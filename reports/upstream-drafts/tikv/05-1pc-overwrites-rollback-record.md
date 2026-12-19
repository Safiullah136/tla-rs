# txn: a pessimistic 1PC commit overwrites another transaction's rollback record at its commit_ts, and the rolled-back transaction can then lock and commit

## Bug Report

`handle_1pc_locks` writes each key's commit record at the one-phase `commit_ts` without looking at the key's
records there. The comment above the write says "Transactions committed with 1PC should be impossible to
overwrite rollback records". An optimistic 1PC prewrite secures that through its newer-version check. A
pessimistic prewrite with `DO_PESSIMISTIC_CHECK` skips that check (`skip_constraint_check`).

Suppose another transaction `U` rolled back on the key while the pessimistic lock was held, and the one-phase
`commit_ts` (`max_ts + 1`) equals `U.start_ts`. Then `U`'s rollback record is replaced by the commit record,
with no overlapped-rollback flag. TiKV writes that rollback record "in case that a stale prewrite command is
received after a cleanup command". Once it is gone, a stale prewrite of `U` succeeds, `CheckTxnStatus` reports
`U` alive, and a commit of `U` succeeds.

We note that TiKV seems to allow this for the record we used. `mark_rollback_on_mismatching_lock` says "A
non-protected rollback record is ok to be overwritten". `Cleanup` and `CheckTxnStatus` push `max_ts` so that
no commit can land on a *protected* rollback record. The record in our reproduction comes from
`BatchRollback`, which is unprotected. If this is the intended contract, we would ask for two things:
- correct the comment in `handle_1pc_locks`;
- state the client obligation it relies on: after its own `BatchRollback`, a client must not commit the
  transaction.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying TiKV's
transaction layer (`src/storage/txn/`) against an abstract Percolator model with
[Verus](https://github.com/verus-lang/verus). In the model, a rolled-back transaction never commits. For this
code path, the verifier could not prove that a pessimistic one-phase commit writes its record at a
`(key, commit_ts)` that holds no other transaction's record, as the comment states. The program below
reproduces the overwrite on v8.5.8.

**LLM disclosure:** LLM tools helped us write the proof annotations, the client program and this text. The
finding comes from the verification.

### What version of TiKV are you using?

v8.5.8 (`a1fdd6a`), from `tiup playground v8.5.8`. The code involved is unchanged on master `2ee9caf`
(2026-10-28).

### What operating system and CPU are you using?

Ubuntu 24.04, Linux 6.8, x86_64 (AMD EPYC 7702P). The cluster is a single-node
`tiup playground v8.5.8 --db 0 --kv 1 --pd 1 --tiflash 0 --without-monitor` with the default configuration.

### Steps to reproduce

The program below uses client-go: the version TiDB v8.5.8 pins, `c3b50791`. It sends single kvrpcpb
requests. It uses fresh keys `k` and `ko`, in one Region:

1. `T` (start `S`) locks `k` pessimistically at `F = S`; `k` is `T`'s primary;
2. `U` (optimistic, start `u`) prewrites `k` and is refused by `T`'s lock. `U`'s client then rolls `k` back
   with `BatchRollback`, which leaves a rollback record of `U` at `(k, u)`;
3. a read of `ko` pushes TiKV's `max_ts`: at `u - 1` in `overwrite` mode, at `u + 5` in `control` mode;
4. `T` sends a one-phase prewrite of `k` with `DO_PESSIMISTIC_CHECK`, minimum `F + 1` and `max_commit_ts` well
   above. TiKV commits it at `max_ts + 1`;
5. a stale prewrite of `U` at `k` arrives;
6. a resolver sends `CheckTxnStatus` for `U` at its primary `k`;
7. `U` sends a commit; the client program plays this step.

To run it, start the playground, put `main.go` and the `go.mod` below in an empty directory, run
`go mod tidy && go build -o repro .`, and then run `./repro 127.0.0.1:2379 overwrite` or `control`. The
program needs Go 1.25; `GOTOOLCHAIN=auto` fetches it.

<details><summary>go.mod</summary>

```
module repro

go 1.25.12

require (
	github.com/pingcap/kvproto v0.0.0-20260608025309-50b863799195
	github.com/tikv/client-go/v2 v2.0.8-0.20260803075849-c3b50791b9fb
)
```

</details>

<details><summary>main.go</summary>

```go
// A pessimistic transaction's one-phase commit writes its record at the commit timestamp c without looking at
// the key's records there. If another transaction U rolled back on that key with start_ts = c, U's rollback record
// (which TiKV writes "in case that a stale prewrite command is received after a cleanup command") is replaced.
// Usage: repro <pd-addr> <mode>   mode: overwrite | control
//
// T locks k pessimistically at F = S. U (start u) tries to prewrite k (refused: T's lock) and its client rolls k back:
// a rollback record of U at (k, u). A read at u-1 (overwrite) or u+5 (control) pushes TiKV's max_ts; T's one-phase
// prewrite of k then commits at max_ts + 1: u (overwrite) or u + 6 (control). Then a late prewrite of U at k arrives.
package main

import (
	"context"
	"fmt"
	"os"
	"time"

	"github.com/pingcap/kvproto/pkg/kvrpcpb"
	"github.com/tikv/client-go/v2/oracle"
	"github.com/tikv/client-go/v2/tikv"
	"github.com/tikv/client-go/v2/tikvrpc"
	"github.com/tikv/client-go/v2/txnkv"
)

func must(err error) {
	if err != nil {
		fmt.Println("FATAL:", err)
		os.Exit(1)
	}
}

func main() {
	pd, mode := os.Args[1], os.Args[2]
	if mode != "overwrite" && mode != "control" {
		fmt.Println("mode: overwrite | control")
		os.Exit(2)
	}
	client, err := txnkv.NewClient([]string{pd})
	must(err)
	store := client.KVStore
	ctx := context.Background()
	ts := func() uint64 {
		t, err := store.GetOracle().GetTimestamp(ctx, &oracle.Option{TxnScope: oracle.GlobalTxnScope})
		must(err)
		return t
	}
	send := func(key []byte, req *tikvrpc.Request) *tikvrpc.Response {
		bo := tikv.NewBackofferWithVars(ctx, 20000, nil)
		loc, err := store.GetRegionCache().LocateKey(bo, key)
		must(err)
		resp, err := store.SendReq(bo, req, loc.Region, 10*time.Second)
		must(err)
		return resp
	}
	mvcc := func(k []byte, tag string) {
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: k})).Resp.(*kvrpcpb.MvccGetByKeyResponse)
		fmt.Printf("%s mvcc: error=%q\n  lock=%v\n  writes=%v\n", tag, r.Error, r.Info.GetLock(), r.Info.GetWrites())
	}

	prefix := fmt.Sprintf("p4-%d-", time.Now().UnixNano())
	k := []byte(prefix + "k")
	ko := []byte(prefix + "other") // another key of the region, for the read that pushes max_ts

	// 1. T locks k pessimistically at F = S (its primary)
	sT := ts()
	fT := sT
	lk := &kvrpcpb.PessimisticLockRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_PessimisticLock, Key: k}},
		PrimaryLock:  k,
		StartVersion: sT,
		ForUpdateTs:  fT,
		LockTtl:      20000,
		WaitTimeout:  -1,
		MinCommitTs:  fT + 1,
	}
	r1 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, lk)).Resp.(*kvrpcpb.PessimisticLockResponse)
	fmt.Printf("key %q  T.start_ts=%d F=%d\n1 T acquire k: errors=%v region_error=%v\n", k, sT, fT, r1.Errors, r1.RegionError)

	// 2. U (optimistic) begins at u, tries to prewrite k: refused by T's lock; U's client rolls k back
	u := ts()
	pwU := &kvrpcpb.PrewriteRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("vU")}},
		PrimaryLock:  k,
		StartVersion: u,
		LockTtl:      3000,
		MinCommitTs:  u + 1,
		TxnSize:      1,
	}
	r2 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pwU)).Resp.(*kvrpcpb.PrewriteResponse)
	fmt.Printf("2 U.start_ts=%d prewrite k: errors=%v region_error=%v\n", u, r2.Errors, r2.RegionError)
	r2b := send(k, tikvrpc.NewRequest(tikvrpc.CmdBatchRollback, &kvrpcpb.BatchRollbackRequest{StartVersion: u, Keys: [][]byte{k}})).Resp.(*kvrpcpb.BatchRollbackResponse)
	fmt.Printf("2 U rollback k: error=%v region_error=%v\n", r2b.Error, r2b.RegionError)
	mvcc(k, "2")

	// 3. a read pushes TiKV's max_ts: to u-1 (overwrite: T's one-phase commit lands at u) or u+5 (control: at u+6)
	at := u - 1
	if mode == "control" {
		at = u + 5
	}
	r3 := send(ko, tikvrpc.NewRequest(tikvrpc.CmdGet, &kvrpcpb.GetRequest{Key: ko, Version: at})).Resp.(*kvrpcpb.GetResponse)
	fmt.Printf("3 read %q at %d: not_found=%v error=%v\n", ko, at, r3.NotFound, r3.Error)

	// 4. T's one-phase prewrite of k (DoPessimisticCheck, as client-go sends it: minimum F+1, max_commit_ts well above)
	pwT := &kvrpcpb.PrewriteRequest{
		Mutations:          []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("vT")}},
		PrimaryLock:        k,
		StartVersion:       sT,
		LockTtl:            3000,
		ForUpdateTs:        fT,
		PessimisticActions: []kvrpcpb.PrewriteRequest_PessimisticAction{kvrpcpb.PrewriteRequest_DO_PESSIMISTIC_CHECK},
		MinCommitTs:        fT + 1,
		MaxCommitTs:        ts() + (10000 << 18),
		TxnSize:            1,
		TryOnePc:           true,
	}
	r4 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pwT)).Resp.(*kvrpcpb.PrewriteResponse)
	c := r4.OnePcCommitTs
	fmt.Printf("4 T one-phase prewrite k: errors=%v region_error=%v one_pc_commit_ts=%d\n", r4.Errors, r4.RegionError, c)
	fmt.Printf("   T's commit timestamp %d vs U's start %d: %s\n", c, u, map[bool]string{true: "EQUAL (the rollback record's position)", false: "different"}[c == u])
	mvcc(k, "4")

	// 5. a late prewrite of U at k (a delayed or retried request): the rollback record is what refuses it
	r5 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pwU)).Resp.(*kvrpcpb.PrewriteResponse)
	fmt.Printf("5 U late prewrite k: errors=%v region_error=%v\n", r5.Errors, r5.RegionError)
	mvcc(k, "5")

	// 6. U's status as a resolver reads it (CheckTxnStatus at U's primary k, rolling back if not found)
	cts := ts()
	r6 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCheckTxnStatus, &kvrpcpb.CheckTxnStatusRequest{PrimaryKey: k, LockTs: u,
		CallerStartTs: cts, CurrentTs: cts, RollbackIfNotExist: true})).Resp.(*kvrpcpb.CheckTxnStatusResponse)
	fmt.Printf("6 CheckTxnStatus(U at k): error=%v action=%v lock_ttl=%d commit_version=%d lock_info=%v\n",
		r6.Error, r6.Action, r6.LockTtl, r6.CommitVersion, r6.LockInfo)

	// 7. a commit of U (the experiment's client plays it): TiKV refuses a rolled-back transaction's commit
	cU := ts()
	r7 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCommit, &kvrpcpb.CommitRequest{StartVersion: u, Keys: [][]byte{k}, CommitVersion: cU})).Resp.(*kvrpcpb.CommitResponse)
	fmt.Printf("7 U commit k at %d: error=%v region_error=%v\n", cU, r7.Error, r7.RegionError)
	mvcc(k, "7")
}
```

</details>

### What did you expect?

This is the `control` run. `U`'s rollback record stays next to `T`'s commit. The stale prewrite is refused
with `WriteConflict`, `CheckTxnStatus` finds `U` rolled back, and `U`'s commit is refused with
`TxnLockNotFound`.

### What did happened?

`T` commits at exactly `u`, and `k` then holds `T`'s commit record at `u` alone. `U`'s stale prewrite
succeeds, `CheckTxnStatus` reports `U` alive (`MinCommitTSPushed`), and `U`'s commit succeeds. Output of
`overwrite` mode on v8.5.8 (client-go's log lines removed):

```
key "p4-1793488538977464289-k"  T.start_ts=470152259556868098 F=470152259556868098
1 T acquire k: errors=[] region_error=<nil>
2 U.start_ts=470152259556868099 prewrite k: errors=[locked:<primary_lock:"p4-1793488538977464289-k" lock_version:470152259556868098 key:"p4-1793488538977464289-k" lock_ttl:20000 lock_type:PessimisticLock lock_for_update_ts:470152259556868098 min_commit_ts:470152259556868099 > ] region_error=<nil>
2 U rollback k: error=<nil> region_error=<nil>
2 mvcc: error=""
  lock=type:PessimisticLock start_ts:470152259556868098 primary:"p4-1793488538977464289-k" versions_to_last_change:1
  writes=[type:Rollback start_ts:470152259556868099 commit_ts:470152259556868099 ]
3 read "p4-1793488538977464289-other" at 470152259556868098: not_found=true error=<nil>
4 T one-phase prewrite k: errors=[] region_error=<nil> one_pc_commit_ts=470152259556868099
   T's commit timestamp 470152259556868099 vs U's start 470152259556868099: EQUAL (the rollback record's position)
4 mvcc: error=""
  lock=<nil>
  writes=[start_ts:470152259556868098 commit_ts:470152259556868099 short_value:"vT" ]
5 U late prewrite k: errors=[] region_error=<nil>
5 mvcc: error=""
  lock=start_ts:470152259556868099 primary:"p4-1793488538977464289-k" short_value:"vU"
  writes=[start_ts:470152259556868098 commit_ts:470152259556868099 short_value:"vT" ]
6 CheckTxnStatus(U at k): error=<nil> action=MinCommitTSPushed lock_ttl=3000 commit_version=0 lock_info=primary_lock:"p4-1793488538977464289-k" lock_version:470152259556868099 key:"p4-1793488538977464289-k" lock_ttl:3000 txn_size:1 min_commit_ts:470152259569975299
7 U commit k at 470152259569975300: error=<nil> region_error=<nil>
7 mvcc: error=""
  lock=<nil>
  writes=[start_ts:470152259556868099 commit_ts:470152259569975300 short_value:"vU"  start_ts:470152259556868098 commit_ts:470152259556868099 short_value:"vT" ]
```

In `control` mode, `T` commits at `u + 6`, both records stay, step 5 fails with `WriteConflict`, step 6
returns `NoAction`, and step 7 fails with `TxnLockNotFound`.

### Where

`src/storage/txn/commands/prewrite.rs`, `handle_1pc_locks`, lines 971–991 (the same on master):

```rust
for (key, lock, delete_pessimistic_lock) in std::mem::take(&mut txn.locks_for_1pc) {
    let write = Write::new(
        WriteType::from_lock_type(lock.lock_type).unwrap(),
        txn.start_ts,
        lock.short_value,
    )
    ...;
    // Transactions committed with 1PC should be impossible to overwrite rollback
    // records.
    txn.put_write(key.clone(), commit_ts, write.as_ref().to_bytes());
```

`src/storage/txn/actions/prewrite.rs`: a pessimistic prewrite with `DO_PESSIMISTIC_CHECK` skips
`check_for_newer_version` (line 192, and `skip_constraint_check` at lines 897–905; 896–904 on master). That
check is what keeps an optimistic one-phase commit above every record of its keys.

`src/storage/mvcc/txn.rs:207-219`, `mark_rollback_on_mismatching_lock`, returns early for an unprotected
rollback ("A non-protected rollback record is ok to be overwritten"). It also returns early for a lock that
does not use async commit, which a pessimistic lock does not.

### Impact

A transaction whose client rolled it back can take a lock again and commit. The coincidence
`commit_ts = U.start_ts` needs `max_ts = U.start_ts - 1` at `T`'s prewrite. Any read at that timestamp
produces it, and TSO timestamps are consecutive. We do not claim a TiDB/client-go path:
- the client program plays `U`'s stale prewrite and `U`'s commit;
- a correct client does not commit after its own `BatchRollback`;
- we have not measured how often the coincidence occurs under load.

Related, but not the same: tikv/tikv#7364, where a collapsed rollback record lets a pessimistic transaction
commit, and the design argument in tikv/sig-transaction#46 that a commit never overwrites a rollback record.

### Suggested fix

If a one-phase commit should never replace another transaction's rollback record, `handle_1pc_locks` could
check the write at `(k, commit_ts)`. If a rollback is there, it could either set `has_overlapped_rollback` on
the commit record, as a two-phase commit does through `lock.rollback_ts`, or fall back to 2PC. If the
overwrite is intended for unprotected records, the comment should say so. We have not written or verified a
patch.

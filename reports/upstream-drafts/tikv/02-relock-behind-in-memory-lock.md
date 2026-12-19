# txn: a re-lock that falls back to Raft leaves the older in-memory pessimistic lock in front of it

## Bug Report

With in-memory pessimistic locks on (the default), a key's pessimistic lock can live in the leader's in-memory
table. Suppose the same transaction later re-locks the key at a larger `for_update_ts`, and the new lock does
not go into the table. This happens when the table cannot take the batch. The re-lock is then proposed through
Raft as `Modify::PessimisticLock`.

The scheduler marks a table entry deleted only for `Modify::Put` and `Modify::Delete` on CF_LOCK, so the old
entry stays. `load_lock` reads the table first, so every later command sees the old lock instead of the stored
one:
- A `PessimisticRollback` with a `for_update_ts` between the two deletes the newer lock. TiKV is supposed to
  keep a lock whose `for_update_ts` is above the request's.
- The transaction's own `TxnHeartBeat` writes the old lock back, which regresses the stored lock's
  `for_update_ts`. `CheckTxnStatus` also writes back the lock it read.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying TiKV's
transaction layer (`src/storage/txn/`) against an abstract Percolator model with
[Verus](https://github.com/verus-lang/verus). The proof treats the in-memory table as a cache of CF_LOCK. It
needs the table never to hold an entry older than the stored lock of the same key. Checking the scheduler's
write path against that requirement exposed the case below, and the program below reproduces it on v8.5.8.

**LLM disclosure:** LLM tools helped us write the proof annotations, the client program and this text. The
finding comes from the verification.

### What version of TiKV are you using?

v8.5.8 (`a1fdd6a`), from `tiup playground v8.5.8`. The code involved is unchanged on master `2ee9caf`
(2026-10-28).

### What operating system and CPU are you using?

Ubuntu 24.04, Linux 6.8, x86_64 (AMD EPYC 7702P). The cluster is a single-node
`tiup playground v8.5.8 --db 0 --kv 1 --pd 1 --tiflash 0 --without-monitor --kv.config tikv.toml`. The
`tikv.toml` file only lowers the per-peer table limit, so that a small batch overflows it:

```toml
[pessimistic-txn]
in-memory-peer-size-limit = "1KB"
```

The default limit is 512 KiB. Any batch that exceeds the room left takes the same path.

### Steps to reproduce

The program below uses client-go: the version TiDB v8.5.8 pins, `c3b50791`. It sends single kvrpcpb requests
to the key's Region leader. It uses one fresh key `k` and one transaction `T` with start `S`:

1. `PessimisticLock(k, primary k, S, for_update_ts F1 = S)`: a one-key batch, which goes into the table;
2. `PessimisticLock({k} + 16 new 200-byte keys, S, for_update_ts F2 > F1)`: the batch exceeds the table's room,
   so it goes through Raft, and `k`'s re-lock becomes `Modify::PessimisticLock` at `F2` in CF_LOCK;
3. depending on the mode:
   - `rollback`: `PessimisticRollback(k, S, for_update_ts Fmid)`, with `F1 < Fmid < F2`;
   - `heartbeat`: `TxnHeartBeat(k, S, advise_ttl 30000)`;
   - `control`: as `rollback`, but step 2 re-locks `k` alone, which fits the table.

After each step the program prints `MvccGetByKey` and `ScanLock`. `MvccGetByKey` reads the table first;
`ScanLock` shows the stored lock.

To run it, start the playground, put `main.go` and the `go.mod` below in an empty directory, run
`go mod tidy && go build -o repro .`, and then run `./repro 127.0.0.1:2379 rollback`, `heartbeat` or
`control`. The program needs Go 1.25; `GOTOOLCHAIN=auto` fetches it.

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
// A re-lock that falls back to Raft leaves the older in-memory pessimistic lock in front of the new one.
// Usage: repro <pd-addr> <mode>   mode: inspect | rollback | heartbeat | control (the rollback with a re-lock that fits the table)
//
// Needs TiKV with in-memory pessimistic locks on (the default) and a small per-peer table
// (in-memory-peer-size-limit = "1KB"). Transaction T locks k at F1 (into the table), then re-locks k at F2 > F1 together
// with enough new keys that the batch does not fit the table: the whole batch goes through Raft, k's new lock L2 lands in
// CF_LOCK as `Modify::PessimisticLock`, which the scheduler's deletion marking skips, so the table keeps L1.
package main

import (
	"bytes"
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
	prefix := fmt.Sprintf("im1-%d-", time.Now().UnixNano())
	k := []byte(prefix + "k")
	s := ts()
	f1 := s
	fmt.Printf("key %q  T.start_ts=%d F1=%d\n", k, s, f1)

	lock := func(keys [][]byte, fut uint64) *kvrpcpb.PessimisticLockResponse {
		ms := make([]*kvrpcpb.Mutation, 0, len(keys))
		for _, kk := range keys {
			ms = append(ms, &kvrpcpb.Mutation{Op: kvrpcpb.Op_PessimisticLock, Key: kk})
		}
		req := &kvrpcpb.PessimisticLockRequest{Mutations: ms, PrimaryLock: k, StartVersion: s, ForUpdateTs: fut,
			LockTtl: 20000, WaitTimeout: -1, MinCommitTs: fut + 1}
		return send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, req)).Resp.(*kvrpcpb.PessimisticLockResponse)
	}
	// the two views of k's lock: the table first (MvccGetByKey / load_lock-style) and storage first (ScanLock: storage wins)
	views := func(tag string) {
		mv := send(k, tikvrpc.NewRequest(tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: k})).Resp.(*kvrpcpb.MvccGetByKeyResponse)
		fmt.Printf("%s MvccGetByKey: error=%q lock=%v\n", tag, mv.Error, mv.Info.GetLock())
		sl := send(k, tikvrpc.NewRequest(tikvrpc.CmdScanLock, &kvrpcpb.ScanLockRequest{MaxVersion: ts(), StartKey: k, EndKey: append(append([]byte{}, k...), 0), Limit: 10})).Resp.(*kvrpcpb.ScanLockResponse)
		for _, l := range sl.Locks {
			if bytes.Equal(l.Key, k) {
				fmt.Printf("%s ScanLock: k lock_version=%d for_update_ts=%d ttl=%d type=%v\n", tag, l.LockVersion, l.LockForUpdateTs, l.LockTtl, l.LockType)
			}
		}
		if len(sl.Locks) == 0 {
			fmt.Printf("%s ScanLock: no lock at k (error=%v)\n", tag, sl.Error)
		}
	}

	// 1. T locks k at F1: a one-key batch, into the in-memory table
	r1 := lock([][]byte{k}, f1)
	fmt.Printf("1 lock k @F1: errors=%v region_error=%v\n", r1.Errors, r1.RegionError)
	views("1")

	// 2. T re-locks k at F2 > F1 with 16 new 200-byte keys: the batch exceeds the 1 KB table, so it goes through Raft
	f2 := ts()
	keys := [][]byte{k}
	n := 16
	if mode == "control" { n = 0 } // the control: the re-lock of k alone fits the table (no fallback to Raft)
	for i := 0; i < n; i++ {
		keys = append(keys, []byte(fmt.Sprintf("%s%03d-%s", prefix, i, string(bytes.Repeat([]byte("x"), 200)))))
	}
	r2 := lock(keys, f2)
	fmt.Printf("2 re-lock k + %d keys @F2=%d: errors=%v region_error=%v\n", n, f2, r2.Errors, r2.RegionError)
	views("2")

	switch mode {
	case "inspect":
	case "rollback", "control":
		// 3. a pessimistic rollback of T at F1 < Fmid < F2: L2 (at F2) should stay (the rollback deletes a lock only at
		//    or below the request's for_update_ts)
		fmid := f1 + 1
		pr := &kvrpcpb.PessimisticRollbackRequest{StartVersion: s, ForUpdateTs: fmid, Keys: [][]byte{k}}
		r3 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticRollback, pr)).Resp.(*kvrpcpb.PessimisticRollbackResponse)
		fmt.Printf("3 pessimistic rollback k @Fmid=%d (F1 < Fmid < F2): errors=%v region_error=%v\n", fmid, r3.Errors, r3.RegionError)
		views("3")
	case "heartbeat":
		// 3. T's heartbeat on its primary k: it reads the lock and writes it back with the new TTL
		hb := &kvrpcpb.TxnHeartBeatRequest{PrimaryLock: k, StartVersion: s, AdviseLockTtl: 30000}
		r3 := send(k, tikvrpc.NewRequest(tikvrpc.CmdTxnHeartBeat, hb)).Resp.(*kvrpcpb.TxnHeartBeatResponse)
		fmt.Printf("3 heartbeat k: error=%v lock_ttl=%d region_error=%v\n", r3.Error, r3.LockTtl, r3.RegionError)
		views("3")
	default:
		fmt.Println("mode: inspect | rollback | heartbeat")
		os.Exit(2)
	}
}
```

</details>

### What did you expect?

The stored lock after step 2 is at `F2`. A pessimistic rollback at `Fmid < F2` should leave it in place, as in
the `control` run. A heartbeat should only extend its TTL.

### What did happened?

After step 2, `ScanLock` shows the stored lock at `F2`. The rollback at `Fmid` then removes `k`'s lock entirely
(`rollback`, v8.5.8, client-go's log lines removed):

```
key "im1-1793472863484222542-k"  T.start_ts=470148150319906818 F1=470148150319906818
1 lock k @F1: errors=[] region_error=<nil>
1 ScanLock: k lock_version=470148150319906818 for_update_ts=470148150319906818 ttl=20000 type=PessimisticLock
2 re-lock k + 16 keys @F2=470148150319906821: errors=[] region_error=<nil>
2 ScanLock: k lock_version=470148150319906818 for_update_ts=470148150319906821 ttl=20000 type=PessimisticLock
3 pessimistic rollback k @Fmid=470148150319906819 (F1 < Fmid < F2): errors=[] region_error=<nil>
3 MvccGetByKey: error="" lock=<nil>
3 ScanLock: no lock at k (error=<nil>)
```

The heartbeat writes the stored lock back at `F1`, with the new TTL (`heartbeat`):

```
2 re-lock k + 16 keys @F2=470148150346121221: errors=[] region_error=<nil>
2 ScanLock: k lock_version=470148150346121218 for_update_ts=470148150346121221 ttl=20000 type=PessimisticLock
3 heartbeat k: error=<nil> lock_ttl=30000 region_error=<nil>
3 ScanLock: k lock_version=470148150346121218 for_update_ts=470148150346121218 ttl=30000 type=PessimisticLock
```

In the `control` run, where the re-lock fits the table, the same rollback leaves the lock at `F2`:

```
2 re-lock k + 0 keys @F2=470148150359228421: errors=[] region_error=<nil>
2 ScanLock: k lock_version=470148150359228418 for_update_ts=470148150359228421 ttl=20000 type=PessimisticLock
3 pessimistic rollback k @Fmid=470148150359228419 (F1 < Fmid < F2): errors=[] region_error=<nil>
3 ScanLock: k lock_version=470148150359228418 for_update_ts=470148150359228421 ttl=20000 type=PessimisticLock
```

### Where

`src/storage/txn/scheduler.rs`, the write path, lines 1783–1794 on v8.5.8 (1826–1837 on master):

```rust
to_be_write
    .modifies
    .iter()
    .filter_map(|write| match write {
        Modify::Put(cf, key, ..) | Modify::Delete(cf, key) if *cf == CF_LOCK => {
            locks.get_mut(key).map(|(_, deleted)| {
                *deleted = true;
                key.to_owned()
            })
        }
        _ => None,
    })
```

The comment above this code says "Mutations on the lock CF should overwrite the memory locks". A re-lock of a
key that the transaction already holds is written by `txn.put_pessimistic_lock` as `Modify::PessimisticLock`
(`actions/acquire_pessimistic_lock.rs:447-448`). Its column family is CF_LOCK, but the match does not cover it.

`src/storage/mvcc/reader/reader.rs`, `load_lock`, lines 233–236 (the same on master), reads the table first:

```rust
pub fn load_lock(&mut self, key: &Key) -> Result<Option<LockOrSharedLocks>> {
    if let Some(pessimistic_lock) = self.load_in_memory_pessimistic_lock(key)? {
        return Ok(Some(Either::Left(pessimistic_lock)));
    }
```

`try_write_in_memory_pessimistic_locks` (`scheduler.rs`, line 2042 on v8.5.8, 2167 on master) is where a
batch falls back to Raft. That happens when the batch exceeds the per-peer or per-instance limit, or when the
table is not writable. The table is not writable during a leader transfer, and after `pessimistic-txn.in-memory`
is switched off online. In that second case, every entry left in the table shadows later re-locks of its key.

### Impact

Only the same transaction's lock is affected; no other transaction's state changes. Prewrite's
`DO_PESSIMISTIC_CHECK` and the `for_update_ts` constraints turn the damage into a retry or an abort. We have
not shown a safety violation. The effects are:
- a pessimistic rollback deletes a lock that it should keep;
- a heartbeat or `CheckTxnStatus` regresses a lock's `for_update_ts`. A later prewrite with a
  `for_update_ts` constraint then fails, which aborts or retries a transaction that held its lock.

The trigger here is the table's memory limit. We have not shown that stock TiDB produces this exact
sequence: a statement that re-locks an already locked key at a newer `for_update_ts`, in a batch that falls
back to Raft, followed by a heartbeat or a pessimistic rollback below the new `for_update_ts`.

### Suggested fix

Treat `Modify::PessimisticLock` on CF_LOCK like `Put` and `Delete` in the deletion marking:

```rust
Modify::Put(cf, key, ..) | Modify::Delete(cf, key) if *cf == CF_LOCK => { /* as now */ }
Modify::PessimisticLock(key, _) => { /* the same marking */ }
```

Alternatively, overwrite the table entry with the new lock. We have not written or verified a patch.

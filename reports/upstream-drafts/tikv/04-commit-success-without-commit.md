# txn: Commit of a primary key that holds only the transaction's pessimistic lock removes the lock, commits nothing, and replies success

## Bug Report

When `commit` meets a pessimistic lock of the transaction, it removes the lock instead of committing ("rollback
a pessimistic lock when trying to commit"). The `Commit` command still replies success with the requested
`commit_version`. On a secondary key of a committed transaction, this cleans up a stale lock, and it is
correct. On the transaction's primary key, it is not: no commit record is written anywhere. A resolver that
checks the transaction afterwards finds it rolled back, while the client has been told it committed at `C`.

We reached this state with a stale `PessimisticLock` of a transaction whose rollback record on its primary had
been collapsed:
- A `BatchRollback` with no lock present writes an unprotected rollback record. It cannot tell whether the key
  is a primary.
- Another transaction's rollback on the same key then collapses that record.
- The acquire's `PessimisticLockRolledBack` check only looks for that record, so it now grants the lock.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying TiKV's
transaction layer (`src/storage/txn/`) against an abstract Percolator model with
[Verus](https://github.com/verus-lang/verus). We require each reply to match the store. For this code path,
the verifier could not prove that a successful `Commit` reply at a transaction's primary key comes with the
transaction's commit record on that key. The program below reproduces the reply on v8.5.8.

**LLM disclosure:** LLM tools helped us write the proof annotations, the client program and this text. The
finding comes from the verification.

### What version of TiKV are you using?

v8.5.8 (`a1fdd6a`), from `tiup playground v8.5.8`. The `commit` path is unchanged on master `2ee9caf`
(2026-10-28), apart from the logging.

### What operating system and CPU are you using?

Ubuntu 24.04, Linux 6.8, x86_64 (AMD EPYC 7702P). The cluster is a single-node
`tiup playground v8.5.8 --db 0 --kv 1 --pd 1 --tiflash 0 --without-monitor` with the default configuration.

### Steps to reproduce

The program below uses client-go: the version TiDB v8.5.8 pins, `c3b50791`. It sends single kvrpcpb requests
to the key's Region leader. It uses one fresh key `k`, a transaction `T` with start `S`, and a transaction `U`
with start `U > S`:

1. `BatchRollback(k, S)` while `T` holds no lock on `k`: `T`'s rollback record at `(k, S)`, unprotected;
2. `BatchRollback(k, U)`: `U`'s rollback record, which collapses `T`'s (in `collapse` mode only);
3. `T`'s stale `PessimisticLock(k, primary k, S, for_update_ts F)` with a fresh `F`, as a retried lock request
   carries it;
4. `Commit(k, S, C)`;
5. `CheckTxnStatus(k, S, rollback_if_not_exist)`: what a resolver learns of `T`;
6. `Get(k)` at a fresh timestamp.

To run it, start the playground, put `main.go` and the `go.mod` below in an empty directory, run
`go mod tidy && go build -o repro .`, and then run `./repro 127.0.0.1:2379 collapse` or `control`. The
`control` mode skips step 2. The program needs Go 1.25; `GOTOOLCHAIN=auto` fetches it.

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
// A pessimistic transaction T whose rollback record at its primary was collapsed takes a pessimistic lock there again
// (a late acquire), and T's commit request then removes that lock, commits nothing and replies success; a resolver
// afterwards finds T rolled back.
// Usage: repro <pd-addr> <mode>   mode: collapse | control
//
// collapse: T's unprotected rollback at (k, S) (BatchRollback with no lock on k) is collapsed by another transaction's
// rollback at (k, U); control: the same without U's rollback, so T's rollback record stays.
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
	if mode != "collapse" && mode != "control" {
		fmt.Println("mode: collapse | control")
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
	rollback := func(k []byte, start uint64) *kvrpcpb.BatchRollbackResponse {
		return send(k, tikvrpc.NewRequest(tikvrpc.CmdBatchRollback, &kvrpcpb.BatchRollbackRequest{StartVersion: start, Keys: [][]byte{k}})).Resp.(*kvrpcpb.BatchRollbackResponse)
	}

	k := []byte(fmt.Sprintf("p1c-%d", time.Now().UnixNano()))
	s := ts() // T's start
	u := ts() // U's start (another transaction, above S)
	fmt.Printf("key %q  T.start_ts=%d  U.start_ts=%d  mode=%s\n", k, s, u, mode)

	// 1. T is rolled back on k while it holds no lock there (T's client gives up): the
	//    missing-lock path writes T's rollback record at (k, S), unprotected
	r1 := rollback(k, s)
	fmt.Printf("1 BatchRollback(T, k): error=%v region_error=%v\n", r1.Error, r1.RegionError)
	mvcc(k, "1")

	// 2. (collapse) U is rolled back on k the same way: U's record at (k, U), and T's earlier unprotected one collapsed
	if mode == "collapse" {
		r2 := rollback(k, u)
		fmt.Printf("2 BatchRollback(U, k): error=%v region_error=%v\n", r2.Error, r2.RegionError)
		mvcc(k, "2")
	}

	// 3. T's late pessimistic lock request on k, as a retried acquire carries it (a fresh for_update_ts F above U)
	f := ts()
	lk := &kvrpcpb.PessimisticLockRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_PessimisticLock, Key: k}},
		PrimaryLock:  k,
		StartVersion: s,
		ForUpdateTs:  f,
		LockTtl:      3000,
		WaitTimeout:  -1,
		MinCommitTs:  f + 1,
	}
	r3 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, lk)).Resp.(*kvrpcpb.PessimisticLockResponse)
	fmt.Printf("3 PessimisticLock(T, k, for_update_ts %d): errors=%v region_error=%v\n", f, r3.Errors, r3.RegionError)
	mvcc(k, "3")

	// 4. T's commit request on k (its primary) at C
	c := ts()
	r4 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCommit, &kvrpcpb.CommitRequest{StartVersion: s, Keys: [][]byte{k}, CommitVersion: c})).Resp.(*kvrpcpb.CommitResponse)
	fmt.Printf("4 Commit(T, k, %d): error=%v region_error=%v commit_version=%d\n", c, r4.Error, r4.RegionError, r4.CommitVersion)
	mvcc(k, "4")

	// 5. what a resolver learns of T at its primary
	cts := ts()
	r5 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCheckTxnStatus, &kvrpcpb.CheckTxnStatusRequest{PrimaryKey: k, LockTs: s,
		CallerStartTs: cts, CurrentTs: cts, RollbackIfNotExist: true})).Resp.(*kvrpcpb.CheckTxnStatusResponse)
	fmt.Printf("5 CheckTxnStatus(T at k): error=%v action=%v lock_ttl=%d commit_version=%d\n", r5.Error, r5.Action, r5.LockTtl, r5.CommitVersion)
	mvcc(k, "5")

	// 6. a read of k after T's commit timestamp: T's value would be there had T committed
	r6 := send(k, tikvrpc.NewRequest(tikvrpc.CmdGet, &kvrpcpb.GetRequest{Key: k, Version: ts()})).Resp.(*kvrpcpb.GetResponse)
	fmt.Printf("6 Get(k): not_found=%v value=%q error=%v\n", r6.NotFound, r6.Value, r6.Error)
}
```

</details>

### What did you expect?

In the `control` run, where `T`'s rollback record stays, step 3 fails with `PessimisticLockRolledBack` and
step 4 fails with `TxnLockNotFound`. With the record collapsed, step 4 should still not reply success: no
commit record of `T` exists, and none is written.

### What did happened?

After step 2, only `U`'s rollback record is on `k`. Step 3 succeeds. Step 4 replies success with
`commit_version` `C`, removes the lock and writes nothing. Step 5 then reports `T` rolled back
(`LockNotExistRollback`), and step 6 finds no value. Output of `collapse` mode on v8.5.8:

```
key "p1c-1793499542394643738"  T.start_ts=470155144038449154  U.start_ts=470155144038449155  mode=collapse
1 BatchRollback(T, k): error=<nil> region_error=<nil>
1 mvcc: error=""
  lock=<nil>
  writes=[type:Rollback start_ts:470155144038449154 commit_ts:470155144038449154 ]
2 BatchRollback(U, k): error=<nil> region_error=<nil>
2 mvcc: error=""
  lock=<nil>
  writes=[type:Rollback start_ts:470155144038449155 commit_ts:470155144038449155 ]
3 PessimisticLock(T, k, for_update_ts 470155144038449156): errors=[] region_error=<nil>
3 mvcc: error=""
  lock=type:PessimisticLock start_ts:470155144038449154 primary:"p1c-1793499542394643738" versions_to_last_change:1
  writes=[type:Rollback start_ts:470155144038449155 commit_ts:470155144038449155 ]
4 Commit(T, k, 470155144038449157): error=<nil> region_error=<nil> commit_version=470155144038449157
4 mvcc: error=""
  lock=<nil>
  writes=[type:Rollback start_ts:470155144038449155 commit_ts:470155144038449155 ]
5 CheckTxnStatus(T at k): error=<nil> action=LockNotExistRollback lock_ttl=0 commit_version=0
5 mvcc: error=""
  lock=<nil>
  writes=[type:Rollback start_ts:470155144038449155 commit_ts:470155144038449155  type:Rollback start_ts:470155144038449154 commit_ts:470155144038449154 short_value:"p" ]
6 Get(k): not_found=true value="" error=<nil>
```

TiKV's log for step 4:

```
[2026/11/01 02:19:02.413 +00:00] [WARN] [commit.rs:119] ["rollback a pessimistic lock when trying to commit"] [commit_ts=470155144038449157] [start_ts=470155144038449154] [key=7031632D31373933FF3439393534323339FF3436343337333800FE] [thread_id=174]
```

### Where

`src/storage/txn/actions/commit.rs`, `commit`, lines 112–129 and 136–150 on v8.5.8 (lines 168–188 and onward
on master):

```rust
// It's an abnormal routine since pessimistic locks shouldn't be committed in
// our transaction model. But a pessimistic lock will be left if the pessimistic
// rollback request fails to send or TiKV receives duplicated stale pessimistic
// lock request, and the transaction need not to acquire this lock again(due to
// WriteConflict). If the transaction is committed, we should remove the
// pessimistic lock (like pessimistic_rollback) instead of committing.
if lock.is_pessimistic_lock() {
    warn!("rollback a pessimistic lock when trying to commit"; ...);
    (lock, shared_locks, false)
}
...
if !commit {
    // Rollback a stale pessimistic lock (or remove a sub-lock from shared
    // locks). This function must be called by resolve-lock in this case.
    assert!(lock.is_pessimistic_lock());
    return match shared_locks { ... None => Ok(txn.unlock_key(key, lock.is_pessimistic_txn(), TimeStamp::zero())) };
}
```

`src/storage/txn/commands/commit.rs:71-73` replies `TxnStatus::committed(self.commit_ts)` whatever `commit`
did. The comment's condition, "If the transaction is committed", is not checked.

How the state arises (all unchanged on master):
- `src/storage/txn/commands/rollback.rs:59-62`: `BatchRollback` calls `cleanup(.., protect_rollback = false)`.
  ("Rollback is called only if the transaction is known to fail.")
- `src/storage/txn/actions/check_txn_status.rs:423-433`: `collapse_prev_rollback` deletes the previous
  unprotected rollback record of the key.
- `src/storage/txn/actions/acquire_pessimistic_lock.rs:196-224`: the acquire refuses a rolled-back transaction
  only by finding its rollback record at `start_ts`.

### Impact

TiKV acknowledges a commit that it did not perform. The client is told that `T` committed at `C`, and every
later reader and resolver sees `T` rolled back.

Reaching this needs a stale lock request and then a commit after the client's own `BatchRollback`. A correct
client does not send that commit, so this is a robustness issue: a reply that contradicts the store. We do not
claim a TiDB/client-go path. The state before the commit, a rolled-back transaction's pessimistic lock on its
primary, belongs to the tikv/tikv#7364 family. Its fix protects a primary's rollback only when the lock is
present (`rollback_lock`'s `protected`), not on the missing-lock path that `BatchRollback` takes here.

### Fix

On the pessimistic-lock branch of `commit`, when the key is the lock's primary
(`key.is_encoded_from(&lock.primary)`), look up the transaction's commit record. If the transaction has
committed, remove the lock and succeed, as now. Otherwise, return `TxnLockNotFound` and write nothing. On
secondaries, the current behaviour is what resolve-lock needs and is kept.

**Formally verified fix.** We made the change in our Verus port. Verus now proves that a successful `Commit` reply
at a transaction's primary comes with the transaction's commit record there, without the assumption that
the primary never holds a stale lock of the transaction. The state itself remains possible: TiKV cannot see
an unprotected rollback record once another transaction's rollback has collapsed it. What the fix removes is
the success reply. The check applies to a plain lock only; a sub-lock of shared locks keeps its behaviour.

TiKV's tests, at master `2ee9caf` and at v8.5.8: with the patch, all `storage::` unit tests pass. A new test,
`test_commit_pessimistic_lock_at_primary_without_commit_record`, fails without the patch. One existing test,
`test_commit_pessimistic_lock` (`mvcc/txn.rs`), asserted the behaviour reported here: a commit at the primary
over a bare pessimistic lock succeeds and writes nothing. It now expects the error at the primary, and keeps the
old behaviour at a secondary.

On a v8.5.8 TiKV built with the patch, the program above (`collapse`) gets `TxnLockNotFound` for the commit. The
stale lock stays until the resolvers handle it.

<details><summary>Patch against master 2ee9caf (the fix and its tests)</summary>

```diff
diff --git a/src/storage/mvcc/txn.rs b/src/storage/mvcc/txn.rs
index 240227a..0cbb593 100644
--- a/src/storage/mvcc/txn.rs
+++ b/src/storage/mvcc/txn.rs
@@ -1281,8 +1281,15 @@ pub(crate) mod tests {
         let k = b"k";
         must_acquire_pessimistic_lock(&mut engine, k, k, 10, 10);
         must_commit_err(&mut engine, k, 20, 30, None);
-        must_commit(&mut engine, k, 10, 20);
+        // At its primary, a transaction with no commit record is not committed by removing
+        // its pessimistic lock.
+        must_commit_err(&mut engine, k, 10, 20, None);
         must_seek_write_none(&mut engine, k, 30);
+        // At a secondary the stale pessimistic lock is removed and nothing is written.
+        let s = b"s";
+        must_acquire_pessimistic_lock(&mut engine, s, k, 10, 10);
+        must_commit(&mut engine, s, 10, 20);
+        must_seek_write_none(&mut engine, s, 30);
     }
 
     #[test]
diff --git a/src/storage/txn/actions/commit.rs b/src/storage/txn/actions/commit.rs
index e3d7a67..293ac54 100644
--- a/src/storage/txn/actions/commit.rs
+++ b/src/storage/txn/actions/commit.rs
@@ -172,6 +172,26 @@ pub fn commit<S: Snapshot>(
             // WriteConflict). If the transaction is committed, we should remove the
             // pessimistic lock (like pessimistic_rollback) instead of committing.
             if lock.is_pessimistic_lock() {
+                // At the transaction's primary the commit is the transaction's: without its
+                // commit record there the transaction is not committed, and removing a
+                // stale pessimistic lock is no commit to report as one.
+                if shared_locks.is_none() && key.is_encoded_from(&lock.primary) {
+                    match reader.get_txn_commit_record(&key)?.info() {
+                        Some((_, WriteType::Put))
+                        | Some((_, WriteType::Delete))
+                        | Some((_, WriteType::Lock)) => {}
+                        _ => {
+                            let mvcc_info = collect_mvcc(reader);
+                            return Err(ErrorInner::TxnLockNotFound {
+                                start_ts: reader.start_ts,
+                                commit_ts,
+                                key: key.into_raw()?,
+                                mvcc_info,
+                            }
+                            .into());
+                        }
+                    }
+                }
                 warn!(
                     "rollback a pessimistic lock when trying to commit";
                     "key" => %key,
@@ -973,4 +993,32 @@ pub mod tests {
         // (it was rolled back, not committed)
         must_not_have_write(&mut engine, key, commit_ts);
     }
+
+    #[test]
+    fn test_commit_pessimistic_lock_at_primary_without_commit_record() {
+        // At the transaction's primary, a commit that meets the transaction's own
+        // pessimistic lock and finds no commit record of the transaction must not report
+        // a commit: the lock is no commit point.
+        let mut engine = TestEngineBuilder::new().build().unwrap();
+        let (p, s) = (b"p", b"s");
+        must_acquire_pessimistic_lock(&mut engine, p, p, 10, 10);
+        must_err(&mut engine, p, 10, 20, None);
+        must_not_have_write(&mut engine, p, 20);
+        crate::storage::txn::actions::acquire_pessimistic_lock::tests::must_pessimistic_locked(
+            &mut engine, p, 10, 10,
+        );
+
+        // at a secondary the stale lock is still removed (what resolve-lock needs)
+        must_acquire_pessimistic_lock(&mut engine, s, p, 10, 10);
+        let res = must_succeed(&mut engine, s, 10, 20).unwrap();
+        assert_eq!(res.commit_ts, 0.into());
+        must_unlocked(&mut engine, s);
+
+        // with the transaction's commit record at the primary, a stale lock there goes
+        let q = b"q";
+        must_acquire_pessimistic_lock(&mut engine, q, q, 30, 30);
+        must_pessimistic_prewrite_put(&mut engine, q, b"v", q, 30, 30, DoPessimisticCheck);
+        must_succeed(&mut engine, q, 30, 40);
+        must_written(&mut engine, q, 30, 40, WriteType::Put);
+    }
 }
```

</details>

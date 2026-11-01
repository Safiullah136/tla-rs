# p1-commit-reply: a commit that replies success for a transaction it does not commit

The second variant of candidate P-1 (`docs/ghost-log/tikv/pessimistic.md` §5.7, finding T-3), and the effect the
reply obligation exposed. Written and run 2026-11-01 on v8.5.8.

**Question.** The IOMatch output obligation (`coupling.md` §4.38, CS-3) asks that a commit reply of success at the
transaction's primary come with the commit in the store: the reply's status is the store's. TiKV's commit, meeting the
transaction's own pessimistic lock on a key, removes the lock, commits nothing and returns success
(`actions/commit.rs`: "rollback a pessimistic lock when trying to commit"). The obligation therefore needs the primary
never to hold a pessimistic lock of a transaction that is rolled back — which the port's store keeps only through the
acquire's premise P-1, and the spec does not exclude (an aborted transaction may lock its primary again once its
rollback record is collapsed). So: can a rolled-back transaction lock its primary again on TiKV, and what does a commit
then reply?

**Setup.** `tiup playground v8.5.8 --db 0 --kv 1 --pd 1 --tiflash 0 --without-monitor`; `main.go`, a client-go client
(the module TiDB v8.5.8 pins, `c3b50791`) sending single kvrpcpb requests to the key's region leader, timestamps from PD.

**Steps** (one fresh key `k`; transaction `T` with start `S`, another transaction `U` with start `U > S`):
1. `BatchRollback(k, S)` while `T` holds no lock on `k`: the missing-lock path writes `T`'s rollback record at `(k, S)`,
   unprotected (`BatchRollback` passes `protect_rollback = false`; with no lock TiKV cannot tell the key is a primary);
2. (`collapse` only) `BatchRollback(k, U)`: `U`'s rollback record, and `T`'s earlier unprotected one collapsed
   (`collapse_prev_rollback`);
3. `T`'s late `PessimisticLock(k, primary k, S, for_update_ts F)` with a fresh `F` (a retried acquire's);
4. `Commit(k, S, C)`;
5. `CheckTxnStatus(k, S, rollback_if_not_exist)` — what a resolver learns of `T`;
6. `Get(k)` at a fresh timestamp.

**Result, 2026-11-01, v8.5.8** (`results/2026-11-01-v8.5.8/`, two runs of each mode, the same).
- `control` (`control.out`): step 3 fails, `PessimisticLockRolledBack`; step 4 fails, `TxnLockNotFound`; step 5 `NoAction`
  (the rollback record stands); step 6 not found.
- `collapse` (`collapse.out`): after step 2 only `U`'s rollback record is on `k`. Step 3 succeeds — `T`'s pessimistic lock
  on its primary after its rollback (the second variant of P-1). Step 4 replies success with `commit_version` `C`, and
  removes the lock: no commit record of `T` (MVCC after step 4), TiKV logging `rollback a pessimistic lock when trying to
  commit` (`tikv-warn.txt`). Step 5 reports `LockNotExistRollback` and writes `T`'s rollback; step 6 finds nothing. A
  client told its transaction committed at `C` while TiKV rolls it back.

**What it shows and what it does not.** On the TiKV side: a primary's rollback written with no lock present is
unprotected and can be collapsed by another transaction's rollback; the transaction's own pessimistic lock can then be
taken there again; and a commit meeting that lock replies success while committing nothing. The client plays every
request. A stock client reaches step 3 with a delayed acquire (the request that lost the race with the rollback); step 4
is a commit after the client's own rollback, which a correct client does not send — as the rollback after commit in the
first variant (`../p1-stale-lock/`). The reply is the harm the verification exposes: TiKV's commit acknowledges a commit
it did not perform.

**Known upstream.** The state is tikv#7364's family (2020): a primary's unprotected rollback collapsed, the primary
locked again, atomicity broken by a stale cleanup of a secondary; the code at the pin protects a primary's rollback only
when its lock is present (`rollback_lock`: `protected = key is primary || generation > 0`), not on the missing-lock path
used here. The reply of success without the commit was not found reported (tidb#33641 is a different mechanism, async
commit). Not reported upstream (the user decides).

**Running it.** `tiup`, Go (the module asks for Go 1.25; `GOTOOLCHAIN=auto` fetches it), ports 2379/20160 free: start
the playground above, `go build -o p1c .` here, then `./p1c 127.0.0.1:2379 collapse|control`.

# p1-stale-lock: a late pessimistic lock over the transaction's own commit

The experiment of `docs/ghost-log/tikv/pessimistic.md` §5.7, candidate P-1. Written and run 2026-10-30 on v8.5.8.

**Question.** The acquire's certificate (`surface/couple.rs`, `lemma_acquire_cert`) needs a premise the code does not
check (`acquire_pending`): when a fresh pessimistic lock is taken for transaction `T` on key `k`, `T` has no record on
`k`. Under `allow_lock_with_conflict` (the request's `WakeUpModeForceLock`, TiDB's fair locking) the acquire grants a
lock past any newer record, its own commit included. So: does TiKV put `T`'s pessimistic lock over `T`'s own commit
record when the request arrives after the commit, and what does such a lock do next?

**Setup.** `tiup playground v8.5.8 --db 0 --kv 1 --pd 1 --tiflash 0 --without-monitor`; `main.go`, a client-go client
(the module TiDB v8.5.8 pins, `c3b50791`) that sends single kvrpcpb requests to the key's region leader, timestamps
from PD.

**Steps** (one fresh key `k`, one transaction `T` with start `S`):
1. `PessimisticLock(k, primary k, S, for_update_ts S, normal mode)`;
2. `Prewrite(Put k, primary k, S, for_update_ts S, DoPessimisticCheck)`;
3. `Commit(k, S, C)` with a fresh timestamp `C`;
4. the late request: `PessimisticLock(k, primary k, S, for_update_ts S, WakeUpModeForceLock)` — step 1 again, as a
   retried or delayed copy would arrive;
5. `MvccGetByKey(k)`;
6. by mode: `check` — what a resolver sends on meeting the lock (`CheckTxnStatus(k, S, resolving_pessimistic_lock)`);
   `rollback` — `BatchRollback(k, S)`; `cleanup` — `Cleanup(k, S, current_ts 0)`.

**Result, 2026-10-30, v8.5.8** (`results/2026-10-30-v8.5.8/`).
- Step 4 succeeds: `LockResultLockedWithConflict`, `locked_with_conflict_ts` = `C`, `T`'s own commit. Step 5 shows
  `T`'s pessimistic lock (`for_update_ts` `C`) and `T`'s commit record at `C` on `k` together (`inspect.out`).
- `check`: TiKV recognises the stale lock-with-conflict, reports `T` committed at `C` and removes it (`check.out`).
- `rollback`: TiKV panics in `rollback_lock` — `[FATAL] txn record found but not expected: Write { Put, start_ts S } C
  txn @S Lock { Pessimistic, … for_update_ts C … }` — and the TiKV process exits (`tikv-0 quit: exit status 1`); the
  client sees the request fail (`epoch_not_match`) (`rollback.out`, `tikv-fatal.txt`, `playground-quit.txt`).
- `cleanup` was not run (the `rollback` mode had already brought the node down; `cleanup` takes the same
  `rollback_lock` path with `current_ts` 0).

**What it shows and what it does not.** The TiKV side of P-1 is real: a late force-lock acquire puts a pessimistic
lock over the transaction's own commit (the state the spec forbids), and a later rollback of that transaction on the
key crashes the node instead of being refused. The client here plays both the late request and the rollback. Whether
stock TiDB / client-go send that sequence is not shown: TiKV's own code expects late force-lock acquires
(`actions/prewrite.rs:476-500`, "a stale pessimistic lock request … maybe because of retrying due to network
issue"), but a rollback of a committed transaction is not something a correct client sends — the resolver's path
(`check`) handles the lock. Any client that can reach TiKV's gRPC port can bring a node down with these five valid
requests.

**Known upstream.** The state is: tidb#43540 (2023, closed) is this very sequence — a stale fair-locking request
locks a committed transaction's primary — and its harm there, `CheckTxnStatus` rolling the lock back and a resolver
then rolling back the transaction's secondaries; the fix made `CheckTxnStatus` (and `CheckSecondaryLocks`) read the
key's records first under a lock-with-conflict, the `check` result above. tikv#14311 (2023) is the replay before the
commit, fixed by the prewrite's `expected_for_update_ts`. The acquire still grants the lock, and `rollback_lock`'s other
callers (`Cleanup`, `BatchRollback`, a rolling-back `ResolveLock`) were not guarded: the `rollback` result. The same
panic in production, from a different cause (a RocksDB sequence-number regression leaving a lock beside its
transaction's commit, replicated to every peer: a crash loop), is tikv#19891 (2026, severity critical).

**Running it.** `tiup`, Go (the module asks for Go 1.25; `GOTOOLCHAIN=auto` fetches it), ports 2379/20160 free:
start the playground above, `go build -o p1 .` here, then `./p1 127.0.0.1:2379 inspect|check|rollback|cleanup`.
`rollback` and `cleanup` crash the TiKV node: restart the playground between runs.

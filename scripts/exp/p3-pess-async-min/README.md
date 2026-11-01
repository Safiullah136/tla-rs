# p3-pess-async-min: a pessimistic async / one-phase commit below the version it locked with conflict

The experiment of `docs/ghost-log/tikv/pessimistic.md` §5.7, candidate P-3. Written and run 2026-10-31 on v8.5.8
(`results/2026-10-31-v8.5.8/`); written up as finding T-4 (`docs/ghost-log/tikv/findings.md`).

**Question.** TiKV computes a pessimistic async-commit / one-phase prewrite's minimum commit timestamp from the
*request's* `for_update_ts` (`async_commit_timestamps(.., self.txn_props.for_update_ts(), ..)`), while the lock it
converts may carry a larger one: under fair locking a lock request that meets a newer commit `C2` is granted at `C2`
(`LockedWithConflict`). When neither the request's `for_update_ts`, its minimum, the lock's minimum nor TiKV's `max_ts`
reaches `C2`, the transaction commits at or below `C2` although it locked (and read) the version at `C2`. The spec's
`PrewritePessimisticAsync` forbids this (its minimum above the lock's conflict point); the port's certificate cannot be
built without the client contract "the request's `for_update_ts` is at least each converted lock's".

**Setup.** `tiup playground v8.5.8 --kv 1 --pd 1 --tiflash 0 --without-monitor` (with `--db 1` for `e2e.sh`, `--db 0`
for `main.go`); `main.go`, a client-go client (the module TiDB v8.5.8 pins, as P-1) sending single kvrpcpb requests;
`e2e.sh`, two SQL sessions through TiDB.

**`main.go` (the TiKV side).** `p3 <pd> async|onepc`: B commits `k` at `C2`; A (for_update_ts `F < C2`) force-locks `k`
(expect `LockedWithConflict` at `C2`), then prewrites `k` at `F` with async commit (or 1PC), `ExpectedForUpdateTs = C2`
(what client-go sends for a key locked with conflict); the reported commit timestamp is compared with `C2`; async: A
commits at it; the key's MVCC records and its latest value are printed.

**`e2e.sh` (reachability through TiDB).** `e2e.sh update|sfu`: B holds row 1; A writes row 2, then as its last locking
statement touches row 1 (`UPDATE` or `SELECT ... FOR UPDATE`), waits, is woken by B's commit, and commits; A's and B's
commit timestamps come from TiDB's MVCC API. Whether TiDB retries the statement after `LockedWithConflict` (a retry
fetches a newer `for_update_ts`, above `C2`) decides the outcome.

**Running it.** `go build -o p3 .` here (Go 1.25 through `GOTOOLCHAIN=auto`), the playground above, then
`./p3 127.0.0.1:2379 async`, `./p3 127.0.0.1:2379 onepc`; with TiDB, `./e2e.sh update` and `./e2e.sh sfu`.

**Result, 2026-10-31, v8.5.8** (`results/2026-10-31-v8.5.8/`).
- `async`: A's lock is `LockedWithConflict` at `C2` (B's value returned); A's async prewrite at `F` with
  `ExpectedForUpdateTs = C2` is accepted with `min_commit_ts = C2 - 1`; A commits there; `k` holds A's version under B's,
  and a read returns B's value (`async.out`).
- `onepc`: the same, `one_pc_commit_ts = C2 - 1` (`onepc.out`).
- `e2e.sh update` / `sfu` (TiDB, fair locking + async commit + 1PC on): A commits at `C2 + 2`, above B's commit; `update`
  ends with v = 11, the correct value (`e2e-update.out`, `e2e-sfu.out`). TiDB takes a fresh `for_update_ts` after the
  conflict; the contract the TiKV side relies on holds on these paths.

# p4-1pc-rollback: a pessimistic one-phase commit replaces another transaction's rollback record

The experiment of `docs/ghost-log/tikv/pessimistic.md` §5.7, candidate P-4. Written and run 2026-10-31 on v8.5.8
(`results/2026-10-31-v8.5.8/`); written up as finding T-6 (`docs/ghost-log/tikv/findings.md`).

**Question.** A one-phase commit writes each key's commit record at the commit timestamp `c` (`handle_1pc_locks`,
`src/storage/txn/commands/prewrite.rs:971-991`) without looking at the key's records there; its comment says
"Transactions committed with 1PC should be impossible to overwrite rollback records". An optimistic prewrite secures that
with its newer-version check (nothing above the start on the key); a pessimistic prewrite with `DoPessimisticCheck` skips
the check (`skip_constraint_check`, `actions/prewrite.rs:192, :897-905`). Another transaction `U` that rolls back on the
converted key leaves a rollback record at `(k, U.start)` — inserted "in case that a stale prewrite command is received
after a cleanup command" (`actions/check_txn_status.rs:287`). If `c = U.start`, is the record replaced, and what follows?

**Setup.** `tiup playground v8.5.8 --db 0 --kv 1 --pd 1 --tiflash 0 --without-monitor` (default configuration); `main.go`,
a client-go client (the module TiDB v8.5.8 pins, as P-1, P-3) sending single kvrpcpb requests.

**Steps** (fresh keys `k`, `ko` in one region):
1. `T` (start `S`) locks `k` pessimistically at `F = S` (its primary);
2. `U` (optimistic, start `u`) prewrites `k` (refused: `T`'s lock) and its client rolls `k` back (`BatchRollback`): a
   rollback record of `U` at `(k, u)`;
3. a read of `ko` at `u - 1` (overwrite) or `u + 5` (control) pushes TiKV's `max_ts` — any transaction with that start
   reading the region does; TSO timestamps are consecutive;
4. `T`'s one-phase prewrite of `k` (`DoPessimisticCheck`, minimum `F + 1`, `max_commit_ts` well above, as client-go sends
   it): TiKV commits it at `max_ts + 1`;
5. a late prewrite of `U` at `k` (a delayed or retried request);
6. a resolver's `CheckTxnStatus` of `U` at its primary `k`;
7. a commit of `U` (the experiment's client plays it).
After each step the program prints `MvccGetByKey`.

**Result, 2026-10-31, v8.5.8.**
- `overwrite`: `T` commits at exactly `u`; `k`'s records are then `T`'s commit record at `u` alone — `U`'s rollback record
  is gone, no overlapped-rollback flag. `U`'s late prewrite succeeds (its lock on `k`); `CheckTxnStatus` finds `U` alive
  (`MinCommitTSPushed`); `U`'s commit succeeds: `k` ends with `U`'s value committed above `T`'s.
- `control`: `T` commits at `u + 6`; `U`'s rollback record stays; the late prewrite is refused (`WriteConflict`),
  `CheckTxnStatus` finds `U` rolled back (no lock), `U`'s commit is refused (`TxnLockNotFound`).

**What it shows and what it does not.** TiKV's own invariant ("1PC never overwrites rollback records") fails for a
pessimistic transaction's converted key, and with it the record's purpose: a transaction its client rolled back takes a
lock again and commits. The coincidence `c = U.start` needs `max_ts = U.start - 1` at `T`'s prewrite (a read at that
timestamp, or a request's minimum); the witness arranges it with one read. Not shown: that stock TiDB / client-go send a
prewrite of `U` after its rollback and then commit `U` (the experiment's client plays both); how likely the coincidence is
under load.

**Running it.** `go build -o p4 .` here (Go 1.25 through `GOTOOLCHAIN=auto`), the playground above, then
`./p4 127.0.0.1:2379 overwrite`, `./p4 127.0.0.1:2379 control`.

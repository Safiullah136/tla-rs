# im1-stale-lock: a re-lock through Raft leaves the older in-memory pessimistic lock in front

The experiment of `docs/ghost-log/tikv/pessimistic.md` §5.8, candidate IM-1. Written and run 2026-10-31 on v8.5.8
(`results/2026-10-31-v8.5.8/`); written up as finding T-5 (`docs/ghost-log/tikv/findings.md`).

**Question.** With in-memory pessimistic locks on (TiKV's default), a key's lock may live in the leader's table. A later
re-lock of the key by the same transaction at a larger `for_update_ts` that does not go into the table (the table is not
writable, or the batch does not fit) goes through Raft as `Modify::PessimisticLock`. The scheduler marks a table entry
deleted only for `Put` / `Delete` on CF_LOCK (`src/storage/txn/scheduler.rs:1787`), so the old entry stays, and
`load_lock` reads the table first. Does every later command then act on the old lock?

**Setup.** `tiup playground v8.5.8 --db 0 --kv 1 --pd 1 --tiflash 0 --without-monitor --kv.config tikv.toml`, where
`tikv.toml` sets `pessimistic-txn.in-memory-peer-size-limit = "1KB"` (the default is 512 KiB; any batch that exceeds the
remaining room takes the same path); `main.go`, a client-go client (as P-1, P-3) sending single kvrpcpb requests.

**Steps** (a fresh key `k`, transaction `T` with start `S`):
1. `PessimisticLock(k, primary k, S, for_update_ts F1 = S)` — one small lock: it goes into the table (`L1`);
2. `PessimisticLock({k} + 16 new 200-byte keys, S, for_update_ts F2 > F1)` — the batch exceeds the table's room, so the
   whole batch goes through Raft; `k`'s re-lock is `Modify::PessimisticLock` (`L2` at F2 in CF_LOCK);
3. by mode: `rollback` — `PessimisticRollback(k, S, for_update_ts Fmid)` with `F1 < Fmid < F2`; `heartbeat` —
   `TxnHeartBeat(k, S, advise_ttl 30000)`; `control` — as `rollback`, but step 2 re-locks `k` alone (it fits the table);
   `inspect` — steps 1 and 2 only.
After each step the program prints `MvccGetByKey` and `ScanLock` (which prefers the stored copy).

**Result, 2026-10-31, v8.5.8.**
- After step 2 the stored lock is `L2` (`ScanLock`: `for_update_ts` F2) (`inspect.out`).
- `rollback`: the pessimistic rollback at `Fmid` removes `k`'s lock entirely — `L2`, held at F2 above the request's
  `for_update_ts`, is gone (TiKV removes a pessimistic lock only at or below the request's `for_update_ts`) (`rollback.out`).
- `heartbeat`: after the heartbeat the stored lock is back at `for_update_ts` F1 with the new TTL — the table's `L1` was
  written over `L2` (`heartbeat.out`).
- `control`: with the re-lock in the table, the same rollback leaves `L2` at F2 (`control.out`).
So the outcomes follow the stale table entry, not the stored lock.

**What it shows and what it does not.** A transaction's own pessimistic lock can be deleted by a pessimistic rollback that
should have kept it, and its `for_update_ts` can be regressed by its own heartbeat (or by `CheckTxnStatus`, which also
writes the lock it read). No other transaction's state is touched, and prewrite's `DoPessimisticCheck` (a missing lock is
amended only when no newer version exists) and the `for_update_ts` constraints turn the damage into a retry or an abort:
a liveness and correctness-of-locking issue, not a demonstrated safety violation. The trigger here is the table's memory
limit; the code paths that make the table unwritable are also a leader transfer in progress and switching
`pessimistic-txn.in-memory` off online (then every remaining entry shadows later re-locks). Whether stock TiDB's sequence
(a statement re-locking an already locked key at a newer `for_update_ts`, then a pessimistic rollback below it or a
heartbeat) occurs is not shown here.

**Running it.** `go build -o im1 .` here, the playground above, then `./im1 127.0.0.1:2379 inspect|rollback|heartbeat|control`.

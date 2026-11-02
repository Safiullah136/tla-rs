# sl1-shared-wakeup: shared-lock waiters woken together are re-locked exclusively in one resumed command

Written and run 2026-11-02 on v8.5.8 (`results/2026-11-02-v8.5.8/`); written up as finding T-7
(`docs/ghost-log/tikv/findings.md`).

**Question.** The verified resumed acquire (`AcquirePessimisticLockResumed`, PL-6) needs its items' keys distinct
(`res_gate`): items on one key would each lock it at the same snapshot, the later lock overwriting the earlier in the
batch. The port states this as a host contract on TiKV's lock-wait queues. Do the queues keep it? `pop_for_waking_up`
(`src/storage/lock_manager/lock_waiting_queue.rs`) pops, after the first entry, every following entry whose
`is_shared_lock` is set — a waiter whose own request is a shared lock (`scheduler.rs:2130`, `is_shared_lock_request`) —
and the resumable ones (`WakeUpModeForceLock`) go into one resumed command (`schedule_awakened_pessimistic_locks`), which
acquires every item as an exclusive lock (`acquire_pessimistic_lock(.., allow_lock_with_conflict = true,
is_shared_lock_req = false)`). Nothing rejects a shared lock request in force-lock mode (`commands/mod.rs:216-231`).

**Setup.** `tiup playground v8.5.8 --db 0 --kv 1 --pd 1 --tiflash 0 --without-monitor` with the default configuration
(`results/.../tikv-pessimistic-txn-config.txt`: `wait-for-lock-timeout` 1 s, pipelined and in-memory locks on); `main.go`,
a client-go client sending single kvrpcpb requests.

**Steps** (a fresh key `k`): H takes an exclusive pessimistic lock on `k`; A (at +0 ms) and B (at +200 ms), both started
after H, request a lock on `k` with `WaitTimeout` 10 s and wait behind H; H releases at +400 ms (a pessimistic rollback);
the program prints each response with its arrival time, `k`'s lock (`MvccGetByKey`), then A's pessimistic prewrite of `k`
(`DoPessimisticCheck`). Modes: `shared` (A and B request a **shared** lock, force-lock wake-up), `exclusive` (the
control: exclusive requests, force-lock wake-up), `shared-normal` (the control: shared requests, normal wake-up).

**Result, 2026-11-02, v8.5.8, three runs of each mode.**
- `shared`: A and B are both answered with success at the same instant after the release (one resumed command). `k`
  then holds one lock: **B's, exclusive** (`PessimisticLock`, not a shared lock). A's pessimistic prewrite of `k` fails
  (`PessimisticLockNotFound`, `LockTsMismatch`): A was told it holds the key and holds nothing.
- `exclusive`: A gets the lock at the release; B is answered at its wait timeout (+1.2 s) with `KeyIsLocked` naming A.
  A's prewrite succeeds. One waiter per release, as expected.
- `shared-normal`: both waiters are answered with `WriteConflict` (`PessimisticRetry`) at the release; nothing is locked
  on their behalf, as expected.

`timing-collision-runs.txt`: the first runs released at +1000 ms, which collides with the 1 s wait timeout (A was
answered by its timeout as the release arrived, and only B was resumed); they are kept for the record, not as the result.

**What it shows and what it does not.** Two transactions are told they hold a lock on `k`; only the last one woken does,
and its lock is exclusive although both asked for a shared one. Both grants are legitimate for shared locks — the defect
is that neither shared lock is recorded: A's protection is gone (a writer can take `k` once B finishes, while A proceeds
as if it held a shared lock), and B's exclusive lock blocks the other shared requests. Stock client-go never sends this
combination: it leaves fair locking for a lock in share mode (`txn.go`, `exitAggressiveLockingIfInapplicable`), and
TiKV's code marks force locking as not yet compatible with shared locks. So the witness's client is outside the client
contract TiKV relies on; the server accepts the request and mishandles it. Shared locks are TiKV's newer feature and lie
outside the port's gate.

**Running it.** `go build -o sl1 .` here, the playground above, then `./sl1 127.0.0.1:2379 shared|exclusive|shared-normal`.

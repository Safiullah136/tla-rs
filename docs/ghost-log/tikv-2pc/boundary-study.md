# TiKV 2PC T0: the boundary study

> Started 2026-10-05. Reference: `tikv/tikv` at `a1fdd6a59bb9c8a282c15677e1894501a52425cf`
> (`v8.5.8`, 2026-08-21), pinned in `third_party/tikv.lock`. Charter: `roadmap.md` §1 and
> `case-studies/selection.md` §3, §4.3. This is a boundary study, not a proof: it decides
> go/no-go for the gated classic 2PC path and writes down the boundary the T1 spec must sit on.

## The question

In the gated configuration (optimistic/classic 2PC; pipelined and in-memory pessimistic locks,
async commit and 1PC all off), does the reachable write path touch state shared outside the
latches — above all the `ConcurrencyManager`'s `max_ts` and its lock table — and if it does, is
each touch a *mechanism under a contract* or a *protocol decision* (`selection.md` §2)?

## What the path touches (file:line at the pin)

| Site | Touch | Closure | Verdict |
|---|---|---|---|
| `src/storage/txn/actions/prewrite.rs:73-79` | `update_max_ts(start_ts)`, **only for Insert** (`mutation.should_not_exist`), "to guarantee linearizability and snapshot isolation" | name only (`format!("prewrite-{}", start_ts)`) | monotone bump, no decision |
| `src/storage/txn/commands/check_txn_status.rs:92-104` | `update_max_ts(max(lock_ts, current_ts, caller_start_ts))` before reading the lock | name only (`MaxTsUpdateSource::new(|| format!(...))`) | monotone bump, no decision |
| `src/storage/txn/commands/cleanup.rs:51-57` | `update_max_ts(start_ts)` ("not allowed for commit to overwrite a protected rollback") | name only | monotone bump, no decision |
| `src/storage/txn/actions/commit.rs` | **no ConcurrencyManager touch** (grep: no `update_max_ts`, no `lock_table`, no `KeyHandle`) | — | clean |
| `src/storage/txn/actions/{prewrite,commit,check_txn_status,cleanup}.rs` | **no lock-table read** (grep: no `lock_table`, no `KeyHandle`) | — | the lock table is not consulted by the gated write path |
| `src/storage/txn/actions/acquire_pessimistic_lock.rs:79` | `update_max_ts(for_update_ts)` | name only | gated off (pessimistic) |
| `src/storage/mod.rs:1519, 1699, 3451` | `update_max_ts(start_ts, …)` in the **read** path (get/scan) | to read: closures may consult the lock table | **the open item** |

Also outside the gated write path: `commands/check_secondary_locks.rs:152` (pessimistic/rollback
resolution path) and the async-commit / 1PC sites.

## Preliminary verdict

**Go for the write path, with `update_max_ts` as a contract-covered mechanism.** In the gated
configuration the write commands reach the ConcurrencyManager only through `update_max_ts`, an
`AtomicU64` monotone bump whose callbacks are *names* — they carry no lock-table decision. Under
`selection.md` §2 the bump is a mechanism ("moves or stores bytes without deciding anything"): its
contract is *after `Ok`, `max_ts >= ts`; `Err` (the origin check) aborts the command without
committing anything*. The protocol decisions — what to write, whether the transaction is decided,
which status the primary gets — stay in the verified, latched code. `prewrite`, `commit`,
`check_txn_status` and `cleanup` do **not** read the lock table.

**The stop condition is not (yet) triggered, but the read path is the live question.** Snapshot
isolation is a claim about reads, and the read commands (`get`/`scan`) call `update_max_ts` with
closures that may consult the lock table (`src/storage/mod.rs:1519, 1699, 3451` — contents not yet
traced). Two ways forward, to decide at T1:
- **Narrow the claim to the write commands' decisions** ("a primary is decided once"): the lock
  table never enters; snapshot isolation's read side becomes a recorded boundary row with the
  lock-table contract to be checked separately.
- **Include the read path**: then the lock table becomes part of the boundary and the study's own
  stop condition applies unless its check is shown to be a mechanism too — the pessimistic paths
  off, the lock table is only *written* by the gated write path through the CM's bumps and read by
  reads; this is where the ConcurrencyManager's design ("max_ts + lock table") exists precisely to
  be consulted by reads.

**Next (T0 close-out).** Trace the three read-path closures; state the `update_max_ts` mechanism
contract precisely (including the `Err` path and who may call it); then fix the boundary table and
the trusted-base rows, and land the T1 spec outline (actions, invariants: primary decided once,
snapshot isolation) in Verus.

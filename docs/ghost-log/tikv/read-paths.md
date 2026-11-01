# The read side of the async-commit fence: TiKV's read entry points at the pin

> [T3b-6] Written 2026-10-26 against TiKV `a1fdd6a` (v8.5.8, `third_party/tikv`). The question: which reads push the
> concurrency manager's `max_ts` and check its memory lock table before taking their snapshot — the discipline the
> async-commit fence rests on (an async prewrite publishes `min_commit_ts > max_ts`; a read at `ts` that pushed
> `max_ts ≥ ts` first is therefore below every minimum published after it, and a read that comes after the publish
> sees the memory lock and is refused when `min ≤ ts`). Also: what the port models of it, and what the proof takes
> as a premise.

## 1. The entry points

| Entry (`src/storage/mod.rs` unless noted) | pushes `max_ts` to the read's `start_ts` | checks the memory lock table | notes |
|---|---|---|---|
| `Storage::get`, `batch_get`, `batch_get_command`, `buffer_batch_get` | yes, in `prepare_snap_ctx`, **unless `ctx.stale_read`** | per key (`read_key_check`), iff the isolation level is `Si` or `RcCheckTs` (`need_check_locks`) | the check is before the snapshot; under replica read the key ranges go to the read index (`need_check_locks_in_replica_read`) |
| `Storage::scan` | yes, inline, unless `ctx.stale_read` | range (`read_range_check`), same condition | same shape |
| `Storage::scan_lock` | yes (`update_max_ts` at its `max_ts` argument) | range | a lock scan, not a data read |
| coprocessor (`coprocessor/endpoint.rs`, `check_memory_locks_for_ranges`) | yes, unless `ctx.stale_read` | range, same condition | TiDB's DAG reads |
| read index on the leader (`server/raftkv/mod.rs`, serving a follower's replica read) | yes (`read_index`) | range; the locks found go back to the follower in the read-index context | the follower checks nothing locally that matters: the leader's table is the one that holds the memory locks |
| the raw API (`raw_*`) | no | no | no transactions: outside the fence |
| the debug reads (`mvcc_by_key`, `mvcc_by_start_ts`) | no | no | diagnostics, not reads at a timestamp |
| writes that read (`prewrite`, `check_txn_status`, `cleanup`, `check_secondary_locks`, …) | yes (`update_max_ts_*` in the port) | — | already in the port's actions |

So every transactional read at the pin follows the discipline, with two deliberate exceptions, both outside the
ported slice:

**P1, stale reads.** `ctx.stale_read` skips the push (the check still runs under `Si`). A stale read's timestamp is
at or below the region's `safe_ts`, which is at or below `resolved_ts`; the resolved-ts advancer pushes `max_ts` to
the `min_ts` it got from PD **before** advancing and gives up the round if the push fails
(`components/resolved_ts/src/advance.rs:124`), so any async prewrite published after the advance has a minimum
above `resolved_ts`, hence above the stale read. The fence is kept by the advancer, not by the read: a
cross-component contract (the port's read gate has no stale reads; the premise is recorded in host-contract.md §4).

**P2, leader transfer.** A new leader's `max_ts` knows nothing of the reads its predecessor served; an async-commit
or 1PC prewrite is refused until the region's `max_ts` is synced from PD (`txn_ext.max_ts_sync_status`,
`commands/prewrite.rs:569` at the pin, `raftstore/.../pd.rs` pushes from `get_tso`). The port's manager is one store's;
a leader change is outside T3.

**RC.** Under `Rc` the memory locks are not checked (reads ignore locks by design); the push still happens, so an
async commit's minimum still clears the read. `RcCheckTs` checks.

## 2. The push's policy

`update_max_ts` refuses a timestamp above a limit derived from PD's TSO (`max_ts_limit`, with a drift allowance;
an exact limit for non-TiDB request origins). The policy's modes (`action_on_invalid_max_ts`): `Panic`, `Error`
(the request fails: closed), `Log` (logged; the push proceeds — `fetch_max` runs after the checks return `Ok`).
In no mode is the push skipped with the request allowed to continue: whenever `update_max_ts` returns `Ok`,
`max_ts ≥ argument` holds afterwards (the shim's contract, `boundary-study.md` §2). The resolved-ts advancer and
the leader's sync treat an `Err` as "do not advance / not synced" (P1, P2).

## 3. What the port models, and what the proof takes

- The point read (`PointGetter::get`, the read gate `pg_gate`: `Si`, no bypass set, `ts < u64::MAX`) through the
  manager's `cm_peek_key` (push `max_ts` to `ts`, then the slot's content) and the read's conflict check on the
  memory lock found (`check_ts_conflict`, the same function the record in CF_LOCK goes through), before the
  snapshot. The check's pass yields a fence token (`Fence { key, ts, saw }`, `shims/concurrency_manager.rs`).
- The store's `read_snapshot` takes the token with the read it records; the engine's contract `fenced(g)`: every
  recorded read at a key whose guard holds a published data lock is below the lock's minimum (the manager's
  argument, `lemma_fence`, applied to the tokens the store keeps). The async prewrite's chain reads its spec guard
  ("the minimum is above every recorded read at the key") off `fenced` for each key guard it hands the write
  (`guards_of`), in place of the premise "no read recorded at a key of the transaction" (host-contract.md §4,
  T3b-4 step 2b).
- Premises kept: P1 and P2 above (outside the slice); the trusted engine keeps the tokens of the reads it records
  (a host contract, like the manager's fence argument).

## 4. Findings

None unsafe at the pin within the ported slice: every transactional read pushes before it snapshots, except stale
reads, whose fence is the resolved-ts advancer's (P1); the push policy never lets a request proceed without the
push. P1 and P2 are the contract-level dependencies the estimate anticipated; they are recorded as premises, not
found violated.

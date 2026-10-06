# TiKV 2PC T0: boundary study

Reference: TiKV `v8.5.8`, `a1fdd6a59bb9c8a282c15677e1894501a52425cf`, pinned in
`third_party/tikv.lock`. Paths/line numbers below refer to that checkout. Revised 2026-10-05.
This file records source evidence. Subsequent decoded-port/native RocksDB execution and
refinement status are recorded separately in `model-plan.md` §7.

## Verdict and correction

**The earlier unconditional “write path clean” sign-off is withdrawn.** Name-only callbacks
and absence of a `lock_table` identifier in an action do not establish boundary closure.

**The decoded port proceeds under explicit client, shared-state noninterference,
snapshot/epoch and region-application contracts; there is no unconditional native sign-off.**
The reachable path is NOT literally free of shared-state reads even with the two pessimistic
options disabled. Under the selection study's literal no-shared-state criterion, that gate
failed. The port's conditional boundary names these owners rather than silently dropping SI.
Neither the independent model nor decoded-source proof discharges native host/client contracts.

## 1. Two lock tables, not one

| Reachable path | Actual effect and proof boundary |
|---|---|
| `commands/prewrite.rs:587-608` → `actions/prewrite.rs:281,650-770` | Classic is `secondary_keys=None && !try_one_pc`. `write_lock` calls the CM-publishing helper only for async/1PC; classic stages a persisted lock via `MvccTxn.put_lock`. |
| `actions/prewrite.rs:929-978` (excluded helper) | Acquires CM key guard, reads `max_ts`, computes minimum timestamp, publishes `Some(lock)` in CM, retains guard until application. This is why classic-only execution can preserve CM emptiness; timestamp bumps themselves do **not** publish locks. |
| `SnapshotReader.load_lock` → `MvccReader.load_lock` → `load_in_memory_pessimistic_lock` (`mvcc/reader/reader.rs:65-68,233-279,413-461`) | Reads the **separate peer pessimistic-lock table** before persisted CF_LOCK. Used by prewrite, commit, cleanup and status. Not gated by the pessimistic configuration bit. Even an empty table checks term/version/flashback status and can reject the command. |
| `scheduler.rs:1770-1834` | Accesses that peer table before submitting nonempty writes, marks matching locks deleted, removes them on successful application. Shared metadata remains relevant even if no excluded locks exist. |
| `storage/mod.rs:3440-3483` (Get/BatchGet), `1516-1564` (Scan) | Bumps CM max timestamp, then **separately** calls `read_key_check`/`read_range_check` with `txn_types::check_ts_conflict`, before snapshot handling. These callbacks make real conflict decisions. |

For a restricted proof, establish empty relevant CM/peer lock entries initially and preserve
that invariant by excluding every producer in the same keyspace and outstanding requests.
Configuration changes alone do not drain locks (`server/lock_manager/config.rs:131-137`).
CM also has a RawKV producer (`storage/mod.rs:3385-3408`); exclude it or prove keyspace
separation. API-v1 is not protected by API-v2's transactional/raw prefix separation.
Peer term/epoch/status errors must be mapped to definite pre-publication failure, not erased.

## 2. What `update_max_ts` really promises

`components/concurrency_manager/src/lib.rs:208-435` uses SeqCst `fetch_max`. For a **finite**
argument, successful update establishes `max_ts >= argument` at that point; other threads may
increase it. `TimeStamp::max()` is explicitly **Ok/no-op** (`227-229`), an exception the old
contract omitted.

The closures label the operation. They do not authenticate timestamps. `MaxTsUpdateSource`
can request origin-dependent checking (`675-739`); validation applies differently to TiDB and
non-TiDB origins (`85-91`). The limit policy may query PD, update caches, extrapolate a drifted
limit, log, panic or return an error. An error requires a confirming PD fetch under the Error
policy; an unavailable/timed-out PD check may permit the update (`335-435`). This is **not** a
fail-closed timestamp-validity boundary. The model's valid ordered TSO inputs remain a separate
client/PD contract.

Correct call inventory:
- `actions/prewrite.rs:73-77`: **Insert and CheckNotExists**, not Insert alone; mutation
  classification is `components/txn_types/src/types.rs:441-449`.
- `prewrite.rs:225-242`: the read-like CheckNotExists path bumps again and returns without a lock.
- `commands/check_txn_status.rs:86-106`: max of lock timestamp and finite current/caller timestamps,
  before creating the write buffer; origin-aware checking.
- `commands/cleanup.rs:50-60`: start timestamp, also before buffer creation, origin-aware.
- `storage/mod.rs:1698-1740`: **ScanLock**, not an ordinary value scan; separate range conflict test.

A failed update does not reach its own `fetch_max`, but may have changed PD-limit caches;
earlier mutations/other threads may already have bumped the shared timestamp. Dropping this
request's write buffer does not roll back earlier successful requests or regions. Its error is
not a durable transaction abort. The replica-read observer even logs update failure and
continues (`server/raftkv/mod.rs:866-899`), so the contract cannot be applied blanket-fashion.

## 3. Snapshot isolation retains protocol decisions

`SnapshotStore` forwards snapshot timestamp, isolation and bypass/access sets to PointGetter
and Scanner (`txn/store.rs:328-355,411-452`). PointGetter checks persisted CF_LOCK before
CF_WRITE, seeks the newest eligible write, skips Lock/Rollback records, distinguishes Put/Delete,
and reads long values from CF_DEFAULT (`mvcc/reader/point_getter.rs:187-260,273-385,428-476`).
Both scanner directions also check persisted locks.

`components/txn_types/src/lock.rs:363-421` permits specific SI bypasses: later lock start,
local `min_commit_ts > read_ts`, value-neutral lock types, or a caller-provided bypass entry.
`MAX_TS` primary reads have a separate autocommit rule, not ordinary fixed-snapshot semantics.
`resolved_locks` becomes **bypass_locks** (read older versions); `committed_locks` becomes
**access_locks** (read prepared value through a certified committed lock). Neither is checked
against a remote primary in the reader. A forged or confused list can invalidate SI.

The composition proof must produce these certificates from durable status, bind them to the
transaction and snapshot, and distinguish commit-above-snapshot from commit-at/below-snapshot.
Reading through a committed unresolved secondary and resolving it before retry are two valid
paths. A model covering only the second is not a proof of the full read API.

Batched Get uses shared snapshot-cache IDs (`storage/mod.rs:859-943`); do not assume every
physical snapshot is freshly created after its own precheck. Ordinary readers do not take
scheduler write latches. Coprocessor, stale, follower/replica and ScanLock paths need additional
contracts; Get evidence does not prove SQL/coprocessor reads.

## 4. Command preparation is not durable commit

1. Local scheduler latches cover all command keys, with sorted/deduplicated hashes
   (`txn/latch.rs:116-135,182-203`). They serialize conflicting local commands, not all regions
   or an entire distributed transaction. Snapshot acquisition follows latch acquisition
   (`scheduler.rs:638-676,812-851`). Region epoch/term and snapshot validity remain obligations.
2. `MvccTxn` owns `Vec<Modify>` and optional guards (`mvcc/txn.rs:60-196`). Put/unlock operations
   only append tentative changes. One helper call is not an abstract durable commit.
3. Prewrite can stage earlier keys then encounter an error. Collected lock errors yield **empty
   WriteData**, dropping the request's whole tentative batch (`commands/prewrite.rs:700-716,
   779-795`). Committed-retry recognition explicitly clears the buffer (`actions/common.rs:63-92`).
   Previously applied requests elsewhere are not undone.
4. Empty writes can complete immediately (`scheduler.rs:1585-1601`). A response can contain
   per-key prewrite errors even though the engine/RPC completed successfully.
5. Nonempty writes go to `engine.async_write` (`1837-1842`). Classic commands use `OnApplied`,
   not async/1PC's eligible `OnCommitted` or pessimistic pipelining's `OnProposed`.
6. On Finished, the scheduler drops guards, updates known-status cache only on success, invokes
   the response/next-command callback, and releases latches (`986-1063`). Delivery into an RPC
   future is not receipt by the client.
7. Undetermined outcomes cannot be treated as no-effect failures: the scheduler refuses to
   release the latches as if absence were known (`1010-1023,1931-1945`). Model possibly-applied
   operations and lost replies separately from definite pre-submission discard.

The ghost log must have separate tentative and durable projections, plus Apply/Discard/Reply
facts. It must not close a durable action merely at `put_write` or when `process_write` returns.

## 5. Region storage contracts and persistence

RaftKv preserves region/epoch/term when converting the batch into a Raft request
(`server/raftkv/mod.rs:170-204,537-609`). Raftstore v1 uses savepoints to discard execution errors,
checks epoch again at apply, validates keys and executes one region command
(`raftstore/src/store/fsm/apply.rs:1495-1533,1718-1741,1792-1834`). The engine trait promises atomic
multi-CF batches (`components/engine_traits/src/write_batch.rs:56-96`); native RocksDB multibatch
visibility/durability is an explicitly unverified dependency, not proved by the Rust caller.
ResolveLock can split into multiple batches (`commands/resolve_lock.rs:135-157`).

**OnApplied does not imply local fsync.** The apply path syncs conditionally, and
`raftstore.max-apply-unpersisted-log-limit` defaults to 1024 (`raftstore/src/store/config.rs:92-94,
544`): application can run ahead of local persistence. A local-log-before-apply contract would
need that limit set to zero; otherwise specify replicated durability/recovery correctly.
Raft-kv v1, raft-kv2 and partitioned backends are distinct contracts. A successful Raft proof is
not automatically a proof of this TiKV storage integration.

## 6. Client and whole-execution gates

- Server settings `pessimistic-txn.pipelined=false` and `pessimistic-txn.in-memory=false` disable
  optimizations, not all pessimistic requests or existing shared entries.
- Requests: `for_update_ts=0`, `use_async_commit=false`, `try_one_pc=false`; no SharedLock,
  Flush/pipelined DML, excluded lock RPCs, flashback/import/raw writes to the modeled keyspace.
  `use_async_commit=true` with empty secondaries is still async. `enable-async-apply-prewrite`
  is a response timing option, not an async-commit disable switch.
- Caller `skip_constraint_check` cannot be trusted alone. The decoded command takes source
  sorting and full empty-CF_WRITE-range evidence (`commands/prewrite.rs:840-866`), including
  range gaps. Native byte ordering/range acquisition belongs to the codec/engine boundary.
- Finite ordered timestamps, fixed primary/mutations per start timestamp, no ID reuse; prepare
  every participant successfully before issuing a fresh commit timestamp.
- Primary application precedes remote secondary resolution, or the same atomic local batch
  contains the authorized primary and commutes to a primary-first ghost path. Secondary
  resolution and read-bypass metadata require genuine primary evidence. Commit/ResolveLock
  do not themselves authenticate the distributed client/resolver rules.
- Honor every participant's initial minimum timestamp, not just the primary's later pushed
  bound. Classic secondary locks can carry nonzero request-supplied minima.
- Preserve commit timestamp across ambiguous retries, or obtain authoritative status and
  discard superseded responses. Duplicate Commit accepts an existing record without checking
  its timestamp (`actions/commit.rs:17-44`), while the command response uses the **request**
  timestamp (`commands/commit.rs:71-87`). Success alone does not authenticate a different retry
  timestamp for secondary resolution.
- Leader finite-ts SI reads are the initial interface; no arbitrary resolved/access lists.
  Do not label this all TiDB reads. Liveness and serializability are not the target.
- Retention: protected primary rollback survives ordinary collapse, **not GC**
  (`actions/gc.rs:99-119`). Retain logical outcome history and prove concrete conflict fences,
  plus admission/retirement rules for old snapshots and delayed RPCs. `model-plan.md` §8 proves
  key-mode GC point-read preservation and records a native old-RPC replay after rollback GC;
  the latter bypasses TiDB's retirement lifecycle and is not a confirmed production bug.

The source-only TLA model also needs hardening: it folds responses into server actions, contains
`commiting` versus `committing` in its retry stage, and has optimistic resolution coverage gaps.
Its safety declaration cannot substitute for the independent Verus proof or supply those missing
histories. See `model-plan.md` for the proof sequence and current model's exact coverage.

## 7. Historical regression scope

[#16620](https://github.com/tikv/tikv/issues/16620) is a **mixed-history** optimistic-2PC victim:
an older async commit occupied the victim's start timestamp, an unprotected primary rollback
was lost, and a delayed prewrite resurrected the primary after a secondary rolled back.
The pinned code protects all primaries (`actions/check_txn_status.rs:330-349`) and encodes the
overlapping rollback (`438-455`). This is not a newly reproduced bug in the pin.
A globally fresh-timestamp, all-classic model cannot expose the collision. Do not promise that
replay inside that gate: widen the history/overlap model first, or classify it outside the gate.

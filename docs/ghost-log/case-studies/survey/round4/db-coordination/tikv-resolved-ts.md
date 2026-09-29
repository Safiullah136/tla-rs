# tikv/tikv beyond raft-rs and the txn layer: resolved-ts / safe-ts (+ CDC, log backup, GC)

Surveyed 2026-09-29. Clone: `<scratchpad>/cat2/repos/tikv` (depth 1, sparse: `components/{resolved_ts,cdc,backup-stream,raftstore/src/store,txn_types,pd_client}`,
`src/storage/{mvcc,txn}`, `src/server/gc_worker`), HEAD 7709ab9 (2026-09-29). TLA+:
`<scratchpad>/cat2/repos/tla-plus` (pingcap/tla-plus, HEAD 8ae629d, 2022-04-21). Test modules stripped
with `tools/notest_db.py`; counts are `cloc` code lines.

## Identity
- https://github.com/tikv/tikv: 16,889 stars, pushed 2026-09-29, 70 commits since 2026-06-29.
- resolved-ts is what every TiDB stale read (`AS OF TIMESTAMP`, `tidb_read_staleness`), follower /
  TiFlash safe-ts, TiCDC and PITR log backup (`backup-stream` checkpoint) stand on.

## Protocol (what would be verified)
1. **Per-region Resolver** (`components/resolved_ts/src/resolver.rs`, struct at l. 78): tracks
   `key -> start_ts` of locks seen in the applied Raft log (`track_lock` l. 309, `untrack_lock` l. 365);
   `resolve(min_ts)` (l. 415) sets `resolved_ts := max(resolved_ts, min(min lock start_ts, min_ts))`.
   Large (pipelined) txns use `min_commit_ts` from a shared `TxnStatusCache`.
2. **Initial scan vs. incremental apply** (`endpoint.rs`, `ResolverStatus::Pending` l. 53): change logs
   are buffered as `PendingLock`s while the lock CF is scanned, then replayed.
3. **Leader check / advance** (`advance.rs`): a TSO `min_ts` is fetched, pushed into the
   ConcurrencyManager's `max_ts`, lowered to the global in-memory lock minimum
   (`advance.rs:138-147`, with the comment "This step must be done before scheduling `Task::MinTs`"), and
   the leader confirms leadership with a quorum of stores via `CheckLeader` RPCs (`LeadershipResolver`,
   l. 180, `resolve` l. 250) before publishing.
4. **Follower read progress** (`components/raftstore/src/store/util.rs:1444-1455`,
   `RegionReadProgress { core: Mutex<RegionReadProgressCore>, safe_ts: AtomicU64, read_index_safe_ts: AtomicU64 }`):
   a sorted queue of `(apply_index, safe_ts)`; a follower adopts `safe_ts` only once it has applied
   `apply_index`.

## Size and shape (non-test code lines; `tools/shape.sh`, same regexes as the crucible note)
| component | code | async fn | .await | tokio:: | unsafe | Atomic | Ordering:: | Mutex/RwLock | spawn | Arc< |
|---|---|---|---|---|---|---|---|---|---|---|
| `resolved_ts` (all) | 3,256 | 4 | 15 | 6 | 0 | 3 | 1 | 9 | 2 | 46 |
| ├ `resolver.rs` | 484 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 14 |
| ├ `endpoint.rs` | 1,262 | 0 | 0 | 1 | 0 | 0 | 0 | 3 | 0 | 16 |
| ├ `advance.rs` | 621 | 3 | 12 | 4 | 0 | 3 | 1 | 6 | 1 | 12 |
| └ `cmd.rs` | 319 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `cdc` | 4,979 | 11 | 37 | 6 | 0 | 41 | 12 | 3 | 9 | 47 |
| `backup-stream` | 8,494 | 119 | 220 | 48 | 4 | 34 | 44 | 30 | 24 | 44 |
| `src/server/gc_worker` | 3,470 | 0 | 1 | 0 | 7 | 19 | 7 | 15 | 1 | 36 |

The Resolver and the endpoint are single-threaded (`impl Runnable for Endpoint`, one `Task` at a time).
**But the safety argument crosses shared memory**: (i) async commit / 1PC correctness requires that
`cm.update_max_ts(min_ts)` happens before `cm.global_min_lock()` is read (`advance.rs:138-147`), and the
ConcurrencyManager is a lock table plus atomic `max_ts` shared with the txn scheduler's threads;
(ii) `RegionReadProgress` is `Mutex` + `AtomicU64` shared between the raftstore apply threads, the
resolved-ts worker and the read path; (iii) large-txn resolution reads `Arc<TxnStatusCache>` written
by the scheduler (`resolver.rs:107`). A sequential port would have to make all three trusted, and they
are exactly where the property can break (#9526 below).

## Safety property
No transaction commits with `commit_ts ≤ resolved_ts` after that `resolved_ts` has been published, so
a (stale / follower) read at `ts ≤ safe_ts`, served only after the matching `apply_index`, sees every
commit with `commit_ts ≤ ts`.

## Spec source
- `ResolvedTS/ResolvedTS.tla` (240 lines, "Created Oct 2019 by neil", committed 2022-04-21 in #27),
  authors' own. Models one resolver fed by a channel of Prewrite / Commit / Rollback / FetchTS messages.
  Invariants `RTTypeOK`, `CommitConsistency`, `ResolvedConsistency` (every commit ts output after a
  resolved ts is greater than it), property `ResolveLiveness`. `MC.cfg`: `RM = {k1, k2}`, constraint
  `nextTS < 106` (bounded TLC).
- Not modeled: check-leader / leader transfer, follower `(apply_index, safe_ts)` pairing, initial scan
  vs. incremental apply, async commit's `max_ts`, pessimistic locks (a `RTSpecWithPessimistic` exists
  but `MC.cfg` checks `RTSpec`), large txns. Spec quirk: `HandleMsg` omits `HandleMsgRollback`, so once
  a Rollback enters `chan` the resolver never consumes past it, and states after a rollback are
  explored only up to that point.
- Companion: `OptimizedCommitTS/OptimizedCommitTS.tla` (459 lines, async commit / `max_ts`), bounded
  configs `Test1/2.cfg`.

## Bug signal (`gh api -X GET search/issues`, 2026-09-29)
`repo:tikv/tikv is:issue label:type/bug` + `resolved-ts`: 99; `"stale read"`: 34; `"safe ts"`: 25;
`cdc`: 114; `log-backup`: 139; `"gc safe point"`: 14. Most resolved-ts bugs are **liveness**
("stuck", "not advancing": #19768 open 2026-06, #16634, #18821, #16504). Safety-typed ones:
- #9526 (critical, closed): GC did not update `min_commit_ts`, so async commit could commit below the
  safe point.
- #13353 (major, closed): `tracked_index` not updated for IngestSST / 1PC, so a safe_ts was paired with
  a stale apply index.
- #11187 (open, customer report, affects 4.0-8.5): stale non-pessimistic lock prewritten after commit,
  breaking CDC's old-value assumption.
- #10570 (closed): Jepsen stale read; #17282 (in-memory engine safe point larger than a live snapshot's
  read ts).

## Evaluation plan
Replace `Resolver` / the advance path inside TiKV and run TiDB stale reads (`AS OF TIMESTAMP`) plus
TiCDC under go-ycsb or sysbench; Jepsen-style checks for stale-read anomalies. Feasible, like the txn
layer.

## Criteria
| # | | evidence |
|---|---|---|
| 1 | △ | Resolver/endpoint sequential, but the property depends on ConcurrencyManager atomics, `RegionReadProgress` (Mutex + AtomicU64) and `TxnStatusCache`, all shared across threads |
| 2 | ✓ | no commit at or below a published resolved ts |
| 3 | △ | authors' TLA+ exists but is tiny, bounded, 2019-era, and covers only the single-resolver part |
| 4 | ✓ | `resolved_ts` 3,256 lines; a core of ≈2K (resolver + cmd + leader check + read progress) |
| 5 | ✓ | under every TiDB stale read / TiCDC / PITR |
| 6 | ✓ | TiDB stale read + TiCDC workloads |
| 7 | △ | many bugs, but mostly liveness; safety ones (#9526, #13353) sit in the shared-memory hand-off |
| 8 | ✓ | no code-level verification known |
| 9 | ✓ | closed-timestamp / watermark family, new |
| 11 | + | continues the TiKV line: replication (raft-rs) → transactions → stale reads |

**Verdict: Optional.** Great story fit, but the part that can break is the cross-thread hand-off with
the ConcurrencyManager, which criterion 1 puts out of scope; what remains verifiable (the per-region
min-lock tracker) is small and its bugs are liveness.

## CDC, log backup, GC: dropped
- `cdc` (4,979 lines): 41 atomics, 12 `Ordering::`, 47 `Arc<` (`delegate.rs` alone 15 atomics); its
  consistency rests on the same resolver, so it adds shape problems without a new property.
- `backup-stream` (8,494 lines): 119 async fn, 220 await, 34 atomics, 30 Mutex/RwLock, 4 unsafe
  (`checkpoint_manager.rs` 14 async fn; `router.rs` 21 atomics, 12 Mutex/RwLock).
- `gc_worker` (3,470 lines): 7 unsafe, 19 atomics, 15 Mutex/RwLock; the GC safe point itself is computed
  outside TiKV (PD / TiDB, Go).
- `raft_log_engine` is a storage-engine wrapper (tikv/raft-engine), not a protocol.

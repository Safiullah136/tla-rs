# risingwavelabs/risingwave: barrier / checkpoint protocol

Surveyed 2026-09-29. Clone: `<scratchpad>/cat2/repos/risingwave` (depth 1, sparse:
`src/meta/src/barrier`, `src/stream/src/task`, `src/meta/src/hummock`, `src/storage/hummock_sdk/src`, `docs`),
HEAD 4313f91 (2026-09-29). Test modules and `tests/` dirs stripped with `tools/notest_db.py`.

## Identity
- https://github.com/risingwavelabs/risingwave: 9,352 stars, pushed 2026-09-29, Apache-2.0, 452 commits
  since 2026-06-29. Production streaming database (cloud + self-hosted users).

## Protocol
Meta's `GlobalBarrierWorker` injects barriers with `EpochPair`s into each partial graph; compute nodes'
`LocalBarrierWorker` forwards them to actors, actors align barriers across inputs (Chandy-Lamport /
Flink ABS style) and report collection; when every worker has collected a checkpoint barrier, meta
commits the epoch to Hummock (`commit_epoch`). Recovery resets all actors to the last committed epoch.

## Size and shape (non-test `cloc` code lines; `tools/shape.sh` regexes)
| slice | code | async fn | .await | tokio:: | unsafe | Atomic | Mutex/RwLock | spawn | Arc< |
|---|---|---|---|---|---|---|---|---|---|
| `src/meta/src/barrier` (all) | 18,159 | 74 | 202 | 23 | 0 | 11 | 4 | 3 | 22 |
| └ `barrier/checkpoint/` (`CheckpointControl`, per-database state, independent jobs) | 6,308 | 0 | 0 | 0 | 0 | 5 (`&AtomicU32` actor-id counter param) | 0 | 0 | 0 |
| `src/stream/src/task` (compute-side barrier worker + actor manager) | 3,708 | 19 | 47 | 18 | 0 | 9 | 0 | 7 | 33 |

`CheckpointControl` (`checkpoint/control.rs`, `barrier_collected` l. 190, `next_complete_barrier_task`
l. 170) is a synchronous state machine driven by the async `GlobalBarrierWorker::run_inner`
`tokio::select!` loop (`worker.rs:516-525`), a good sign. But (a) actors are separate tokio tasks
(`actor_manager.rs:536` `spawn_actor`, `:626` `runtime.spawn`), and barrier alignment lives in the
executors, which are concurrent; (b) the commit crosses into Hummock's version manager and, for
exactly-once sinks, into sink coordinators; (c) the meta core alone is ~6.3K and depends on
`partial_graph.rs` (803), `info.rs` (1,308), `command.rs` (1,500).

## Safety property
An epoch is committed only after every actor of its (partial) graph has collected that checkpoint
barrier and its state is synced ("no early commit"; see the regression test
`src/meta/src/barrier/tests/worker_crash_no_early_commit.rs`); committed epochs increase monotonically;
after recovery no actor observes state beyond the committed epoch.

## Spec source
Published protocol only (Chandy-Lamport; Carbone et al. 2015, "Lightweight Asynchronous Snapshots
for Distributed Dataflows"). No RisingWave model found (`find -name '*.tla' -o -name '*.qnt'`: none;
web search: none). The code adds partial graphs, independent checkpoint jobs (creating jobs with
snapshot backfill, batch refresh jobs), log-store rewinds and per-database recovery; an abstract ABS
spec would not cover them, and a spec that does would follow the code.

## Bug signal (`gh api -X GET search/issues`, 2026-09-29)
`repo:risingwavelabs/risingwave is:issue label:type/bug barrier`: 313; `... epoch commit`: 69;
`... recovery barrier`: 133. Examples: #4270 (2022, an actor never collects a barrier, epoch cannot
commit: liveness), #14858 (2024, panic "epoch older than epoch to seal"), #26492 (2026-07,
exactly-once coordinated sink: empty pre-commit acked but never persisted, stale rewind epoch after
recovery), #25848 (2026-05, open, CDC backfill loses buffered events on crash recovery), #27111
(2026-09, open, recovery purges state tables before compute nodes finish reset). Many sit in sinks,
connectors and backfill rather than the barrier core.

## Evaluation plan
Feasible in principle (RisingWave playground / nexmark), but replacing `CheckpointControl` means
keeping its interfaces to catalog, scale and Hummock.

## Criteria
| # | | evidence |
|---|---|---|
| 1 | △ | meta `CheckpointControl` is sync; actors and alignment are concurrent tasks; commit spans Hummock |
| 2 | ✓ | no early commit; monotonic committed epochs |
| 3 | △ | ABS/Chandy-Lamport is published, but the extensions would make the spec follow the code |
| 4 | ✗ | 18.2K meta barrier + 3.7K compute task; the sync core alone 6.3K and not self-contained |
| 5 | ✓ | 9.3K stars, very active |
| 6 | △ | nexmark on a local cluster; invasive swap |
| 7 | △ | many bugs, mostly at the edges (sinks, backfill, recovery cleanup) |
| 8 | ✓ | none known |
| 9 | ✓ | distributed snapshot, new family |

**Verdict: No** (size and shape; the interesting safety spans compute actors, Hummock and sinks).

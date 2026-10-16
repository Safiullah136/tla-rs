# Round 7 — streaming, dataflow, messaging logs, durable execution: ranked by bug-finding potential

> Written 2026-10-05. One slice of the round-7 survey. It ranks Rust systems by **how likely a refinement proof
> of the kind we built for raft-rs would find real bugs in them**, and only then judges fit with the method.
> It builds on, and does not repeat, `../../selection.md` §1–§2 (criteria and how they are applied), §4.1
> (Timely), §4.4 (Restate `sdk-shared-core`), §4.9 (rejections), on
> `../../selection-evidence/young-2026-09-30/other/README.md` (Nisshi/Tansu N1–N4, the reject list), and on
> the Timely historical-bug survey on branch `timely-1` (`docs/ghost-log/timely/historical-bugs.md`). Nothing
> was filed, commented on or reported upstream.

## 0. Scope and method

**Systems.** 21 repositories in detail or semi-detail plus 9 briefly. The four families are: streaming
engines with their own checkpointing (RisingWave, Feldera, Arroyo, Pathway, Bytewax); dataflow (Materialize,
differential-dataflow, Hydro); messaging logs and brokers (Iggy, Nisshi, Fluvio, Danube, s2-lite, Vector,
Quickwit, mrecordlog); and durable execution (Restate server and SDK core, Temporal's core, Golem, Obelisk).
The brief list covers rocketmq-rust, RobustMQ, kafgres, fluss-rust, walrus, rmqtt, Windmill, apalis and Rivet.

**Measurements.** All counts are at the pinned commit named in each section, taken from blobless clones.
- **Size:** "code" = `cloc` code lines with `tests/`, `benches/`, `*_test(s).rs` and brace-matched
  `#[cfg(test)] mod` blocks removed. The tool is the young-track `shape.sh`/`strip.py`
  (`../../selection-evidence/young-2026-09-30/other/tools/`), which reproduces selection.md's 3,755 for
  `sdk-shared-core/src/vm`. The same pass counts occurrences of `async fn`, `.await`, `unsafe`, atomics and
  `Mutex|RwLock`.
- **Churn:** commits touching the core paths in the 12 and 36 months to 2026-10-05, "all / fix-like". A commit
  is fix-like when its subject matches
  `fix|bug|panic|race|stale|lost|duplicat|inconsisten|corrupt|wrong|incorrect|deadlock|hang|data loss|regress`.
  The regex is a churn signal only. Every bug listed by hand was read from its PR, issue or commit message.
  Materialize titles its serious fixes "prevent …" or "make … idempotent", so the regex under-counts it.
- **Bug classes** follow selection.md §2: **safety** (a bad state or output with a finite bad prefix),
  **crash** (a reachable panic or abort), **liveness** (outside the method).

**Scores (1–5).**
- **H:** historical correctness bugs in the core.
- **C:** recent large change, meaning a rewrite or new architecture in the last 12–18 months.
- **X:** churn in the core.
- **Fit:** fit with our method under selection.md §1–§2, judged on the *smallest sub-core that carries the
  bugs*, not the whole system.

The **bug-potential rank** weighs H most, then C and X, then the system's known complexity and real use.
Fit is reported separately.

**Labels.**
- "**lead**" means suspected from reading and not reproduced.
- "**reproduced**" means we ran an executable witness in the scratchpad (§5).
- An issue or fix counts as established when it cites a merged fix or a maintainer-confirmed issue.
- We say "no public code-level proof found", never "none exists".

## 1. Ranked table (by bug potential)

| # | System | Core path (sub-core that carries the bugs) | Core size (code) | H | C | X | Fit | Why, in one line |
|---|---|---|---|---|---|---|---|---|
| 1 | risingwavelabs/risingwave | `src/meta/src/barrier/` (sub-core `barrier/checkpoint/`) | 18,161 (sub-core 6,308; 0 async/locks/Arc) | 5 | 5 | 5 | 3 | Premature epoch commit after a worker crash (#22384), snapshot ahead of upstream (#26786), meta aborts (#26060), in a checkpoint controller rewritten every month of 2026 |
| 2 | MaterializeInc/materialize (persist) | `src/persist-client/src/internal/` (sub-core `state.rs` + `trace.rs`) | 14,612 (sub-core 3,742; pure transitions) | 5 | 5 | 4 | 4 | A recurring "retry after an indeterminate CaS that actually committed returns a wrong answer" class: 2022 → #36740 (2026-05) → #38460 (2026-09). GC freed a live batch (#35554). A sibling of #38460 checked at HEAD (§5) |
| 3 | apache/iggy (server, excluding VSR) | `core/partitions`, `core/metadata/src/stm` (sub-core `consumer_group.rs`) | 17,083 partitions (sub-core 779) | 5 | 5 | 5 | 2 | Weekly safety fixes in 2026: duplicate offsets after SIGKILL (#3975), permanently skipped messages (#2958), resurrected torn tails (#3946); open #3793, #4128. Two full rewrites in 10 months (#2299, #3856) |
| 4 | golemcloud/golem | `golem-worker-executor/src/{durable_host,worker,services/oplog}` | ~136K (status fold 1,966) | 5 | 5 | 5 | 1 | Oplog corruption (#962), replay divergence (#3749), missing epoch fencing (#3845), indeterminate writes (#3833), all inside ~100K lines of async, atomics-heavy code |
| 5 | restatedev/restate (server) | `crates/worker/src/partition/state_machine`, `crates/bifrost`, `crates/log-server` | 7,903 state machine; Bifrost 12,622 | 4 | 5 | 5 | 2 | 2026 safety bugs in the partition processor: lost acknowledged signals (#4566), replica divergence (#5416), duplicate delivery (#5375), stale reads (#4513). Open crash loop #4839 and dropped signals #5459. vqueues on by default since 2026-09-14 |
| 6 | feldera/feldera | `crates/adapters/src/controller.rs` (FT), `crates/dbsp/src/circuit/checkpointer.rs` | 7,191 + 569 | 4 | 5 | 5 | 2 | 2026 fixes: GC deleted every checkpoint (bb1815a90), a checkpoint was published before its data (5c2e1a53f), a non-durable journal (47ef71d45), replay diverged after transactions (3101ecdd1). The multihost coordinator is closed source |
| 7 | vectordotdev/vector | `lib/vector-buffers/src/variants/disk_v2/`, `topology/acks.rs`, Kafka source offsets | 4,030 (decision sub-core ~1.5K) | 4 | 5 | 4 | 3 | Recovery rewrite (#25845, 2026-07). Antithesis still finding bugs. Open data loss: #26198 (drop-and-ack), #25440 (u16 file-ID wrap, hidden by `MAX_FILE_ID = 6` in tests), #24215 (Kafka offset skips). Open PR #25639: "not crash safe" |
| 8 | s2-streamstore/s2 (s2-lite) | `lite/src/backend/` (sub-core `streamer.rs`) | 5,196 (sub-core 1,032) | 4 | 5 | 5 | 3 | <1 year old, 56% of backend commits fix-like. Sequence-number reuse (#757), lost acknowledged appends (#670), fencing persisted with the wrong batch (#198/#209), open #784. Single-node, and already swept by DST, Antithesis and an AI bug-finder |
| 9 | TimelyDataflow/differential-dataflow | `src/trace`, `src/operators/{join,reduce,arrange}` | 11,501 crate (sub-core ~2.5K) | 3 | 5 | 4 | 2 | #801 (2026-07) silently dropped join output after the 2026 join/reduce rewrite. The same `advance_upper` pattern is unpatched in `reduce.rs`/`count.rs`/`threshold.rs` (lead). The author's Lean `formal/` is model-level |
| 10 | temporalio/sdk-core (now sdk-rust) | `crates/sdk-core/src/worker/workflow/machines` | 7,111 (0 async) | 4 | 3 | 3 | 4 | A steady stream of replay/nondeterminism bugs. #1616 (2026-09-30): a local-activity result delivered to the wrong handle on replay. Open #1231: missed mismatch detection |
| 11 | nisshi-io/nisshi (ex-Tansu) | `nisshi-broker/src/coordinator`; txn coordinator in `nisshi-storage-dynostore` | 2,843 + ~550 + ~600 | 4 | 3 | 3 | 4 | N1/N2 (ours, 2026-09-29) unfixed at HEAD. #742 loses acknowledged idempotent writes. Transaction fixes landed on Postgres only. Fetch never reports aborted transactions (lead) |
| 12 | quickwit-oss/quickwit | `quickwit-ingest/src/ingest_v2`, control-plane model, metastore shards + `checkpoint.rs` | 4,977 (sub-core 1,366, 0 async) | 3 | 4 | 4 | 2 | Ingest-v2 replication removed in 2026-08 (#6688). Publish-token fencing added (#6520). Most recent bugs are liveness |
| 13 | ArroyoSystems/arroyo | `crates/arroyo-state-protocol` (+ worker `job_controller`) | 1,670 (+ 2,610) | 2 | 5 | 3 | 5 | A new, unreleased object-store checkpoint protocol (#1051, 2026-05) is now the only control plane (#1146). #1124 rolled back a committed checkpoint. Split-brain fencing is admitted unfinished (#1035); see §5 |
| 14 | obeli-sk/obelisk | `crates/wasm-workers/src/workflow` (`event_history.rs`) | 14,060 (3,535) | 3 | 3 | 5 | 2 | Replay and cancellation fixes, all found by the single author. No visible users |
| 15 | restatedev/sdk-shared-core | `src/vm` | 3,755 (0 async) | 3 | 4 | 2 | 5 | selection.md §4.4 stands. The last real bug (#95) sat in the 2026 `UnresolvedFuture` rewrite (#71) |
| 16 | hydro-project/hydro | `hydro_lang`, `dfir_rs`, example protocols in `hydro_test` | 1,485 (examples) | 2 | 4 | 5 | 1 | A DSL and compiler, not a deployed protocol. Its own Verus use (#3198) and simulator |
| 17 | pathwaycom/pathway | `src/persistence/` (sub-core `state.rs` + `tracker.rs`) | 3,452 (~600) | 3 | 3 | 2 | 2 | 2026 silent-loss bugs (iterate commit race 23e64ad, MQTT loss 2ef275f, S3 snapshot corruption 8011437). Correctness lives in dataflow wiring. BSL licence |
| 18 | danube-messaging/danube | `danube-broker/src` (key-shared window ~500) | 16,363 | 1 | 5 | 4 | 2 | Very high architectural churn, but one author and no correctness bug on record |
| 19 | infinyon/fluvio | `crates/fluvio-spu/src/replication` | 1,905 | 2 | 1 | 1 | 3 | No follower truncation and no leader epoch: a KIP-101-class hole (lead). Dormant since 2026-02 |
| 20 | quickwit-oss/mrecordlog | `src/` | 1,929 (0 async) | 2 | 1 | 1 | 5 | Ideal shape, almost no churn. Open #51 truncates too early on reload |
| 21 | bytewax/bytewax | `src/recovery.rs` | 1,477 | 2 | 1 | 1 | 1 | Dormant since the company wound down |

## 2. Picks

**Top 5 by bug potential.**
1. **RisingWave's meta barrier/checkpoint control.** It has the densest record of exactly our bug class:
   premature commit (#22384), state ahead of the committed upstream (#26786) and abort-on-invariant (#26060),
   in a controller that is still being rewritten (partial graphs, independent jobs, change-log decoupling, all
   in 2026).
2. **Materialize persist.** It has a four-year recurring class (an indeterminate CaS that committed is retried
   and the retry answers wrongly), the latest instance on 2026-09-01. It has GC and lease races (#35554), and
   five major changes in 18 months.
3. **Iggy's server.** It has the most confirmed safety bugs per month of any system here, in code that is
   almost all less than 10 months old.
4. **Golem's durable executor.** Oplog corruption, replay divergence and missing fencing, all in 2026, after a
   197K-line migration.
5. **Restate's partition processor.** Three distinct 2026 safety bugs and an open reproducible crash loop,
   after the vqueues migration.

**Top 3 combining bug potential and fit.**
1. **Materialize persist** (`state.rs` + `trace.rs`, 3.7K, pure `&mut State → ControlFlow` transitions under one
   CaS loop). The natural instrumentation is a ghost log of committed `(seqno, cmd, result)`. The
   distinguishing theorem is "every command's returned result agrees with the linearized log, including across
   indeterminate retries". It rejects #38460, #36740 and 51fc287cb0, and it is exactly the property the
   unaudited sibling in §5 (L1) violates. The evaluation host is Materialize itself, which already has
   Maelstrom and turmoil harnesses. It is also the production user named for Timely in selection.md §4.1, so
   the two case studies share a host.
2. **RisingWave `meta/src/barrier/checkpoint/`** (6.3K, no async, locks, Arc or atomics, driven by one select
   loop). The spec is abstract barrier snapshotting (Chandy–Lamport/ABS) with per-database and per-partial-graph
   epoch queues, which we would prove ourselves. Its 83 `assert!`/`expect` sites become proof obligations. The
   risk is a moving target: 96 commits in 12 months, so a pinned port plus re-injection of #22384 and #26786 is
   the realistic plan.
3. **Nisshi's transaction coordinator plus group coordinator** (~4K, pure closures over one CAS record; Kafka
   EOS semantics, with Vanlightly's transactions TLA+ as a source). It has the best confirmed-bug density per
   line in the slice: N1/N2 (ours) are still unfixed, #742 and the read_committed bugs are confirmed, and the
   pg-only fixes leave unfixed siblings. The aborted-transactions lead (L5) is cheap to confirm.
   **Runner-up: Arroyo's `arroyo-state-protocol`** (1.7K, sans-IO by design, Fit 5). It is the fastest pilot, but
   its bug history is thin, and its split-brain gap is one the authors already list as unfinished (§5, L3).

## 3. Cross-cutting observations

- **One bug class recurs across families: an answer or side effect inconsistent with the linearized outcome of a
  conditional write.** It appears as Materialize's indeterminate-CaS retries (#38460, #36740, 51fc287cb0),
  Golem's indeterminate oplog writes (#3833), Nisshi's offset written although the fence rejected the commit
  (N1/N2) and idempotent sequence advanced before the record (#742), Vector's acknowledgement before
  durability (#19599, #25639), and Arroyo's epoch claim after GC (§5). A ghost log of committed CAS outcomes is
  the natural instrument for all of them. This is a good argument for the method beyond consensus: the "CAS on
  an object store or database as the linearization point" pattern is now common (SlateDB, Arroyo, Nisshi,
  persist, s2-lite).
- **"Fixed in one place, not in its siblings" is the most productive lead pattern.** Examples: #38460's check
  order versus `compare_and_downgrade_since` (§5 L1); differential's #801 fixed in `join.rs` only; Nisshi's
  Postgres-only transaction fixes; Vector's ring arithmetic in `get_offset_reader_file_id` versus the new
  `checkpoint_recovery.rs`. A refinement proof checks every path against the same spec, so it does not inherit
  this blind spot.
- **Tests that shrink parameters hide bugs a parametric proof would not.** Vector's test build sets
  `MAX_FILE_ID = 6` (`disk_v2/common.rs:47`; the comment above it still says 0–31), so the u16 wrap of #25440
  is unreachable in its proptest model.
- **Selection.md §4.9's rejection of RisingWave and Arroyo was on whole-system shape. The sub-cores that carry
  the bugs do fit.** RisingWave's `barrier/checkpoint/` has 0 `async fn`, 0 locks and 0 `Arc` (re-measured);
  Arroyo's protocol crate is sans-IO by design and is newer than that rejection (crate created 2026-05-05).
- **The strongest testing programs are already here: Antithesis (Vector, Temporal core, Materialize nightly,
  s2.dev), DST (RisingWave madsim, Iggy's simulator, s2-lite turmoil, persist Maelstrom/turmoil) and AI
  bug-finders (s2).** These systems still produce safety bugs, which is the paper's argument. It also means
  the shallow bugs are found by others first. The places where they are not found are interleavings the
  simulators do not generate: Iggy's simulator has no join/leave/rebalance operations, and Vector's model has
  no crash action at HEAD.
- **Prior formal work to cite, none of it code-level:**
  - McSherry's Lean `formal/` for differential's reduce (2026-07, model-level);
  - Materialize's unpublished Lean4 model of its Postgres CaS queries (#37153);
  - the Lean-checked DBSP algebra;
  - Hydro's Verus obligations for closures (#3198);
  - s2's Porcupine linearizability model;
  - the Kafka TLA+ models (hachikuji/kafka-specification for KIP-101/279/320; Vanlightly/kafka-tlaplus for
    transactions and KIP-848).
- **Side finding for the raft-rs case study.** Restate's replicated metadata server depends on
  `restatedev/raft-rs` rev `9bab5c27`, which forks raft-rs only to bump `rand`
  (`crates/metadata-server/Cargo.toml:38–41`). Restate is therefore a second production host of the raft-rs
  core we verified.

## 4. Per-system sections

Sections 4.1–4.13 are in detail, 4.14–4.23 shorter. Each section was measured at the pin it names.

### 4.1 risingwavelabs/risingwave — distributed streaming SQL database (Chandy-Lamport-style barrier epochs over the Hummock LSM on object storage)
- **Pinned:** 422f1d56f5 (2026-10-03), 9.4K stars, created 2022-01-28 (history from 2021-07), 1,613 commits
  repo-wide in the last 12 months. Core commits in the last 12 months: `src/meta/src/barrier` 158 (its `checkpoint/`
  subdir 96), `src/meta/src/hummock/manager` 78, `src/storage/hummock_sdk/src` 40, `src/stream/src/task` 44.
- **Protocol core:**
  - Meta barrier manager `src/meta/src/barrier/`: 27 files, code=18,161, async fn 74, .await 202, unsafe 0,
    atomics 0, Mutex/RwLock 8, Arc 22, expect 146, panic/assert 173.
  - Hummock version manager `src/meta/src/hummock/manager/`: code=10,254, async fn 157, .await 391, atomics 11,
    Mutex 33.
  - `hummock_sdk` (version deltas, compaction groups, table watermarks, change log): code=7,839, no async, unsafe 1,
    panic/assert 92.
  - Compute-side `src/stream/src/task/barrier_worker` + `barrier_manager`: code=2,964, async fn 11, Mutex 0.
  - **Smallest sequential sub-core:** `src/meta/src/barrier/checkpoint/` has 9 files, code=6,308, and **0 async fn,
    0 .await, 0 Mutex, 0 Arc, 0 atomics**. It holds `control.rs` 1,268, `state.rs` 1,589, `recovery.rs` 502 and
    `independent_job/` 2,934 (creating snapshot-backfill jobs and batch-refresh jobs). It is driven only by the single
    `GlobalBarrierWorker::run` select loop in `worker.rs` (code=1,279). Add the epoch collector
    `BarrierItemCollector` in `utils.rs` (about 150 lines) and `partial_graph.rs` (code=803, only 4 async fns, all at
    the edge). The protocol kernel (inject epoch → collect from every worker in `to_collect` → complete in epoch
    order → commit to Hummock → ack; reset/recover a database or partial graph) is then about 3-4K lines without
    `independent_job/`, or about 7K with it. It depends on `command.rs` (1,830 physical) and `info.rs` (1,453
    physical), which a port would have to abstract.
- **Bug history (core paths):** `meta/barrier`: 12m 158/52, 36m 454/121 (all/fix-like). `meta/barrier/checkpoint`:
  12m 96/30, 36m 147/38. `hummock/manager`: 12m 78/28, 36m 316/99. `hummock_sdk`: 12m 40/12, 36m 201/61.
  `stream/task`: 12m 44/8, 36m 189/41. GitHub search: 316 `type/bug` issues mention "barrier", 253 mention
  "recovery", 45 of the latter still open. The most serious bugs:
  - #22384 (2025-06-27): after a worker crash, `is_valid_after_worker_err` removed the worker from `node_to_collect`.
    The barrier then counted as collected and its epoch was **committed early, without that worker's data**. The fix
    is in `utils.rs`; #22393 added the regression test `tests/worker_crash_no_early_commit.rs`. **safety**
    (premature commit = checkpoint inconsistency)
  - #26786 (2026-08-26): a batch-refresh job's partial graph completed independently of its database graph and
    persisted a snapshot epoch that the upstream had not committed yet. After a compute crash, every recovery bailed
    with "downstream epoch ... later than upstream epoch", and the database never recovered. **safety** (state ahead
    of the committed upstream), shown as a permanent recovery failure.
  - #27041 (2026-09-24): the FULL_RELOAD refresh state machine let the first actor truncate the shared staging table
    while others were still merging, recovery resumed from a partly loaded staging table, and a new RefreshStart
    could overlap the previous cycle. The result was `Delete`s emitted for rows that still exist. **safety** (wrong
    output)
  - #26339 (2026-07-20): `force_checkpoint_databases.drain().next()` dropped pending forced checkpoints for other
    databases. **safety-adjacent** (a requested checkpoint is silently lost; this matters for sinks that wait on it)
  - #26060 (2026-06-29): an epoch-contiguity `assert_eq!` in `BarrierItemCollector::enqueue` aborted the meta node
    (exit 134) and took the cluster down. It was introduced by the refactor #25219. **crash**
  - #24245 (2025-12-24) and #20937 (2025-03-18): panics in snapshot-backfill (cross-database) recovery. **crash**
  - #16260 (2024-04-16): full GC could delete SST objects still used by a pinned version between the min-pinned and
    checkpoint versions. #16613 (2024-05-07): a compaction version delta dropped table change logs. #21946
    (2025-05-22): the read version applied the previous committed table watermark. **safety** (all three)
  - #19443 (2024-11-20): shared Kafka source lost data after a rate-limit rebuild. **safety**, but it is in executor
    code, not the barrier core.
  - Open correctness issues: #27111 (2026-09-16) global recovery purges dropped jobs' state tables before compute
    nodes finish their reset, and an OverWindow actor then panics (crash, recovery ordering). #26502 (2026-07-30)
    upsert sink drops a retraction at the recovery boundary (safety, sink). #27027 (2026-09-10) and #25848
    (2026-05-30) CDC backfill loses events across recovery (safety, connector). #27015 (2026-09-09) Pause does not
    reach snapshot backfill.
- **Recent large changes:**
  - Per-database checkpoint and failure isolation: #19173 (2024-11), #19664 (2024-12), #20734 and #20792
    (2025-03).
  - "Partial graph" rewrite in 2026: #24239 (2026-01-19, 24 files +762/-697) makes the compute side handle only
    partial graphs. #24428 (2026-02-26, +1252/-878) introduces the partial-graph manager. #25123 (2026-03-24,
    +598/-602) unifies epoch nodes. #25219 and #25157 (2026-04) unify collection and completion.
  - Independent checkpoint jobs: #25249 (2026-04-07), #26806 and #26893 (2026-09-08), #26979 (2026-09-21) and
    #26980 (2026-09-29, +740/-689).
  - Change log decoupled from Hummock versions (#24252, 2026-03; #26561, 2026-08) and truncated asynchronously
    (#26775, 2026-08-28).
  - Batch refresh jobs (#25251, #25271, 2026-05/06) and two-phase barrier command notifiers (#26612, 2026-08).
- **External evidence:** madsim deterministic simulation (in-repo `src/tests/simulation`, with recovery, scale,
  sink and compaction suites; RisingWave blog "Deterministic Simulation" parts 1 and 2). These tests caught #26786:
  its PR cites madsim main-cron failures. Chaos Mesh tests exist (#14030). Design prose:
  `docs/dev/src/design/checkpoint.md` and `meta-service.md`; the RFC repo has only sink-decoupling RFCs (0055,
  0078). Searched for Jepsen, TLA+, formal verification and RisingWave: nothing found. No public code-level proof
  found.
- **Fit (selection.md §1-§2):** better than selection.md §4.9 assumed for the whole system. The `checkpoint/`
  sub-core is plain sequential Rust (no async, no locks, no unsafe), owned by one event loop that receives worker
  responses as messages. Spec: barrier-epoch snapshotting (ABS / Chandy-Lamport) with per-database and per-partial-
  graph epoch queues. It is abstract and model-checkable, and we would prove it ourselves. Safety theorem: "an epoch
  is committed only after every worker in its partial graph's to-collect set has reported it since the graph's
  last reset; committed epochs are a prefix of injected epochs in order; after recovery every graph resumes from its
  last committed epoch; an independent job's snapshot epoch is never ahead of its upstream's committed epoch." The
  dense `assert!`/`expect` invariants (83 panic sites in `checkpoint/`) become proof obligations, and #26060 shows
  that they do fire. Costs: size (4-7K lines plus the command/info abstractions) and very high churn (96 commits in
  12 months on `checkpoint/`). The Hummock side is less suitable (async, Mutex 33).
- **Leads:**
  - **lead** `src/meta/src/barrier/checkpoint/independent_job/creating_job/mod.rs:301-330`
    (`resolve_upstream_log_epochs`): it takes an arbitrary first table from a `HashSet` of upstream tables and
    `expect("not reach committed epoch yet")` / `assert_eq!`s that its change log contains
    `exclusive_start_log_epoch`. This silently assumes that every upstream table's log is aligned. Change logs are
    now stored independently and truncated asynchronously (#24252, #26561, #26775), and cross-database snapshot
    backfill exists. A sibling of the panics fixed in #24245 and #20937. Possible outcome: meta abort during
    recovery. Not reproduced.
  - **lead** `src/meta/src/barrier/utils.rs:272-282` (`BarrierItemCollector::collect`) and
    `partial_graph.rs:774-780`: a `CompleteBarrier` response is matched only by `partial_graph_id` and epoch, then
    `expect("should exist")` and `assert!(to_collect.remove)`. Per-database recovery reuses partial-graph ids across
    attempts (stated in #26931, which fenced stale *exchange* requests with a term id, not barrier responses). Safety
    rests on per-worker stream FIFO plus reset-ack ordering. A late response would either abort meta or, if its epoch
    matches, be counted for the new incarnation, which is a premature commit like #22384. Worth a model check.
  - **lead** `src/meta/src/barrier/command.rs:983`: `// XXX: what if pause(r1) - pause(r2) - resume(r1) -
    resume(r2)??`. The pause state is a single boolean while pause reasons can interleave; compare the open #27015.
- **Scores:** H 5 (premature commit, state ahead of upstream, wrong deletes after recovery, GC of live SSTs, plus
  meta aborts, all recent). C 5 (partial-graph and independent-job rewrites are still landing in September 2026).
  X 5 (454 barrier commits in 36 months). Fit 3 (the sequential, lock-free sub-core exists, but it is large and its
  types move every month). **Bug potential:** the highest in this group, because the barrier/checkpoint control
  state machine is being rewritten while correctness bugs of exactly our class (premature commit, recovery epoch
  mismatch) keep being fixed in it.

### 4.2 MaterializeInc/materialize — streaming SQL database; its storage layer `persist` is a CaS-driven per-shard state machine over S3 + a linearizable Consensus (Postgres/CRDB/FoundationDB)
- **Pinned:** 85d823df7a (2026-10-05), 6,380 stars, created 2019-02-22. Commits in the last 12 months: persist-client `internal/` 79, txn-wal 44, timestamp-oracle 32, storage-controller 67, compute controller 43. The repo has GitHub issues disabled; the tracker `MaterializeInc/database-issues` returns 404 to the API (private), and newer tickets live in Linear (PER-16, SQL-616). The bug evidence below therefore comes from commit and PR messages, which are unusually detailed.
- **Protocol core:**
  - (a) **persist** `src/persist-client/src/internal/`. All 18 files: code=14,612 (async fn 88, .await 202, unsafe 1, atomics 6, Mutex/RwLock 16, Arc 78). Whole persist-client: code=26,105 (async fn 230, .await 519, Mutex 39).
    **Sequential sub-core:** `state.rs` (the `StateCollections` transitions: `compare_and_append`, `downgrade_since`, `compare_and_downgrade_since`, `register_*`, `expire_*`, `add_rollup`, `remove_rollups`, `apply_merge_res`, `become_tombstone_and_shrink`, `expire_at`) plus `trace.rs` (the persist Spine: batches, fueled merges, `apply_merge_res_checked`): code=3,742 (async fn 2, .await 3, unsafe 0, atomics 0, Mutex 0). Every transition is a pure `&mut StateCollections -> ControlFlow<NoOp, R>` closure. The design doc says "Persist is a deterministic state machine" (`doc/developer/design/20220330_persist.md` §State Machine). The CaS driver around it is small but async: `apply.rs` (`apply_unbatched_cmd`, `expire_at` on every commit) and `machine.rs` (`compare_and_append_idempotent`, `apply_unbatched_idempotent_cmd` retry loops; machine.rs alone code=972, async fn 25). `gc.rs` and `compact.rs` (code=1,376, tokio 7) delete blobs and produce merge results.
  - (b) Controllers: `src/storage-controller` code=6,111 (tokio 48, Mutex 18); compute controller code=4,133. Both are async, built on channels, tasks and shared handles. Poor fit.
  - (c) `src/timestamp-oracle` code=1,309 (async fn 32, Mutex 17). Its linearizability lives in SQL (`postgres_oracle.rs` code=743).
  - (d) `src/txn-wal` code=3,471 (async fn 50). Its sequential piece is `txn_cache.rs` (`TxnsCacheState`), code=792 (async fn 8).
- **Bug history (core paths):** persist `internal/`: 12m 79/13, 36m 391/55. Consensus impls (`persist/src/postgres.rs`, `location.rs`): 12m 14/0, 36m 39/3. txn-wal: 12m 44/6, 36m 133/16. storage-controller: 12m 67/10, 36m 525/50. The fix-like regex under-counts here, because most serious fixes are titled "prevent ...", "make ... idempotent" or "obtain a lease before ...". The serious ones:
  - #38460 (9c45b1ea67, 2026-09-01). `compare_and_evolve_schema` retried after an **indeterminate CaS that had actually committed**. The retry checked `expected` before "already in place", returned ExpectedMismatch for a change that had committed, and the coordinator panicked (production `ALTER TABLE ... ADD COLUMN`). **safety (wrong result returned) → crash.**
  - #36740 (1f5d5df538, 2026-05-27, Linear PER-16). `add_rollup` was replayed after an indeterminate CaS while a concurrent GC removed the rollup. The same `PartialRollupKey` was re-inserted at a new seqno, producing a double Insert and later a double Delete; `find_removable_blobs` asserted and the persist worker SIGABRTed. **safety (state invariant broken) → crash.**
  - #35554 (b33ffcb977, 2026-03-20, incident response). Readers chose a batch and only then took the seqno lease that stops GC from deleting it, so GC could delete a batch that was being read. "Unexpected read-time halt". **safety (GC frees a live blob) → halt.** Possibly exacerbated by #34590's more aggressive seqno downgrades.
  - #37153 → #37588 (d6dff42fd6, 2026-06-26 → 83c55157ed, 2026-07-13). The new READ COMMITTED Postgres CaS queries were proven linearizable "in isolation" in a Lean4 model. That model is not in the repo; the PR says a prose version is a source comment. The queries shipped in v26.31/v26.32 and were **not linearizable when mixed with older-version queries during a 0dt upgrade**; the fix gated them behind a flag. **safety (Consensus CaS linearizability)**, in the SQL layer.
  - #37696 (7db395b8e4, 2026-07-16). `upgrade_version` committed a state transition on a tombstoned shard and tripped the tombstone sanity check; environmentd crash-looped in production. The upstream storage-controller bug that left a tombstoned shard referenced was "tracked separately". **crash** (plus an unfixed-here controller safety bug).
  - b0e98933ef (2022-09-12) / 51fc287cb0 (2022-09-09). GC deleted rollups below `old_seqno_since`, breaking the invariant "current state has a rollup for the earliest live diff". Separately, an indeterminate initial CaS that had committed made the writer delete its own rollup, leaving a permanently hung shard. The second was found by the persist Maelstrom harness. **safety.**
  - 4feac6ad23 / #19954 (2023-06-15). `apply_diff` did not update some State fields, so state rebuilt from diffs differed from the state that was written. **safety.**
  - 4c7495153c (2022-10-24), still open as `TODO(database-issues#6885)` at state.rs:2074/2107. Expiring two leased readers in quick succession "jumps the since forward" (the "remap since bug"). It was mitigated by no longer recomputing since on expiry, and has never been re-enabled. **safety (premature since advance), mitigated rather than resolved.**
  - Compaction family: 9521044eef / #32605 (2025-06) added diff-sum conservation asserts on spine replacement. These then fired as false positives: ae10a51000 (2025-10), 6ebd534824 / #38261 (2026-08, truncated batches), and #35132 / database-issues#10097 (2026-02, `inline_desc.since <= registered_desc.since` failing at fetch). 4e5774c503 (2025-10-10) fixed a TOC/TOU bug in which a flag flip sent a partial incremental-compaction result down the "complete replacement" path. **safety (compaction replacing the wrong range)**; the asserts themselves were **crash**.
  - txn-wal: 1243449ea4 / #26969 (2024-05). The `TxnsCacheState` invariant `since_ts <= progress_exclusive` was broken at init "in almost all caches". 9ebe2787cb / #26930: `registered_at` answers for future times were not stable. 38d579be5b (2024-02): register ts was advanced past the forget ts. **safety-ish (wrong cache answers) / debug-assert crash.**
  - Liveness and incidents, for the record: #38060 (2026-08). Heartbeat timestamps were frozen across retries; incidents 1177 and 1134 involved reader registration retrying for more than 15 minutes and committing an already expired lease. Also #34980 (futurelock, database-issues#10081), and #34875 (one CaS per shard at a time, reverted).
  - **Open:** database-issues#6885 (since-on-expiry, above). The `compare_and_append` indeterminate path still ends in a deliberate `panic!("cannot distinguish compare_and_append success or failure")` at machine.rs:~620, with "TODO: if this technique works in practice ... remove the Indeterminate".
- **Recent large changes:**
  - Active rollups and GC stored in state: #32301 (2025-04-24, 8 files, +1,211/−586). Follow-ups #36322, #37237, #36740.
  - Incremental compaction: #32381 (2025-05-07); reverted 2025-05-26 (4cad14126a); re-landed and enabled 2025-10 (a853c521bb, 93a4b8077d).
  - New state versioning scheme: 53a0a45c78 (2025-11).
  - Seqno-lease and shared-state rework: 6150c04c20, 0fa91257d0 (2026-01).
  - FoundationDB Consensus and timestamp oracle: #33819 (2026-01-30, 89 files, +2,534).
  - Simpler consensus interface: #35387 (2026-04).
  - READ COMMITTED CaS queries: #37153 / #37588 (2026-06/07).
  - txn-wal de-async of `txns_progress_frontiers`: #36537 (2026-05, reverted for a regression in #36553, then #36810 in 2026-06).
- **External evidence:**
  - In-repo: a Maelstrom harness (`src/persist-cli/src/maelstrom/`, lin-kv-backed Consensus, txn-list-append workloads); turmoil-enabled Consensus/Blob since 2025-11 (cb6c8aa3e8, `src/persist/src/turmoil.rs`); proptest regressions in persist-client; Antithesis runs referenced in #37237 (2026-07, "test blocker (Antithesis, nightly, Long Workload Replay)").
  - A Lean4 model of the Postgres CaS queries is mentioned in #37153 but not in the repo.
  - Searched the file tree for tla/stateright/quint/shuttle/madsim/loom: no hits.
  - Searched the web for a Jepsen report, Antithesis case study or persist postmortem: none public found.
  - Design docs: `20220330_persist.md`, `20231102_read_holds.md`, `20230921_distributed_ts_oracle.md`, `20230705_v2_txn_management.md`, `20260529_txn_wal_frontiers_deasync.md`, plus long correctness comments in `machine.rs` and `postgres.rs`.
  - No public code-level proof found.
- **Fit (selection.md §1-§2):** Strong for persist's state machine, weak for everything around it.
  - The transitions are synchronous, pure, unsafe-free and atomics-free, and are driven by a single CaS-at-seqno+1 loop. This is the "single writer per CaS" shape, and a ghost log of committed `(seqno, cmd, result)` is the natural instrumentation.
  - The spec stays abstract: a shard is a TVC with `upper`/`since`, leased and critical readers, writers with idempotency tokens, rollups and a `seqno_since`. Consensus is a linearizable register with *indeterminate* outcomes.
  - Safety theorems:
    - (i) `upper` and `since` are monotone, and `since` ≤ every live reader hold;
    - (ii) **every command's returned result agrees with the linearized log**, even across indeterminate retries (no "committed but reported failed"), which rejects #38460, #36740 and 51fc287cb0;
    - (iii) GC never deletes a blob reachable from a state at seqno ≥ `seqno_since`, which rejects #35554 and b0e98933ef;
    - (iv) `apply_merge_res` preserves the accumulation at every time beyond `since`.
  - Size: the port target is state.rs + trace.rs (3.7K code) plus the retry loops (a few hundred lines). That is close to raft-rs's 6K. The port would replace `Antichain`, `Lattice` and `Codec64` generics with concrete u64 times.
  - Obstacles: the retry loops are `async` (but contain no interior concurrency); `state_diff.rs`/encoding (incremental rollups) is large and would be trusted; controllers and txn-wal operators are out of scope.
- **Leads:**
  - **lead (sibling of #38460):** `state.rs:2026` `compare_and_downgrade_since` checks `reader_state.opaque != *expected_opaque` before anything else. When an indeterminate CaS committed `new_opaque != expected`, the idempotent retry sees `new_opaque` and returns `Err((new_opaque, since))`, a mismatch for a write that committed. The `storage_collections.rs:~700` epoch-takeover loop happens to absorb this: it re-reads the opaque and retries with expected = our epoch. Every other caller passes `expected == new` (txn-wal `lib.rs:544`, `storage_collections.rs:1865`). Each caller still needs checking; a sufficient fix is the reorder done in #38460.
  - **lead (safety, rare):** `state.rs:1785` `compare_and_append` recreates a missing writer with `or_insert_with(SENTINEL token, upper = minimum)`. Suppose an indeterminate CaS committed and the writer was then force-expired by `expire_at` (apply.rs:537 runs it on every transition, writer lease 60 min) before the retry. Then `machine.rs:598` takes the "writer_upper < batch upper ⇒ No way this could have committed" branch and returns `UpperMismatch` for a committed append. This needs retries lasting longer than the writer lease; incidents 1177/1134 show retries of more than 15 minutes do happen.
  - **lead:** The `add_rollup` PER-16 fix (`state.rs:1441-1470`) reasons with a "min kept rollup is a GC watermark" argument that relies on `remove_rollups` always keeping the latest rollup ≤ `seqno_since`. That is the very invariant b0e98933ef (2022) and #37237 (2026) had to repair, and a proof would have to discharge it.
  - **lead:** `TODO(database-issues#6885)` at `state.rs:2074/2107`. Since does not advance on expiry because of an un-root-caused premature-since bug from 2022. A refinement proof of "since = min of live holds" would either show the original code safe or pin the bug down.
- **Scores (1-5):**
  - H 5: about ten distinct safety-relevant persist bugs with written root causes, and a recurring indeterminate-retry class (2022 → 2026-09).
  - C 5: active GC and rollups, incremental compaction, FDB consensus, READ COMMITTED CaS and the lease rework, all within 18 months.
  - X 4: about 80 commits per year in `internal/`, roughly 390 over 36 months.
  - Fit 4: pure transition functions under a CaS loop; the spec is natural; the retry loops are async and the generics need concretising.
  - Bug potential: the highest in this group, and the indeterminate-CaS retry class is still producing production bugs in 2026, with at least one unaudited sibling (`compare_and_downgrade_since`).

### 4.3 apache/iggy — persistent message-streaming server (append-only partitions, consumer groups), now on VSR
- **Pinned:** `2d7fddba` (2026-10-03). 5,030 stars, repo created 2023-03-18. Activity in the last 12 months:
  `core/partitions` 105 commits, `core/metadata` 120, `core/shard` 98, `core/server/src` 173 (VSR crates
  `core/consensus` 104 were excluded here, because another agent covers them).
- **Protocol core (non-consensus):**
  - `core/partitions/src` (segments, offsets, consumer offsets, recovery, state transfer): 17,083 code,
    212 async fn / 535 .await, unsafe 88 (79 in `journal.rs`, io_uring buffers), atomics 67, Mutex 8.
    `iggy_partition.rs` alone is 6,297 code with 34 atomics.
  - `core/metadata/src` (replicated metadata state machines): 10,088 code; `stm/` 5,492 code with 0 async fn.
  - `core/shard/src` (thread-per-core routing): 10,052 code, 81 async fn, 13 atomics.
  - `core/journal/src`: 4,885 code, 129 async fn. `core/server/src`: 19,145 code, 167 async fn, 47 atomics.
  - **Smallest sequential sub-core:** the consumer-group state machine
    `core/metadata/src/stm/consumer_group.rs`: 779 code lines, 0 async, 0 unsafe/atomics/Mutex, with
    deterministic `apply` (rebalance_members, rebalance_cooperative with pending revocations,
    complete_revocation, session refresh). Next sequential pieces: `core/partitions/src/consumer_offset_capacity.rs`
    (377, no async) and `log.rs` (329, no async). The consumer-offset logic that carries the serious bugs is
    mostly in async code (`offset_storage.rs` 341 / 19 async fn, `iggy_partition.rs`).
- **Bug history (core paths):** `core/partitions` 12m 105 / 40 fix-like (all of its history is within 12
  months). `core/metadata` 120 / 41. `core/shard` 98 / 46. `core/server/src` 12m 173 / 74, 36m 202 / 88.
  Consumer-group paths 29 / 8. Legacy `core/server/src/streaming`+`shard` (deleted 2026-08) 12m 62 / 23,
  36m 82 / 34. The most serious bugs:
  - #3975 (2026-09-04): a single node acknowledged sends from RAM. After SIGKILL the offset counter restarted at
    the last on-disk offset + 1, so **two messages shared one offset**. Safety.
  - #3946 (2026-08-24): recovery found the valid end of a segment, then reopening it restored the torn
    tail. The garbage was resurrected, the next boot failed, and replicas copied the bad bytes. Safety + crash.
  - #2958 (2026-03-23): after restart the journal's `base_offset` was 0 (`init()` was never called), so
    consumers with auto-commit **permanently skipped messages**. Safety.
  - #4325 (2026-09-29): an offset store queued before a purge could become valid again against the new
    history and skip unread records. Queued deletes could also hit the replacement history. Safety.
  - #3859 (2026-08-12): each replica stamped offsets from local state, so repaired or retransmitted prepares
    could carry **divergent offsets** after a view change. Safety.
  - #3846 (2026-08-10): redundant partition rebuilds reset offsets. Safety.
  - #2521 (2025-12-29): a consumer-group leave race left `members` inconsistent and panicked on `remove`.
    `append_messages` also raced on `current_position`, so wrong indexes were written. Crash + safety.
  - #3334 (2026-05, closed): `rebalance_cooperative` moved only one partition per new member. #4273
    (2026-09-23, closed by #4283): a dead member kept the only partition across restart, and new members
    polled empty forever. Both are liveness/fairness bugs in the sequential consumer-group core.
  - **Open:** #4391 (2026-10-02): a member that joins while a revocation is pending never gets a partition
    (A=2, B=2, C=0 forever). Liveness/fairness, in the 779-line state machine. #3793 (2026-08-01): partition
    journal repair resurrects purged data after restart (~30% of runs). Safety. #4128 (2026-09-11): purge can
    record completion after the consumer-offset directory fsync failed, so old bookmarks can return after
    power loss and skip messages. Safety. #4284 (2026-09-24): a partition replica commits its own stale
    prepare after rejoining (committed logs diverge). Safety, but in the VSR plane. #4294: metadata primary
    panics "committed prepare must be in journal". Crash, VSR plane.
- **Recent large changes:** #2299 (2025-11-10) thread-per-core io_uring server, 654 files +30,218/−22,474.
  #2555 (2026-01-26) LeftRight global metadata, 144 files. #2916 (2026-03-26) persistent metadata WAL.
  #3151 (2026-05-06) v2 consumer-offset commands with AckLevel. #3527 (2026-06-25) consumer group ported
  to server-ng. #3856 (2026-08-11) "promote server-ng": 511 files, +12,893/−50,948, which deleted the legacy
  server and made the VSR-replicated partition/metadata planes the product. Almost all of the current core
  is less than 10 months old.
- **External evidence:** the project has its own TigerBeetle-style deterministic simulator
  (`core/simulator`, workload fuzzer with oracle/auditor/state checker, ops including purge,
  store_consumer_offset, create/delete consumer group; **no join/leave/rebalance ops** in the workload).
  Web search for Jepsen + iggy found nothing. No TLA+/P/Stateright files in the tree. No public code-level
  proof found.
- **Fit:** the partition plane is async, uses io_uring buffers (unsafe) and atomics, and is entangled with
  VSR repair and state transfer: a poor fit as a whole. The consumer-group state machine is an excellent fit
  in shape: pure, deterministic, replicated `apply`, no async, 779 lines. Its safety property is crisp:
  "at most one member owns a partition at each generation", plus "a completed revocation moves only a drained
  partition". The spec source is our own abstract model (Kafka's cooperative-sticky / KIP-429 semantics as
  reference). The catch is that its history is mostly liveness/fairness (#3334, #4391, #4273), which our method
  cannot claim, and its safety stakes are at-least-once redelivery rather than loss. The offset/recovery bugs
  (#3975, #2958, #4325, #3946, #3793, #4128) are the high-value ones, but they sit in async storage code
  around the VSR journal.
- **Leads:**
  - **lead:** `core/metadata/src/stm/consumer_group.rs:325-362` (`complete_revocation`) together with the
    request at `:793` (`CompleteConsumerGroupRevocationRequest` carries only group_id, source_client_id and
    partition_id: no generation and no `created_at`). A completion decided for an earlier revocation of the
    same (source, partition) can be applied to a newer pending revocation (ABA after leave → rebalance →
    re-poll → join). The partition then moves while the source still has in-flight data. Expected effect is
    duplicate delivery, not loss. Not reproduced.
  - **lead (open bug):** `consumer_group.rs:234-250`. The idle filter excludes members that are revocation
    targets, and no rebalance runs when a revocation completes. That is the cause of #4391; it also suggests
    a sibling where a member whose revocation target leaves keeps an excess share.
  - **lead:** purge and offset history. #4325 fixed queued stores; #3793 and #4128 are open siblings on
    the restart and fsync paths. Any remaining path that resets a partition history without bumping the history
    id that offsets carry is a candidate (`core/partitions/src/offset_storage.rs`,
    `offset_recovery.rs`).
- **Scores:** H 5 (many confirmed safety bugs: duplicate offsets, skipped messages, resurrected data).
  C 5 (two full rewrites in 10 months). X 5 (100+ commits per core per year, about 40% fix-like). Fit 2 overall
  (async/io_uring/VSR-coupled), 4 for the 779-line consumer-group state machine alone. **Bug potential:**
  the highest in this group; bugs keep arriving weekly. But the best bugs are in the storage/recovery plane,
  and the sub-core that fits our method has mostly liveness bugs.

### 4.4 golemcloud/golem — WebAssembly durable execution platform (oplog-based replay of agents)
- **Pinned:** `110bb6e12` (2026-10-04), 1,506 stars, created 2023-11-24. Commits in 12 months on the worker
  executor core (`worker`, `durable_host`, `services/oplog`, incl. old `golem-worker-executor-base` paths):
  326.
- **Protocol core:** `golem-worker-executor/src/durable_host` 98,684 code (async fn 1,321, .await 3,711,
  atomics 326, Mutex/RwLock 204, Arc 531, unsafe 4); `worker` 25,583 (async fn 359, atomics 160, Mutex 132);
  `services/oplog` 11,605 (async fn 419, atomics 50, Mutex 46); `durable_host/replay_state` 4,946 (async fn 90,
  atomics 35, Mutex 20). Smallest sequential sub-core: worker status calculation `worker/status/mod.rs`,
  1,966 code (async fn 10 for oplog reads, atomics 2): `update_status_with_new_entries` and its helpers are
  plain functions folding oplog entries into an `AgentStatusRecord`.
- **Bug history (core paths):** combined 12m 326 / 87 fix-like, 36m 602 / 169 (`durable_host` 260/60,
  364/96; `worker` 195/44, 229/53; `services/oplog` 131/29, 159/38; `worker/status` 10/1 since its move).
  - #962 (2024-09-23) oplog corruption: after all entries were archived and caches dropped, a reopened
    oplog took its last index from the primary layer only and reused index 1 — **safety** (oplog
    corruption).
  - #3749 (2026-08-20) replay of durable calls completed in the crash window: the `End` entry was written
    when the host completed, before the guest observed the result, so replay handed the guest a completion
    it never saw — **safety** (replay divergence).
  - #3717 (2026-07-24) TOCTOU in `mark_begin_operation` / `get_oplog_index`: appended an entry, then re-read
    "current index" in a separate await while background tasks (new since the WASI P3 migration) append
    concurrently — **safety** (wrong atomic-region boundaries).
  - #3845 (2026-09-28, +14,503/-3,012, 135 files) oplog epoch fencing: before it, an executor that lost its
    shard (pause, VM migration, partition) could still finish writes; only a primary-key conflict stopped
    it, often killing the rightful owner — **safety** (fencing / split-brain writer).
  - #3833 (2026-09-04) indeterminate oplog writes: retries could not tell committed from failed appends —
    **safety** (duplicate or lost entries).
  - #2351 (2025-11-24, issue #2344) race in oplog handling made `ReplayState` believe more entries existed,
    hitting an intentional panic — **crash**. Also #3861 (2026-09-10) replay-to-live boundary failures in
    recovery, #1571 (2025-04) unexpected oplog entry during recovery, #2089 (2025-09) multilayer oplog
    panics.
  - Open: #3773 (2026-08-25) agent update can permanently trap long-lived agents with no recovery path —
    **liveness**. Few open issues overall (25); work is tracked in Linear (GOL-xxx), so the public tracker
    understates bugs.
- **Recent large changes:** WASI P3 migration (#3638, 2026-06-16, +197,800/-91,418 in 1,147 files) — brought
  concurrent background appends to the oplog; oplog epoch fencing (#3845, 2026-09); crash-window replay
  rework (#3749, 2026-08, 64 files); snapshot-assisted automatic agent updates (#3968, 2026-10-01).
- **External evidence:** proptest in a few places (`golem-worker-executor/proptest-regressions/...admission`),
  golden recovery tests (#1010). No Jepsen, DST, Antithesis or formal spec found (searched the repo tree and
  web for Golem + Jepsen/TLA+). No CVE/GHSA found. No public code-level proof found.
- **Fit:** poor for the replay/oplog core (≈100K async lines with atomics and locks; since P3 the guest's
  durable calls and background tasks append concurrently). The status fold is sequential and has a crisp
  property — "the incrementally updated status equals the status folded from the whole oplog" — but
  that covers one bug class (status calculation, e.g. `ef800ec1c` #1800 failed-update status) and none of
  the serious ones above. No spec source.
- **Leads:**
  - lead: `golem-worker-executor/src/worker/status/mod.rs:491` — `// TODO: changing the retry policy will
    cause inconsistencies when reading existing oplogs.` in `update_status_with_new_entries`: incremental and
    full recomputation can disagree under a changed default retry policy.
  - lead: `durable_host/mod.rs:3236` and `:3688` take `current_oplog_index()` as a begin index (suppressed
    durability paths) in the same "read index in a separate await" pattern that #3717 fixed; not checked
    whether concurrent P3 appends can interleave there.
- **Scores (1-5):** H 5 — oplog corruption, replay divergence, fencing and indeterminate-write bugs, many in
  2026. C 5 — P3 migration, epoch fencing and crash-window rework within 4 months. X 5 — 326 commits/12
  months, 87 fix-like. Fit 1 — huge async core with shared state; only the status fold is portable.
  **Bug potential:** very high, but the bugs live where our method cannot reach them.

### 4.5 restatedev/restate — durable execution server (Bifrost replicated log + partition processors + Raft metadata store)
- **Pinned:** `8a383eba0` (2026-10-02), 4,520 stars, created 2023-01-04. Commits in the last 12 months: partition
  processor (`crates/worker/src/partition`) 235, invoker 109, vqueues 94, Bifrost 73, log-server 53, metadata
  server 45. 1,168 non-merge commits repo-wide in the last 12 months.
- **Protocol core:**
  - `crates/worker/src/partition/state_machine` (applies one log command at a time to RocksDB-backed
    tables): 7,903 code; async fn 92, .await 245, tokio 0, unsafe 1, atomics 0, Mutex/RwLock 0, Arc 0;
    expect 44, panic/assert 47. The async is only the storage traits (`Read*/Write*Table`); `mod.rs` alone is
    4,841 code. Whole `partition` dir 15,130 (async fn 157, .await 392, Mutex 8); `leadership` 2,795
    (tokio 17, Mutex 7).
  - `crates/vqueues` (new queueing layer used by the state machine): 5,570; async fn 20, atomics 6, unsafe 3.
  - `crates/bifrost/src` 12,622 (async fn 161, .await 374, atomics 77, Mutex 30, Arc 107, unsafe 6);
    replicated loglet 5,371 (atomics 22, Mutex 10); sequencer (`sequencer.rs` + `sequencer/`) 986
    (atomics 12, Mutex 3; correctness relies on a `TaskTracker` of in-flight appender tasks and a semaphore,
    see `3c07df2a9`); seal/find-tail/repair/trim tasks 2,079.
  - `crates/log-server/src` 3,665; its per-loglet worker `loglet_worker.rs` is 732 code, async fn 2, .await 3,
    atomics/Mutex 0: one `select!` loop calling plain `fn process_store / process_seal / process_trim /
    process_wait_for_tail`.
  - `crates/metadata-server/src` 4,993 (async fn 53): a Raft-replicated metadata store built on a **fork of
    raft-rs** (`restatedev/raft-rs` rev `9bab5c27`, `crates/metadata-server/Cargo.toml:40`).
  - `crates/invoker-impl/src` 5,093; its `invocation_state_machine.rs` is 547 code with 0 async, 0 atomics.
  - Cluster controller `crates/admin/src/cluster_controller` 2,867 (async fn 42).
  - Smallest sequential sub-cores: (a) the log-server loglet worker (732) — the acceptor side of the
    replicated loglet: store / seal / trim / wait-for-tail on one node; (b) partition-processor dedup + epoch
    fencing (`processor/dedup.rs` + `leadership/fencing.rs`, 196) inside the state machine's apply;
    (c) the invoker's per-invocation FSM (547).
- **Bug history (core paths):** partition 12m 235 / 22 fix-like, 36m 649 / 73; state_machine 107/6, 325/41;
  leadership 105/11, 208/18; Bifrost 73/9, 451/50 (replicated loglet 27/5, 182/28); log-server 53/4, 161/15;
  metadata server 45/2, 148/12; invoker 109/8, 254/26; vqueues 94/11 (crate created 2025-11-20).
  - #4566 (2026-04-07, fixed `cfd67d321`) — awakeable signals accepted by ingress (HTTP 202) silently
    dropped: the old leader's Bifrost appender commits a `NotifySignal` after the new leader's
    `AnnounceLeader`, and epoch-based dedup in `apply_record` discards it; invocation stays suspended
    forever — **safety** (acknowledged input lost).
  - #5416 (2026-09-24, fixed by a version barrier in `c5d55951a`, 2026-09-28) — external state mutations get
    vqueue entry ids generated independently on each replica, so the leader's decision names an id the
    followers do not have; "the replicas' state diverges"; a follower can later execute a stale mutation
    and overwrite newer state — **safety** (replica divergence of a replicated state machine).
  - #5375 (2026-09-21, fixed in #5376) — a journal notification appended while an attempt starts is sent to
    the SDK twice (replay + forward); a cancel signal resolves a promise that should be pending —
    **safety** (duplicate delivery).
  - #4513 (2026-03-20, fixed `5c22144af`) and #4587 (fixed `451d44f5f`) — followers with a lagging local
    store answer `/output` and mutation RPCs (`restart_as_new`, `resume`, `pause`) with NotFound instead of
    NotLeader during reconfiguration — **safety** (stale read; the issue says it "can affect production").
  - `3c07df2a9` / #2094 (2024-10-15) "Fix seal correctness on sequencers" — acks could be delivered after a
    seal; fixed by draining in-flight appends before the seal is published — **safety**. Related Bifrost
    fixes: `289249ef7` sequencer drain, `f73758aa5` tail repair on previously trimmed logs (2025-02-10),
    `2561670c5` find-tail panicked on concurrent repair (2026-07-29) — **crash**.
  - #4064 / #4085 (2025-11/12, fixed `f681676dc`) — invoker FSM `assert!` fired by stale retry timers after
    pause/resume or kill — **crash** (release-blocker).
  - Older: #1714 (2024-07) cleanup action lost on recovery, #1651 (2024-06) lost submit notification,
    #1972 (2024-09) awakeable completion sent twice — **safety**.
  - Open: #4839 (2026-05-30) reproducible partition-processor panic in `on_neo_invoke_timer` when the
    invocation is not `Free`/`Scheduled`; the entry is in the log so every restart re-panics (crash loop) —
    **crash**, still on main. #5459 (2026-10-01) signals to Inboxed/Scheduled invocations silently dropped —
    **safety**. #5377 (2026-09-21) log trim reports success but sends no trims when a fresh loglet client has
    not discovered its tail — **liveness/space** (not safety). #5239 (2026-08-26) orphaned journal-index
    cleanup can delete live entries on read failure and races with partition processing — **safety**
    (umbrella, sub-tasks closed).
- **Recent large changes:** vqueues (new crate 2025-11-20; automatic migration `66c7d0d70` 2026-07-16; enabled
  by default `2809b63a3` 2026-09-14); "Phase 1 of redesigning the main partition loop" (`4d5479756`,
  2026-07-15, 60 files +2,031/-2,141) and a new `BecomingLeader` leadership state (`9e2aa4a35`); envelope-v2
  typed commands (#4700, #4980, 2026-09-15); byte-aware self-proposer scheduler (#5088, 2026-09-24);
  log-server store deduplication and priority seal (`d67191e27`, 2026-03-11, +1,674/-690); state-machine
  feature flags via `VersionBarrier` (2026-05). 368 non-merge commits touched `partition` or `vqueues` since
  2025-04.
- **External evidence:** Restate runs its own Jepsen suite (`restatedev/jepsen`, since 2023-05; nightly
  dispatch `.github/workflows/jepsen-nightly-dispatch.yml`; issues #2906, #3067 found unresponsive clusters
  after partitions — liveness), plus `restatedev/e2e` and `e2e-verification-runner`. Blog: "Restate 1.4"
  reports Jepsen partition tests (latency, not a correctness report). Bifrost follows Delos virtual
  consensus (OSDI'20); no Restate TLA+/P/Stateright spec found. No Kingsbury Jepsen report, CVE/GHSA or
  postmortem found. Searched: restate.dev blog, web search for "Restate Jepsen / Bifrost / DST", the repo
  tree for `.tla`, madsim, turmoil, shuttle, antithesis, stateright, the restatedev org repo list.
  No public code-level proof found.
- **Fit (selection.md §1-§2):** the full server fails §1 (size: 40K+ code over the cores; Bifrost's sequencer
  and tasks share state through atomics, watches and task trackers). The partition-processor state
  machine is the interesting middle: it applies one command at a time and has no tokio/atomics/locks, but
  every handler is `async` over storage traits (245 awaits) and it is 7.9K + 5.6K (vqueues) lines; porting
  means abstracting storage as a sync map, which is a mechanical but large change. Spec source: none
  public; we would write "replicated state machine over a log with leader epochs" ourselves. Theorems:
  (1) every record appended with an acknowledged ingress request is applied exactly once despite
  leader-epoch dedup (#4566 class); (2) replicas that apply the same log prefix reach equal state (#5416
  class — needs the apply function to be a function of the log only). Sub-core (a), the log-server worker,
  fits well (sequential, 732 lines) but its safety ("no store accepted past a durable seal; trim never past
  the local tail") is only half of seal correctness; the other half lives in the async sequencer/tasks.
- **Leads:**
  - lead: `crates/worker/src/partition/state_machine/lifecycle/suspend.rs:124-128` panics ("todo resolve once
    we decided on the actual migration strategy") when an invocation has a `vqueue_id` but no vqueue entry;
    the same pattern is at `lifecycle/pinned_deployment.rs:104`, `lifecycle/purge.rs:105`, and `.expect`s at
    `suspend.rs:138`, `yield_invocation.rs:81`, `paused.rs:117`. With vqueues now on by default and #5416
    showing vqueue entries can differ between replicas, these are #4839-style crash loops if reachable (the
    panicking entry is replayed on restart).
  - lead: `state_machine/mod.rs:2473-2478` (`on_neo_invoke_timer` asserts `Scheduled`) is #4839, still
    unfixed at the pin; it is the clearest reachable-abort target.
  - lead: `state_machine/entries/mod.rs:134-142` drops journal entries for invocations that are not
    Invoked/Suspended/Paused (cause of open #5459); other commands routed through the same guard for
    `Inboxed`/`Scheduled` targets were not checked.
  - lead: `crates/bifrost/src/providers/replicated_loglet/tasks/trim.rs:77` clamps the trim point to the
    client's cached tail (#5377); other operations that trust a freshly created client's
    `known_global_tail` (initialised to `OLDEST`, `loglet.rs:74`) were not audited.
- **Scores (1-5):** H 4 — several 2026 safety bugs in the partition processor (lost signal, replica
  divergence, duplicate delivery, stale reads) plus a 2024 seal-correctness fix. C 5 — vqueues, partition loop
  redesign, envelope-v2 and leadership state changes all landed in the last 12 months, vqueues on by default
  only three weeks before the pin. X 5 — 235 commits/12 months on the partition dir alone. Fit 2 — the
  apply loop is sequential but async-over-storage and large; the cleanly sequential pieces (log-server
  worker, dedup) are small and cover only part of the bug classes. **Bug potential:** the highest in this
  group; the vqueue migration and replica-divergence fixes are fresh and the open crash loop shows reachable
  asserts in replayed code.

### 4.6 feldera/feldera — incremental view maintenance engine (DBSP) with checkpoint + input journal fault tolerance, new multihost mode
- **Pinned:** f334878e2 (2026-10-05), 2.1K stars, created 2023-05-11, about 3,110 commits repo-wide in the last 12
  months. Core commits in the last 12 months: `adapters/src/controller.rs` 211, `adapters/src/controller/` 116,
  `dbsp/src/circuit/` 180, `checkpointer.rs` 42, `pipeline-manager/src/runner` 70.
- **Protocol core:**
  - `crates/adapters/src/controller.rs` (circuit thread, step/transaction/checkpoint orchestration, `FtState`
    journal replay at line 4995): code=7,191, Arc 97, **atomics 67**, Mutex 13, async fn 13.
  - `controller/{checkpoint,journal,sync}.rs`: code=635 (journal.rs 165).
  - `crates/dbsp/src/circuit/checkpointer.rs` (checkpoint catalog, commit/publish, GC): code=569, no async, no
    Mutex, unsafe 1.
  - `crates/dbsp/src/circuit/`: code=12,142, unsafe 11, atomics 23, Mutex 25.
  - `pipeline-manager/src/runner/pipeline_automata.rs` (desired vs current status): code=1,580, async fn 12,
    .await 50. It is mostly HTTP and DB orchestration.
  - The **multihost coordinator** (the process that sequences steps, checkpoints and transactions across hosts,
    documented in `crates/feldera-types/src/coordination.rs`) and **checkpoint sync to S3** (`CheckpointSynchronizer`,
    gated by `#[cfg(feature = "feldera-enterprise")]` in `controller/sync.rs`) are **not in the open repo**.
  - **Smallest sequential sub-cores:** (a) `checkpointer.rs`, a crash-consistency protocol (catalog + per-checkpoint
    dependencies + GC) of about 570 lines; (b) `FtState` + `CircuitThread::step/checkpoint`, about 1.5-2K lines but
    entangled with `ControllerInner` atomics.
- **Bug history (core paths):** `controller.rs`: 12m 211/40. `controller/`: 12m 116/18, 36m 393/66.
  `dbsp/circuit`: 12m 180/46, 36m 360/83. `checkpointer.rs` + journal + checkpoint: 12m 42/6. `runner`: 12m 70/12. On
  2026-05-18 a burst of 12 crash-consistency hardening commits landed in `checkpointer.rs`. Most serious:
  - bb1815a90 (2026-05-18): if the catalog `checkpoints.feldera` was missing, startup treated storage as empty and
    `gc_startup` **recursively deleted every intact checkpoint directory**. **safety** (data loss)
  - 5c2e1a53f (2026-09-09): a checkpoint appeared in the catalog **before connectors finished writing the data it
    needs**, and the catalog was updated before `<uuid>/state.json`. The fix splits commit and publish. **safety**
  - 47ef71d45 (2026-09-18): `Journal::write` relied on `write()` for durability, so "a step is replayable only if its
    record survives a crash" did not hold. **safety** (exactly-once replay)
  - 3101ecdd1 (2026-07-01): after transactions and streaming exchange were introduced, journal replay no longer
    produced the same outputs as the original run. The journal now records transaction boundaries. **safety**
    (exactly-once)
  - #6765 (closed 2026-08-02): restoring a checkpoint into an unchanged circuit **silently lost all state inside
    `recursive()` scopes**. **safety**
  - #5613 (closed 2026-02-20): a network failure during checkpoint download could make the pipeline start fresh.
    **safety**, enterprise sync.
  - 157254596 (2026-05-23, #6121): Postgres CDC advanced the replication slot before a durable checkpoint, losing
    records on crash. **safety**, connector.
  - 9ddd360fa / 2c7d55be9 (2026-05-18): renames not fsynced and a phantom in-memory checkpoint after a failed catalog
    write. **safety**
  - Open: #4567 (2025-08-12) force-restarting twice from a local checkpoint starts fresh (`state.json` disappears),
    safety. #6205 (2026-05-08) two pipelines can write to the same checkpoint bucket and corrupt it (no fencing;
    24ddffd95 added owner takeover on 2026-09-26). #7075 (2026-09-07) `checkpoint()` hangs when DBSP fails a
    checkpoint (liveness). a843d4279 (2026-09-01) adds tests for an **unexplained inconsistent snapshot** seen on
    arm64 (feldera/cloud#1934: two views at different input prefixes after commit). It is not reproduced on x86_64,
    which suggests memory ordering and is out of our scope if so.
- **Recent large changes:** three-phase checkpoints (7488e6739, 2025-10-24). Automatic transaction orchestration
  (c3675e6c0, 2025-11-06). Multihost: coordination support 345667194 (2026-01-22), graceful pipeline restarts
  57bbed23c (2026-02-16), new inter-host exchange protocol e60a8a3ec (2026-03-24), streaming exchange (2026-04/05).
  Checkpoint commit/publish split (2026-09). Bucket ownership (2026-09-26).
- **External evidence:** the DBSP theory is machine-checked in Lean (VLDB 2023; Feldera blog "Correctness at
  Feldera"). That covers the algebra, not the runtime or fault tolerance. Fault-tolerance design: docs.feldera.com
  "fault tolerance", the blog "Fault tolerance technical details", and github.com/feldera/dist-design. Testing:
  crash-injection differential testing, proptest model-based tests for the control plane, SQL logic tests. Searched
  for Jepsen, TLA+, Antithesis and DST with Feldera: nothing found. No public code-level proof of the runtime or
  fault tolerance found.
- **Fit (selection.md §1-§2):** mixed. `checkpointer.rs` is small and sequential and has a crisp crash-consistency
  property: "every checkpoint in the durable catalog is restorable, and GC never removes a file reachable from a
  cataloged checkpoint". It is mostly a storage-protocol proof (fsync/rename modelling) rather than a distributed one.
  The exactly-once property ("outputs after journal replay equal the original outputs; an output is released only
  for a durably journaled step") lives in `controller.rs`, whose state is shared through Arc plus 67 atomics with
  connector threads. That is a poor fit unless the circuit-thread logic is carved out. The genuinely distributed part
  (multihost coordinator) is closed source. Spec source: Feldera's FT docs, abstract enough.
- **Leads:**
  - **lead** `crates/dbsp/src/circuit/checkpointer.rs:434-450` (`publish`) and `:523-528`
    (`update_checkpoint_file`): the catalog is rewritten in full on every publish and GC. a58d26c87 (2026-07-29,
    #6750) found a race between catalog writes and checkpoint *sync*. The same file is also read by the enterprise
    sync thread, so other interleavings of publish, GC and sync deserve a model. Unverified because sync is closed
    source.
  - **lead** `crates/adapters/src/controller.rs:4995-5030` (`FtState`): replay uses `replay_steps` and
    `replay_cursor`, decoupled from the physical step counter since 3101ecdd1. Checkpoints taken *during* replay
    (`replay_at_boundary`, line 4850) must land exactly on recorded transaction boundaries, or the post-checkpoint
    journal is truncated mid-transaction. Worth checking against the July and September fixes.
  - Open #4567 (state.json lost on repeated force restart) is unresolved and sits in the same
    commit/publish/GC path.
- **Scores:** H 4 (several silent state-loss and exactly-once bugs in 2026, but discovered mostly by hardening rather
  than by user incidents). C 5 (transactions, multihost, streaming exchange and phased checkpoints in the last 12
  months). X 5 (211 commits on controller.rs in 12 months). Fit 2 (the small sequential pieces are storage-local;
  the exactly-once core is shared-memory heavy; the distributed coordinator is closed). **Bug potential:** high.
  The fault-tolerance contract has been broken by each new feature (transactions, exchange), and the 2026 hardening
  burst shows the crash-consistency surface is still being discovered.

### 4.7 vectordotdev/vector — observability data pipeline; disk buffer v2 (WAL-like on-disk queue), end-to-end acks, Kafka/file source checkpointing
- **Pinned:** 9aee1f50e (2026-10-02), 22.7K stars, created 2018-08, very active. Core commits last 12 months:
  `disk_v2/` 14, `lib/vector-buffers` 54, `src/sources/kafka.rs` 13, file source 21. Now maintained largely by Datadog staff.
- **Protocol core:**
  - `lib/vector-buffers/src/variants/disk_v2/`: code 4,030 (10 files): 63 async fn, 116 .await, 9 unsafe (mmap'd ledger),
    34 atomics, 5 Mutex. Split: ledger.rs 546 code (all 34 atomics: the ledger is an mmap'd struct that the reader and
    writer tasks share through `Arc<Ledger>`), reader.rs 783, writer.rs 1,288, checkpoint_recovery.rs 587 (new, see below).
  - Ack ordering: `lib/vector-buffers/src/topology/acks.rs`: 232 code, 0 async / 0 atomics (the
    `OrderedAcknowledgements` marker structure with gap markers). Together with `vector-common` finalization.rs + finalizer.rs: 697 code.
  - Kafka source `src/sources/kafka.rs`: 1,105 code; the offset logic is ~30 lines in a per-partition `tokio::select!` loop.
  - File source + checkpointer (`lib/file-source`, `lib/file-source-common`): 1,632 code, 26 async fn (the file server
    became async in #23612, 2025-09).
  - **Smallest sequential sub-core:** the record-ID / file-ID accounting: `acks.rs` (232) + the reader's
    `track_read` / `handle_pending_acknowledgements` (reader.rs:485-760) + `checkpoint_recovery.rs`'s classification and
    truncation decisions (pure functions over a file snapshot). About 1.2-1.5K code. The I/O is async but the decisions
    are sequential; the atomics sit in the ledger, which a ghost model can abstract as one shared record.
- **Bug history (core paths):** disk_v2 12m: 14 / 6 fix-like; 36m: 29 / 9. lib/vector-buffers 12m: 54 / 14; 36m: 179 / 20.
  Kafka source 12m 13 / 3; 36m 38 / 10. File source 12m 21 / 6; 36m 107 / 9.
  - #25845 (2026-07-27): disk_v2 startup mixed independently flushed ledger state and file state; after a crash the
    buffer-size counter could underflow and wrap (see the comment at ledger.rs:828-836), wedging the writer. Fix = new
    1,365-line checkpoint_recovery.rs, +3,634/-497 over 14 files. Type: safety (wrong recovery state) + liveness.
  - #25872 (2026-07-17): the writer woke readers before it published its progress to the shared ledger, so readers
    could read and ack bytes against stale writer state. Found by Antithesis assertions. Type: safety (accounting
    corruption) leading to stalls.
  - #25795 (2026-07-21): an over-limit record returned an unrecoverable error that tore down the whole topology. Found by
    Antithesis. Type: crash. Its fix introduced the next bug:
  - #26198 (open, 2026-08-25): since #25795, an oversized `EventArray` (one record, many individually valid events) is
    dropped *and acknowledged* as a whole. Permanent data loss caused by an internal batching boundary. Type: safety. No fix merged.
  - #25639 (open PR by blt, 2026-06-16): extends the proptest model with `Crash` / `Writeback` (ALICE-style) and
    states that "disk buffers v2 are not crash safe". Minimal failing sequence: `[WriteRecord, Crash, FlushWrites]`.
    Acks reach the source before the data is durable (the docs say: fsync on a 500 ms interval). Type: safety (lost data
    that was already acknowledged). This is a design gap, acknowledged by maintainers, not yet fixed.
  - #25440 (open, 2026-05-15): `get_offset_reader_file_id` computes `current.wrapping_add(offset) % MAX_FILE_ID` with
    `MAX_FILE_ID = u16::MAX`. For current = 65534 and offset = 2 it returns 0 instead of 1, so the reader's file ID comes
    out wrong near rollover. A user confirms the fix PR #25539 resolves their issue; the PR is still open. Type: safety.
    The test build sets `MAX_FILE_ID = 6` (common.rs:47-48), and in that range the wrap never happens, so the proptest
    model cannot hit this bug.
  - #19599 (open since 2024-01): `record.encode` consumes the record, which drops its finalizers. The source is acked
    even if the disk write then fails. Re-reproduced on 0.54.0 by a third party. Type: safety (premature ack).
  - #24215 / #24543 (open, 2025-11 / 2026-01): the Kafka source calls `store_offset(entry.offset)` for each *delivered*
    entry independently (kafka.rs:639-644). When message N is rejected and N+1 is delivered, the committed offset skips
    N. That violates at-least-once ("committed offset = high watermark of contiguous deliveries"). Two fix PRs (#24566,
    #25130 "track contiguous offsets") are open and unmerged. Neither issue has a maintainer reply. Type: safety.
  - Older: #23617 (2025-09) panic on corrupted file (crash); #17099 (2023-04) partial writes in reader seek during init;
    #13356 overrunning max buffer size. Open: #25642 / #25691 (2026-06) restart fails with "failed to seek ... InvalidProtobufPayload"
    after a crash (crash-loop, so availability, and the proposed fix skips the file, which loses data); #23068
    corruption under multi-stage buffers.
- **Recent large changes:** #25845 recovery rewrite (2026-07, +3.6K/-0.5K); #25824 removed record-ID wraparound support
  (2026-07, -290); #25562 Antithesis harness + antithesis_sdk assertions inside ledger/reader/writer (2026-06, +1.5K);
  #23612 file server made async (2025-09). Most of this comes from a June-August 2026 Datadog push on disk_v2 (graphcareful, blt).
- **External evidence:** Antithesis in use since 2026-06 (#25562, scenario `vector_to_vector_e2e_disk`, conservation
  and liveness assertions). It found #25795 and #25872 and drove #25639. proptest model in `disk_v2/tests/model/`
  (actions: WriteRecord / FlushWrites / ReadRecord / AcknowledgeRead; **no crash action at HEAD**). An open issue
  asks for buffer fuzzing (#16754). Searched: web (vector.dev buffering-model docs, Antithesis); no Jepsen
  report or CVE for the buffer found. No public code-level proof found.
- **Fit (selection.md §1-§2):** mixed. The reader and writer are separate async tasks that share an mmap'd ledger
  through atomics: shared memory, which we cannot handle. But the *decisions* (record-ID ranges, gap markers, file-ID ring
  arithmetic, checkpoint classification and truncation, ack ordering) are sequential and port cleanly if the ledger is
  modelled as one atomic record. Spec: an abstract FIFO queue with an ack prefix and a durable prefix. Safety theorem:
  after any crash and recovery, the recovered unread window equals (durable writes) minus (acked prefix); no record
  acked to the source is lost; record IDs are strictly monotone. That theorem is currently *false*
  (#25639), so a proof would need to assume fsync-before-ack or prove a weaker "durable prefix" property. The Kafka
  offset rule is tiny but crisp. Size of the sub-core: about 1.5K, under raft-rs.
- **Leads:**
  - **lead**: ledger.rs:194-195 (`get_offset_reader_file_id`, #25440) is still unfixed at HEAD. Its callers
    (ledger.rs:369 `get_current_reader_file_id`, used by reader.rs:886 seek and by the cleanup checkpoint at ledger.rs:425) mean a
    wrong file ID could make the reader seek or clean up the wrong data file after 65K file rotations.
  - **lead**: checkpoint_recovery.rs (new, 587 code, 2 months old): the wrapped-window distance at :362 and
    `data_file_id_in_range` (common.rs:51-57) are the same ring arithmetic as #25440. The new file has unit tests only with
    `MAX_FILE_ID = 6`.
  - **lead**: reader.rs:540 `panic!("record ID monotonicity violation detected")` is reachable if recovery hands
    the reader a record whose ID does not advance. The code comment says this "can wedge it in a restart loop". It is a
    crash sibling of the #25845 recovery fixes.
  - **lead**: ledger.rs:843-849 `spawn_finalizer` ignores `BatchStatus` (`_status`): errored or rejected deliveries delete
    data from the buffer. That is probably by design (the event's own finalizers carry the status back), but it should be
    checked against the e2e-ack spec.
  - kafka.rs:639-644 (#24215): reproduced by reporters, not by us.
- **Scores (1-5):** H 4 (repeated recovery, accounting and premature-ack bugs; several open safety issues) / C 5
  (recovery rewrite, ID-wraparound removal and Antithesis assertions, all in summer 2026) / X 4 (54 buffer commits in 12
  months, concentrated in disk_v2) / Fit 3 (sequential decision core inside a shared-mmap, two-task design).
  Bug potential: high. disk_v2 was rewritten two months ago, Antithesis is still finding bugs in it, and two open
  data-loss issues (#26198, #25440) plus a Kafka offset gap (#24215) are unfixed.

### 4.8 s2-streamstore/s2 — s2-lite: open-source single-server durable stream store (S2 API) on SlateDB / object storage
- **Pinned:** 1bfecaf (2026-09-28), 753 stars, created 2025-11-07 (628 commits). The hosted s2.dev service is closed
  source; this repo holds s2-lite, the SDK, the CLI and `sim/`. Core `lite/src/backend` commits last 12 months: 82, of
  which 46 are fix-like (the repo is under a year old).
- **Protocol core:** `lite/src/backend/`: code 5,196 (30 files), 79 async fn, 184 .await, 14 Mutex, 1 atomic, 0 unsafe.
  **Smallest sequential sub-core:** the per-stream actor `streamer.rs` (1,032 code). One tokio task per stream with a
  message loop; `sequence_records` / `apply_command` / `handle_append` / `on_db_durable_seq_advanced` are synchronous
  (streamer.rs:328-460, 598-640). Plus the background trim / delete-on-empty tasks in `bgtasks/` (799 code, async over
  SlateDB transactions).
- **Bug history (core paths):** 82 / 46 fix-like (12m = 36m). Serious ones:
  - #757 (2026-09-18): cancelling an append after it reached memory could drop the streamer's last lease. A replacement
    streamer recovered the older durable tail and **reused the cancelled append's sequence number**. Type: safety.
  - #670 (2026-07-28): local object store had fsync off, so acknowledged appends were lost and a 484-byte WAL SST was
    zero-filled, giving a permanently unopenable volume. Type: safety (durability).
  - #198 → fix #209 (2026-02-13): off-by-one in `CommandState::is_applied_in` (`<=` instead of `<`), so the fencing token
    and trim point were persisted with the wrong batch. The reporter claims a fencing bypass under split brain (the claim
    is not confirmed; the off-by-one is). Type: safety (persisted fencing state).
  - #760 (2026-09-22, +772/-556): delete-then-recreate a stream; a delayed deletion, trim job or delete-on-empty deadline could
    modify the recreated stream, and an ensure-mode provision could be acknowledged and then erased. Type: safety.
  - #641 (2026-07-16): auto-create races made "already exists" outcomes visible before they were durable. Type: safety
    (non-durable read). Similar: #756 (2026-09-17) a delete retry returned success on a non-durable marker.
  - #759 (2026-09-18): config notifications applied out of order or lost, leaving stale retention. Type: safety (stale config).
  - Open: #784 (2026-09-25, introduced by #772) delete-on-empty can destroy a stream after a committed `min_age` increase
    (stale config race). Type: safety (data loss). Also #790 (S2S append auto-creates an empty stream on a malformed
    body). Many open "[Detail Bug]" issues are SDK or CLI issues.
- **Recent large changes:** whole repo is new (2025-11). #542 DST setup (2026-06, +7K); #618 SlateDB 0.14 (2026-07);
  #772 coalesced delete-on-empty scheduling (2026-09, +1.8K/-0.9K, which introduced #784).
- **External evidence:** turmoil-based DST for s2-lite (`sim/`, #542) and Antithesis for the hosted service
  ([s2.dev/blog/dst](https://s2.dev/blog/dst)). A Porcupine linearizability model in
  [s2-verification](https://github.com/s2-streamstore/s2-verification) with state `(tail, cumulative hash, fencing
  token)`. That is a ready-made abstract spec of the stream API: append with `match_seq_num`, fencing token CAS, reads. Many bugs
  are filed by the AI bug-finder "Detail" (detail.dev), so automated bug-hunting already sweeps this code.
  No public code-level proof found.
- **Fit (selection.md §1-§2):** better than the young-slot README judged, for the streamer alone. It is a per-stream
  actor, sequential, 0 unsafe, with durability arriving as messages. The safety spec is crisp and published: positions are
  contiguous; an ack only follows durability; no seq num is reused across streamer generations; the fencing token and
  match_seq_num are checked against the state that includes all earlier accepted appends; the trim point is monotone; deletion
  is terminal. The weak points remain. It is single-node (the "protocol" is local recovery from SlateDB), small impact
  (753 stars, real users unclear), and the deletion and delete-on-empty bugs live in SlateDB transactions across bgtasks, not in the streamer.
- **Leads:**
  - **lead**: streamer.rs:665-668: on a `db.write` error the streamer `break`s while `inflight_appends` (already in the
    memtable, not yet durable) may still become durable if the DB stays open. A replacement streamer starts from the
    durable tail (`DurabilityLevel::Remote`, store.rs:33), the same pattern as #757 (sequence-number reuse, and a
    pending Fence command persisting under the new streamer). This only matters if SlateDB can fail a write without closing.
  - **lead**: `handle_append` updates the in-memory fencing token and trim point (`apply_command`) at sequencing time,
    before durability. Later appends are admitted against a fence that may never become durable. Check this against the
    linearizability model's treatment of failed or indeterminate appends.
- **Scores (1-5):** H 4 (many safety fixes in under a year: seq reuse, lost acked appends, fencing persistence,
  delete/recreate races) / C 5 (the whole codebase is under a year old; big rewrites of deletion and DOE in Sept 2026) /
  X 5 (82 backend commits in 11 months, 56% fix-like) / Fit 3 (clean actor sub-core and a ready spec, but single-node,
  small impact, and many bugs lie outside the streamer).
  Bug potential: high per line of code. It is still being found buggy by DST and AI bug-finders, which also means
  competition for the same bugs.

### 4.9 TimelyDataflow/differential-dataflow — incremental computation library on Timely (arrangements, trace spines, join/reduce)
- **Pinned:** aa8745f (2026-07-29; repo pushed 2026-10-01), 3,016 stars, created 2015-05-05. 46 commits in the last 12 months on `src/trace` + `src/operators`.
- **Protocol core:** `differential-dataflow/src`, all of it: code=11,501 (async 0, unsafe 1, atomics 5, Mutex 0).
  - Trace: code=3,688 (unsafe 0). The spine (`spine_fueled.rs` + `description.rs`) is code=489.
  - `operators/arrange` (`agent.rs`: since/upper handling of shared traces): code=813.
  - `join.rs` + `reduce.rs` (frontier logic, `advance_upper`, interesting times): code=1,230.
  - Smallest sub-core with a crisp property: spine + agent + join's frontier bookkeeping, about 2.5K. The whole thing is single-threaded per worker.
- **Bug history (core paths):** trace + operators: 12m 46/4, 36m 70/6. Whole crate: 12m 57/6, 36m 84/8. The issue tracker has 139 real issues since 2015. Serious ones:
  - #801 → 59dfd3d (2026-07-15). `join_with_tactic` skipped arriving batches below `acknowledged`, but `advance_upper` could move `acknowledged` past in-flight batches whose region had consolidated to zero in the shared, compacted trace. Their cross-products were silently dropped. Under multi-worker contention this gave **wrong output** (about 10% of runs) or livelock (about 30%). **safety** (plus liveness).
  - #793 → reverted in #796 (2026-07-13). The extract-first seal folded the frontier before cross-chain consolidation, so the batcher held a capability that never discharges. **liveness**, caught pre-release.
  - #660 (2026-02-06). The chainless batcher computed lower bounds on pre-compaction updates. **liveness/perf** (frontier held low).
  - #834 (2026-08-15). The columnar `ValDistributor` emitted nothing when its output consolidated away, so the frontier froze. **liveness.**
  - #242 → #243 (2020-01). Compaction and timestamp-rewriting trace wrappers (AltNeu) reported frontiers too far forward. **safety (premature compaction ⇒ wrong results).**
  - #247 (2020-02, still open; 95798e6 "since of a merged batch is the join ...", #252). Wrong `since` of a merged batch. **safety.**
  - #172 (2019). `advance_by` to the empty frontier cleared the trace, so importers saw no data. **safety.**
  - #526 (2024-10). `count_total` panicked on an advanced trace. **crash.**
  - #306 (2021). `count.rs` reset its upper tracking each iteration. **correctness, effect unstated.**
  - **Open:** #247 and #271 (`TraceFrontier` wrapper does not update since metadata, 2020); #398 (holding a trace compacted to the empty frontier stalls compaction; liveness).
- **Recent large changes:** a sustained 2026 re-architecture.
  - `Chunk` abstraction for collections, batching and batches: #744 (2026-06-23).
  - Join and reduce rewritten as navigation-free drivers over pluggable tactics: #773 (2026-06-28), #789/#790.
  - Integer-proxy join/reduce: #781 (2026-07-10).
  - Columnar module and spilling batcher: #730 (2026-04), #741 (2026-05).
  - `Cursor`/`TraceReader` API rework: #771, #772, #726.
  - Timely 0.27/0.28 migration: #671 (124 files).
  - Several of these were co-authored with an LLM, and the #801 regression is from this period.
- **External evidence:**
  - **Prior formal work in-repo:** `formal/` (#776, #777, #779, #787; 2026-07, Lean 4 + Mathlib, by the author). It proves compositional adequacy of operators, coverage/interesting-time enumeration for `reduce`, soundness and canonicity of `Lattice::advance_by`, and end-to-end stream correctness of an *abstract model* of the incremental reduce under adversarial compaction (`Model.Run.stream_correct`). It is model-level only ("nothing in the Rust workspace depends on it, and no CI gates on it"); no public code-level proof found.
  - #780 added a model-derived `reference` reduce tactic as a differential oracle.
  - Materialize's Antithesis/nightly runs exercise DD indirectly.
  - No Jepsen, CVE or fuzzing program found.
- **Fit (selection.md §1-§2):** Better than §4.9's "no" suggests on the compaction and frontier axis.
  - The code is sequential with no async, the safety property is crisp ("for every t beyond since, the trace's accumulation equals the input's"; "each arriving batch is joined exactly once"), and the author has an abstract Lean model to refine against (the same situation as Timely + Isabelle).
  - Against it: the code is extremely generic (associated-type-heavy `Cursor`/`Layout`/`BatchContainer`/`Chunk` traits), which is costly for Verus. It is a library, not a protocol between nodes. The 2026 refactor makes it a moving target, and the bugs that matter come from interplay with Timely progress and shared traces across operators, i.e. composition.
- **Leads:**
  - **lead (sibling of #801):** `operators/reduce.rs:183`, `count.rs:134` and `threshold.rs:198` all call `advance_upper` on the shared trace to jump over regions the compacted trace shows as empty. 59dfd3d's own argument ("emptiness ... is a valid summary only for readers at or beyond the compaction frontier; iterative dataflows read finer times") applies to these operators when their input batches are still in flight. Only `join.rs` received the preload-boundary fix and the f8f1645 assertions.
  - **lead:** `operators/int_proxy/join.rs` (new in #781, 2026-07-10) has its own `prep`/`work` path. Check that it inherits the post-#801 guard rather than predating it.
  - **lead:** #247 and #271 (since metadata of merged batches and of `TraceFrontier`) remain open. A refinement proof of the spine's `Description` invariants would settle both.
- **Scores (1-5):**
  - H 3: few but real wrong-output bugs (2019-2020 compaction family, #801 in 2026).
  - C 5: core join/reduce/batcher rewritten in 2026.
  - X 4: about 46 core commits per year, concentrated in 2026.
  - Fit 2: sequential, but generics-heavy library code, the bugs arise in composition, and the author's own Lean work overlaps at the model level.
  - Bug potential: high right now because of the 2026 rewrite and #801's unpatched siblings, but the payoff is wrong-output bugs in a library, not a protocol.

### 4.10 temporalio/sdk-core (now temporalio/sdk-rust) — Rust core of the TypeScript/Python/.NET/Ruby Temporal SDKs: workflow replay state machines
- **Repository status:** `temporalio/sdk-core` redirects to **`temporalio/sdk-rust`** ("Temporal Rust & Core
  SDKs"); same repository renamed, not split. The clone's 994 commits are the full history (first commit
  2021-01-12; GitHub reports 994 commits on `main`; PRs are squash-merged). Paths moved twice:
  `src/machines` → `core/src/workflow/machines` → `core/src/worker/workflow/machines` →
  `crates/sdk-core/src/worker/workflow/machines` ("Reorganize Crates", #1034, 2025-10-21). Counts below
  include the old paths.
- **Pinned:** `d24904c` (2026-10-02), 528 stars, created 2021-01-12. 28 commits on the machines in 12 months.
- **Protocol core:** `crates/sdk-core/src/worker/workflow/machines` 7,111 code over 21 files (17 contain
  `fsm!` blocks); async fn 0, .await 0, tokio 0, unsafe 0, atomics 0; the 4 Mutex hits are all in
  `transition_coverage.rs` (test coverage helper). Whole `worker/workflow` dir 12,048 (async fn 13, Arc 28,
  atomics 8) — the driver/cache around the machines is async; the machines are not.
- **Bug history (core paths):** machines 12m 28 / 7 fix-like, 36m 93 / 27; `worker/workflow` 61/18, 157/50.
  - #1616 (merged 2026-09-30, +928/-36) — on replay, local-activity results delivered in separate
    activations were regrouped, so "a later recorded result can then reach the wrong activity handle";
    regression since Python SDK 1.32.0 (temporalio/sdk-python#1881) — **safety** (wrong result to the wrong
    call; histories recorded by one version fail to replay on the same version).
  - #1455 (2026-08-05) NDE when try-cancel children complete/fail after cancel; #1162 (2026-03-17) NDE on a
    valid child-cancel transition (closes sdk-core#906); #1225 (2026-04-21) NDE when several patches in one
    WFT exceed the 2,048-byte search-attribute limit — **safety-adjacent** (valid histories rejected:
    false nondeterminism, blocks the workflow).
  - #858 (2024-12-20) history out-of-order bug; #833 (2024-10-23) replay bug with empty WFT sequences and
    updates; #808 (2024-09-03) NDEs from LAs and immediate cancels resolving in different order on replay;
    #678 (2024-02) LA marker sent after workflow-complete command — **safety** (command order).
  - #1304 (2026-05-29) panic when an LA completes after eviction; #1158 (2026-03-17) panic if the workflow
    stream is still up during eviction — **crash**.
  - Open: #1231 (2026-04-23) `ScheduleNexusOperation` does not raise NDE on service/operation mismatch
    (missed detection — **safety**); #1146 (2026-03-10) potential NDE on empty WFT followed by a WFT with an
    inbound update; #1613 (2026-09-25) adding `Patched` to a running workflow causes NDE on the next update;
    #449 (2022) LA fixes to port from Java. Earlier known: #888, #110, #659 (selection.md §4.9).
- **Recent large changes:** LA resolution grouping recorded in markers (#1616, 2026-09-30); workflow
  versioning overrides (#1624, 2026-10-02); crate reorganisation (#1034, 2025-10-21); Antithesis
  instrumentation of the state machines (#1049, 2025-11-21, 19 files). Nexus machines
  (`nexus_operation_state_machine.rs`, `cancel_nexus_op_state_machine.rs`) and update machine are the
  newest machines (2024-25).
- **External evidence:** in-repo Antithesis assertions (`crates/sdk-core/src/antithesis.rs`, `dbg_panic`
  → `assert_always` in machines, #1049); `transition_coverage.rs` tracks fsm transition coverage in tests.
  No TLA+/formal model of the SDK replay protocol found (selection.md §4.9 found no usable spec source).
  No CVE/GHSA found for the core. No public code-level proof found.
- **Fit:** good code shape (sync fsm! machines, no shared state), 7.1K lines (above raft-rs's 6K). The spec
  would be ours: "a workflow's command sequence on replay matches the recorded history, and each
  recorded result is delivered to the call that produced it". #1616 is exactly the second clause. Two
  theorems as for Restate: replay of a matching program reproduces results; a mismatching program is
  detected (which #1231 and the lead below violate). Spec effort is the main cost: Temporal's history
  event semantics are large (16 machine kinds).
- **Leads:**
  - lead: `machines/signal_external_state_machine.rs:141-145` (`on_signal_external_workflow_execution_initiated`)
    accepts the history event without comparing signal name or target; `SharedState` holds only `seq`
    (line 55). Same for `machines/cancel_external_state_machine.rs:101-105`. This is the #1231 class (no NDE on
    a changed command); Go's SDK checks these fields (not re-verified here).
  - lead: the #1616 fix keeps old behaviour for markers "without this field", so histories recorded by
    the regressed versions (1.32-1.33) still replay through the old grouping path.
- **Scores (1-5):** H 4 — a steady stream of replay/NDE bugs, one wrong-result safety bug in the last week.
  C 3 — LA marker change and versioning overrides are recent but incremental; the 2025 reorg was a move.
  X 3 — 28 commits/12 months on the machines. Fit 4 — clean sync machines, but no spec source and 7.1K
  lines. **Bug potential:** high for a mature core; replay-equivalence bugs keep appearing, and missing
  mismatch checks (#1231 and siblings) are cheap targets for a "mismatch is detected" theorem.

### 4.11 nisshi-io/nisshi (formerly tansu-io/tansu) — stateless Kafka-compatible broker on pluggable CAS storage
- **Pinned:** `4f76946` (2026-10-02). 1,877 stars, created 2024-08-21; 515 commits in the last 12 months
  (whole repo). It was previously surveyed at `16d19ced` (2026-09-29) in
  `selection-evidence/young-2026-09-30/other/nisshi-group-coordinator.md`. That survey is not repeated here.
- **Protocol core:**
  - Group coordinator `nisshi-broker/src/coordinator`: 2,843 code, 38 async fn, 3 Mutex, 0 unsafe (the earlier
    survey had 2,822).
  - **Second sub-core: the transactions coordinator (Kafka EOS).** It is implemented **once per storage
    backend**, behind the `Storage` trait (`init_producer`, `txn_add_partitions`, `txn_add_offsets`,
    `txn_offset_commit`, `txn_end`, `maintain_transactions`, `aborted_transactions`). In
    `nisshi-storage-dynostore/src/dynostore.rs` (object store / in-memory), lines 2002–2645 are 554 code
    lines. Each state change is a **pure closure over `Meta`** (`producers`, `transactions: Txn{producer,
    epochs: BTreeMap<epoch, TxnDetail{state, produces, offsets}>}`), run by `OptiCon::with_mut`, an optimistic
    CAS on `meta.json`. The awaits sit between closures (marker writes, offset commit). Other implementations:
    `nisshi-storage-slatedb/src/storage.rs` (txn at 1883–2700, 2,790 physical total), and SQL in
    `nisshi-storage-sql/src/{pg,lite,limbo}.rs` (6,585 / 5,658 / 4,356 physical, txn spread through SQL files).
    Service layer: `nisshi-storage/src/service/{txn/*,init_producer_id,produce}.rs` (about 1,200 physical lines).
  - Idempotent producer: per-(producer, epoch) sequence map inside the same `Meta` closure in
    `dynostore.rs` `produce` (733–1014).
- **Bug history (core paths):** group coordinator 12m 18 / 8 fix-like, 36m 26 / 8. Txn/produce service
  files 12m 15 / 4. Storage backends (dynostore, slatedb, sql, plus old tansu-storage paths) 12m 84 / 22,
  36m 202 / 35. Serious bugs:
  - N1/N2 (2026-09-29, reproduced by us): a rejected OffsetCommit still writes the offset. **Unchanged at
    HEAD**: the only commit to `administrator.rs` since `16d19ced` is `2495c72` (session_timeout
    validation). The fence is now at `administrator.rs:1858`, `commit_offset` at `:1890`, and the `todo!()`
    lines at `:2572`/`:3163` (N4) are still there. Safety.
  - #742 (open, 2026-09-22, outside reporter with a test): an idempotent produce on dynostore is three separate
    object writes. The sequence is advanced first, so a failure or crash before the record write makes the retry
    answer `DuplicateSequenceNumber`. The Java client treats that as success, so an **acknowledged write is
    lost**. Safety. This is the same "side effect before commit" shape as N1.
  - `321a304` (2026-06-25): read_committed read up to the high watermark, not the LSO (pg/lite/limbo), so
    **uncommitted transactional data was delivered**. Safety.
  - `39c5d88` (2026-08-03): a sweep-triggered abort did not fence the producer epoch, so a zombie producer's
    data could be delivered as committed (pg only). Safety. `f32e524` (2026-08-03): EndTxn finalization guard
    (pg only). `9a14344`: AddPartitionsToTxn not idempotent (pg). `632789b`: InitProducerId panicked on
    request shapes other than (-1,-1) (pg only). Crash.
  - `23b19b5` (2026-09-28): DeleteGroups with an empty group id **wiped every group**. Safety. #757 / `139af87`
    (2026-09-25): SlateDB `update_group` without a version overwrote an existing group and dropped all
    members. Safety.
  - Open: #798 (2026-09-29): object-store ListOffsets(Latest) returns base offset + 1 of the newest batch,
    not the HW. A consumer seeking to the end skips or re-reads. Correctness.
- **Recent large changes:** rename tansu → nisshi (`7bbbb75`, 2026-06-27). Backends split into separate
  crates (`165458d`, 2026-08-26). Group-coordinator fencing and generation fixes (`5b8853d`, `50e5666`,
  2026-06). The pg transaction path was hardened in August 2026 (four commits above, about 2,600 lines changed
  in `pg.rs`). The object-store and SlateDB transaction paths did not receive the same changes.
- **External evidence:** `fuzz/` (request-decoding fuzzing, `fec48ea`). No turmoil/madsim/loom (earlier
  survey). Spec sources: Jack Vanlightly's Kafka TLA+ models,
  https://github.com/Vanlightly/kafka-tlaplus: `transactions/diary/01_InitPidRequest`,
  `02_AddPartitionsToTxn` (TLA+ and FizzBee), and `groupprotocol/consumer_group_protocol_kip_848*.tla`
  (KIP-848, the new group protocol, not the classic one nisshi implements). Also KIP-98 for EOS semantics.
  No public code-level proof found.
- **Fit:** good. In dynostore and SlateDB the transaction coordinator is a set of pure closures over one
  versioned record (CAS), which is the "sequential core plus host doing I/O" shape we want. The multi-step
  async glue between closures is exactly where the bugs are, and it becomes host outputs and steps in the
  model. Safety theorems: (1) after `InitProducerId` bumps the epoch, no request carrying an older epoch
  changes state (fencing). (2) A transaction's produced records and its TxnOffsetCommit offsets become visible
  to read_committed consumers atomically, and only on commit. (3) An acknowledged idempotent produce is
  stored exactly once. Size is about 550 code lines for one backend plus about 600 for the produce/sequence
  path. Together with the group coordinator (2,843) this gives about 4K, close to raft-rs. Caveat: there are
  five implementations; pick dynostore (pure closures, fewest fixes) as the subject.
- **Leads (all from reading at `4f76946`; none reproduced):**
  - **lead (safety, EOS):** `nisshi-storage/src/service/fetch.rs:220` always answers
    `aborted_transactions(Some([]))`, and every backend's `aborted_transactions` returns `vec![]`
    (`dynostore.rs:2691`, `slatedb/storage.rs:2718`, `pg.rs:4001`). Kafka read_committed clients drop aborted
    batches only when they appear in that list. Once the abort marker moves the LSO past them, **aborted
    records are delivered to read_committed consumers**. Integration tests (`tests/it/txn.rs:599`,
    `simple_txn_produce_abort`) check ListOffsets under read_committed, not fetched content. A test should
    confirm or refute this quickly.
  - **lead (safety, EOS):** `dynostore.rs` `txn_end` is four non-atomic steps: CAS to Prepare* (`:2467`),
    write markers (`:2522`), CAS to Committed that **clears `txn_detail.offsets`** (`:2637`), then
    `offset_commit` (`:2668`). A crash or error between the third and fourth steps commits the transaction but
    loses its consumer offsets for good: a retried EndTxn finds state Committed and nothing to replay. The
    consumer then re-processes input, so exactly-once becomes at-least-once. A crash between the first and
    second steps leaves Prepare* with no recovery: `maintain_transactions` is a no-op (`dynostore.rs:2687`,
    and the same in slatedb `:2714`), so the LSO is pinned. That second case is liveness.
  - **lead (unfixed sibling):** the pg-only fixes `39c5d88` (fence on sweep abort) and `632789b`
    (InitProducerId shapes) have no counterpart in dynostore. There, `init_producer` returns
    UnknownServerError for any (pid, epoch) other than (-1,-1), so KIP-360 recovery is broken, and there is no
    timeout sweep at all.
  - **lead (crash/fencing):** `dynostore.rs:2071` `let epoch = current_epoch + 1` on `i16`, with no check for
    exhaustion. It panics in debug and wraps negative in release; Kafka bumps the producer id instead. The same
    pattern is in `slatedb/storage.rs:1998`. Also `todo!()` at `dynostore.rs:2098` (Txn with no epochs),
    `:2349` (AddPartitionsToTxn v4+, reachable from any v4+ client request), `:639`, and `:1733`.
  - **lead:** `txn_add_offsets` (`dynostore.rs:2188`) returns `None` without checking the transaction, producer
    or epoch, so a fenced producer gets success. Low impact by itself, because `txn_offset_commit` does check
    the epoch.
- **Scores:** H 4 (several confirmed safety bugs in 2026: N1/N2, #742, read_committed past LSO,
  DeleteGroups wipe, SlateDB group overwrite). C 3 (rename, backend split, pg transaction hardening). X 3
  (moderate churn, concentrated in pg). Fit 4 (pure CAS closures, ~4K with the group coordinator, Kafka
  semantics plus existing TLA+ for the transaction protocol). **Bug potential:** high relative to size. The
  pattern "fixed on pg, not on the object store" leaves concrete unfixed siblings, and the EOS leads above
  are cheap to confirm.

### 4.12 quickwit-oss/quickwit — cloud-native log search engine; ingest v2 (WAL-backed shards), control plane, metastore with checkpoint-delta exactly-once publish
- **Pinned:** d18e34ee (2026-10-02), 11.7K stars, created 2021-04. Acquired by Datadog (2025-01); relicensed to Apache 2.0
  (#5645, 2025-01). Development continues and accelerated in 2026 (35-59 commits/month Jan-Sep 2026). Committer emails
  since 2025-10: 204 datadoghq.com, 68 quickwit.io, plus users (Sekoia, Celonis). Core commits last 12 months: ingest_v2 40,
  control plane 40, metastore 29.
- **Protocol core:**
  - `quickwit-ingest/src/ingest_v2/`: code 4,977 (20 files), 70 async fn, 136 .await, 26 Mutex/RwLock, 0 atomics, 0 unsafe.
    The ingester state is `Arc<Mutex<Inner>>` + `Arc<RwLock<mrecordlog>>`, used by many tasks.
  - Control plane (`control_plane.rs`, `ingest/ingest_controller.rs`, `scaling_arbiter.rs`, `model/`): 3,027 code, 35 async fn.
    It is an actor (quickwit-actors), so it is single-threaded per actor.
  - Metastore: `checkpoint.rs` 377 code (0 async); file-backed index 965 code (`file_backed_index/{mod,shards}.rs`,
    0 async); postgres metastore.rs 1,815 code + SQL (`queries/shards/acquire.sql`, …).
  - **Smallest sequential sub-core:** `ingest_v2/models.rs` (shard state) + `control-plane/model/shard_table.rs` +
    `file_backed_index/shards.rs` (open/acquire/delete/prune/try_apply_delta) + `checkpoint.rs`: **1,366 code, 0 async
    fn, 0 atomics, 0 Mutex**. This is the place where exactly-once is decided: the checkpoint delta must chain from the stored
    position, and a stale publish token is rejected.
- **Bug history (core paths):** ingest_v2 12m: 40 / 6 fix-like; 36m: 194 / 36. Control plane 12m: 40 / 10; 36m: 192 / 42.
  Metastore 12m: 29 / 5; 36m: 97 / 15. Most recent bugs are ownership, routing and liveness bugs rather than
  exactly-once violations:
  - #6520 (2026-07-30): two indexers holding different indexing plans each believed they owned a shard and kept
    re-acquiring it. Fix: indexing-plan ULIDs become monotone **publish tokens** (fencing) in both metastores
    (+1,215/-374, 45 files). Type: safety-adjacent (fencing; exactly-once was still guarded by checkpoint compatibility).
  - #6509 (2026-06-18): a retiring indexer was excluded from the plan broadcast, so several indexers crash-looped on one
    shard. Type: crash/liveness (the PR says no data loss).
  - #6518 (2026-06-22): `is_indexed` was wrong for empty shards after #6504, so the control plane re-applied plans in a
    loop. Type: wrong state predicate (liveness).
  - #6217 (2026-03-25): routing entries were not cleared on index reincarnation (same id, new uid), so the index became
    unavailable. The sibling issue #6324 (2026-04, open) says the routing table keeps stale entries. Type: liveness.
  - #6078 (2026-01-08): infinite loop / OOM when rebalancing shards away from unavailable ingesters. Type: liveness/crash.
  - #5029 (2024-05): control plane and metastore became inconsistent on shard init (no error handling for the
    metastore write). Type: safety (divergent state).
  - #2893 (2023-02): duplicated documents with two Pulsar indexers (overlapping checkpoints). Type: safety (exactly-once).
  - Open correctness issues: #6762 (2026-09) control-plane panic from a race between shard-load reports and index
    deletion (`.expect("index should exist")`; crash); #6607 (2026-07, third-party audit) the GCP Pub/Sub source acks a message
    before its checkpoint delta is recorded, so a timeout drops it (safety, no maintainer reply); #6842 / #6846
    (2026-09) `commit=wait_for` hangs (liveness); #6531 / #6480 persistent "no open shard" after restarts (liveness);
    #6598 WAL truncation blocks persist (liveness); #5431 "precondition failed for splits" (a split is Staged when it
    should be Published; unresolved).
- **Recent large changes:** #6688 (2026-08-18) **removed ingest v2 replication entirely** (+1,114/-5,294, 49 files;
  the PR says "Nobody uses it. We certainly don't."). #6520 publish-token fencing (2026-07). #6461 opt-in compactor
  service (2026-07, +5.9K, 81 files). #6185 rebalance shards on ingester status change (2026-03, +2.3K).
- **External evidence:** proptest is used in control-plane scheduling; no DST, Antithesis or Jepsen work found in the
  repo (no `turmoil` / `madsim` / `antithesis` paths). A wave of audit-style "[bug] ingest v2: …" issues from one
  third-party account (2026-07 to 2026-09) is visible. Searched: repo tree, issue labels `bug`, one search query on
  "checkpoint", web search on the Datadog acquisition. No public code-level proof found.
- **Fit (selection.md §1-§2):** the ingester and router are async and lock-heavy (poor fit). The metastore and
  shard-table sub-core is sequential, has no unsafe or atomics, and is small (1.4K). Spec: per-shard log positions
  (persisted ≥ published ≥ truncated), checkpoint deltas that must chain (`from == current`), monotone publish tokens. Safety
  theorem: every doc persisted on a shard is published in exactly one split (no gap, no duplicate), and the WAL is never
  truncated beyond the published position. Two issues for the paper: the postgres path implements the same rules in SQL
  (acquire.sql), outside Verus; and with replication removed, the interesting distributed part (leader/follower positions) is gone.
- **Leads:**
  - **lead**: `state.rs:245-251` opens the WAL with `PersistPolicy::OnDelay { 5 s, PersistAction::Flush }` and a
    "TODO maybe we want to fsync too?". Persist succeeds before the data is durable. With replication removed (#6688),
    a host crash can lose docs already acknowledged to the client. This is a design choice, not a code bug.
  - **lead**: `file_backed_index/shards.rs:58-69` `can_acquire_shard` and `postgres/queries/shards/acquire.sql`: a
    legacy (`/`-containing) presented token **always wins** and equal ULIDs both win. During a rolling upgrade an old
    indexer can still steal a shard from a fenced one. Two implementations of the same rule (Rust and SQL) must agree,
    a classic spot for divergence.
  - **lead**: `state.rs:276-310` recovers every WAL queue as Closed, with `truncation = start-1` and `replication = end`.
    That changed recently (the comment says empty shards used to be deleted and diverged from the control plane). The
    shard-table / metastore agreement after an ingester restart is where #6531 / #6480 / #6324 cluster.
  - #6607 (Pub/Sub ack before checkpoint) was reported with a concrete interleaving but is not maintainer-confirmed.
- **Scores (1-5):** H 3 (many ownership/routing/state bugs, few confirmed exactly-once violations recently) / C 4
  (replication removed, fencing tokens added, compactor, all in 2026) / X 4 (≈110 core commits in 12 months) / Fit 2
  (the sequential sub-core fits, but the bugs live in async router/ingester/control-plane interplay).
  Bug potential: medium-high. The code changes a lot and fresh audit issues keep arriving, but most are liveness, so the
  safety bugs our method can find are thin.

### 4.13 ArroyoSystems/arroyo — SQL stream processor (Flink-like, barrier-aligned checkpoints, two-phase-commit sinks), acquired by Cloudflare
- **Pinned:** 1546c10e (2026-10-01), 5.0K stars, created 2023-03-31, 152 commits repo-wide in the last 12 months
  (Micah Wylde 82, Bruno Roy 43). Core commits in the last 12 months: `arroyo-controller` 48,
  `arroyo-worker/src/job_controller` 20, `arroyo-state-protocol` 8 (the crate was created 2026-05-05). Cloudflare
  acquired Arroyo in April 2025 (Cloudflare blog "Cloudflare acquires Arroyo"). The engine stayed open source and
  development continues in this repo under the same lead. The last release is v0.15.0 (2025-11-30), so the new
  leader-mode protocol is **unreleased**.
- **Protocol core:**
  - `crates/arroyo-worker/src/job_controller/` (the worker-hosted "leader" job controller): code=2,610, async fn
    28, .await 67, Mutex 9. Its `checkpoint_state.rs` + `committing_state.rs` are code=511 with no async.
  - **`crates/arroyo-state-protocol/`**: code=1,670, async fn 30, .await 53, **0 Mutex, 0 Arc, 0 atomics,
    0 unsafe, 0 unwrap**. Its header says "Pure types and decision logic for Arroyo's object-store checkpoint
    protocol. Object-store I/O is kept at the edge". It contains pure functions `derive_checkpoint_state` and
    `resolve_candidate` (state.rs + resolve.rs, about 200 lines), async workflows over a `ProtocolStore` trait with
    conditional create (`workflow.rs`, 926 physical), and GC (`gc.rs`, 253 physical).
  - `arroyo-controller/src/states/` (job lifecycle state machine): code=2,344, async. `arroyo-state`: code=3,161.
    `arroyo-operator` (barrier alignment): code=2,718, atomics 9, unsafe 3.
  - **Smallest sequential sub-core:** `arroyo-state-protocol` (about 1.7K). It is already written as a sans-IO
    state machine over one trait, close to the raft-rs shape.
- **Bug history (core paths):** `arroyo-controller`: 12m 48/1, 36m 109/9. `job_controller`: 12m 20/2.
  `arroyo-state`: 12m 17/1, 36m 61/7. `state-protocol`: 8/1. `arroyo-operator`: 12m 18/2, 36m 67/9. Few historical
  bugs, but the new protocol already has some:
  - #1124 (2026-08-07): in leader mode, a stop-with-checkpoint could skip the final checkpoint's metadata. Recovery
    then **rolled back to the previous checkpoint although the final checkpoint had committed** to the sinks. The PR
    also added output-correctness integration tests. **safety** (duplicate or re-committed output)
  - #894 (2025-05-30): filesystem sink multipart APIs used the wrong path components, breaking **commit restoration**
    after recovery. **safety** (2PC sink)
  - #1150 (2026-09-14): async UDF calls restored after recovery were replayed with the wrong argument. **safety**
    (wrong output after recovery), operator code.
  - #1086 (2026-06-18): checkpoint cleaning failures starved checkpointing. **liveness**
  - #731 (2024-09-02) and #688/#689 (2024-07): state cleanup with a non-root checkpoint location. **safety/liveness**
    (GC paths). #444 (2023-12): a panic in the state backend stalls checkpointing. **crash/liveness**
  - Open: no open correctness issue on checkpointing. The bug-labelled tracker is small (about 35 issues, mostly
    SQL planner).
- **Recent large changes:** #1035 (2026-04-01, 29 files +3,863/-1,274) "worker job controller mode". #1051
  (2026-05-05, 50 files +5,172/-624) "Implement new checkpoint protocol" (object-store metadata with generations,
  epoch records and commit markers; the author calls it "a large PR with a high degree of complexity"). #1076
  (2026-06-03) leader-mode GC by walking parent refs. #1124 (2026-08-07) adds a checkpoint_stopping state. #1146
  (2026-09-09, +208/-2,485) **removes the old controller-mode job controller**, so leader mode is now the only control
  plane. #1035 explicitly listed "Fencing at commit for split-brain" as not yet implemented.
- **External evidence:** the protocol design doc is a Google Doc linked from #1051 (not public-indexed). Searched
  for Jepsen, TLA+, DST and Antithesis with Arroyo: nothing found. Testing consists of unit tests over an in-memory
  `MemoryProtocolStore` (lib.rs test module) and integration tests. No public code-level proof found.
- **Fit (selection.md §1-§2):** for this crate it is the best fit in the group. The decision logic is pure, and the
  workflows are short sequences of object-store operations (read, put, create-if-not-exists, delete) behind one
  trait, which is easy to model as atomic steps of an actor. Spec: an object-store checkpoint-commit protocol with
  generation fencing; it is abstract and small enough to model-check and prove ourselves. Safety theorems: (1) at
  most one canonical checkpoint per epoch; (2) external (2PC) commit is sent only for a canonical checkpoint and at
  most once per epoch, across leaders and generations; (3) recovery restores only a Ready canonical checkpoint whose
  parent chain is canonical and Ready; (4) GC never deletes a checkpoint reachable from any live generation's
  recovery path. Size (about 1.7K, plus about 500 lines of job-controller glue) is below raft-rs. Weak points: the
  bug history is short, and evaluation in a real system depends on Cloudflare Pipelines, which runs Arroyo
  internally.
- **Leads:**
  - **lead** `crates/arroyo-state-protocol/src/gc.rs:56`: GC deletes the global, not generation-scoped, epoch record
    `epochs/epoch-N.record` of every old checkpoint. Epoch-record existence is the only arbiter of epoch ownership
    (`claim_epoch_record`, `workflow.rs:829-860`, create-if-not-exists). The current-generation fence in
    `publish_checkpoint` is a read at `workflow.rs:541-549` that is not atomic with the claim at `:579`. A stale
    leader that passes the fence check and then pauses could, after the new leader's GC
    (`job_controller/controller.rs:833-856`, spawned as a tokio task) deletes that epoch's record, successfully claim
    an old epoch and get a `CommitPermit`. The result would be a duplicate external commit (exactly-once violation)
    in the split-brain case that #1035 listed as unfenced. The same applies to the `ClaimUnclaimed` recovery claim at
    `workflow.rs:729`. **Reproduced at the protocol-API level for the publish path: §5.1** (the `ClaimUnclaimed` path was not run).
  - **lead** `workflow.rs:233-253` (`initialize_generation`): the "current generation must be monotonic" check is a
    read followed by an unconditional `put_json`. Two controllers with generations g2 < g3 can interleave and leave
    `current-generation.json` at g2 (the code's own TODO mentions "a confused controller").
  - **lead** `gc.rs:44-57` deletes data files, markers and epoch records before manifests. A recovery that runs
    concurrently and reads a manifest whose epoch record is already gone classifies it as `Unclaimed`, and the current
    generation may then re-claim it (`resolve.rs`, `ClaimUnclaimed`).
- **Scores:** H 2 (few historical correctness bugs; #1124 and #894 are real safety bugs). C 5 (the whole control plane
  and checkpoint protocol replaced in April-September 2026 and not yet released). X 3 (moderate absolute churn,
  concentrated in the new code). Fit 5 (sans-IO decision logic over one store trait, about 1.7K). **Bug potential:**
  moderate-to-high and front-loaded. The new protocol's fencing and GC under contested leadership are unproven and
  partly admitted to be unfinished, but the project has little bug history to point to.

### 4.14 obeli-sk/obelisk — single-binary durable workflow engine for WASM components (event history + SQLite/Postgres)
- **Pinned:** `e5f53082` (2026-10-04), 759 stars, created 2024-04-25 (first commit 2023-11-17), v0.42.0.
  515 commits on `crates/wasm-workers/src/workflow` in 12 months.
- **Protocol core:** `crates/wasm-workers/src/workflow` 14,060 code (async fn 131, .await 262, atomics 9,
  unsafe 5); `event_history.rs` (replay of a workflow against its stored history) 3,535 (async fn 28, .await
  51, atomics 9, expect 24, panic 15); `crates/db-sqlite/src` 6,705 (async fn 84, atomics 22, Mutex 6);
  `crates/db-common/src` 1,000 (sync); `crates/executor/src` 1,591 (tokio 29, Arc 26);
  `crates/concepts/src/storage.rs` 3,207 (the storage trait + event types).
- **Bug history (core paths):** workflow 12m 515 / 98 fix-like, 36m 793 / 174; db-sqlite 313/56, 584/145;
  executor 139/16, 386/66. All found by the author; the GitHub tracker has no issues at all.
  - `7a49db7e` (2026-04-17) replay of unfinished executions pushed events past the end of history and
    tried to insert new events — **crash/safety** (replay leaves replay mode early).
  - `062874e2` (2026-09-01) cancel requests to child workflows not appended during replay (only on one
    DB-connection path) — **safety** (lost cancellation).
  - `173031d8` (2026-09-30) response wakeups lost during lock-extension (`close_to_expired`) — **liveness**.
  - `48054abc` (2026-01-21) unflushed cache: a submitted-but-not-awaited activity not found when cancelling
    — **safety-adjacent** (extra execution).
  - `bfcec560` (2026-02-03) paused execution receiving a response did not return to pending —
    **liveness**; `0e49db52` (2026-10-01) replay version mismatch panicked — **crash**.
- **Recent large changes:** Postgres backend (`crates/db-postgres`, 2025-12-25); JS workflow runtime
  (`crates/workflow-js-runtime`, 2026-02-17); `replay_advance.rs` (2026-05-09); deadline tracker rewrite
  (`173031d8`).
- **External evidence:** none found (no fuzz/DST/formal tooling in the tree; no issues, CVEs or
  postmortems). Single maintainer (`tomasol`, 6,402 commits; next contributors are bots); release assets
  ~30-50 downloads each.
- **Fit:** async throughout; the replay logic interleaves with a DB cache and lock extension. Sizes
  are moderate but the impact criterion fails (no visible users).
- **Leads:** none worth recording; TODOs in `event_history.rs` are performance notes.
- **Scores (1-5):** H 3 — real replay/cancel fixes, but all self-found and unconfirmed by users. C 3 —
  new DB backend and JS runtime in the last 12 months. X 5 — very high commit rate. Fit 2.
  **Bug potential:** moderate-high per line, low value: no users to make a finding matter.

### 4.15 restatedev/sdk-shared-core — the SDK-side journal/replay VM shared by five Restate SDKs (bug-potential addendum to selection.md §4.4)
- **Pinned:** `511152be` (2026-09-21) — still HEAD on 2026-10-05 (GitHub commits API since 2026-09-20 returns
  only this commit). 7 stars, created 2024-07-15. 19 commits on `src/vm` in the last 12 months.
- **Protocol core:** `src/vm` 3,755 code, no async/unsafe/atomics/Mutex (selection.md §4.4; not re-measured).
- **Bug history (core paths):** `src/vm` 12m 19 / 6 fix-like, 36m 57 / 14. No new correctness fix after the pin.
  Serious ones (beyond §4.4's #95 and #57): #92 (2026-07-10) `sys_send` / `sys_sleep` and retry policy
  panicked on out-of-bounds durations — **crash**; #84 (2026-06-03) `sys_run` did not tell the SDK whether
  the run was replayed (SDKs needed it to decide whether to keep the closure) — interface fix, possible
  **safety** (re-execution) for SDKs relying on the old shape; #85/#86 (2026-06-08) mismatch *diagnostics*
  (`CommandMessageHeaderDiff`) compared the wrong fields — error-message quality, not detection;
  `747cd01` (2024-07) VM hang when input closes during replay — **liveness**.
  Open: #64 / PR #65 (2026-02-18) protocol V7 streaming eager state — new state-transfer path, not merged.
- **Recent large changes:** "AwaitingOnMessage + Future" (#71, merged 2026-04-30, 25 files +2,590/-513) —
  replaces flat handle lists with an `UnresolvedFuture` tree and introduces protocol V7 handling;
  `ProposeRunCompletionAck` (#79, 2026-05-19); pause-or-fail on nondeterminism (#89, 2026-06-16); protocol
  v6 (#49, 2025-09-05), v5 (#35, 2025-03-06), v4 immutable journal (#26, 2025-01-31). #95's bug sat in
  `src/vm/async_results_state.rs`, i.e. inside the post-#71 future machinery.
- **External evidence:** none beyond §4.4 (no fuzz/DST/model-checking found in the repo tree; Restate's
  Jepsen suite drives SDK services but targets the server).
- **Fit:** unchanged from §4.4 (5): sans-IO, synchronous, normative protocol document as spec.
- **Leads:** lead: the `UnresolvedFuture` combinators from #71 (`FirstCompleted` / `AllCompleted` trees) are
  five months old and already produced #95; cancellation of a sub-tree after partial resolution is the
  natural sibling to test. Not checked further.
- **Scores (1-5):** H 3 — two real replay/cancellation fixes in 2026 plus crash fixes, in a small core.
  C 4 — the future-tree rewrite and V7 work landed in 2026. X 2 — 19 commits/12 months. Fit 5.
  **Bug potential:** moderate; small and quiet, but its newest code (#71) is where the last real bug was.

### 4.16 hydro-project/hydro — Berkeley's distributed-programming stack (DFIR dataflow runtime, Hydro/hydro_lang staged DSL, hydro_deploy), with Paxos/Raft/2PC examples in `hydro_test`
- **Pinned:** aca1170a3 (2026-09-30), 1,364 stars, created 2021-08-25. 347 commits in 12 months on `hydro_lang/src`.
- **Protocol core:** No production protocol. The shipped protocols are research examples written in the staged DSL (`q!` closures compiled to DFIR). `hydro_test/src/cluster/paxos.rs` + `raft.rs` (Raft added 2026-07-30, #3082): code=1,485 (async 0, unsafe 0). The DFIR scheduler is `dfir_rs/src/scheduled` code=562 (atomics 12, tokio 3; all of `dfir_rs/src` code=1,619). The `sim` deterministic simulator (`hydro_lang/src/sim`, code=12,983, unsafe 24) is new since 2025-10-03 (#2158).
- **Bug history (core paths):** `hydro_test/src/cluster`: 12m 156/29, 36m 248/46. `hydro_lang/src`: 12m 347/104. `dfir_rs/src`: 12m 45/14. Most fixes are compiler/DSL issues: codegen nondeterminism #2511/#2929, boundedness typing #3100, watermark operator #2632 (deleted items equal to the watermark: wrong output). Protocol bugs in the example Paxos:
  - #1615 (2025-01-09). Proposers filled holes before the latest checkpoint with no-ops after a p1b quorum (acceptors had truncated those slots). **safety** (example code).
  - #1488 (2024-10-31). Proposer/acceptor state not maintained atomically. **safety** (example).
  - #1701 (2025-02). kv_replica bug fix. **unclear.**
- **Recent large changes:**
  - The `sim` simulator and scripted sim hooks: #2158, 2025-10 → #3141/#3151/#3201, 2026-09.
  - DFIR `loop {` syntax conversion: #3070 (2026-09).
  - Raft example: #3082 (2026-07).
  - Verus-checked commutativity proofs for DSL closures: #3198 (2026-09-17), with the new crate `hydro_verus_tests`.
- **External evidence:** The project does its own verification-adjacent work: the Hydroflow OOPSLA 2023 paper; the lattice/CALM-based type system; the `sim` exhaustive/fuzzing simulator (docs `docs/docs/hydro/reference/simulation/`); a Maelstrom feature (#3194); and now **Verus** obligations generated from closure bodies (#3198). Those obligations cover algebraic properties of closures, not protocol safety. No public code-level protocol proof found.
- **Fit (selection.md §1-§2):** Poor. The "protocols" are a few hundred lines of staged DSL whose semantics live in the hydro_lang compiler, so porting would mean verifying a compiler output or the DSL itself. There is no production deployment for an evaluation. Hydro's own Verus use and its simulator overlap with the verification story.
- **Leads:** none at protocol level worth pursuing. Watermark and keyed-singleton semantics in hydro_lang (#2632, #3187) show that the DSL's operator semantics still change.
- **Scores (1-5):**
  - H 2: a handful of example-Paxos safety fixes; the rest are compiler bugs.
  - C 4: simulator, loop syntax, Raft and Verus integration all within the last year.
  - X 5: very high churn.
  - Fit 1: DSL and compiler, not a sequential protocol core; overlaps with the group's own verification work.
  - Bug potential: high churn but low protocol bug yield for our method.

### 4.17 pathwaycom/pathway — Python-fronted streaming ETL/RAG framework on a Rust engine over vendored timely/differential forks, with persistence-based recovery
- **Pinned:** 5585bc8 (2026-10-04), 62.2K stars, created 2022-11-27. About 400 commits in the last 12 months (340 by
  the "Pathway-Dev" mirror bot, 255 by Sergey Kulik). The public repo is a GitOrigin mirror and commit bodies are
  empty. Core commits in the last 12 months: `src/persistence` 14, `src/engine/dataflow.rs` 24,
  `src/engine/dataflow/persist.rs` 4, `src/connectors` 112, `external/timely-dataflow` 2.
- **Protocol core:**
  - `src/persistence/`: 13 files, code=3,452, async fn 1, Mutex 20, Arc 8, atomics 0, unsafe 0. Without
    backends: code=2,951.
  - Commit/threshold logic: `tracker.rs` + `state.rs` + `frontier.rs`, code=612. Per-worker
    `WorkerPersistentStorage`, behind `Arc<Mutex<..>>` because operators share it. Each worker commits its own
    finalized time; recovery takes the minimum over workers of the latest version that has metadata for every worker.
  - `input_snapshot.rs` 339, `operator_snapshot.rs` 459, `src/engine/dataflow/persist.rs` 873.
  - `src/engine/dataflow.rs`: code=6,907, Arc 152.
  - **Smallest sequential sub-core:** `state.rs` + `tracker.rs` (about 600 lines). It covers per-worker metadata
    versions, the threshold computation, commit-after-upload ordering and deferred source acks.
- **Bug history (core paths):** `src/persistence`: 12m 14/3, 36m 49/4. `dataflow.rs`: 12m 24/4, 36m 105/17.
  `src/connectors`: 12m 112/11, 36m 242/17. The public tracker is thin (18 issues mention persistence); the evidence
  is in CHANGELOG.md:
  - 23e64ad (2026-07-07): "fix iterate losing last-timestamp data on checkpoint commit race". The CHANGELOG says
    `pw.iterate`'s snapshot was written on a branch that no output depends on, so **a checkpoint could commit before
    those writes finished**; after restart the rows were neither replayed nor in the snapshot. The fix touched
    11 files (+1,166/-310). **safety** (data loss)
  - 8011437 (2026-07-24): "fix wordcount hangs and the s3 snapshot corruption behind them" (`backends/s3.rs`,
    `operator_snapshot.rs`). **safety** (snapshot corruption)
  - 2ef275f (2026-08-11): persistence for non-replayable sources (MQTT, NATS) "prefer duplication over data loss",
    which adds a two-phase source ack after a durable checkpoint. The CHANGELOG says MQTT with persistence "silently
    lost messages on restart". **safety**
  - CHANGELOG (unreleased/0.33): after restart, each source resumed on its own clock, so cross-source operators saw
    intermediate states (spurious key-missing / duplicate-key errors). **safety** (inconsistent recovery cut)
  - The comment in `tracker.rs:208-212` records a fixed bug: a threshold could certify times from an earlier crashed
    run, whose half-uploaded snapshot leftovers "would then be treated as committed state". **safety**
  - 543b094 (2024-10-30): "ensure all workers participate in the threshold timestamp calculation". **safety**
- **Recent large changes:** operator persistence (c21bf24, 2025-01; 1cba641, 2024-12). Dynamic worker-count scaling
  0f94840 (2026-02-12; touches the timely fork's `worker.rs`; persistence must survive a change of worker count).
  `pw.iterate` operator persistence (2026-04). Eager uploads in `CachedObjectStorage` a355dc1 (2026-07). Deferred
  acks 2ef275f (2026-08).
- **External evidence:** searched GitHub issues and the web. No Jepsen, DST, TLA+ or formal spec of persistence
  found; docs describe persistence modes only. The vendored timely fork has local patches (e415681, 2024-03: always
  propagate a flush in `Counter`, which is a liveness fix in a pusher, not progress tracking). No public code-level
  proof found.
- **Fit (selection.md §1-§2):** fair-to-poor. The commit/threshold logic is small, but it is called from timely
  operators through `Arc<Mutex<WorkerPersistentStorage>>`, and its correctness depends on frontier semantics. The 2026
  data-loss bug (iterate) was a dataflow-wiring bug: a commit was not ordered after writes on an unobserved branch.
  Catching it needs a model of which operators gate the sink frontier, which brings in `dataflow.rs` (6.9K, Arc 152).
  It overlaps our Timely line (the same progress-tracking substrate), which could be a plus as a second host for
  that proof. Spec: "committed threshold T implies every input and operator snapshot write for times < T is durable
  on all workers; recovery restarts from the min over workers of the latest complete version". It is abstract and
  ours to prove. BSL licence.
- **Leads:**
  - **lead** `src/persistence/state.rs:160-245` + `MetadataAccessor::new` (`:247-270`): each worker independently
    computes `current_version = max(existing)+1` from a key listing, and worker 0 concurrently deletes obsolete
    versions. Correctness needs every worker to list before any worker writes a block of the new version; otherwise
    workers split across two versions and no version is ever "stable". I believe timely's initial-capability
    accounting (no frontier advance until all workers have built the dataflow) enforces this implicitly, but I did not
    verify it, in particular across processes and with dynamic worker scaling.
  - **lead** `src/persistence/tracker.rs:156`: `// FIXME make sure the condition is correct` on
    `input_persistence_enabled` (which persistence modes snapshot inputs).
  - **lead** `operator_snapshot.rs:380-388`: background snapshot merging queries the global finalized time via a fresh
    key listing (`FinalizedTimeQuerier`) while workers commit; the merge/commit interleaving is unmodelled.
- **Scores:** H 3 (several real silent-loss bugs in 2026, visible only in the CHANGELOG). C 3 (dynamic scaling,
  operator and iterate persistence, deferred acks). X 2 (14 commits in 12 months on `persistence`). Fit 2 (small
  logic, but its correctness lives in dataflow wiring plus shared Mutex state). **Bug potential:** moderate. The
  persistence layer keeps changing at the edges (new sources and operators), and each addition has had to
  re-establish the commit-after-durable ordering.

### 4.18 danube-messaging/danube — Pulsar-like broker (topics, subscriptions, reliable dispatch, Raft metadata)
- **Pinned:** `9632acf` (2026-09-20). 181 stars, created 2024-04-17. 177 commits in the last 12 months, **all
  by one author** (Dan Rusei). No external issue reporters: of 10 issues on the first page, none is a
  correctness bug.
- **Protocol core:** `danube-broker/src` 16,363 code, 402 async fn, 890 .await, tokio 83, Mutex 76,
  Arc 127, atomics 29. `danube-persistent-storage/src` 4,645 code, 108 async fn. `danube-raft/src`
  (openraft + redb metadata) 1,818. Dispatcher `danube-broker/src/dispatcher` 2,709 code, 34 async fn, Mutex 0.
  **Sequential sub-cores:** `dispatcher/key_shared/in_flight_window.rs` (184, no async: ack bitmap → "safe
  cursor", all offsets ≤ cursor acked or skipped), `key_shared/consumer_state.rs` (149), `dispatch_window.rs`
  (160). Together about 500 code lines. The subscription cursor (`subscription_engine.rs`) is async.
  Topic ownership lives in the async broker plus Raft metadata watchers (`danube_service/*`), not sequential.
- **Bug history:** broker + storage + raft 12m 93 / 4 fix-like, 36m 320 / 29. Dispatcher 12m 32 / 2.
  Serious: `e52ab76` (#125, 2025-10-12) infinite loop in the dispatcher (liveness). `ecae3a9` (#186, 2026-02-01)
  topic distribution bug. `77ee7bd` (#48, 2024-12-31) consumer disconnect in reliable dispatching. `c490d4f`
  (#203, 2026-03-12) removed topic workers that "mixed actor-style components with lock-based shared state".
  Most fixes are from 2024. No confirmed data-loss or duplication bug on record.
- **Recent large changes:** etcd → openraft/redb (#199, 2026-02-28). Storage refactor (#208, 2026-03-20).
  Nack + DLQ (#210, 2026-03). Raft untangled for single-node mode (#215, 2026-04-27). WAL replay from Valkey
  (#230), tiered storage (#233), pipelined dispatch replacing single-slot PendingDelivery (#235), all
  2026-06. object_store migration (#236, 2026-07). Very high architectural churn.
- **External evidence:** none found (no Jepsen, no fuzzing, no model checking in the tree). Pulsar's
  subscription/cursor semantics are the informal spec.
- **Fit:** poor for the broker (async, Mutex-heavy). The ~500-line key-shared in-flight window is a clean
  sequential core with a crisp invariant ("the persisted cursor never passes an unacked offset"), but it is
  tiny and has no bug history.
- **Leads:** `subscription_engine.rs:334` `on_acked` sets `last_acked` to the latest acked offset (not the
  contiguous prefix). It is marked `#[allow(dead_code)] // production uses advance_cursor_to()`, so it is a
  test-only hazard. A **lead** only if any shared (non-key-shared) reliable path still persists "last acked"
  rather than a contiguous safe cursor; not checked further.
- **Scores:** H 1 (no confirmed correctness bugs; single author, no outside users reporting). C 5
  (rewrites every few months). X 4. Fit 2 (1 for the broker, 4 for the in-flight window alone). **Bug
  potential:** high churn but no evidence of users or bugs. A finding would land in a 181-star, one-person
  project. Not recommended.

### 4.19 infinyon/fluvio (now fluvio-community/fluvio) — distributed streaming platform (SPU replication, SC controllers)
- **Pinned:** `52673942` (2026-05-14). 5,261 stars, created 2019-08-31. **Maintenance mode:** the core
  replication path had 1 commit in the last 12 months (a clippy fix). The repo moved to the `fluvio-community`
  org ("replace infinyon with fluvio-community", `#4629`, 2026-01-03). Since 2026-02 the main branch has
  only dependabot bumps plus one clippy commit (2026-04-28). InfinyOn appears to have stepped back from it.
- **Protocol core:** `crates/fluvio-spu/src/replication` (leader/follower, HW/LEO, follower sync): 1,905 code,
  57 async fn / 94 .await, Mutex/RwLock 25, Arc 21, unsafe 0, atomics 0. `crates/fluvio-sc/src/controllers`:
  1,469 code, 33 async fn; partition election `controllers/partitions` + `scheduler` is 441 code.
  `crates/fluvio-storage/src`: 4,614 code, 125 async fn, unsafe 16, atomics 14.
  **Smallest sequential sub-core:** `compute_hw` + `update_states_from_followers` + follower
  `update_from_leader`/`write_recordsets` (`leader/replica_state.rs`, `follower/state.rs`; about 300 lines of
  logic, though wrapped in async RwLock access), plus the SC election policy
  (`stores/partition/policy.rs`, ~40 lines).
- **Bug history (core paths, replication + SC controllers + storage):** 12m 1 / 1, 36m 52 / 22. Serious:
  - #4474 / #4472 (2025-04-01): replication stuck when syncing large batches. Liveness.
  - #4450 (2025-03-18): follower did not recalculate replicas on timeout or rejection. Liveness.
  - #4452 (2025-03, closed): "3 spu/replica/partition failures": followers not syncing in production.
    Liveness.
  - #4527 (2025-05-09): double free on storage error; #4521/#4529 out-of-space handling and partition status
    returning to Online. Crash / correctness.
  - #4500, #4505, #3963, #4325 (2024-2025): consumer offsets not committed, or wrong start offset. Safety (offset
    management), outside replication.
  - #2909 (2022-12): recover from invalid segments. Crash.
  - Open: #2792 (2022-11) "replication on spu=3 in CI", #3790 replica sync startup delay.
- **Recent large changes:** none in the last 12 months. The last architectural work on this path was
  mirroring (#3956 2024-05, #4231 2024-11).
- **External evidence:** web search "Jepsen iggy OR fluvio" found nothing. No TLA+ or DST in the tree. Spec
  sources for the protocol it imitates (Kafka ISR/HW replication): Jason Gustafson's
  https://github.com/hachikuji/kafka-specification (`KafkaReplication.tla`,
  `KafkaTruncateToHighWatermark.tla`, `Kip101.tla`, `Kip279.tla`, `Kip320.tla`), and Vanlightly's
  `kafka-tlaplus/kafka_data_replication`. No public code-level proof found.
- **Fit:** medium. The logic is small and mostly sequential, but it is spread over async methods holding
  `RwLock` guards on shared follower maps. The safety theorem is Kafka's: committed (≤ HW) records are never
  lost or changed across leader changes, and replicas agree on every offset ≤ HW.
- **Leads (from reading; not reproduced):**
  - **lead (safety, KIP-101 class):** Fluvio has **no follower truncation and no leader epoch** (`truncat` /
    `epoch` do not appear in the SPU replication or storage code, apart from producer_epoch and dispatcher
    log fields). A follower whose LEO is ahead of a newly elected leader is ignored
    (`leader/replica_state.rs:200`: "follower pos must not be newer"). Once the new leader's LEO passes it, the
    follower appends from its own LEO (`follower/state.rs:248-262`, writes only if base offset == local LEO).
    It keeps the old leader's uncommitted records below that point, so **replica logs diverge at the same
    offsets**. `compute_hw` (`replica_state.rs:546`) then counts that follower's LEO toward the HW. A record
    acknowledged with acks=all can be held only by the new leader, while the divergent follower holds a
    different record at that offset. If the leader then fails and the follower is elected (policy accepts any
    replica with `lag < 4`, `sc/src/stores/partition/policy.rs:40`), an acknowledged record is replaced. This is
    exactly the scenario `Kip101.tla` was written for.
  - **lead:** `compute_hw` computes `(min_replica - 1)` on `u16` (`replica_state.rs:553`). With an
    `in_sync_replica` of 0 this underflows. It is set to `replica.replicas.len()` (`:121`), so it is reachable
    only with an empty replica list. `set_in_sync_replica` is `#[allow(unused)]`, so the configured
    `min_in_sync_replicas` (`config/spu_config.rs:39`) is never applied: HW waits for **all** replicas, and one
    slow follower stalls commits (liveness; consistent with #4452).
  - `replica_state.rs:611` "TODO: Revisit check of min lrs"; `sc/.../partitions/reducer.rs:305` "TODO: Fix this".
- **Scores:** H 2 (replication bugs on record are liveness; correctness bugs are in offset management). C 1
  (no recent change). X 1 (dormant). Fit 3. **Bug potential:** the KIP-101 divergence lead is a real
  protocol-level hole with a published TLA+ counterpart. But the project is dormant, so a finding would have
  little impact or upstream uptake, and the history gives no signal that anyone runs it at scale today.

### 4.20 quickwit-oss/mrecordlog — multi-queue WAL under Quickwit ingest v2 (brief)
- **Pinned:** 3b3562e (2026-05-14), 33 stars, 94 commits. Code 1,929 (21 files), **0 async** (async removed in #53, 2024-03),
  0 unsafe, 0 atomics. Has proptests (`src/proptests.rs`).
- **Bug history:** 12m 2 / 1; 36m 20 / 6. Open: #51 (2024-02) "mrecordlog truncates too early" (on reload, an append at
  a position below the queue's position: truncate 6300 then append 6303; safety/crash at recovery); #52 (2024-02) append
  not cancel-safe, so disk and RAM diverge and position reuse is "observed in prod" (likely mooted by the async removal, unverified).
  Fixed: #39 (2023) `create_queue` twice deletes data on replay (safety); #60 fsync data (2024-03).
- **Fit:** excellent shape (sequential, small, crisp replay spec: reload yields the same per-queue contents and
  positions; truncation is monotone). Bug potential is low now (almost no churn). Impact comes only through Quickwit.
  Scores: H 2 / C 1 / X 1 / Fit 5.

### 4.21 bytewax/bytewax — Python stream processor with a Rust/Timely core (epoch-based snapshots, SQLite recovery store)
- **Pinned:** 9fce5b6 (2026-06-19), 2,055 stars, created 2022-02-04. The company wound down in May 2025 (90bb53d, "Set up project for community maintenance", 2026-05-05). The last 12 months hold 14 commits, all CI/tooling/PyO3 upgrades; 2 touch the core.
- **Protocol core:** `src/` code=5,400 (async 0, atomics 15, unsafe 0). `src/recovery.rs` code=1,477, of which 36 lines are PyO3-typed. It uses rusqlite and is interleaved with Python objects (`Py<...>`) and Timely operators.
- **Bug history (core paths):** `recovery.rs` + `timely.rs` + `worker.rs`: 12m 2/0, 36m 46/11. Relevant fixes are old:
  - 45ef611 (2022-12). Resume state was not routed to the correct worker. **safety (wrong recovery state).**
  - 600d0e2 / b6dc7eb (2023-04). Capabilities were not delayed to the resume epoch, and the progress operator was fixed. **safety-ish.**
  - 70b9983 (2024-02). Inconsistent partition detection on resume (diagnostic).
  - **Open:** #577 (2026-07-30; SessionWindower leaks per-key husks into the recovery store; liveness/resource) and #528 (2024-12; `TestingSource.PAUSE` misbehaves with snapshotting/recovery).
- **Recent large changes:** none in the core. The latest changes are PyO3 0.21 → 0.25 (f934525, 2026-06) and Rust 1.86.
- **External evidence:** a Technical Architecture Overview doc (3772a59, 2025-03). No DST, fuzzing or formal model found.
- **Fit (selection.md §1-§2):** Weak. The recovery logic is entangled with PyO3 and Python state, SQLite I/O and Timely operator code. The safety property ("resume from a consistent epoch across partitions") is crisp, but there is no isolated state machine. The project is effectively unmaintained, so impact and evaluation are weak.
- **Leads:** none worth recording. The core has not changed since 2024.
- **Scores (1-5):**
  - H 2: a few 2022-23 recovery fixes.
  - C 1: dormant.
  - X 1: 2 core commits in 12 months.
  - Fit 1: PyO3-entangled and unmaintained.
  - Bug potential: low.

### 4.22 Other Rust brokers and queues (brief; not cloned)
Discovery used 3 GitHub search queries (Kafka broker, message queue streaming, Kafka/RocketMQ/Pulsar
in Rust with >500 stars).
- **mxsm/rocketmq-rust** (1,523 stars, created 2023-12, pushed 2026-10-04; author mxsm has 3,900 of the
  commits). A Rust port of Apache RocketMQ, including RocketMQ 5 controller-mode HA:
  `rocketmq-store/src/ha/auto_switch/*` (SyncStateSet, epoch-based truncation, RIP-44),
  `ha/ack_frontier.rs`, `ha/write_lease.rs`, and `rocketmq-controller` on openraft. Churn in the last 12
  months: `rocketmq-store/src/ha` 86 commits / 11 fix-like, `rocketmq-controller/src` 100 / 13 (GitHub API).
  As a port, its bugs would be "departs from the Java reference", a kind our method finds. The Java auto-switch
  protocol has a design doc (RIP-44) but no formal spec we know of. **Worth a clone next round**: auto-switch HA
  is a small epoch/truncation protocol, ISR-like, with bug potential.
- **robustmq/robustmq** (1,831 stars): Kafka and MQTT layers over a shared storage engine. The young README
  rejected it on shape (storage-engine 10.2K / meta-service 14.6K code, 197 / 386 async fn); nothing new seen.
- **RayElg/kafgres** (388 stars, created 2026-09-04): Kafka broker embedded in Postgres. Too new to have a
  history.
- **apache/fluss-rust** (58 stars): client only. **nubskr/walrus** (1,934 stars): already covered by the young
  README. **rmqtt/rmqtt** (1,022 stars): MQTT broker, outside this family.

### 4.23 Other Rust durable-execution and job engines (brief)
- **windmill-labs/windmill** (18,101 stars, created 2022-05-05, active daily). Developer platform whose
  job queue lives in Postgres (`backend/windmill-queue/src/jobs.rs` 336 KB physical,
  `backend/windmill-worker/src/worker_flow.rs` 271 KB physical); flow state and exactly-once pulls are SQL
  transactions over sqlx, mixed with enterprise-edition stubs (`substitute_ee_code.sh`). Bug potential is
  plausible (very large, fast-moving) but the protocol is in SQL and async Rust across many workers: no fit.
  Not cloned.
- **apalis-dev/apalis** (formerly geofmureithi/apalis; 1,408 stars, created 2022-06-04). A background-job
  library: workers + tower middleware over pluggable storages (Redis/Postgres/SQLite in separate crates);
  at-least-once semantics are implemented in each backend's SQL/Lua. Library, no protocol core of its own:
  no fit. Not cloned.
- **rivet-dev/rivet** (6,236 stars, created 2023-06-16), found by discovery search. Two relevant engine
  packages: **gasoline**, a durable workflow engine with history replay over UniversalDB (`engine/packages/
  gasoline/src` 645 KB physical; replay fixes #4175 "history rebuilding for signals events", #4102 "history
  location assignment for optional execs", #4148 "corrupt history preventing wf pull", all 2026-02); and
  **epoxy**, a geo-distributed KV with per-key single-decree Fast Paxos (162 KB physical; README describes
  the protocol; ex-EPaxos), with #4234 "make quorum sizes match paper" (2026-02-19) and #3295 "fix replica
  recovery to skip old ballots" (2025-10-31), "Epoxy v4 rollout" in 2026-09. Both run as async workflows over
  UniversalDB transactions, so fit is doubtful; epoxy's quorum fix is a **lead** for the consensus group,
  not for this one. Not cloned.
- Discovery used 3 search API queries ("durable execution", "workflow engine durable", "durable workflow",
  Rust, stars>100/150). Apart from the already-rejected pg_durable / Resonate (young README), only rivet and
  obelisk came up.

## 5. Concrete leads

Ordered by how directly a refinement proof of the sub-core would expose them. Line numbers are at the pins in
§4. "Read at HEAD" means the coordinator re-read the code after the section writer flagged it. Nothing was
reported upstream.

| Id | System | Where | What | Class | Status |
|---|---|---|---|---|---|
| L1 | Materialize persist | `src/persist-client/src/internal/state.rs:2004–2045` (`compare_and_downgrade_since`) | Same check order that #38460 (9c45b1ea67) fixed in `compare_and_evolve_schema`: the `opaque != expected` test runs before anything else. Take an indeterminate CaS that committed `new_opaque != expected`. The idempotent retry (`machine.rs:652`, `apply_unbatched_idempotent_cmd`) sees `new_opaque` and returns `Err((new_opaque, since))` for a downgrade that committed. The epoch-takeover loop in `storage_collections.rs` (~700) re-reads and absorbs it. Other callers pass `expected == new`, where the answer is right | safety (wrong answer) → caller-dependent | **lead; code path read at HEAD.** #38460's test harness (a Consensus wrapper that commits and then reports a timeout) would exercise it directly |
| L2 | Materialize persist | `state.rs:1785` + `machine.rs:598` | An indeterminate `compare_and_append` committed, then `expire_at` (run on every transition, `apply.rs:537`) expires the writer before the retry. The retry recreates the writer with `upper = minimum` and takes the "no way this could have committed" branch, returning `UpperMismatch` for a committed append. Needs retries longer than the 60 min writer lease; incidents 1177/1134 show retries of more than 15 min | safety (wrong answer) | lead |
| L3 | Arroyo | `arroyo-state-protocol/src/gc.rs:56`, `workflow.rs:541–579`, `prepare_commit` (`:428`) | GC deletes the global (not generation-scoped) `epochs/epoch-N.record`. The fence in `publish_checkpoint` is a read not atomic with the claim, and the leader calls `prepare_commit` with its in-memory record and `assume_not_committed = true`, so nothing re-checks the generation. A stale leader delayed between the fence and the claim can claim an epoch the new leader committed and GC'd, and is then `Authorized` to send `CommitReq` again | safety (exactly-once: second commit of an epoch) | **reproduced at the protocol-API level** (§5.1): with GC the stale generation-1 leader is `Authorized` for an epoch generation 2 already committed; the same interleaving without GC is fenced (`StopOrphaned`). Known-unfinished area (#1035: "Fencing at commit for split-brain"); unreleased code |
| L4 | Arroyo | `workflow.rs:223–253` (`initialize_generation`) | The "current generation must be monotonic" check is a read followed by an unconditional `put_json`. Two controllers g2 < g3 can interleave and leave `current-generation.json` at g2 (the code's TODO mentions "a confused controller") | safety (fencing regress) | lead |
| L5 | Nisshi | `nisshi-storage/src/service/fetch.rs:220`; `dynostore.rs:1021–1036` (fetch), `:2691` (`aborted_transactions`) | Fetch always sends an empty `aborted_transactions`. Every backend's `aborted_transactions` returns `vec![]`, and the dynostore fetch caps read_committed at the LSO without filtering aborted batches. Kafka read_committed clients skip aborted batches only through that list, so aborted records below the LSO are delivered | safety (EOS) | **lead; both ends read at HEAD**, not run against a client |
| L6 | Nisshi | `dynostore.rs:2467–2668` (`txn_end`) | Four non-atomic steps. A crash after the CaS to Committed (which clears `txn_detail.offsets`, `:2637`) and before `offset_commit` (`:2668`) commits the transaction and loses its consumer offsets for good | safety (EOS → at-least-once) | lead |
| L7 | Nisshi | `dynostore.rs:2071` (`current_epoch + 1` on `i16`); `todo!()` at `:2098`, `:2349` (AddPartitionsToTxn v4+), `:639`, `:1733`; `administrator.rs:2572/3163` | Producer-epoch overflow (panics in debug, wraps in release; Kafka bumps the producer id instead). `todo!()` reachable from client request shapes | crash / fencing | lead |
| L8 | Vector | `lib/vector-buffers/src/variants/disk_v2/ledger.rs:194–195` | `current.wrapping_add(offset) % MAX_FILE_ID` with `MAX_FILE_ID = u16::MAX`: for current = 65534 and offset = 2 it returns 0, not 1 (#25440, open; fix PR #25539 unmerged). The same ring arithmetic is in the 2-month-old `checkpoint_recovery.rs:362` and `common.rs:51–57`, whose tests only run with `MAX_FILE_ID = 6` | safety (wrong file read or deleted) | established (open issue; code read at HEAD); sibling = lead |
| L9 | Vector | `disk_v2/reader.rs:540` | `panic!("record ID monotonicity violation detected")`, which the code comment says "can wedge it in a restart loop". Reachable if recovery hands the reader a non-advancing ID; a crash sibling of the #25845 recovery fixes | crash | lead |
| L10 | RisingWave | `meta/src/barrier/utils.rs:272–282`, `partial_graph.rs:774–780` | `CompleteBarrier` responses are matched only by `(partial_graph_id, epoch)`, then `expect`/`assert!`. Per-database recovery reuses partial-graph ids, and #26931 fenced stale exchange requests with a term, not barrier responses. A late response either aborts meta or is counted for the new incarnation: a premature commit like #22384 | safety / crash | lead (worth a model check) |
| L11 | RisingWave | `barrier/checkpoint/independent_job/creating_job/mod.rs:301–330` | `resolve_upstream_log_epochs` takes an arbitrary table from a `HashSet` and `expect`/`assert_eq!`s that its change log contains the start epoch. Change logs are now stored independently and truncated asynchronously (#24252, #26561, #26775). A sibling of the recovery panics #24245 and #20937 | crash (meta abort in recovery) | lead |
| L12 | RisingWave | `barrier/command.rs:983` | `// XXX: what if pause(r1) - pause(r2) - resume(r1) - resume(r2)??` — the pause state is one boolean while pause reasons interleave (compare open #27015) | safety (wrong pause state) | lead |
| L13 | differential-dataflow | `operators/reduce.rs:183`, `count.rs:134`, `threshold.rs:198`; `operators/int_proxy/join.rs` | The `advance_upper` jump over regions that the compacted shared trace shows as empty. #801's fix (59dfd3d) explains why this is unsound for in-flight batches, but patched `join.rs` only | safety (dropped output) | lead |
| L14 | Restate | `partition/state_machine/lifecycle/suspend.rs:124–128`, `pinned_deployment.rs:104`, `purge.rs:105`; `mod.rs:2473–2478` (#4839) | Panics when an invocation has a `vqueue_id` but no vqueue entry ("todo resolve once we decided on the actual migration strategy"). The entry is replayed on restart, so a #4839-style crash loop follows. vqueues have been on by default since 2026-09-14, and #5416 showed that vqueue state could diverge between replicas | crash loop | lead (#4839 itself is open and reproducible upstream) |
| L15 | Temporal core | `machines/signal_external_state_machine.rs:141–145`, `cancel_external_state_machine.rs:101–105` | The history event is accepted without comparing signal name or target, so a changed command raises no nondeterminism error: the #1231 class | safety (missed mismatch) | lead |
| L16 | Iggy | `core/metadata/src/stm/consumer_group.rs:325–362`, request at `:793` | `complete_revocation` carries no generation, so a completion for an earlier revocation of the same (source, partition) can apply to a newer one (ABA). The partition moves while the source still holds in-flight data | safety (duplicate delivery) | lead |
| L17 | Fluvio | `fluvio-spu/src/replication/leader/replica_state.rs:200, 546`; `follower/state.rs:248–262` | No follower truncation and no leader epoch: a follower keeps the old leader's uncommitted suffix and counts toward HW. Electing it can replace an acks=all record. This is the `Kip101.tla` scenario | safety | lead (project dormant) |
| L18 | s2-lite | `lite/src/backend/streamer.rs:665–668` | On a `db.write` error the streamer stops while in-flight appends may still become durable. A replacement starts from the durable tail, the pattern of #757 (sequence-number reuse) | safety | lead (needs SlateDB to fail a write without closing) |
| L19 | Feldera | `dbsp/src/circuit/checkpointer.rs:434–450, 523–528`; `adapters/src/controller.rs:4850, 4995–5030` | The catalog is rewritten in full on publish and GC and also read by the closed-source sync thread (a58d26c87 fixed one such race). Checkpoints taken during replay must land on recorded transaction boundaries | safety | lead |
| L20 | Quickwit | `metastore/src/metastore/file_backed/file_backed_index/shards.rs:58–69`, `postgres/queries/shards/acquire.sql` | A legacy `/`-containing publish token always wins, and equal ULIDs both win. The same rule is implemented twice (Rust and SQL) | safety (fencing bypass during rolling upgrade) | lead |
| L21 | Golem | `worker/status/mod.rs:491`; `durable_host/mod.rs:3236, 3688` | A TODO: changing the retry policy makes incremental and full status computation disagree. `current_oplog_index()` is read in a separate await, the pattern #3717 fixed | safety | lead |
| L22 | Pathway | `src/persistence/state.rs:160–268` | Each worker computes `current_version = max(existing) + 1` from its own listing while worker 0 deletes obsolete versions. Workers could split across two versions under dynamic scaling | safety (no stable version) / liveness | lead |

### 5.1 The Arroyo reproduction (L3)

**Setup.** The test is `ghostlog_repro.rs`, given below. It is added as a `#[cfg(test)]` module to
`crates/arroyo-state-protocol` at `1546c10e` and run with
`cargo test -p arroyo-state-protocol --lib ghostlog_repro`. It drives the crate's public workflow functions
over the crate's own `MemoryProtocolStore`, which offers linearizable conditional create, the store contract
the crate states. A wrapper pauses one store write to model a delay.

**Interleaving.**
1. Generation 1 commits epoch 1.
2. Generation 1 starts publishing epoch 2. It passes the current-generation fence, writes its checkpoint
   manifest and passes the parent check. It then stalls on its next write.
3. Generation 2 takes over (`initialize_generation`, `update_current_generation = true`) and recovers from
   epoch 1.
4. Generation 2 publishes, authorizes and completes commits for epochs 2–14.
5. Generation 2 runs the leader GC with `new_min = 4`, the value `controller.rs` would compute with
   `CHECKPOINTS_TO_KEEP = 10` and `CLEAN_AT_LEAST = 3`. This deletes `epochs/epoch-2.record`.
6. Generation 1 resumes. Its conditional create of `epochs/epoch-2.record` succeeds, `publish_checkpoint`
   returns `CommitRequired`, and `prepare_commit` (called as `job_controller/model.rs:473` calls it, with the
   in-memory record and `assume_not_committed = true`) returns `Authorized`.

**Result.** Two different checkpoints of epoch 2 are each authorized to fan out `CommitReq`, while the stored
current generation is 2. In the control test, which is the same interleaving without step 5, generation 1 gets
`StopOrphaned`. The global epoch record is the protocol's arbiter, so GC deleting it is what re-opens the
epoch.

**Scope of the claim.**
- This is a protocol-level witness, not an end-to-end run. It needs a leader delayed across about 13
  checkpoint intervals (a GC pause, VM stall, or delayed object-store request) whose workers still accept its
  `CommitReq`.
- Whether a sink then commits twice depends on the sink's own idempotence.
- The authors list split-brain fencing at commit as unfinished (#1035).
- What the test adds is that the epoch-record arbiter, which does fence a stale leader without GC, is defeated
  by the protocol's own GC.
- A refinement proof of the crate against "at most one checkpoint per epoch is ever authorized to commit"
  would fail at `gc.rs:56`, or force a generation-scoped record, a GC watermark that claims must respect, or a
  fence re-checked at commit.

<details><summary><code>ghostlog_repro.rs</code> (scratch test, not upstream)</summary>

```rust
//! Ghost-log survey round 7 (scratch reproduction, not upstream).
//!
//! Scenario: a stale leader (generation 1) passes the current-generation fence in
//! `publish_checkpoint` and is then delayed before it claims the epoch record. A new
//! leader (generation 2) takes over, re-runs the same epoch, keeps checkpointing, and its
//! GC deletes the (global, not generation-scoped) epoch record of that epoch. The stale
//! leader's delayed conditional create then succeeds and it obtains a commit permit and
//! `CommitAuthorization::Authorized` for an epoch that generation 2 already committed.
//! The delay is modelled by pausing the stale leader's first store write after the fence.

use crate::ProtocolPaths;
use crate::gc::cleanup_leader_checkpoints;
use crate::store::tests::MemoryProtocolStore;
use crate::store::{CreateResult, ProtocolStore, StoreError};
use crate::types::{CheckpointRef, CurrentGeneration, Epoch, Generation, GenerationManifest};
use crate::workflow::{
    CheckpointPublication, CommitAuthorization, GenerationInitialization,
    InitializeGenerationRequest, PublishCheckpointRequest, complete_commit, initialize_generation,
    prepare_commit, publish_checkpoint,
};
use arroyo_rpc::grpc::rpc::CheckpointManifest;
use arroyo_types::{JobId, PipelineId};
use async_trait::async_trait;
use std::sync::Arc;
use std::sync::Mutex;
use std::time::SystemTime;
use tokio::sync::Notify;

struct GatedStore {
    inner: MemoryProtocolStore,
    gate: Mutex<Option<String>>,
    reached: Notify,
    release: Notify,
}

impl GatedStore {
    /// One-shot pause: the first write to the gated path waits until released.
    async fn pause_if_gated(&self, path: &CheckpointRef) {
        let hit = {
            let mut g = self.gate.lock().unwrap();
            if g.as_deref() == Some(path.as_str()) {
                *g = None;
                true
            } else {
                false
            }
        };
        if hit {
            self.reached.notify_one();
            self.release.notified().await;
        }
    }
}

#[async_trait]
impl ProtocolStore for GatedStore {
    async fn read_bytes(&self, path: &CheckpointRef) -> Result<Option<Vec<u8>>, StoreError> {
        self.inner.read_bytes(path).await
    }
    async fn put_bytes(&self, path: &CheckpointRef, bytes: Vec<u8>) -> Result<(), StoreError> {
        self.pause_if_gated(path).await;
        self.inner.put_bytes(path, bytes).await
    }
    async fn create_bytes(
        &self,
        path: &CheckpointRef,
        bytes: Vec<u8>,
    ) -> Result<CreateResult<Vec<u8>>, StoreError> {
        self.pause_if_gated(path).await;
        self.inner.create_bytes(path, bytes).await
    }
    async fn delete_object(&self, path: &CheckpointRef) -> Result<(), StoreError> {
        self.inner.delete_object(path).await
    }
    async fn delete_directory(&self, path: &str) {
        self.inner.delete_directory(path).await
    }
}

fn manifest(gen_: u64, epoch: u64, parent: Option<&CheckpointRef>) -> CheckpointManifest {
    CheckpointManifest {
        pipeline_id: "P".to_string(),
        job_id: "J".to_string(),
        generation: gen_,
        epoch,
        min_epoch: 1,
        start_time: 0,
        finish_time: 0,
        needs_commit: true,
        operators: vec![],
        parent_checkpoint_ref: parent.map(|p| p.to_string()),
    }
}

/// Publish + prepare + complete one committing checkpoint, as the leader's model does.
async fn checkpoint_and_commit(
    store: &GatedStore,
    paths: &ProtocolPaths,
    gm: &GenerationManifest,
    epoch: u64,
    parent: Option<&CheckpointRef>,
) -> CheckpointRef {
    let r = paths.checkpoint_manifest(gm.generation, Epoch(epoch));
    let m = manifest(gm.generation.0, epoch, parent);
    let res = publish_checkpoint(
        store,
        PublishCheckpointRequest {
            generation_manifest: gm,
            checkpoint_ref: &r,
            checkpoint: &m,
            created_at: SystemTime::UNIX_EPOCH,
        },
    )
    .await
    .unwrap();
    let CheckpointPublication::CommitRequired { commit_permit, .. } = res else {
        panic!("gen {} epoch {epoch}: expected CommitRequired, got {res:?}", gm.generation.0)
    };
    let auth = prepare_commit(store, &r, m, Some(commit_permit.epoch_record().clone()), true)
        .await
        .unwrap();
    assert!(matches!(auth, CommitAuthorization::Authorized { .. }));
    complete_commit(store, &commit_permit, gm.generation).await.unwrap();
    r
}

async fn init(store: &GatedStore, g: u64) -> GenerationManifest {
    match initialize_generation(
        store,
        InitializeGenerationRequest {
            pipeline_id: PipelineId::new("P"),
            job_id: JobId::new("J"),
            generation: Generation(g),
            updated_at: SystemTime::UNIX_EPOCH,
        },
        true,
    )
    .await
    .unwrap()
    {
        GenerationInitialization::Initialized { generation_manifest, .. } => generation_manifest,
        other => panic!("init gen {g}: {other:?}"),
    }
}

#[tokio::test]
async fn control_without_gc_stale_leader_is_orphaned() {
    let res = scenario(false).await;
    assert!(
        matches!(res, CheckpointPublication::StopOrphaned { .. }),
        "without GC the epoch record fences the stale leader: {res:?}"
    );
}

#[tokio::test]
async fn stale_leader_reclaims_gc_deleted_epoch_and_gets_commit_authorization() {
    scenario(true).await;
}

async fn scenario(run_gc: bool) -> CheckpointPublication {
    let store = Arc::new(GatedStore {
        inner: MemoryProtocolStore::default(),
        gate: Mutex::new(None),
        reached: Notify::new(),
        release: Notify::new(),
    });
    let paths = ProtocolPaths::new(PipelineId::new("P"), JobId::new("J"));

    // Generation 1 is the leader and commits epoch 1.
    let g1 = init(&store, 1).await;
    let c1_1 = checkpoint_and_commit(&store, &paths, &g1, 1, None).await;

    // Generation 1 starts publishing epoch 2. It passes the current-generation fence, writes
    // its checkpoint manifest, passes the parent check, and then stalls on its next store
    // write (the generation-manifest update that precedes the epoch claim). A stall at any
    // point between the fence read and that write has the same effect.
    *store.gate.lock().unwrap() =
        Some(paths.generation_manifest(Generation(1)).as_str().to_string());
    let c1_2 = paths.checkpoint_manifest(Generation(1), Epoch(2));
    let m1_2 = manifest(1, 2, Some(&c1_1));

    let stale = async {
        publish_checkpoint(
            store.as_ref(),
            PublishCheckpointRequest {
                generation_manifest: &g1,
                checkpoint_ref: &c1_2,
                checkpoint: &m1_2,
                created_at: SystemTime::UNIX_EPOCH,
            },
        )
        .await
        .unwrap()
    };

    let new_leader = async {
        store.reached.notified().await;
        // Generation 2 takes over, recovers from epoch 1, and checkpoints epochs 2..=14
        // (CHECKPOINTS_TO_KEEP = 10, CLEAN_AT_LEAST = 3 in job_controller/controller.rs).
        let g2 = init(&store, 2).await;
        let mut parent = c1_1.clone();
        let mut c2_2 = None;
        for e in 2..=14 {
            let r = checkpoint_and_commit(&store, &paths, &g2, e, Some(&parent)).await;
            if e == 2 {
                c2_2 = Some(r.clone());
            }
            parent = r;
        }
        if run_gc {
            // Leader GC: new_min = epoch - CHECKPOINTS_TO_KEEP = 4.
            cleanup_leader_checkpoints(store.as_ref(), &paths, parent.clone(), Epoch(4))
                .await
                .unwrap();
            assert!(
                store.read_bytes(&paths.epoch_record(Epoch(2))).await.unwrap().is_none(),
                "GC deleted the epoch-2 record"
            );
        }
        store.release.notify_one();
        c2_2.unwrap()
    };

    let (stale_res, c2_2) = tokio::join!(stale, new_leader);
    if !run_gc {
        return stale_res;
    }

    // The current generation is 2, yet the generation-1 publish claims epoch 2 ...
    let cur: CurrentGeneration =
        crate::store::read_json(store.as_ref(), &paths.current_generation()).await.unwrap().unwrap();
    assert_eq!(cur.generation, Generation(2));
    let CheckpointPublication::CommitRequired { commit_permit, checkpoint_ref } = stale_res.clone() else {
        panic!("stale leader was fenced: {stale_res:?}");
    };
    assert_eq!(checkpoint_ref, c1_2);
    // ... and is authorized to send CommitReq for epoch 2, which generation 2 already committed
    // with a different checkpoint (c2_2).
    let auth = prepare_commit(
        store.as_ref(),
        &c1_2,
        m1_2.clone(),
        Some(commit_permit.epoch_record().clone()),
        true,
    )
    .await
    .unwrap();
    assert!(matches!(auth, CommitAuthorization::Authorized { .. }), "{auth:?}");
    assert_ne!(c1_2, c2_2);
    eprintln!(
        "VIOLATION: epoch 2 committed by generation 2 ({c2_2}) and authorized again for stale \
         generation 1 ({c1_2}) while current generation = {:?}",
        cur.generation
    );
    CheckpointPublication::Ready { checkpoint_ref: c1_2 }
}
```

</details>

### 5.2 Re-injection candidates

Each candidate pairs an original that shows the bug with a verified version that excludes it, in the style of
the raft-rs and Timely historical-bug experiments:
- RisingWave #22384 (worker removed from `node_to_collect`) and #26786 (batch-refresh completion not gated on
  the upstream commit);
- Materialize #38460 and #36740 (indeterminate-CaS retries);
- differential #801;
- Restate #4566 (epoch dedup drops an acknowledged signal);
- Vector #25440 (ring arithmetic, which needs a parametric `MAX_FILE_ID`);
- Temporal #1616.

## 6. Evidence boundary

- Clones were blobless, at the pins in §4. Sizes and churn are reproducible with the tools named in §0.
- Bug lists were assembled from commit messages, PRs and issues read through the GitHub REST API, plus a
  handful of search-API queries. They are not exhaustive. Materialize's tracker
  (`MaterializeInc/database-issues`) is private, and Golem and Materialize track work in Linear, so public
  counts understate both.
- Prior-work claims rest on the public record only. External searches covered Jepsen, CVE/GHSA, the
  projects' blogs and repository trees (tla, stateright, quint, shuttle, madsim, turmoil, loom, antithesis).
  "No public code-level proof found" is the claim, not "none exists".
- The scores are judgements against selection.md's criteria. H counts only bugs in the named core paths, not
  connector or SQL-layer bugs.
- Nothing was filed, commented, starred or reported upstream.

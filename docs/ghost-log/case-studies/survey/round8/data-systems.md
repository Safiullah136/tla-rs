# Round 8: data systems (2026-11-03)

**Scope.** Distributed databases, storage engines with replication or commit protocols, object-store table
formats, streaming and log systems, durable execution and observability pipelines. This slice looks for four more
case studies under the user's criteria of 2026-11-03: high impact, a core of at most about 5K lines, a safety
proof of 1–2 weeks, and about 3 weeks for each case. It also runs the phase-0 check of the accepted delta-rs
candidate (§3). It builds on `../../selection.md` §1–§5c and on round 7 (`../round7/databases.md`,
`../round7/streaming.md`) and does not repeat them. Systems that round 7 rejected for concurrency, async or
`unsafe` were judged again under the relaxed rules: lock-based sharing is allowed, and an async runtime counts as
host when the protocol core runs as sequential steps between awaits.

**Method.**
- **Size.** Measured with round 7's `shape.sh`/`strip.py`
  (`../../selection-evidence/young-2026-09-30/other/tools/`), run unchanged. Sizes are `cloc` code lines with
  `tests/`, `benches/`, `test.rs`/`tests.rs`, `*_test(s).rs` and brace-matched `#[cfg(test)] mod` blocks
  removed. The same pass counts `async fn`, `.await`, `unsafe`, atomics and `Mutex|RwLock`.
  - The stripper misses a `#[cfg(test)]` that is followed by a second attribute. In delta-rs
    `conflict_checker.rs` the test module was cut by hand at line 741.
  - Test files whose names do not match the patterns (Meilisearch `test_*.rs`) stay in the directory totals. The
    per-file figures quoted below are not affected.
- **Clones and metadata.** Shallow blobless clones with sparse checkout, deleted after measuring. Stars,
  `pushed_at` and issue states come from `gh api` on 2026-11-03. Recent downloads come from the crates.io API
  (`recent_downloads`, 90 days), pypistats (last month) and the npm downloads API (last month). Downloads include
  CI and are not user counts (selection.md §2).
- **Labels.** "Lead" means read in the code, not run. "Evidence" means legal input, a known affected version and
  inside the verified scope (user rule). Nothing was filed, commented on or reported, and nothing was built or run.

**Pinned commits.**

| Repository | Commit | Date | Paths measured or read |
|---|---|---|---|
| delta-io/delta-rs | `460c9040` | 2026-11-03 | `crates/core/src/{kernel/transaction,logstore}` |
| delta-io/delta `PROTOCOL.md` | `6a62fd86` | 2026-09-30 | whole document (read) |
| apache/arrow-rs-object-store | tag `v0.13.2` | – | `src/client/retry.rs` (read; delta-rs pins `object_store = 0.13.2`) |
| apache/iceberg-rust | `0ebe240a` | 2026-11-03 | `crates/iceberg/src/{transaction,catalog}`, `crates/catalog/{glue,sql,rest}` |
| lance-format/lance | `e82996d9` | 2026-11-03 | `rust/lance/src/io/commit*`, `rust/lance-table/src/{transaction,io/commit*}` |
| qdrant/qdrant (branch `dev`) | `0dc965af` | 2026-11-03 | `lib/storage/src/content_manager/{consensus_state_machine,consensus_manager*}`, `src/consensus.rs` |
| MaterializeInc/materialize | `59d25113` | 2026-11-03 | `src/persist-client/src/internal` |
| restatedev/sdk-shared-core | `353e41f4` | 2026-11-02 | `src/vm` |
| tikv/raft-engine | `097c499a` | 2026-09-10 | `src` |
| slatedb/slatedb | `3d048690` | 2026-11-02 | `slatedb/src` (WAL, fence, manifest), `specs/fizzbee` |
| tikv/client-rust | `1b883bf1` | 2026-10-19 | `src` |
| temporalio/sdk-rust | `8dff9b84` | 2026-11-03 | `crates/sdk-core/src/worker/workflow` |
| vectordotdev/vector | `2b275d7d` | 2026-11-03 | `lib/vector-buffers/src` |
| deuxfleurs-org/garage (branch `main-v2`) | `586726ed` | 2026-10-23 | `src/rpc/layout`, `src/table`, `src/util/crdt` |
| meilisearch/meilisearch | `fccb3537` | 2026-11-02 | `crates/index-scheduler/src` |
| influxdata/influxdb | `185688a5` | 2026-10-22 | `influxdb3_catalog`, `influxdb3_wal` |
| quickwit-oss/tantivy | `360a5ebb` | 2026-10-27 | `src/indexer`, `src/directory` |
| cberner/redb | `e22b7ced` | 2026-11-03 | `src` |
| pgdogdev/pgdog | `624ecb69` | 2026-11-03 | `pgdog/src/frontend/client/query_engine/two_pc` |
| databendlabs/databend | `8b2e83a0` | 2026-11-04 (+0800) | `src/query/storages/fuse/src/operations` (read, not measured) |

---

## 1. Ranked candidates

The ranking weighs impact first, then whether the case fits in 3 weeks, then the bug story. The table is split in
two for width; rows share the rank number.

**1a. Identity, impact, size, shape, verdict**

| # | System and core | Impact | Core size (code) | Shape | 3 weeks |
|---|---|---|---|---|---|
| 1 | **Qdrant `ConsensusStateMachine`** (cluster-metadata state machine), with its raft-rs host | 35.4K stars; `qdrant-client` 2.52M recent; case studies with [Tripadvisor](https://qdrant.tech/blog/case-study-tripadvisor/), [HubSpot](https://qdrant.tech/blog/case-study-hubspot/), [customers page](https://qdrant.tech/customers/) | CSM 2,640 (`mod` 324, `action` 331, `state/{plan,apply}` 1,985); glue 280; raft host `consensus_manager.rs` 1,047 + `src/consensus.rs` 1,123 | CSM: 0 async, 0 `unsafe`, 0 locks, 0 atomics, 30 `expect`. Host: one OS thread owns `RawNode`, 15 `Mutex`/`RwLock` sites around persistent state; apply reaches the data plane via `block_on` (host contract) | **yes** |
| 2 | **delta-rs commit loop + conflict checker** (accepted; phase 0 in §3) | 3.35K stars; `deltalake` PyPI 9.16M/month; `deltalake-core` 0.82M recent; used by [Polars `write_delta`](https://docs.pola.rs/api/python/stable/reference/api/polars.DataFrame.write_delta.html), [Dagster](https://docs.dagster.io/integrations/libraries/deltalake), [Microsoft Fabric Python notebooks](https://learn.microsoft.com/en-us/fabric/data-engineering/using-python-experience-on-notebook), [kafka-delta-ingest](https://github.com/delta-io/kafka-delta-ingest) | 2,036 (loop module 876, checker 568, protocol checker 295, read-set predicates 168, committer 129) + ≤ 730 log-store glue | 0 `unsafe`, locks, atomics; one async loop per writer with 6 host awaits per attempt and no spawn; writers are separate processes over one object store | **yes** |
| 3 | **Materialize persist** `state.rs` + `trace.rs` + CaS retry loops | 6.4K stars; [customer stories](https://materialize.com/customer-stories/) (Bilt, Neo Financial, Nanit, Vontive, Zepz); Timely's production host. **BSL 1.1** (change date 2030-11-03) | state 2,129 + trace 1,613 = 3,742 (unchanged since round 7); `machine.rs` 972, `apply.rs` 553, `gc.rs` 492 | state/trace: 0 `unsafe`, locks, atomics, 2 `async fn`. Retry loops async without interior concurrency. `Antichain`/`Lattice`/`Codec64` generics to concretise | **stretch** |
| 4 | **Restate `sdk-shared-core` VM** (durable execution, SDK side) | Restate 4.65K stars; shared by the TS (npm 1.29M/month), Python (PyPI 0.29M/month) and Rust (crate 0.93M recent) SDKs, plus Go and Ruby per its README; named production users not verified this round | `src/vm` 4,090 (3,755 at `511152be`; grew with protocol V8) | 0 async, locks, atomics, `unsafe`; a synchronous VM fed bytes and notifications | **yes** |
| 5 | **tikv/raft-engine** (TiKV's Raft log store: group commit + recovery) | Every current TiKV deployment: `raft-engine.enable` defaults to `true` ([TiKV config docs](https://docs.pingcap.com/tidb/stable/tikv-configuration-file/)); repo 642 stars, crate 96K recent | crate 7,553; write/recover core ≈ 5.0K (`engine` 598, `write_barrier` 161, `memtable` 1,155, `log_batch` 901, `file_pipe_log` 1,590, `pipe_log` 138, `purge` 468) | No async. Lock-based group commit (leader/follower `WriteBarrier`, 6 `unsafe` raw-pointer list to rewrite as safe slots), `RwLock`ed memtables, a purge thread; crate-wide 34 `unsafe` (mostly allocator and file env), 79 atomics (mostly counters) | **stretch** |
| 6 | **SlateDB WAL writer fencing + manifest** | 3.6K stars; `slatedb` 1.56M recent; [adopters list](https://github.com/slatedb/slatedb#adopters) includes Dropbox, Prisma, Responsive, ZeroFS, s2-lite, Tensorlake | `wal/` 2,864 + `fence` 116 + `wal_replay` 139 + `wal_reader` 116 + `manifest/store` 552 = 3,787; with `manifest/mod` 4,909 | Async (`wal/` 70 `async fn`, 8 `Mutex`, 2 atomics), object store as host, no `unsafe` | **stretch** |
| 7 | **tikv/client-rust transaction client** (the client half of Percolator) | 431 stars; `tikv-client` 129K recent + SurrealDB's fork [`surrealdb-tikv-client`](https://crates.io/crates/surrealdb-tikv-client) 142K recent (SurrealDB's TiKV backend); OpenDAL's TiKV service | `transaction.rs` 1,157 + `lock.rs` 652 + `requests.rs` 801 + `buffer.rs` 326 + `client.rs` 202 = 3,138; + `request/plan.rs` 1,254 (retry and region-error executor) | Async-heavy (transaction dir 70 `async fn`, 209 `.await`); one transaction is a sequential `&mut self` object; secondaries commit as parallel futures; 6 atomics, 3 `Mutex`, 0 `unsafe` | **yes** (padding risk) |
| 8 | **Temporal sdk-core workflow machines** | The largest reach in the slice: `temporalio` PyPI 38.1M/month, `@temporalio/core-bridge` npm 15.8M/month, `temporalio-sdk-core` 3.2M recent; [users page](https://temporal.io/in-use) names Netflix, Datadog, Coinbase, Replit, OpenAI, NVIDIA (which SDK each uses was not checked; Go and Java do not use this core) | `machines/` 7,146; a cut of `workflow_machines.rs` 1,606 + timer 229 + activity 723 + local activity 719 + workflow task 233 + terminal machines ≈ 280 + dispatch ≈ 380 ≈ 4.2K | 0 async, `unsafe`, atomics in the machines; 4 `Mutex` sites; the machines are written in an `fsm!` macro DSL that a Verus port must expand | **stretch, leaning no** |

**1b. Property, spec and proof, bugs, performance, risks**

| # | Safety property | Spec source, proof cost, reuse | Bug evidence | Perf route | Main risks |
|---|---|---|---|---|---|
| 1 | (a) Replay safety: for every operation and every crash point *k*, applying the first *k* actions of its plan and planning again reaches the state of applying the whole plan once, and a partially applied operation is never rejected (the module's rule 1). (b) After every committed operation: each shard keeps at least one Active replica, transfers name existing replicas, shard keys exist. (c) With the raft-rs proof underneath: every peer applies the same operation sequence and reaches the same `ClusterState` | No external spec. Sources: the replay rules in `consensus_state_machine/mod.rs:1-19` and Qdrant's distributed-deployment docs; we write an abstract cluster-metadata model. **Cheap to moderate.** Reuses the Raft spec and the raft-rs refinement; Qdrant still pins raft-rs `aafb07c7` | [#11199](https://github.com/qdrant/qdrant/pull/11199) (2026-10-19, divergences found by the shadow run; the CSM created a missing shard key when resharding started); [#10885](https://github.com/qdrant/qdrant/issues/10885) → [#10887](https://github.com/qdrant/qdrant/pull/10887) (replica removal during transfer abort not replay-safe); open [#10894](https://github.com/qdrant/qdrant/issues/10894) (proptest: "replay after 6 of 8 actions was rejected"); open [#10966](https://github.com/qdrant/qdrant/issues/10966) (aliases not migrated to consensus); earlier #10643, #8917, #9760. Host lead: the Raft snapshot is labelled with the commit index (`consensus_manager.rs:1365-1366`, still at HEAD) | 3-node cluster: latency of consensus operations (create, update and delete collections, shard transfer, resharding), plus `vector-db-benchmark` to show the data path is unchanged; the CSM is off the data path | Switched on only on 2026-10-23 ([#11254](https://github.com/qdrant/qdrant/pull/11254)), one day after v1.20.0, so no release ships it yet; the data-plane bugs (#8103, #5271) stay out of scope; large config types (`CollectionConfigInternal`) must be abstracted |
| 2 | Single serial history; never overwrite a log entry; report consistency under ambiguous outcomes (at most once); write-serializability through the conflict rules; protocol compatibility (§3.3) | `PROTOCOL.md` (normative for log, actions, protocol evolution, domain metadata); conflict rules from Spark's `ConflictChecker`, which delta-rs mirrors; [Vanlightly's TLA+ model](https://github.com/Vanlightly/table-formats-tlaplus/tree/main/delta-lake/basic_cow) (bounded, snapshot isolation). **Moderate.** No reuse of our specs | [#3665](https://github.com/delta-io/delta-rs/issues/3665) open, half fixed by `e9795441` (2026-09-23); [#3622](https://github.com/delta-io/delta-rs/issues/3622) (Python binding, outside the core); D1 and D2 at HEAD (§3.5); `b19e48f8` (2026-10-13, vacuum deleted deletion-vector files still referenced; outside the core) | `crates/benchmarks` (`write`, `merge`, `latency_store`) + N concurrent appenders on MinIO | AI-assisted contributors are auditing the checker now (§5); DataFusion predicate semantics trusted; kernel fork (`buoyant_kernel`) churn; catalog-managed commits landing |
| 3 | `upper` and `since` monotone, `since` ≤ every live hold; every command's result agrees with the linearized CaS log across indeterminate retries; GC never deletes a blob reachable from a state at or after `seqno_since`; merges preserve the accumulation beyond `since` | `doc/developer/design/20220330_persist.md` ("Persist is a deterministic state machine") and the read-holds design doc; we write the model. **Moderate to hard** (spine accumulation). No reuse; shares the host with Timely | [#38460](https://github.com/MaterializeInc/materialize/commit/9c45b1ea67) (2026-09), [#36740](https://github.com/MaterializeInc/materialize/commit/1f5d5df538) (2026-05), [#35554](https://github.com/MaterializeInc/materialize/commit/b33ffcb977) (2026-03), 2022 family; lead L1 (round 7) still at HEAD: `compare_and_downgrade_since` checks the opaque before "already applied" (`state.rs:2026`); incremental compaction on by default since 2026-10-13 ([`acda8937`](https://github.com/MaterializeInc/materialize/commit/acda893797)) | `persistcli open_loop` and the `persist-client` benches (`benches.rs`, `plumbing.rs`, `porcelain.rs`) over Postgres/CRDB consensus and file/S3 blobs | BSL (a research port is non-production use; the artifact keeps the licence); issue tracker private, so evidence comes from commit messages; generic-heavy types. 3-week cut: `state.rs` + the retry loops with the trace abstracted as a multiset of batches (≈ 3.6K); `trace.rs` later |
| 4 | A journaled `run` is never executed again; every completion or signal reaches the right handle exactly once, in protocol order, live and on replay; a replay mismatch ends the stream with the prescribed error; eager and lazy state reads agree | In-repo `service-invocation-protocol.md` (normative prose; V8 since 2026-10-09). **Moderate.** No reuse | [#99](https://github.com/restatedev/sdk-shared-core/issues/99) → [#101](https://github.com/restatedev/sdk-shared-core/pull/101) (2026-10-27: a second delivery of a named signal overwrote the first, which was lost, also on replay); [#95](https://github.com/restatedev/sdk-shared-core/pull/95) (2026-08: cancellation cancelled compensation calls); [#92](https://github.com/restatedev/sdk-shared-core/pull/92) | Restate server `benchmarks/` and SDK load tests with the verified core crate swapped into the Rust SDK or the TS SDK's build | Downloads overstate users; the theorem is SDK-side only; protocol churn (V8, journal replay disabled in #100) |
| 5 | After any crash, the recovered state is the state after a prefix of the write sequence that contains every write acknowledged with `sync = true`; reads return the latest write; compaction and purge never drop entries above the compacted index; atomic groups are all-or-nothing | We write a sequential multi-group log-store spec with a file-system crash contract. **Cheap to moderate**; the work is the linearization of concurrent group commit at the barrier, and recovery | [#395](https://github.com/tikv/raft-engine/issues/395) (2026-03: `Engine::sync()` never reached disk; fixed by #400, 2026-05-07); [#315](https://github.com/tikv/raft-engine/issues/315) (2023, atomic group data loss); open [#407](https://github.com/tikv/raft-engine/issues/407) (recycled files leaked after an unclean shutdown), open #350 (discontinuous file sequence) | raft-engine's `stress` tool, then TiKV with the verified engine on our TiKV perf setup (go-ycsb, sysbench) | Low churn and few recent bugs; file format and codec trusted; the barrier rewrite must keep group-commit throughput (#353). Completes a TiKV story: raft-rs, the transaction layer, the Raft log store |
| 6 | A superseded writer never makes a write durable and visible after a newer writer's fence; every acknowledged durable write is recovered by replay; GC never deletes WAL above the replay boundary | The authors' FizzBee model [`specs/fizzbee/WalProtocol.fizz`](https://github.com/slatedb/slatedb/blob/main/specs/fizzbee/WalProtocol.fizz) (495 lines, replay and probing added 2026-05) and RFC 0001. **Moderate.** Shares only the put-if-absent object-store contract with delta-rs | [#1622](https://github.com/slatedb/slatedb/issues/1622) (closed 2026-05, "slatedb can lose flushed writes"); [#352](https://github.com/slatedb/slatedb/issues/352) (2024, fencing ignored stalled writers); #1420 (WAL replay panic); compaction-view bugs (#2132, round 7); open #2192 is liveness | `slatedb-bencher` | Pre-1.0 (v0.18.0); Specula already modeled its compaction; async-heavy; the adopters list is self-reported |
| 7 | The client side of Percolator: secondaries are never committed before the primary; a transaction that may have committed is never reported as failed; lock resolution follows the primary's status; `commit_ts` > `start_ts` and ≥ `min_commit_ts` | **Our TiKV Percolator spec and its client contract** (proved). **Cheap** | [#555](https://github.com/tikv/client-rust/pull/555) (2026-08: an undetermined apply result at a commit point was retried like a transient error, so "failed" could be claimed for a durable commit); [#556](https://github.com/tikv/client-rust/pull/556) (shared locks resolved against transaction 0); [#561](https://github.com/tikv/client-rust/pull/561) (expired async-commit locks never recovered; a conflicting-commit-ts merge panicked); [#547](https://github.com/tikv/client-rust/pull/547) (prewrite locks left after a pessimistic rollback) | Our TiKV cluster setup, driven by a YCSB-style Rust driver or SurrealDB's benchmark with the TiKV backend | Padding: same spec and server as the TiKV case; modest impact; the async fan-out needs a contract |
| 8 | A result delivered to workflow code belongs to the right command, live and on replay; commands produced on replay match the history; a mismatch is reported as nondeterminism, never silently accepted | Temporal API protos and history-event docs (prose); we write the model. **Moderate to hard.** No reuse | Steady replay bugs: open [#1749](https://github.com/temporalio/sdk-rust/issues/1749) (2026-11-03), [#1694](https://github.com/temporalio/sdk-rust/issues/1694), open [#1613](https://github.com/temporalio/sdk-rust/issues/1613), [#1616](https://github.com/temporalio/sdk-rust/issues/1616), #1618, #1645, #1620 | [`temporalio/omes`](https://github.com/temporalio/omes) load generator with the Python or TS SDK on a patched core | Size; the `fsm!` DSL; prose-only spec; the history semantics live partly in the server |

**Picks for the remaining slots, from this slice.** Qdrant's CSM (1) and delta-rs (2) fit 3 weeks and have
strong impact. Restate's shared core (4) is the cleanest fit, with a fresh bug, but less impact. Materialize
persist (3) has the best bug record but needs a cut to fit. raft-engine (5) is the one that extends a story we
already have (TiKV).

---

## 2. Evidence notes for the top candidates

### 2.1 Qdrant `ConsensusStateMachine`

- **What changed since round 7.** Round 7 saw the CSM as a shadow checker (PR #10469). On 2026-10-23
  [#11254](https://github.com/qdrant/qdrant/pull/11254) replaced `perform_collection_meta_op` and the other
  apply handlers with it ("main consensus logic switch"). v1.20.0 was released the day before, so no release
  contains the switch yet.
- **Interface.** `ConsensusStateMachine::plan` evaluates an operation against `ClusterState` without changing it.
  It returns ordered `Action`s and the response. Storage executes the actions, then advances the cached state with
  `ClusterState::apply_action`, which "cannot fail" (`mod.rs:1-19`).
- **Why the shape fits.** The module states its own refinement obligation: "applying the first N actions
  reproduces state left by a crash after N writes", and "never reject a partially applied operation". A ghost log
  of applied actions is the natural instrument for this. The 30 `expect`s become proof obligations.
- **The proptest found what the proof would check.**
  - [#10885](https://github.com/qdrant/qdrant/issues/10885) and the still-open
    [#10894](https://github.com/qdrant/qdrant/issues/10894) are failures of `replay_after_crash_converges`. One
    fails with "replay after 6 of 8 actions was rejected before reaching the goal: Shard 1 must have at least one
    active replica".
  - #10887 fixed one path. Whether #10894 is the same path was not established.
- **Host.** `src/consensus.rs` and `consensus_manager.rs` drive raft-rs from one thread: persist, send, apply.
  - The raft-rs proof carries over. The new obligations are the host contract (persist before send, apply in log
    order) and the snapshot lead, which is still present. `Storage::snapshot` builds data from the current applied
    state but sets `index = hard_state.commit` (`consensus_manager.rs:1340-1381`, two TODOs there).
  - `apply_snapshot` now invalidates the CSM (`:691`), a new interaction to check.
- **Novelty.** No public code-level proof or formal model of Qdrant's consensus layer was found. The search
  returned nothing on Qdrant.

### 2.2 Materialize persist (refresh of round 7 §4.2)

- `state.rs` and `trace.rs` have had no logic change since round 7 (3,742 code lines again). The only commits
  touching `state.rs` since 2026-09-01 are #38460, a metrics change and the default flip of incremental
  compaction ([#39782](https://github.com/MaterializeInc/materialize/commit/acda893797), 2026-10-13). The flip puts
  the incremental-compaction path (the TOC/TOU fix `4e5774c503` of 2025-10) in production by default.
- Lead L1 is unchanged at HEAD. `compare_and_downgrade_since` (`state.rs:2004-2033`) returns a mismatch on
  `reader_state.opaque != expected` before checking whether the requested downgrade is already in place. This is
  the order #38460 fixed in `compare_and_evolve_schema`.
- The licence is BSL 1.1 with an additional use grant. Copying, modification and non-production use are allowed.
  A research port and a benchmark run are non-production use, and the published port must carry the BSL. This is
  not a blocker, but it should be stated.

### 2.3 Restate `sdk-shared-core` (refresh of selection.md §4.4)

- [#99](https://github.com/restatedev/sdk-shared-core/issues/99) (found while investigating restate#5521) is the
  kind of bug the theorem "every notification reaches its handle exactly once" rejects:
  - `AsyncResultsState::ready` is a `HashMap` keyed by `NotificationId`;
  - two deliveries of `SignalName("ping")` collide, and the first is lost;
  - the same queue is used on replay.
- Fixed in 8.2.0 (2026-10-27). The code grew to 4,090 lines with service protocol V8 (#98, 2026-10-09).
  "Disable journal replay" (#100) changes what replay means and must be read before writing the spec.

### 2.4 tikv/raft-engine

- The repository is quiet (last feature commit 2026-09-10; releases stop at 0.4.2, 2024-04). TiKV consumes it
  as a git dependency.
- #395 is the notable recent bug. `Engine::sync()` built an empty `LogBatch`, and `write()` returns early on an
  empty batch, so `sync()` never reached disk. Fixed 2026-05-07. Whether TiKV relies on `sync()`, rather than
  `write(batch, true)`, on any durability path was not checked.
- `write_barrier.rs` documents that it "relies heavily on unsafe codes": a raw-pointer linked list of waiting
  writers, plus an `unsafe impl Send`. Replacing it with an index-based slot vector changes no protocol decision.
  This is the "small amount of `unsafe` that can be rewritten" case.

### 2.5 SlateDB

- New since round 7: the authors' FizzBee specs. `WalProtocol.fizz` models writer epochs, fence objects written
  with create-if-absent into the next WAL slot, fence validation, replay and GC behind `replay_after_wal_id`.
  `SequencedMetadataBoundary.fizz` models RFC 0026's GC boundary. They are a source, not a proof (route A
  applies).
- The fencing protocol is the object-store analogue of delta-rs's commit (put-if-absent on numbered objects). A
  shared host contract is cheap. A shared spec is not: the properties differ.

### 2.6 tikv/client-rust

- The 2026 fixes come from one contributor stream that ports client-go's behaviour (#555 cites `region_request.go`).
  They are precisely client-side Percolator safety. Our TiKV case already has a written client contract (the
  give-up and client rules from the PL line). Refining client-rust against it is the cheapest proof in this slice.
- The objection is padding. It is the same protocol and the same server, and its impact rests on SurrealDB's TiKV
  backend, which uses a fork (`surrealdb/tikv-client`) whose divergence from upstream was not measured.

---

## 3. delta-rs phase 0 (accepted candidate)

### 3.1 Files that form the commit protocol at `460c9040`

| File | Code (non-test) | Role | In the verified core? |
|---|---|---|---|
| `crates/core/src/kernel/transaction/mod.rs` | 876 | `CommitData`, `CommitBuilder`, `PreparedCommit::into_future` (the retry loop, `:799-1048`), `PostCommit` | Yes: the loop and the commit decision. `CommitData` metadata normalisation can be trusted |
| `kernel/transaction/conflict_checker.rs` | 568 (lines 1-741) | `TransactionInfo` (read predicate, read files, read app ids), `WinningCommitSummary`, `ConflictChecker::check_conflicts` (6 checks, `:421`), `can_downgrade_to_snapshot_isolation` | Yes, all of it. It is synchronous apart from loading the winning commit |
| `kernel/transaction/protocol.rs` | 295 | `ProtocolChecker::can_write_to` (`:231`), `can_commit` (`:260`) | Yes |
| `kernel/transaction/state.rs` | 168 | Read-predicate evaluation over file statistics (feature `datafusion`) | The interface yes; DataFusion's evaluation is trusted as a pure predicate |
| `logstore/committer.rs` | 129 | `Committer` trait (new, #4710, 2026-09-27) and `FileSystemCommitter`: maps the store's answer to `Committed`/`Conflict`/error | Yes: lead D1 lives here |
| `logstore/mod.rs` (`get_latest_version` `:796`, `write_commit_entry` `:903`, `abort_commit_entry` `:931`), `default_logstore.rs` | ≈ 150 of 676, + 53 | Version discovery and the temporary-file commit path | The glue yes; listing is a host contract |

**Total: about 2.0K code lines** (2,036 counted), at most 2.8K with all of `logstore/mod.rs`. The old commit loop
was 250 lines and the checker 700 non-test lines (round 7). The S3 DynamoDB lock store is gone (#4464,
2026-05), so S3 commits now rely only on conditional PUT.

### 3.2 Shape and boundary

- **No `unsafe`, locks or atomics.** The loop is one `async` block per writer with no spawned task.
- **Host awaits per attempt.** Each attempt makes six host calls:
  - `get_latest_version`;
  - per intervening version, `WinningCommitSummary::try_new` (reads that commit) and `conflict_read_set`;
  - `read_snapshot.update`;
  - `committer.commit`;
  - `committer.abort` on failure.

  Each is an object-store read or write, so the loop runs as a sequential step function between awaits, as our
  other async hosts do.
- **Concurrency.** Concurrency between writers is distribution, not shared memory: N writer processes and one
  store.
- **Host contracts (trusted, written down):**
  - **Object store.** `put_opts(PutMode::Create)` and rename-if-not-exists form a per-key put-if-absent register.
    It returns `Ok` (this request landed), `AlreadyExists`, or an error whose effect is unknown.
    - The `AlreadyExists` contract must be stated with retries in mind. In `object_store` v0.13.2
      (`src/client/retry.rs:405-411`) any 5xx, 429 or 408 response is retried whatever the request's
      idempotency. The `idempotent` flag only gates transport timeouts (`:435-441`). So `AlreadyExists` can mean
      "an earlier attempt of this same request landed".
  - **Listing.** `get_latest_version(start)` returns a version between `start` and the true latest.
  - **Snapshot replay.** Through `buoyant_kernel`, a fork of delta-kernel-rs, 0.28, the snapshot at v is the
    replay of `log[0..v]`.
  - **Predicates.** DataFusion predicate evaluation is a pure function of file statistics and partition values.
  - **Operations and data files.** Parquet data files, and the operations (write, merge, delete, optimize) that
    supply `(actions, read predicate, read files, read_whole_table)`.
- **Out of scope for the first cut:**
  - checkpoint writing (#3049 class);
  - log cleanup;
  - vacuum (`b19e48f8`, 2026-10-13: full vacuum deleted deletion-vector files still referenced; open
    [#3392](https://github.com/delta-io/delta-rs/issues/3392));
  - catalog-managed commits (`cff940e7`, 2026-10-14, read side only for now).

  Vacuum is the natural second step: its property, "never delete a file referenced by a snapshot inside the
  retention window", is crisp.

### 3.3 Properties to state

Each property below is anchored to `delta-io/delta` `PROTOCOL.md` at `6a62fd86`.

1. **Single serial history.** "A table has a single serial history of atomic versions, which are named using
   contiguous, monotonically-increasing integers" (Delta Table Specification). Also: "Writers MUST never
   overwrite an existing log entry" (Additional Requirements for Writers, Creation of New Log Entries). Cheap,
   given the put-if-absent contract.
2. **Report consistency.** This is ours: the protocol leaves it to the writer, and it follows the `Committer`
   doc's "exactly one caller can commit a given version, every other caller receives `Conflict`".
   - `Ok(PostCommit { version: v })` means `log[v]` is this transaction and no other version holds it.
   - `CommitConflict` or `MaxCommitAttempts` means no version holds it.
   - Any other error means at most one version holds it.

   Lead D1 breaks the "at most one" clause. Cheap to state; the proof needs the fix.
3. **Serializable writes.** Overview: "Serializable ACID Writes"; the default isolation is WriteSerializable.
   The operational rules are Spark's `ConflictChecker`, which delta-rs mirrors.
   - A transaction committed at v, having read version r, passes when, against every commit in `r+1..v-1`:
     (i) no file it read or removed was removed; (ii) no added file matches its read predicate, unless the
     snapshot-isolation downgrade for `dataChange = false` applies; (iii) no metadata or protocol change happened;
     (iv) no `txn` appId it carries was updated.
   - Theorem: the committed history is equivalent to the serial order of versions.
   - **Moderate.** It needs a commutation lemma over abstract file sets and opaque predicates. The argument is per
     commit; there is no induction over interleavings beyond the register.
4. **Protocol evolution.** A writer commits only if it supports the protocol (versions and `writerFeatures`)
   in force at v-1 (Protocol Evolution). This is #3665's property. Cheap.
5. **One action per reconciliation key in an entry.** "A single log entry MUST NOT include more than one action
   that reconciles with each other" (Delta Log Entries requirements). Cheap.
6. **Domain metadata.** "Two overlapping transactions conflict if they both contain a domain metadata action for
   the same metadata domain" (Domain Metadata). delta-rs does not check this. It is unreachable today because
   `protocol.rs` does not list `domainMetadata` as a supported writer feature, so `can_commit` refuses such tables.
   State it as a guarded obligation.

Transaction identifiers need no separate property. The protocol "only ensures that the latest version for a given
appId is available" and does not require monotonicity. Idempotent sinks rely on property 3(iv).

### 3.4 Status of the known lost-write bugs (verified 2026-11-03)

- **[#3622](https://github.com/delta-io/delta-rs/issues/3622)** "Concurrent overwrite doesn't fail conflict
  checking". Opened 2025-07-25 against Python 0.22.3 and **closed** the same day by the reporter as fixed by
  [PR #3515](https://github.com/delta-io/delta-rs/pull/3515) (merged 2025-06-18).
  - The cause was in the Python binding (`python/deltalake/writer/writer.py`): the writer forced a table update
    before writing. This replaced the snapshot the application had read, so the conflict check compared against
    the wrong read version.
  - For us this is a **precondition of the core** ("the read snapshot handed in is the one that was read"), outside
    the verified scope. It is not evidence for the core. It is a contract-exposed example.
- **[#3665](https://github.com/delta-io/delta-rs/issues/3665)** "`check_protocol_compatibility` doesn't correctly
  handle concurrent changes to the write protocol". Opened 2025-08-08 against 0.27.0 and **still open**.
  - Half 1: the writer-version comparison ran the wrong way (`win_write < curr_write`). It was corrected on `main`
    by 2026-09-20; the commit was not identified.
  - Half 2: feature sets were not compared. Fixed by `e9795441` (#4778, 2026-09-23).
  - The thread states that `python-v1.6.3` and earlier carry both halves.
  - Still open: the same-domain domain-metadata rule (property 6), unreachable today.
  - Inside the scope, with legal input and known affected versions: **evidence**, and a re-injection target for
    property 4.
- **Related, closed:** #2509 (an error was reported although the delete was performed, the ambiguous-outcome
  symptom), closed 2026-09-22 with a regression test only (#4769). #2609 and #2279 have the same symptom.
- **Recent checker churn.** All fixed: `6f105c61` (2025-12, Scala parity for deletes with
  `dataChange = false`), `e9795441`, and `d6798926` + `ab206537` (2026-10-22, optimize's read set; spurious
  conflicts, not lost writes).

### 3.5 Leads at HEAD (read, not run)

**D1: ambiguous conditional PUT, duplicate commit.** Confirmed by reading at `460c9040` and `object_store`
v0.13.2.
- **Path.** `committer.rs:145` maps `AlreadyExists` to `Conflict { version }` without checking whether the
  existing object is this attempt's own payload. The loop then retries (`mod.rs:988-997`), loads the
  "winning" commit (its own) and runs the checker against it.
- **Who is exposed.** Two cases:
  - A blind append is compatible with itself, so it commits again at v+1 and duplicates its rows.
  - An operation that removes files conflicts with its own removes and reports `CommitConflict` for a commit that
    landed.
- **Mitigation.** A transaction that carries a `txn` appId conflicts with its own landed commit
  (`conflict_checker.rs:656-670`; `read_app_ids` come from its own actions). So kafka-delta-ingest-style
  idempotent writers are safe, and plain `write_deltalake(mode="append")` is not.
- **Fix hint.** The schema already has `commitInfo.txnId` (`kernel/models/fields.rs:75`), but
  `TransactionInfo.txn_id` is always `""` (`conflict_checker.rs:161,185`). Own-commit recognition is simply not
  implemented.
- **Other implementations.** lance fixed this class (#7722, #8123); tikv/client-rust fixed its RPC analogue
  (#555).
- **Witness plan.** An `ObjectStore` wrapper that applies a create-only PUT and then returns 503. No delta-rs
  issue about this was found.

**D2: the version-0 race skips conflict checks.** Confirmed by reading.
- **Path.** When version 0 is taken (`mod.rs:836-845`, from #3513, merged 2025-12-09), the loop loads the latest
  snapshot and continues with `read_snapshot = latest`. The test `latest_version > read_snapshot.version()` is
  then false, so no conflict check runs against versions 1..latest.
- **Effect.** The creating writer's Metadata and Protocol actions commit on top of the other creator's table.
- **Not established.** Harm is not established; it depends on whether the operation's own schema checks catch a
  mismatch.

### 3.6 Is there a one-spec, many-implementations opportunity?

- **iceberg-rust at `0ebe240a`.**
  - `transaction/` is 1,691 lines. It implements only `FastAppend`, snapshot expiry and metadata updates; no
    overwrite or row-delta validation action has been merged.
  - The REST catalog (2,562) leaves the compare-and-swap to the catalog server. Glue (993) and SQL (1,030) do it
    client-side.
  - Round 7's lead I1 is still at HEAD: Glue maps `ConcurrentModificationException` to a retryable error
    (`glue/src/catalog.rs:913-917`) without checking whether the commit landed.
  - As an instance of a shared spec it is degenerate: blind appends plus `AssertRefSnapshotId`. It costs 1–2 days
    and adds a second implementation only nominally. Note also that `pyiceberg-core`'s 3.8M/month PyPI downloads
    are not this commit path; PyIceberg commits in Python.
- **lance at `e82996d9`.**
  - Sizes: `io/commit.rs` 1,757, `conflict_resolver.rs` 2,889, `lance-table` `transaction/` 6,058
    (`conflicts.rs` 952), commit handlers 2,672. The minimal instance (loop, resolver, conflict table) is about
    5.6K.
  - It is the richest bug source of the three. At least 15 commits titled "fix" touched `conflict_resolver.rs` in
    October 2026 alone, for example #10512 (metadata loss from concurrent column projections) and #10502 (appends
    accepted after a concurrent column replacement).
  - Over the 3-week budget on its own. A **stretch second instance** after delta-rs.
  - Impact: 7.2K stars, `lancedb` 7.7M/month and `pylance` 3.4M/month on PyPI.
- **What a shared spec would share.** The versioned put-if-absent log with ambiguous outcomes, properties 1 and 2,
  and the serializability lemma given a sound conflict predicate.
  - The conflict predicate is format-specific, and proving it sound is where the work is. Padding risk is
    therefore moderate: the second instance is cheap only in the loop.
  - Recommendation: delta-rs as the case. lance as a second instance if a slot opens. iceberg-rust not counted
    as a case.
  - Vanlightly's [TLA+ and FizzBee models](https://github.com/Vanlightly/table-formats-tlaplus) of Delta,
    Iceberg, Hudi and Paimon are a common source for the abstract spec. They are bounded, and their consistency
    checker records a linearized per-row history, in effect a ghost log.
- SlateDB's WAL, Arroyo's epoch records and Materialize persist share only the conditional-write host contract,
  not a spec.

### 3.7 Prior verification

- delta-rs had a [Stateright model](https://microsites.databricks.com/sites/default/files/2022-07/Ensuring-Correct-Distributed-Writes-to-Delta-Lake-in-Rust-with-Formal-Verification.pdf)
  of the S3 atomic rename with the DynamoDB lock, added by PR #540 (2022). The `proofs/` directory was removed on
  2025-11-12 (`fa028860`, "no longer used"), and the protocol it modeled was removed in #4464. It was a bounded
  model of a different commit path, not of the checker. It must be cited.
- Vanlightly's Delta TLA+ model covers copy-on-write Add/Remove only, without the checker's rules.
- No public code-level proof of delta-rs's commit loop or conflict checker was found.

### 3.8 Phase-0 verdict: go

A 3-week plan:
- **Days 1–3.** The spec and properties 1–5 proved at the spec level.
- **Days 4–8.** A near-verbatim port of the checker, the protocol checker and the committer. The loop is
  restructured as a step function between the six host calls, with the action types under ghost views.
- **Days 9–12.** The refinement proof. D1 should appear as an undischargeable obligation of property 2 until the
  committer recognises its own payload. D2 should appear as one of property 3.
- **Days 13–15.**
  - D1 and D2 witnesses.
  - Performance: `crates/benchmarks` (`write`, `merge`, with `latency_store`), plus N concurrent appenders
    against MinIO, original against verified. The commit loop is a small share of a write, so the realistic
    risk is in the port, not in the ghost state.

The main risk is novelty. Outside contributors with AI assistance are reviewing exactly this checker (§5), so D1
and D2 should be witnessed in the first week.

---

## 4. Examined and not promoted

| System | Reason |
|---|---|
| lance (as its own case) | About 5.6K for the minimal commit core plus 6K transaction types; the best bug record, but over budget; kept as a second instance of the delta-rs spec (§3.6) |
| iceberg-rust | Append-only commit path; server-side compare-and-swap for REST; a degenerate instance (§3.6). Lead I1 still at HEAD |
| Vector `disk_v2` + end-to-end acks | 22.8K stars (Datadog), but 4,063 code lines with 63 `async fn` and 34 atomics in an mmap'd ledger shared by reader and writer tasks, plus 9 `unsafe`. The natural theorem ("no acknowledged record is lost") is false by design without fsync-before-ack (open #25639, #19599). #25440 was fixed on 2026-10-07; #26198 and #24215 are still open |
| Garage layout versioning and table sync | 4.8K stars (GitHub mirror), AGPL. Layout 2,075 lines, mostly pure (`version.rs` 771, `history.rs` 204), but the ack/sync trackers use atomics and the table sync is async (2,506). Main bug (#495) fixed in 2024; open #1542 is a merge-commutativity issue. Medium impact; runner-up |
| Meilisearch index-scheduler autobatcher | 59.8K stars, the largest repository here. `autobatcher.rs` 516 + `create_batch.rs` 852, pure. The property "a batch equals sequential processing" fits the method, but the semantics live in the host (milli), it is single-node, and its safety bug record is thin (open #4340, #5079). Possible 1-week mini case, not a main one |
| RisingWave barrier/checkpoint | The sub-core is 6.3K and rewritten monthly (round 7); over budget and a moving target |
| Neon safekeeper | The public repository is frozen: 12 commits since 2025-08-01, the last a docs typo fix (2026-08-31); the proposer is C |
| Arroyo `arroyo-state-protocol` | The new protocol is still unreleased (last release v0.15.0, 2025-12-01); the crate has been untouched since 2026-09-09, so round 7's reproduced epoch-claim lead stands. Impact through Cloudflare Pipelines cannot be verified |
| Apache Iggy (server, consumer groups) | VSR (shipped in server-0.9.0, 2026-09-18) belongs to the consensus slice. The partition plane is async with io_uring `unsafe`; the 779-line consumer-group state machine has a mostly liveness record (round 7) |
| Fluvio | Dormant: since 2026-03 only dependency bumps and one clippy fix on `master` |
| Quickwit metastore / control plane | Replication removed in 2026-08 (#6688); the sequential 1.4K sub-core's bugs are mostly liveness (round 7) |
| GreptimeDB procedures and region failover | Async `State::next` procedure chains over shared KV, about 16K for migration and repartition, no spec and no fencing (round 7); still very active (6.8K stars) |
| Databend (fuse commit, meta) | The table-commit decision sits inside async pipeline processors (`common/processors/sink_commit.rs`) over the openraft-based meta service; databend-meta itself is an openraft host (8 stars) |
| SurrealDB | BSL; transactions delegated to the KV engines; public `main` quiet (round 7). Its TiKV path is covered by row 7 through its client fork |
| Turso MVCC, redb | Turso: lock-free skip map (round 7). redb: `page_store` 7,778 lines with 41 `unsafe` and 113 atomics; crash safety rests on page-allocator detail |
| InfluxDB 3 catalog and WAL | The catalog is 35.7K lines; multi-node is in the closed Enterprise edition; the Core WAL (1.6K) is single-writer |
| RustFS | 35.7K stars but 1.0.0 only since 2026-09-16 (after about 100 alpha and beta tags) and a very large async erasure-coded store; no small core |
| tantivy commit and segment management | About 1.7K, lock-based (16.4K stars, 5.2M recent downloads), but no spec source and its commit or corruption bugs date from 2020–21 |
| PgDog two-phase commit | A 1,426-line coordinator with a fresh bug run in its 2PC WAL (#1535: checkpointer removed the segment holding a transaction identity, 2026-09; #1910; #1904), and a cheap proof via Lamport–Gray `TwoPhase`. But it is young (created 2024-12, v0.1.63), AGPL, and its README names no production users. Keep as a bug-hunt option |
| Feldera, s2-lite, paimon-rust, Golem, Obelisk | Round 7 reasons stand: closed multihost coordinator, single-node and young, young port, about 100K async lines, no users |
| Lakekeeper, OpenObserve | Not measured this round. Lakekeeper (Iceberg REST catalog, 1.5K stars) would make the Iceberg instance non-degenerate on the server side; OpenObserve (22.8K stars, AGPL) was not examined |

---

## 5. Surprises

- **Qdrant made its new state machine authoritative 11 days ago.** The candidate round 7 saw as a shadow checker
  is now the apply path on `dev` (#11254), with its own replay-safety rules and a proptest that has already found
  replay bugs. It reuses our Raft proof underneath, and no release ships it yet.
- **delta-rs's checker is being audited with AI assistance right now.**
  - 44 of the 341 commits on `main` since 2026-08-01 carry a "Co-Authored-By: Claude" trailer, including the
    2026-10-22 optimize read-set fixes.
  - The #3665 thread is a running exchange between the reporter and a contributor who checks claims at specific
    commits.
  - Leads D1 and D2 may not stay unreported for long. This also strengthens round 7's point that bug-finding
    pressure is now high on popular Rust data systems.
- **The ambiguous-outcome class keeps returning.**
  - `object_store` 0.13.2 retries any 5xx whatever the request's idempotency, so `AlreadyExists` after a retry can
    be one's own write.
  - lance fixed this (#7722), and tikv/client-rust fixed its RPC form in 2026-08 (#555).
  - delta-rs has the `commitInfo.txnId` field that would detect it, but leaves it empty.
  - Related theory: an Isabelle/HOL impossibility result for recovery after a crash between a sink's acceptance
    and the source's checkpoint ([arXiv 2608.00501](https://arxiv.org/abs/2608.00501), model-level, no system
    named).
- **raft-engine's `sync()` was a no-op** until 2026-05 (#395): an empty batch returned before the fsync.
- **Temporal's Rust core has the largest reach of anything in this slice.** Its downloads (38M/month on PyPI,
  16M/month on npm) dwarf every database here. But 7.1K lines in a macro DSL with a prose-only spec does not fit
  3 weeks.
- **Neon's public repository is effectively closed.** The richest authors' TLA+ in the slice
  (`ProposerAcceptorReconfig.tla`) belongs to code that no longer changes in public.

## 6. Evidence boundary

- No lead in this file was run. D1, D2, the Qdrant snapshot lead and Materialize's L1 were read at the pinned
  commits.
- Issue descriptions were read, not reproduced.
- Production users are taken from vendor pages and project READMEs. They show deployment of the product, not of
  the specific commit or feature.
- Download figures include CI.
- "No public code-level proof found" means the web and repository searches above found none, not that none
  exists.

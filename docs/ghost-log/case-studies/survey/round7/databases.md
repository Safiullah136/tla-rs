# Round 7: distributed databases and storage, ranked by bug-finding potential (2026-10-05)

This note is one slice of round 7. It ranks Rust distributed databases and storage systems by how likely a
ghost-log refinement proof is to find real bugs in them, then judges each system's fit with the method
separately. The criteria are fixed in `../../selection.md` §1–§2 and are not restated. Earlier results are cited
and not redone:
- TiKV classic 2PC was judged conditional, and resolved-ts was rejected (`selection.md` §4.3, §4.9).
- SlateDB: `../slatedb.md`. raft-rs: `../tikv-raft-rs.md`. openraft: `../openraft.md`.
- Neon safekeeper and Turso MVCC: `../young-slot-candidates.md` §4 and its rejection table.

**How the scores work.** Each system gets four scores from 1 to 5:

| Score | Meaning |
|---|---|
| H | History of safety and correctness bugs in the protocol core |
| C | Churn, and large changes in the last 12–18 months |
| X | Complexity and notoriety |
| Fit | Fit with the method, judged against criteria 1–4 of `selection.md` |

"Bug potential" is H + C + X (at most 15), with ties broken by H. Fit is deliberately kept out of that sum. The
combined judgement is in §2.

**How the evidence was gathered.**
- Repositories were cloned blobless under
  `/tmp/claude-1017/-home-users-zihao-ghost-log-refinement/daa9cbac-b8a1-476c-94dd-5c732414f6cd/scratchpad/r7-db/<repo>`
  at the HEADs named in each section. Issue dumps and helper scripts are in the same directory.
- **Fix counts:**
  - Counted with `git log --since=12.months|36.months -- <core paths>`.
  - A commit counts as a fix if its subject matches `fix|bug|panic|race|stale|lost|inconsisten|corrupt`.
  - Each count is reported as "fixes / commits".
  - A count is a measure of activity. It is not a bug count.
- **Sizes** state their method each time:
  - "non-test": non-blank, non-comment lines, with trailing `mod tests` blocks removed;
  - "cloc": cloc code lines;
  - "physical": raw line counts.
- **Issue numbers** link to the repository named in the section. Unless marked "confirmed at HEAD", details were
  read from the issue or PR, not re-verified.
- **Leads** are labelled "lead" unless reproduced. One lead was checked against the authors' own TLA+ model
  (§3, Neon). None was reproduced against running code.
- No public code-level proof was found for any system in this slice.

---

## 1. Ranked table (by bug potential)

| # | System | Core path | Core size | H | C | X | Fit | H+C+X | Why |
|---|---|---|---|---|---|---|---|---|---|
| 1 | tursodatabase/turso (MVCC) | `core/mvcc` (+ `sync/engine`) | 22.1K cloc non-test (41.5K with tests); sync 17.3K | 5 | 5 | 5 | 1 | 15 | Hundreds of correctness issues: open isolation anomalies and lost acknowledged writes (#7603, #8079, #7486). ~780 MVCC commits/yr. Lock-free `SkipMap` with 150 `Atomic`: outside the method |
| 2 | risingwavelabs/risingwave (meta) | `src/meta/src/{barrier,hummock}` | 16.8K + 17.0K non-test (checkpoint control 6.3K) | 5 | 5 | 5 | 2 | 15 | Epoch, recovery and version-GC bugs every month; partial-graph and independent-checkpoint rewrites in 2026. Synchronous `CheckpointControl`, but huge and coupled to lock-based Hummock |
| 3 | qdrant/qdrant | `src/consensus.rs`, `lib/storage/.../consensus*`, `consensus_state_machine/`, `lib/collection/src/shards/{replica_set,transfer}` | 23.1K cloc excl. test files (raft driver 4.0K; new pure state machine 2.5K) | 5 | 5 | 4 | 3 | 14 | Hosts raft-rs. Repeated lost-update, stale-read and divergence bugs in shard transfer (#8103, #5271, #5298). A new sans-IO `ConsensusStateMachine` is landing now. Data plane is async + `Arc<RwLock>` |
| 4 | lance-format/lance | `rust/lance/src/io/commit{,.rs}`, `rust/lance-table/src/{transaction,io/commit}` | ~11K non-test (conflict matrix ~3.3K) | 5 | 5 | 4 | 3 | 14 | 80/182 fix commits in 12 months on the commit core; silent data loss (#6595, #5332, #7722, #8123) and rebase anomalies (#9217). Per-writer OCC with a synchronous conflict matrix |
| 5 | GreptimeTeam/greptimedb | `src/meta-srv/src/{procedure,region,handler}`, `src/common/{procedure,meta}` | ~76K cloc incl. tests (migration 6.5K, repartition 9.7K) | 4 | 5 | 4 | 2 | 13 | Repartition and Kafka-WAL data loss and duplication (#7678, #7561, #8862, open #9335). Async procedures over a shared KV; no spec, no fencing |
| 6 | tikv/tikv raftstore (v1) | `components/raftstore/src/store/{fsm/peer,peer,fsm/apply,peer_storage,entry_storage}.rs` | ~20K non-test (crate 50K) | 5 | 2 | 5 | 3 | 12 | Densest safety record in the slice: merge data loss, overlapping snapshots, stale reads, invalid leases. Open same-term two-leader issues (#3572/#9579) and an abort (#20000). Per-region FSM is the natural raft-rs host |
| 7 | tikv/tikv transactions | `src/storage/txn/{actions,commands}`, `src/storage/mvcc` | ~9.5K non-test | 5 | 3 | 4 | 2 | 12 | Atomicity and isolation bugs through 2026 (#18249, #18117, #19891). New shared-lock feature (~4.5K lines, Jan 2026; first semantic fix #20118). Conditional, as already established |
| 8 | neondatabase/neon pageserver | `pageserver/src/tenant/{remote_timeline_client*,upload_queue,mgr,timeline/detach_ancestor}`, `deletion_queue*` | 10.5K cloc incl. tests (of 88K) | 5 | 2 | 5 | 1 | 12 | Richest data-loss record in Neon (GC vs branches, stale generations, upload/delete races). Shared-memory multi-task code. Public repo frozen since 2025-07 |
| 9 | CurvineIO/curvine | `crates/metadata/curvine-raft`, `curvine-master/src/master/{journal,fs,meta}` | raft 6.7K + journal 3.2K + fs/meta 9.8K cloc incl. tests | 4 | 5 | 3 | 3 | 12 | Young raft-rs host; 109/202 fix commits in 12 months. Open id-reuse after failover (#957, #1716) and the raft-rs `hs.commit out of range` panic family. Acknowledges before the Raft commit (lead, confirmed by reading) |
| 10 | restatedev/restate (Bifrost replicated loglet) | `crates/bifrost/src/providers/replicated_loglet`, `crates/log-server`, `crates/types/src/replication`, `crates/metadata-server` | ~6K non-test protocol core (+3.8K metadata server) | 3 | 4 | 5 | 3 | 12 | Delos-style segmented log with flexible quorums, seal and repair. Seal-correctness and fsync-on-seal fixes; field evidence of log loss. The log-server worker is a single-threaded actor; the metadata server runs raft-rs |
| 11 | surrealdb/surrealdb | `surrealdb/{datastore,core/src/kvs,kvs,kvs-tikv}` (v3.3.0) | ~50K physical | 3 | 5 | 4 | 1 | 12 | 3.0 rewrite (+316K/−197K lines) and open lost-write bugs (#7473, #7472). Transactions are delegated to TiKV/RocksDB; its own logic is async KV loops |
| 12 | slatedb/slatedb (update) | `slatedb/src/{manifest,db_state.rs,compactor_state.rs,db_snapshot}` | ~5.6K non-test (`../slatedb.md`) | 4 | 4 | 3 | 3 | 11 | Since 2026-09-08: data loss after union-clone compaction (#2132), dropped unread views (#2134), open non-repeatable snapshot reads (#2097) |
| 13 | tikv/tikv raftstore-v2 | `components/raftstore-v2/src` | 19.8K non-test | 4 | 1 | 5 | 2 | 10 | 166 bugs filed in 2023, then dormant; not the default engine; async apply and `unsafe` |
| 14 | tikv/tikv in-memory engine | `components/in_memory_engine/src` | 6.8K non-test | 4 | 2 | 4 | 1 | 10 | 2024 addition with critical inconsistency bugs (#17645, #17114, #17018); concurrent skiplist; off by default |
| 15 | delta-io/delta-rs | `crates/core/src/kernel/transaction`, `crates/core/src/logstore/committer.rs` | 2.5K non-test (loop ~250, checker ~700) | 4 | 3 | 3 | 4 | 10 | Lost-write and conflict-check holes (#3622, #3665, #3049). Pure synchronous conflict checker, normative `PROTOCOL.md`. Unfixed ambiguous-PUT duplicate commit (lead D1, mechanism confirmed by reading) |
| 16 | neondatabase/neon storage_controller | `storage_controller/src/{service.rs,tenant_shard.rs,reconciler.rs,scheduler.rs}` | 23.7K cloc | 4 | 2 | 4 | 2 | 10 | Young (2024–25) with many split and reconcile races, mostly availability; shared-state async; frozen |
| 17 | apache/datafusion-ballista | `ballista/scheduler/src/state` | 11.1K non-test (AQE 6.1K) | 3 | 4 | 3 | 2 | 10 | AQE newly on by default; bugs mostly hangs; weak safety property; no spec |
| 18 | apache/paimon-rust | `crates/paimon/src/table/table_commit` | ~262 KB single file, young | 2 | 5 | 3 | 3 | 10 | OCC commit being ported from Java right now; the Java code is a reference to diff against |
| 19 | deuxfleurs-org/garage | `src/rpc/layout`, `src/table`, `src/util/crdt` | ~6K cloc | 4 | 2 | 3 | 2 | 9 | Read-after-write violation under layout change confirmed by its own Jepsen suite (#495); open CRDT-law violation (#1542) and production alias-uniqueness bug (#1441). Trackers live in `Arc<RwLock>` + atomics |
| 20 | tikv/tikv CDC | `components/cdc/src` | 5.0K non-test | 4 | 2 | 3 | 2 | 9 | CDC data loss and consistency bugs (#12717, #18016) and many panics; the incremental scan races the apply observers |
| 21 | tikv/tikv backup-stream | `components/backup-stream/src` | 8.9K non-test | 4 | 2 | 3 | 1 | 9 | PiTR data-loss record; open #19897 (a checkpoint can be published past durable data); fully async |
| 22 | neondatabase/neon safekeeper | `safekeeper/src/{safekeeper,state,control_file,control_file_upgrade}.rs`, `libs/safekeeper_api/src/membership.rs` (+ storcon `service/safekeeper_service.rs`) | 2.0K cloc non-test (+1.4K driver) | 3 | 2 | 4 | 3 | 9 | Code omits the term-sync step of the authors' reconfiguration spec. Removing that step from the spec breaks `ElectionSafetyFull` under TLC (§3). But the proposer is C and the repo is frozen |
| 23 | get-convex/convex-backend | `crates/database/src/{committer,write_log,snapshot_manager,...}.rs` | ~6.1K cloc | 2 | 4 | 3 | 3 | 9 | The committer is a single-task actor; the OCC conflict-check pipeline was reworked three times in Aug–Sep 2026. Single-node |
| 24 | databendlabs/databend-meta | `crates/server/{state-machine,leveled-store,service}` | applier 1.5K; server ~35K cloc incl. tests | 3 | 3 | 3 | 2 | 9 | Replica-divergence and read-your-writes bugs; open drift report #19794. Bugs sit in shared storage concurrency; openraft is covered elsewhere |
| 25 | clockworklabs/SpacetimeDB | `crates/{commitlog,durability,datastore,engine}` | ~25K cloc | 3 | 3 | 3 | 1 | 9 | No replication in open source. Worst 2026 bug (#5785, acknowledged transactions lost) was a missing directory fsync |
| 26 | TraceMachina/nativelink | `nativelink-scheduler/src` | 9.6K non-test | 3 | 3 | 3 | 1 | 9 | Mutex-based async scheduler plus Redis OCC; dedup race #2648; weak safety property |
| 27 | readysettech/readyset (replicators) | `replicators/` | not measured | 3 | 3 | 3 | 1 | 9 | "Dropped trailing write in Postgres group commit" (2026-06); core is async and coupled to dataflow |
| 28 | apache/iceberg-rust | `crates/iceberg/src/{transaction,catalog}`, `crates/catalog/*` | ~1.5K txn + 3.0K catalog non-test | 2 | 4 | 2 | 4 | 8 | Small and backed by a normative spec; Glue had no OCC check (#1868); validation actions are landing now; Glue ambiguous-commit lead (I1) |
| 29 | tikv/tikv resolved-ts | `components/resolved_ts/src` | 3.3K non-test | 3 | 2 | 3 | 1 | 8 | Mostly liveness; open #19495; rejected earlier for cross-thread hand-offs |
| 30 | tursodatabase/libsql | `libsql-server/src/replication`, `libsql-replication` | ~4.8K cloc | 2 | 1 | 2 | 2 | 5 | Maintenance mode (1 core commit in 12 months) |
| 31 | cnosdb/cnosdb | `meta/`, `replication/`, `coordinator/` | ~13K cloc | 2 | 1 | 2 | 2 | 5 | Dormant since 2025-09; openraft + `Arc<RwLock>` |
| 32 | tikv/tikv pd_client | `components/pd_client/src` | 4.4K non-test | 1 | 1 | 2 | 1 | 4 | A gRPC mechanism; only deadlock and reconnect bugs |
| 33 | apache/horaedb | `src/metric_engine` (main) | 6.4K, single-node | 1 | 1 | 1 | 1 | 3 | Archived; distributed code abandoned on a side branch |

Not scored here:
- **apache/iggy:** its VSR consensus is being built in 2026 with many consensus fixes (#4365, #4109, #4073). It
  is on the existing slate and belongs to the consensus slice.
- **hiqlite:** a thin openraft host.
- **s2-lite:** single-node, on SlateDB.
- **ParadeDB:** a Postgres extension, not distributed.
- **tikv/raft-engine:** a storage mechanism.
- **fluvio:** low activity.
- **hudi-rs:** a reader.

## 2. Combined judgement: bug potential and fit

The systems with the most bugs are the ones that fit worst: Turso MVCC, RisingWave meta, Neon pageserver and
GreptimeDB. Their bugs come from shared-memory concurrency or from very large async coordinators. Among
systems with Fit ≥ 3, the ranking is:

| Rank | Candidate | Bug potential | Fit | Why it rises |
|---|---|---|---|---|
| 1 | **Qdrant consensus + `ConsensusStateMachine`** | 14 | 3 | Reuses our raft-rs proof directly: qdrant pins raft-rs and drives it from one OS thread. A 2.5K-line sans-IO meta-operation state machine is being written now, with explicit crash-replay rules that read like a spec. It runs only as a shadow checker today. There is a concrete host-contract lead (snapshot index vs applied state, confirmed by reading). Large deployment (34.9K stars). Bugs in the async data plane stay out of reach |
| 2 | **TiKV raftstore v1, region-local part** | 12 (H 5, X 5) | 3 | The deferred "TiKV host carrying the durable certificate" (MEMORY: raft-rs A13). Two open same-term two-leader issues sit exactly on the HardState durability assumption our raft-rs proof makes (#3572/#9579; code path confirmed at HEAD). An open reachable abort, #20000, is the same family as our Finding 9. Impact is the highest in the slice. Cost: the core is ~3× raft-rs, and the `StoreMeta` mutex and lease atomics must be modelled as store-level atomic steps |
| 3 | **Object-store OCC commit: delta-rs (+ lance)** | 10 / 14 | 4 / 3 | A protocol family not yet in the set: optimistic commits over a per-version compare-and-swap register. The spec is normative (Delta `PROTOCOL.md`) and the conflict checkers are already pure synchronous functions. There is a concrete unfixed lead: the ambiguous-PUT class that lance fixed in #7722/#8123 is plausibly open in delta-rs (D1) and in iceberg-rust's Glue catalog (I1). One abstract spec ("exactly one commit per version; an accepted rebase equals a serial execution") could be refined by two implementations, delta-rs (small) and lance (bug-rich). That would repeat the "one spec, two implementations" pattern of `selection.md` §0 |

Runners-up:
- **Neon safekeeper reconfiguration** has the best-evidenced lead in the slice (§3): the code omits a step that
  the authors' own TLA+ model needs for election safety. But the proposer is 5.4K lines of C, and the public repo
  has been frozen since 2025-07-31, after the Databricks acquisition.
- **Curvine** is the best young-system bug hunt (direction 2 of `selection.md` §0): a raft-rs host with open
  safety issues. Its impact is small: one listed adopter, and it is a CNCF Sandbox project.
- **Restate's log-server and sequencer** is the most novel protocol, a Delos-style loglet. It has no spec source
  beyond the Delos paper and the invariants written in its code.

---

## 3. Systems in detail

### 3.1 tikv/tikv beyond raft-rs

**Identity and activity.**
- 16,903 stars. Master `c61d92c2`, 2026-10-02. Releases v7.5.8 (2026-09-17) and v8.5.8 (2026-08-27).
- Activity is falling:
  - commits per year: 642 (2023), 509 (2024), 251 (2025), 176 (2026 to date);
  - type/bug issues filed per year: 443, 308, 178, 146.
- 2,045 type/bug issues in total, 312 open; 295 critical (13 open).
- No GHSA advisories.

**Prior testing, which affects how novel our findings would look.**
- PingCAP runs Jepsen and Chaos Mesh continuously. Issues titled "Jepsen …" keep appearing through 2026.
- An `AI-Bug-Finder` label appeared in 2026 with 15 issues, some marked "codex". Examples: #19870, critical,
  snapshot apply loses data; #19897, backup-stream.
- The Jepsen TiDB 2.1.7 analysis (2019, https://jepsen.io/analyses/tidb-2.1.7) found only startup crashes in
  TiKV; its isolation violations were in TiDB.
- `pingcap/tla-plus` contains `Raft.tla`, `RaftMerge.tla`, `ResolvedTS.tla`, `OptimizedCommitTS.tla` and the
  Percolator specs. It was last pushed 2024-06.

**raftstore v1.**

*Core and fit.*
- Core size: `fsm/peer.rs` 6,467, `peer.rs` 5,131, `fsm/apply.rs` 4,392, `fsm/store.rs` 3,139, plus storage and
  read paths. About 20K non-test lines.
- `PeerFsm` is per region and polled by one batch-system thread at a time. It has no `async`. It talks to
  `ApplyFsm` and to other regions through mailboxes.
- Shared state it touches:
  - `StoreMeta` behind `Arc<Mutex>`, at 25 lock sites in `fsm/peer.rs`: split, merge, snapshot overlap,
    create/destroy, reader delegates;
  - `pending_create_peers`;
  - lease reads in `LocalReader` on other threads, through `RemoteLease { Arc<AtomicU64>, Arc<AtomicBool> }`;
  - `txn_ext` pessimistic locks;
  - merge hand-off via `WaitMergeSource(Arc<AtomicU64>)`.
- Region-local Raft-group handling fits the method. Merge, split, peer lifecycle and lease reads would have to be
  modelled as store-level atomic steps or trusted under a contract.

*History.*
- 7 fixes / 39 commits in 12 months; 52/277 in 36 months for the crate.
- Per-region FSM files: 5/22 in 12 months and 36/172 in 36 months.
- 311 type/bug issues match raftstore by keyword (41 critical, 55 open).

*Most serious bugs.*

| Issue | Year | What happened | Fix / note |
|---|---|---|---|
| [#6460](https://github.com/tikv/tikv/issues/6460) | 2020, critical | A failed merge made a later merge lose data | Merge flow rewritten, #6481 |
| [#6366](https://github.com/tikv/tikv/issues/6366) | 2019 | Overlapping snapshots caused data loss | |
| [#8034](https://github.com/tikv/tikv/issues/8034) | 2020 | Local read was stale during merge | |
| [#9351](https://github.com/tikv/tikv/issues/9351) | 2020 | Stale read through read index | |
| [#15035](https://github.com/tikv/tikv/issues/15035) | 2023 | Two leaders each believed its lease was valid | |
| [#16069](https://github.com/tikv/tikv/issues/16069) | 2023, critical | Follower read broke linearizability (Jepsen) | |
| [#18570](https://github.com/tikv/tikv/issues/18570) | 2025 | Jepsen monotonic failure: snapshot taken after peer destroy | Fixed by invalidating the shared follower-read cache, #18702 |
| [#17258](https://github.com/tikv/tikv/issues/17258) | 2024, critical | Index/record inconsistency | Caused by moving region destroy to another pool (#17121); reverted |

*Open in the protocol logic.*
- [#3572](https://github.com/tikv/tikv/issues/3572) and [#9579](https://github.com/tikv/tikv/issues/9579): two
  leaders in the same term, because an uninitialized peer does not persist its HardState.
- [#7475](https://github.com/tikv/tikv/issues/7475): a tombstone does not record the peer id.
- [#20000](https://github.com/tikv/tikv/issues/20000), 2026-08: `assert!(read.read_index.is_some())` aborts when
  one `MsgReadIndexResp` is lost.
- [#19421](https://github.com/tikv/tikv/issues/19421), 2026, Jepsen: a restart assertion fires when applied >
  commit.
- #18135, #18309 and #18007: reachable panics.

*Scores.*
- H 5: the densest record of real safety bugs in the slice.
- C 2: 39 commits in 12 months and no rewrite.
- X 5: multi-raft with split, merge, snapshot, hibernation, lease and follower read.
- Fit 3, for the reasons above.

**raftstore-v2.**
- 19.8K non-test lines. First commit 2022-06 (#12843). Commits per year: 190 (2023), 22 (2024), 17 (2025), 10
  (2026).
- `RaftKv2` is not the default engine (`src/storage/config.rs`).
- 182 matching bugs, 166 of them filed in 2023. Open: #15420 (Jepsen), #15670 (data inconsistency), #20096
  (use-after-free in `unsafe` code).
- Fit 2: async apply on a `FuturePool`, 26 `unsafe`. Little impact, since it is not deployed by default.

**Transactions.**
- Fit was already assessed as conditional (`selection.md` §4.3). New details:
  - `txn/actions` itself has no atomics or mutexes.
  - But `actions/prewrite.rs` calls `concurrency_manager.update_max_ts`, `lock_key` and `max_ts()` to compute
    async-commit `min_commit_ts`.
- History: 3/36 in 12 months; 21/118 in 36 months. 196 type/bug issues match by keyword (44 critical).
- Bugs beyond those cited in §4.3:
  - #10468/#10552 (2021, Jepsen): lost update;
  - #8589: async commit is not linearizable;
  - #7364: rollback collapsing;
  - #17415 (critical, 2024): flashback breaks atomicity;
  - [#18249](https://github.com/tikv/tikv/issues/18249) (critical, 2025): bank inconsistency. Fixed by a revert
    whose message says the scheduler's use "does not guarantee" the cursor invariant;
  - #18117/#18095 (2025): 1PC locks skipped under max-ts reads;
  - #19393 and #19891 (2026): wrong commit_ts; "txn record found but not expected".
- Large recent change: shared locks, January–March 2026 (#19271–#19402, ~4.5K lines). The first semantic fix
  followed on 2026-09-26: #20118, `CheckTxnStatus` mistook another transaction's shared lock for its own. Fresh
  code with a fresh bug. No spec covers it.
- Scores: H 5, C 3, X 4, Fit 2.

**CDC, resolved-ts, backup-stream, in-memory engine, pd_client.**

| Component | Size (non-test) | Fixes / commits (12 months) | Key bugs | Shape | Fit |
|---|---|---|---|---|---|
| CDC | 5.0K | 3/13 | #12717 (data lost during incremental-scan conflicts), #18016 (critical consistency), a series of critical panics | An actor-like endpoint, but the incremental scan races the apply-thread observers | 2 |
| resolved-ts | 3.3K | — | Mostly liveness; open #19495 (the resolver stops tracking a large transaction early) | Cross-thread hand-offs | 1 |
| backup-stream | 8.9K | — | Data-loss record; open #19897 | 152 `async fn` | 1 |
| in-memory engine | 6.8K | — | Added 2024; #17645, #17114, #17018 (Jepsen bank) | A concurrent skiplist; off by default | 1 |
| pd_client | 4.4K | — | Deadlocks and reconnects only | A gRPC mechanism | 1 |

### 3.2 qdrant/qdrant

**Identity.**
- 34,931 stars. dev `02648aef1`, 2026-10-03. Release v1.19.1, 2026-09-04.
- Pins tikv/raft-rs at git rev `aafb07c7` (`Cargo.toml:268`).

**Core and size** (cloc, test files excluded):

| Part | Lines |
|---|---|
| Raft driver and storage (`src/consensus.rs`, `content_manager/consensus/`, `consensus_manager.rs`) | 4.0K |
| Meta-operation handlers | 3.9K |
| New `ConsensusStateMachine` | 2.5K (+3.9K tests) |
| Data-plane replication (`replica_set`, `transfer`, `wal_delta`, `clock_map`) | 7.9K |
| Shard holder, resharding, proxies | 4.2K |

**Fit.**
- The Raft driver is a single-threaded actor. `Consensus` owns `RawNode` on a dedicated OS thread, drains an mpsc
  channel, and persists, sends and applies in one sequence (`src/consensus.rs:608`, `:1012-1141`).
- Applying committed entries calls into `Arc<TableOfContent>` with `block_on`.
- The new `consensus_state_machine/` (PRs #10220–#10875, 2026-08-21 to 09-30) is sans-IO:
  - no async, locks or atomics;
  - explicit crash-replay rules (`mod.rs:1-19`): "never reject a partially applied operation; emit only missing
    idempotent actions";
  - it runs only as a shadow checker today (`consensus_shadow/`, PR #10469).
- The data plane is async over shared state: `ShardReplicaSet` holds `RwLock<Option<Shard>>`,
  `Arc<SaveOnDisk<ReplicaSetState>>` and `Mutex<ClockSet>`. Greps there: 228 `async fn`, 95 locks.

**History.** 43 fixes / 244 commits in 12 months; 100/652 in 36 months.

**Most serious bugs.**
- #8103 (2026-02): a stream-records transfer skipped queued updates, which were lost. The fix PR says the bug "has
  existed for a very long time".
- #5271 (2024-10): a WAL-delta transfer race dropped updates; follow-up #5302.
- #5298 (2024-10): stale reads from a replica in Recovery, even with `wait=true`.
- #6800 (2025-07): a restart during resharding marked every replica Dead.
- Audit-D commit `7b2799a39` (2026-07): replaying a half-applied transfer `Start` pinned a replica-set
  divergence. Siblings: #8917, #9760.
- #10643 (2026-09): a restarted peer replayed a stale transfer and panicked.
- #8475/#8346: WAL delta accepted for truncated history.
- #9575: a replay resurrected points that had been deleted.
- #4683: the raft-rs `hs.commit … out of range [0, 0]` panic.

**Open.** #9665 and #9745 (cancellation drops a local shard), #9386, #10554, #7851. 100 open bug-labelled issues.

**External evidence.**
- `qdrant/crasher` chaos testing, 104 consensus tests, single-node model testing.
- No Jepsen analysis and no TLA+.
- One unrelated GHSA (GHSA-f632-vm87-2m2f, logger endpoint).

**Scores.**
- H 5.
- C 5: a state-machine rewrite is landing now.
- X 4.
- Fit 3: the driver and the pure state machine fit; the data plane, where most bugs are, does not.

### 3.3 lance-format/lance

**Identity.** 7,134 stars; pushed 2026-10-04; v13.1.0-beta.2.

**Core.** About 11K non-test lines:

| Part | Non-test lines |
|---|---|
| `io/commit.rs` | 1.5K |
| `conflict_resolver.rs` | 2.3K |
| `lance-table/src/transaction/` (moved out by #8056, 2026-08-19) | 4.9K |
| Commit handlers (conditional put, rename, external manifest, DynamoDB) | 2.5K |

**Fit.**
- No memory is shared between writers. Each writer is one sequential OCC loop (`commit.rs:1581
  commit_transaction`).
- `conflict_resolver.rs:414 check_txn` is synchronous and pure, over 16 per-operation tables. The rebase `finish_*`
  steps are async and would need a small step-function refactor.
- Safety properties:
  - P1: at most one manifest per version;
  - P2: an accepted rebase equals a serial execution;
  - P3: nothing referenced by a committed manifest is deleted.

**History.** 80 fixes / 182 commits in 12 months; 124/324 in 36 months.

**Bugs.**
- #6595 and #5332: silent loss when the store ignores put-if-not-exists (COS, OSS).
- #7722 and #8123 (2026-07): an ambiguous conditional PUT was treated as a conflict, and the cleanup deleted
  files that the committed head referenced.
- #9217 and #9216: a rebase reinstates pruned data or drops an overlay.
- #8982: a dropped index resurrected.
- #8949: duplicate rows from a concurrent `merge_insert`.
- #6623: corruption plus a panic.
- #8935: a panic.
- Conflict-matrix fixes every month: #9361, #8347, #7373, #6492.
- Open: #8293 (a skipped memtable flush is lost on replay), #7514, #9608.

**Scores.** H 5, C 5, X 4, Fit 3. No Jepsen and no simulation. The format document `transaction.md` is an
informal spec.

### 3.4 delta-io/delta-rs

**Identity.** 3,328 stars; rust-v1.0.0 (2026-09-28).

**Core.**
- The commit loop is ~250 lines (`kernel/transaction/mod.rs:841-995`).
- `ConflictChecker::check_conflicts` (`conflict_checker.rs:405`) is synchronous and pure, ~700 non-test lines.
- `logstore/committer.rs` is new (#4710, 2026-09-27).
- The S3 DynamoDB lock store was removed in #4464 (2026-05). S3 commits now rely on conditional PUT.
- The kernel dependency moved to a fork of delta-kernel-rs (`buoyant_kernel` 0.28, 2026-09-21).

**Fit 4.** Per-writer sequential, a pure checker, and a normative `PROTOCOL.md` (delta-io/delta). The conflict
rules are de facto those of Spark's ConflictChecker.

**History.** 23 fixes / 90 commits in 12 months; 86/292 in 36 months.

**Bugs.**
- #3622 (2025-07): a concurrent overwrite passed the conflict check, and the first writer's file was deleted.
- #3665: concurrent protocol changes; follow-up e9795441 (2026-09-22).
- #3049, #2643, #2174 and #4433: checkpoint data loss or corruption.
- #2509, #2609 and #2279: an error reported for a commit that happened (ambiguous outcome).
- Open: #3392 (vacuum deletes files the log still references).

**Scores.** H 4, C 3, X 3, Fit 4. Leads D1 and D2 are in §4.

### 3.5 neondatabase/neon (safekeeper, pageserver, storage controller)

**Status.**
- 23,172 stars. Last release tags 2025-07-25..29.
- Commits on main: 150–300 per month through 2025-07, then 5 in the last 365 days. #12873 (2026-03) is the only
  protocol-relevant one.
- In-code `BEGIN HADRON` blocks, Databricks Jira links and a `migrated_to_jira` label suggest that development
  moved private after the Databricks acquisition. That is an inference.
- Any finding would therefore be against a public snapshot (`fa504217`) that may differ from production.

**Safekeeper.**

*Core and shape.*
- The acceptor core is 1,997 cloc lines, non-test. The prior 2,205-line count included tests.
- Counts: 14 `async fn` (storage traits only), 0 atomics, 0 locks.
- It runs serialized per timeline under `write_shared_state()`.

*The proposer is C.* `pgxn/neon/walproposer.c` and `walproposer_pg.c` (5.4K lines) make the term, donor,
truncation-point and commit-LSN decisions. `libs/walproposer` is only an FFI wrapper. The C proposer would have to
be a modelled environment actor.

*Spec.*
- `safekeeper/spec/ProposerAcceptorStatic.tla` (517 lines, rewritten 2024-12, #9607).
- `ProposerAcceptorReconfig.tla` (350 lines, 2025-01, #9966), with RFC 035.
- Neither covers `pull_timeline`, commit-LSN gossip, WAL removal or offload, tombstones, or Hadron.

*History.* 7 fixes / 56 commits in 36 months on the core files; 0 in 12 months.

*Bugs.*
- **#12778 (2025-07-31), two data-loss bugs in safekeeper migration:**
  - `switch_membership` returned `term` instead of `last_log_term`;
  - `pull_timeline` ranked donors by term before `flush_lsn`.
- 25e7d321 (2024-08): an incomplete divergence guard in `ProposerElected`.
- #9685: non-atomic WAL truncation.
- #8383: partial-segment GC deleted re-uploaded data.
- Open #3719 (since 2023): `panic: attempt to truncate committed data`, cause unexplained. The same `assert!` is
  still in `handle_elected`.

*Scores.*
- H 3.
- C 2: reconfiguration (~4K lines, Jan–Jul 2025) is young but has had no public churn since.
- X 4.
- Fit 3.

**Pageserver.**
- 10.5K lines in the coordination files, of 88K in total.
- Data-loss bugs:
  - #865 (GC removed data that child branches still referenced);
  - #11874;
  - #10208 (the GC cutoff goes backwards after restart);
  - #10283;
  - #11159;
  - #9719 (a stale generation can corrupt a tenant);
  - #4326.
- Shape: `Arc<Timeline>` shared across tokio tasks, with atomics in `upload_queue.rs`.
- Scores: H 5, C 2, X 5, Fit 1.

**Storage controller.**
- 23.7K cloc lines; `service.rs` has 106 `async fn` and 163 `unwrap()`.
- Split, reconcile and migration races, mostly about availability: #11254, #11837, #11148, #9124, #12727.
- Scores: H 4, C 2, X 4, Fit 2.

**External.**
- Deterministic simulation: `libs/desim`, `walproposer_sim`.
- Jack Vanlightly's design survey (2025-02).
- Neon's own incident reviews, e.g. the 2024-08 us-east-1 pageserver outage. It was infrastructure, not code.
- No Jepsen analysis or CVE found.

### 3.6 GreptimeTeam/greptimedb

**Identity.** 6,724 stars; v1.2.1 (2026-09-16).

**Core.**

| Part | cloc incl. tests |
|---|---|
| Region migration | 6.5K |
| Repartition (new, #7299 from 2025-11) | 9.7K |
| Procedure framework | 6.8K |
| Election over etcd / Postgres / MySQL | 3.3K |
| DDL | 21.4K |

**Fit 2.**
- Procedures are async `State::next` chains with persisted state (`region_migration.rs:781-797`).
- `RegionSupervisor` is an actor.
- Elsewhere, state is shared through `Arc<RwLock>`, e.g. `MemoryRegionKeeper`.
- There is no log of its own. Safety is region-ownership exclusivity plus WAL-replay completeness, and there is
  no spec.

**History.** 59 fixes / 226 commits in 12 months; 165/742 in 36 months.

**Bugs.**
- #7678 (found by fuzzing) and #7561, #7746: repartition lost or duplicated rows.
- #5842: a downgrading leader kept accepting writes.
- #8862: a watermark published before its rows were installed.
- #8506/#8514: Kafka WAL replay.
- #5598: a follower metasrv accepted procedures.
- Open: #9335 (a Kafka append reported as failed may be persisted and replayed after its sequence numbers are
  reused), #9428, #8809.

**Scores.** H 4, C 5, X 4, Fit 2. There are chaos and fuzz targets in the repo; no Jepsen.

### 3.7 CurvineIO/curvine

**Identity.**
- 955 stars, CNCF Sandbox. First commit 2025-07-02. v0.5.2-alpha (2026-09-18).
- Listed adopter: OPPO.
- Depends on crates.io `raft` 0.7.0 (tikv/raft-rs).

**Core.** `curvine-raft` is 6.7K lines; `raft_node.rs` is ~1K. The journal is 3.2K and fs/meta 9.8K.

**Fit 3.**
- The Raft driver is one async task that owns `RawNode`. `finish_ready` does persist, send, apply and advance in
  order (`raft_node.rs:615-688`).
- Leader-side metadata changes run in RPC handlers under a global `fs_dir` `RwLock`. Their journal entries go to
  a channel, and a separate thread batches them into Raft proposals.

**History.** 109 fixes / 202 commits in 12 months.

**Bugs.**
- Open #957 and #1716: op and inode ids reused after a leader change.
- #1557 (2026-08): fence leader promotion after apply; persist entries before the HardState that commits them.
- #676: a duplicate journal entry after a client retry crashed followers.
- #1268/#1207: an empty snapshot installed over a populated filesystem.
- Open #1551, #1715 and #1368: the raft-rs `hs.commit out of range` crash loop when a wiped node rejoins. Qdrant
  #4683 is the same family.

**Scores.** H 4, C 5, X 3, Fit 3. No Jepsen and no spec found.

### 3.8 restatedev/restate (server)

**Identity.** 4,520 stars; v1.7.13 and v1.8.0-rc.1 (2026-10). BSL 1.1 licence.

**Core.** About 6K non-test lines:
- replicated loglet 5.4K, including the sequencer and the find-tail, seal, repair and trim tasks;
- log-server 3.7K;
- replication types 1.9K;
- separately, metadata server 3.8K, on restate's raft-rs fork (rev 9bab5c27; the fork only bumps `rand`).

**Fit 3.**
- `LogletWorker` (`log-server/src/loglet_worker.rs:77-158`) is one task per loglet. A `select!` loop dispatches to
  synchronous `&mut self` handlers (`process_store`, `process_seal`). Persistence is an enqueued mechanism. This
  is the raft-rs shape.
- The sequencer allocates offsets with an `AtomicU32` and spawns one appender task per batch.
- find-tail and repair are large scatter-gather async functions.
- Invariants are stated in code (`find_tail.rs:208-230`): the global tail never decreases; a seal is permanent;
  acknowledged records stay readable.
- Spec source: Delos (OSDI'20) and LogDevice-style flexible quorums. No TLA+.

**History.** 7 fixes / 122 commits in 12 months; 54/626 in 36 months. Fixes are often folded into feature
commits, so these counts understate.

**Bugs.**
- #2094 (2024-10): seal correctness.
- #3932 (2025-11): fsync on seal.
- 2561670c5 (2026-07): find-tail panic.
- a44f81aee (2026-08): RocksDB iterator errors treated as a clean end of log, so the local tail could be
  under-reported.
- #4566 (2026-04): acknowledged signals lost at leadership change, one layer up.
- #2204: etcd compare-and-swap version bug.
- Release notes v1.7.3: partitions "ahead of the log tail" are parked. This is field evidence that log loss
  occurs.

**Scores.** H 3, C 4, X 5, Fit 3. There is an in-house Jepsen suite (`restatedev/jepsen`).

### 3.9 tursodatabase/turso

**Identity.** 24,601 stars; v0.8.1.

**Core.** MVCC is 22.1K cloc non-test. Shape: 150 `Atomic`, 12 `unsafe`, 105 locks, and a lock-free `SkipMap`
`MvStore` (`core/mvcc/database/mod.rs:4359`). The comment at :4387 reads "Readers may still race with stale TxID
references". This confirms the earlier rejection on shape.

**History.** 153 fixes / 783 commits in 12 months on MVCC.

**Bugs.**
- #7603: COMMIT returned success after the transaction was aborted.
- #7202: writes silently lost after a DDL conflict.
- 1f8b36a4d: inline GC broke snapshot isolation.
- Open: #8079 and #8087/#8093/#8091 (snapshot anomalies), #7486 (dirty read), #8081, #7960, #7992.

**Already heavily tested.** Antithesis (33 labelled issues), a deterministic simulator, the "Whopper" concurrent
simulator with Elle, shuttle, and two TLA+ models (`tlaplus/`), neither of which covers MVCC.

**Scores.**
- H 5, C 5, X 5, Fit 1.
- The sync engine is generator-based and close to sans-IO, but it is tangled with local SQL connections, and the
  server side is not public: Fit 2.

### 3.10 risingwavelabs/risingwave (meta)

**Core.**
- Barrier 16.8K non-test. `checkpoint/` is 6.3K with zero `async fn`: a synchronous state machine driven by
  `GlobalBarrierWorker::run_inner`'s `select!` loop.
- Hummock manager 17.0K, lock-based (`MonitoredRwLock<Versioning>`).

**History.** Barrier: 47 fixes / 158 commits in 12 months. Hummock: 24/78.

**Bugs.**
- #26059: an epoch-continuity assertion panic.
- #26393: time-travel vacuum deletes the newest mappings.
- #26492: an exactly-once sink acknowledges a pre-commit that is never persisted.
- #27180 and #26931: missing fences across recovery.
- Open #27111.

**Testing and spec.** madsim simulation. The spec source is asynchronous barrier snapshotting (Chandy-Lamport).

**Scores.** H 5, C 5, X 5, Fit 2: large and coupled to the catalog.

### 3.11 Others, briefly

**surrealdb/surrealdb.**
- Public `main` nearly stopped after 2026-05: 18, 2 and 1 commits in Jul, Aug and Sep. Tag v3.3.0 carries 355
  commits that are not on main, with a separate PR numbering. That suggests a private upstream (inference).
- FoundationDB was removed (#6578, 2025-11).
- Its own protocol pieces (node heartbeats, task leases, sequences, the live-query router) are async loops over
  KV transactions. Task leases are documented as advisory (`datastore/src/tasklease.rs:280-320`).
- Open lost-write bugs: #7473, #6735, #7096, #7472.

**slatedb/slatedb** (update to `../slatedb.md`).
- Released v0.17.0 (2026-09-29).
- New since 2026-09-08:
  - #2132: data loss after union-clone compaction;
  - #2134: dropped unread views;
  - #2143: clone retention watermark;
  - open #2097: non-repeatable reads within a `DbSnapshot` under remote durability, an isolation anomaly.
- #2073, #1838 and PR #2018 are still open.
- The Specula capacity finding is now fixed upstream by an external contributor (#2110), so that novelty is gone.
- The bug surface moved to manifest view, clone and snapshot invariants, which are mostly synchronous code. That
  is the better target now.

**deuxfleurs-org/garage** (Forgejo issue numbers).
- #495: read-after-write violated during layout changes, reproduced by the in-repo Jepsen suite and fixed in
  2024 (NLnet, PR #667).
- Open #1542: `ObjectVersionState::merge` is not commutative, found by a new fuzzer.
- Open #1441: duplicate bucket aliases in production.
- #1398: weakened quorum for full-replication tables.
- `LayoutHistory::merge` and `src/util/crdt` are pure. The ack, sync and sync_ack trackers are `Arc<RwLock>` plus
  `AtomicUsize` (`rpc/layout/helper.rs:49`), so porting them means restructuring.

**get-convex/convex-backend.**
- The committer is a genuine single-task actor (`committer.rs:358`, `select_biased!`).
- `validate_commit` (:905) assigns the commit timestamp and checks conflicts against the write log plus pending
  writes.
- The check was split into off-thread pre-validation in 2026-08 (#55911), and the interval-overlap algorithm
  changed in 2026-09 (#57317).
- One stale-read fix (3edec2608, 2026-06, index cache). Commits are Copybara syncs with real descriptions.
- Single-node. Fit 3; bug potential low.

**databendlabs/databend-meta.**
- The meta service moved to its own repository in 2026-01 (8 stars, no releases). It runs on openraft.
- Bugs:
  - #19286: responses were sent before the state-machine commit;
  - #18318: a non-persisted `expire_cursor` diverged replicas;
  - #18722: a snapshot had the wrong `last-log-id`;
  - open databend #19794: state-machine drift after an upgrade.

**clockworklabs/SpacetimeDB.**
- No distributed mode in open source; a global `Arc<RwLock<CommittedState>>` and 51 `unsafe`.
- #5785 (2026-08): acknowledged transactions lost after power loss, because a rename was not fsynced. That is a
  mechanism bug below any protocol spec.

**apache/iceberg-rust.**
- Client-side OCC: `TableRequirement::check` is synchronous, and each catalog does a compare-and-swap on the
  metadata pointer.
- #1868: the Glue catalog had no version check, so updates could be lost.
- #3061: the SQL catalog reported rolled-back commits as successful.
- The validation actions (overwrite, rewrite-files, row-delta: PRs #3300, #3046, #2203) are still open PRs.
  Revisit after they merge.

**apache/datafusion-ballista, TraceMachina/nativelink, readyset, paimon-rust.** See the table. Each is either a
weak safety property behind locks (Ballista, nativelink), coupled to dataflow (readyset), or too young to judge
(paimon-rust).

**libsql, cnosdb, horaedb, pd_client.** Dormant, archived, or a mechanism. Dropped.

---

## 4. Concrete leads

None of these was reproduced against running code. "Confirmed by reading" means the code path was checked at the
stated HEAD. Harm is not established unless stated.

1. **Neon: the storage controller omits the spec's term-sync step in reconfiguration. Model-level confirmation.**
   - **The spec requires it.** `ProposerAcceptorReconfig.tla` `FinishChange` condition 3 requires a majority of
     the new set to have `term >= sync_term`. Its comment says this "ensures that two leaders are never elected
     with the same term even after config change (which would be bad unless we treat generation as a part of
     term which we don't)".
   - **The code skips it.** `storage_controller/src/service/safekeeper_service.rs:1338-1340` reads
     `// 6. Call POST bump_term(sync_term) …` followed by `// TODO(diko): do we need to bump timeline term?`, and
     no call. Confirmed at `fa504217`.
   - **TLC on the authors' own model.** Run with tla2tools from TLA+ v1.8.0 on config
     `MCProposerAcceptorReconfig_p2_a2_t2_l2_c3`:
     - unmodified spec: no error, 1,275,904 distinct states;
     - with only the line `/\ acc_state[a].term >= sync_term` removed: `ElectionSafetyFull` is violated in an
       11-state trace. The trace is `StartChange({a2})`, `Vote(p1,a1)`, `BecomeLeader(p1)`, `AccSwitchConf` ×2,
       `FinishChange`, `AccSwitchConf(a2)`, `RestartProposer(p1)`, `Vote(p1,a2)`, `BecomeLeader(p1)`. Two
       elections in the same term.
     - Files are in `repro/neon-term-sync/ (the mutated spec and its trace log are under mut/)`.
   - **Not established: harm in the code.** The safekeeper's generation checks on vote, elected and append may
     fence this. Places that compare `(term, lsn)` without a generation could still be affected:
     - `record_safekeeper_info` adopts a peer's commit LSN when `last_log_term` is equal (~`safekeeper.rs:1407`);
     - `find_highest_common_point`.
   - A refinement proof against the Reconfig spec could not discharge this obligation as the code stands.
2. **Neon: the `assert!(start_streaming_at >= commit_lsn)` in `handle_elected` may be reachable.** The commit LSN
   gossiped from peers is not filtered by generation, and the open #3719 is unexplained. This is a panic-freedom
   obligation.
3. **TiKV #3572/#9579: an uninitialized peer votes without persisting its HardState.** Confirmed at `c61d92c2`:
   `peer_storage.rs:1044-1050` skips `set_hard_state` when `last_index == 0`. Our raft-rs proof assumes that
   HardState is durable before votes are sent. Hosting raft-rs in raftstore would force a proof that this is
   harmless, or a counterexample.
4. **TiKV #20000: an abort in the follower read-index path.** `assert!(read.read_index.is_some())` is at
   `peer.rs:3729`; the issue is open. The sibling assertions in the replica read-index path (`pending_reads`,
   resends) are the same family as our raft-rs Finding 9. #19421 is a restart assertion near where our
   certificate work found gaps.
5. **Qdrant: the Raft snapshot is labelled with the commit index, not the applied index.**
   - Confirmed by reading at `02648aef1`. `Storage::snapshot` (`consensus_manager.rs:1359-1405`) builds its data
     from current state (`toc.collections_snapshot()`), but sets `index = hard_state.commit`. Two TODOs there
     question the ordering.
   - The apply loop (`consensus_manager.rs:391-481`) returns early on a `ServiceError`, leaving entries unapplied.
     `applied_commit_term()` exists but is not used here.
   - If raft-rs asks for a snapshot while applied < commit, a follower would install state that is missing those
     entries, and never apply them. Whether that window is reachable is not established.
6. **Qdrant: node-local apply errors are treated as applied.** `consensus_manager.rs:441-448` treats non-service
   errors as "user error … consider it applied", but the result depends on node-local state, so replicas can
   diverge. Audit-D, #8917 and #9760 each fixed one operation of this kind. The new state machine's rule 1 is in
   effect the spec.
7. **Qdrant: `wait=false` writes leave failed replicas Active.** In `update.rs:559-570`, when no replica returned
   `Completed`, only transient errors are fenced. A replica that failed with a non-transient error stays Active
   and diverges. Possibly related to #9578.
8. **Curvine: the server acknowledges metadata operations before they are proposed to Raft.** Confirmed by
   reading at `032c6dc`:
   - `master_handler.rs:132-143 mkdir` returns `ctx.response(..)` right after `mkdir_with_opts`;
   - that only mutates the in-memory `FsDir` and pushes to a channel (`journal_writer.rs send` → `send_inner`);
   - `SenderTask` batches entries (default 10 ms or 1,000 entries, `journal_conf.rs:223-224`) and later calls
     `block_on_send_propose`.
   - An acknowledged operation can therefore be lost if the leader fails within the batch window. No documented
     weaker durability contract was found. This needs checking before calling it a bug.
   - Related: the leader-side checkpoint (`maybe_emit_snapshot`) may include uncommitted state.
9. **delta-rs D1: an ambiguous conditional PUT can make a writer commit its own actions twice.**
   - Confirmed by reading at `b191b234`: `logstore/committer.rs` maps `ObjectStoreError::AlreadyExists` to
     `CommitResponse::Conflict` without checking whether the existing object is its own payload.
   - In object_store 0.14.1, `client/retry.rs:405-411` retries any 5xx status whatever the request's idempotency.
     So a create-only PUT that lands but returns 503 is retried and comes back as AlreadyExists. delta-rs pins
     0.13.2 in `Cargo.toml`; that version was not checked.
   - The loop then checks for conflicts against its own commit. A blind append is compatible with itself, so it
     is committed again at the next version, duplicating rows.
   - Lance fixed this class in #7722/#8123. No delta-rs issue about it was found.
10. **delta-rs D2: a create that loses the race skips conflict checks.** In the version-0 path
    (`kernel/transaction/mod.rs:818-826`, #3513), the writer re-targets the latest version and commits its
    protocol and metadata without checking conflicts against versions 0..latest.
11. **iceberg-rust I1: a Glue `UpdateTable` that lands but whose response is lost.** The SDK retry sees
    `ConcurrentModificationException`, which maps to a retryable conflict (`glue/src/catalog.rs:946-950`).
    FastAppend is then re-applied. The crate has no check of commit status after an unknown outcome. The SDK's
    retry policy still needs confirming.
12. **Lance L1 and L3.**
    - L1: `check_append_txn` accepts a concurrent `Project`, and the reverse (`conflict_resolver.rs` ~1585-1612
      and ~1982-2008). #9217 has the same symptom and was fixed for legacy `Delete` only.
    - L3: other callers that react to `CommitConflict` by deleting files should be swept for the #7722 pattern.
13. **Restate R1–R3.**
    - R1: `find_tail.rs:177,181` calls `.expect` on fields of a remote reply. That is a reachable panic on a
      malformed or cross-version message.
    - R2: quorums are computed over the current effective node set.
    - R3: seal and repair interact with the staging local tail in `process_store`.
14. **GreptimeDB.**
    - The metasrv has no fencing token. Leadership through a Postgres advisory lock is re-checked only every
      `meta_lease_ttl/2` (`election/rds/postgres.rs:120,455-480`).
    - The `try_join_all` fan-outs that sit next to the code of open #9335 may report failure for writes that were
      in fact persisted.
15. **Garage.**
    - `table/data.rs:263`: "TODO: this probably breaks when the layout changes" (tombstone GC leader).
    - Full-replication tables do not track layout changes (`table/replication/fullcopy.rs:11,82`).
    - Other `merge` implementations may have the shape of #1542.
16. **Convex.** The new two-phase conflict check (off-thread pre-validation up to `validated_through`, then
    on-thread checks up to `commit_ts` plus pending writes) and the new overlap algorithm (#55911, #57317,
    #55986) are 1–2 months old. "A committed transaction's read set is unchanged between `begin_ts` and
    `commit_ts`" is the property to prove.
17. **SlateDB.** Siblings of #2132 (duplicate L0 view ids) in projection and merge. The durable sequence can run
    ahead of the committed sequence (#2097, PR #2098).
18. **Databend-meta.** Audit the applier for inputs that do not come from the log (the `expire_cursor` family),
    against the open drift report #19794.

## 5. Surprises worth carrying forward

- **Two flagship repositories went quiet in public.** Neon has been frozen since 2025-07-31; SurrealDB's `main`
  nearly stopped as release tags started carrying unpublished commits. A finding against either is against a
  snapshot.
- **TiKV already has AI-driven bug finding** (the `AI-Bug-Finder` label, 15 issues in 2026). Our findings there
  must be framed against it.
- **There are two more raft-rs hosts besides TiKV,** Qdrant and Curvine, plus Restate's metadata server on a
  raft-rs fork. Qdrant and Curvine both have open `hs.commit … out of range` crash loops (#4683; #1551/#1715/#1368).
  Our raft-rs proof transfers to all three, and the host contracts (durability ordering, snapshot index, restart)
  are where their bugs are.
- **One bug class cuts across the object-store commit protocols:** a conditional PUT that succeeds but reports an
  error, and is then treated as a conflict. Lance fixed it twice in 2026. It is plausibly open in delta-rs and in
  iceberg-rust's Glue catalog. This is an end-to-end safety property that a commit-protocol spec with an explicit
  "ambiguous outcome" response would expose immediately.

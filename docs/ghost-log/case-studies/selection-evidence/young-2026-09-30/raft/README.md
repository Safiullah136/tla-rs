# Young Rust Raft implementations as bug-hunting case studies (survey of 2026-09-30)

## Scope

This survey looks at young Rust Raft implementations as bug-hunting case studies, against the category-3
criteria:
1. A single-threaded core with no unsafe code, no atomics and no shared memory.
2. Protocol logic the authors wrote themselves.
3. Immature code that still has users.
4. A core of at most about 8K lines.
5. A crisp safety property: Raft safety plus panic-freedom.

Our abstract Raft spec (`docs/ghost-log/spec/raft-spec.md` §1) and its safety proof already exist, so only
the port and the instrumentation are new work for any of these candidates.

## Method

- **Clones.** Shallow clones live in `../../repos/<owner>_<name>`. The pinned commits are listed below.
- **Discovery.** Sources were `gh search repos raft --language=rust` (by stars and by update, 100 each),
  a crates.io search for "raft" (3 sort orders, 484 crates, `discovery/crates.txt`), and `gh search code`
  for `RequestVote`, `AppendEntries`, `fn handle_append_entries` and `PreVote`. Repo metadata is in
  `discovery/repos.tsv`.
- **Wrapper check.** A repo was excluded as a wrapper when its `Cargo.toml` depends on
  `raft`/`openraft`/`raft-proto`/`omnipaxos`, with the dependency name checked by grep.
- **Core LOC.** `cloc` code lines over the core directory after deleting every `#[cfg(test)]` item
  (brace-matched) and the files under `tests/`, `benches/` and `examples/` and the `test_*` helpers
  (`discovery/strip_tests.py`, `discovery/shape2.sh`). Shape counts are grep counts over the same stripped
  text, with `//` comment lines excluded.
- **Bug hunt.** I read noraft and toydb myself. nodedb-raft and kaya-raft were reviewed by subagents, and I
  then re-read their key lines and re-ran their tests. trembita, Aditya-1304/raft and raftlog got a
  screening pass by a subagent (`screened.md`).

## Summary table

| Candidate | Pinned commit | Stars / downloads / users | Core LOC | async / unsafe / atomics / locks | Features (PV, CQ, membership, learners, snapshots, ReadIndex) | Bug likelihood | Verdict |
|---|---|---|---|---|---|---|---|
| **sile/noraft** (ex-raftbare) | f21ec166 (2026-08-22) | 54★; noraft 4.4K dl, raftbare 9.0K dl; users: author's rufton, sukari, raftpico | 1,691 | 0/0/0/0 (no_std, forbid unsafe) | –, –, joint, yes, yes, – (doc recipe only) | **5**: N1 confirmed end-to-end; N3 in the published raftbare; 12+ fix PRs since 2026-07 | **Top 1** |
| **NodeDB-Lab/nodedb** `nodedb-raft` | e235fe55 (2026-09-29) | 201★; 525 dl; used by NodeDB itself | 2,103 | 0/0/0/0 (reads `Instant::now` in the core; async host) | yes, yes, single-server applied at commit, yes (+observers), yes, yes | **5**: D1–D4 confirmed; history of #161/#162 | **Top 2** |
| **erikgrinaker/toydb** `src/raft` | 0f42c9fc (2026-07-28) | 7,285★; 2.4K dl; teaching | 1,008 | 0/0/0/0 | –, –, –, –, –, yes (read_seq) | **2**: T1/T2 panics confirmed; safety looks right | **Top 3** (showcase) |
| **Tuntii/KayaDB** `kaya-raft` | 1584ffb9 (2026-09-25) | 5★; 637 dl; no external users | 2,449 | 0/0/0/0 (host persists after sending) | –, –, joint applied at apply time, yes, yes, yes | **5**: K1 (even-n quorum) and K2–K5, K7 confirmed | Secondary (too basic, no users) |
| lemarco/craft `trembita-core` | 46da4caf (2026-09-17) | 1★ (GitLab 0★); not on crates.io; no users; agent-written | 3,127 (Raft part ≈1.65K) | 0/0/0/0 | yes, –, joint (latest in log), yes, yes, yes + **leases** | **5**: C1 stale-ack commit and C2 prev=0 duplicate both confirmed | Reject on users (bug-rich) |
| Aditya-1304/raft `src/core` | cfe07501 (2026-09-18) | 16★; no crate; used by author's ragnordb | 2,718 | 0/0/0/0 | yes, yes, single-server at commit, yes, yes, yes | **3**: A1 prev=0 duplicate confirmed | Marginal |
| frugalos/raftlog | 25d663b3 (2021-10-12) | 49★; 18.3K dl; only frugalos (dormant since 2022) | 3,185 | futures-0.1 poll / 7 `unsafe fn` markers (no raw memory) / 0 / 0 | –, –, joint + CatchUp, –, yes, heartbeat-seq | **4**: R1 false-ack double commit confirmed; R2 Figure-8 off-by-one witnessed | Reject (dead, poll design) |

PV = pre-vote, CQ = check-quorum. Download counts are crates.io totals and include bots and CI.

## Bug leads

| # | Where | What | Verdict | Status |
|---|---|---|---|---|
| N1 | noraft action.rs:135 + log.rs:611-625 | Two AppendEntries handled in one action batch (old-term leader, then newer-term leader truncating below the pending anchor). `Actions::set` merges them with `LogEntries::append`, whose precondition is only a `debug_assert`. The merged `AppendLogEntries` has the wrong anchor and no entries, while the node acks the new leader. | **Safety bug**: committed entry lost after restart | **Confirmed by a test**, end-to-end 5-node run → `SAFETY VIOLATION` (`repro/noraft/e2e_safety.rs`, `e2e_release.out`); debug build panics at log.rs:616 |
| N2 | noraft node.rs:1388-1390, 726/953 | `voted_for` is overwritten by the AE sender, and cleared on the same-term self-removal step-down | Spec deviation, safe by argument | Suspicious from reading (not a bug) |
| N3 | raftbare 0.2.2 node.rs:811 (published crate; raftpico depends on it) | Election restriction compares the last **index** only | Safety bug (fixed in noraft by PR #22, still shipped as raftbare) | **Confirmed by a test** (`repro/noraft/raftbare022_repro.rs` (a): last (2,3) grants to a candidate with (1,5)) |
| N1' | raftbare 0.2.2 action.rs:113 + log.rs:437-449 | Same merge bug as N1 in the published predecessor | Safety bug | **Confirmed by a test** at the single-node level (`raftbare022_repro.rs` (b)) |
| N4 | noraft node.rs:1039-1048 | The `heartbeat()` consistent-read recipe omits "commit an entry of the current term first" | Documentation-level stale-read risk | Suspicious from reading |
| N5 | noraft node.rs:1094-1102 | A solo voter commits before its own append is durable | Contract-level | Suspicious from reading |
| D1 | nodedb-raft rpc/append_entries.rs:88-156 | No `resp.term < current_term` filter on AE responses; `match_index := resp.last_log_index` | **Safety bug**: commit with a minority | **Confirmed by a test** (`repro/nodedb/bughunt.rs::bug1*`) |
| D2 | nodedb-raft node/read_index.rs:49-66 | ReadIndex = commit_index with no current-term commit | **Linearizability bug** | **Confirmed by a test** (`bug4`) |
| D3 | nodedb-raft node/read_index.rs:72-90 | Read confirmed by pre-probe or old-term acks | Linearizability bug | **Confirmed by a test** (`bug2`) |
| D4 | nodedb-raft log.rs:169-180 | Snapshot install keeps a divergent suffix | Bug (combines with D1) | **Confirmed by a test** (`bug3`) |
| D5 | nodedb-cluster conf_change.rs / membership_convergence.rs | Single-server change applied at commit, no pending-change guard | Possible two-leader scenario | Suspicious from reading |
| D6 | nodedb-raft snapshot path | `next_index` never advances after a snapshot; prev below the snapshot is rejected | Liveness | **Confirmed by tests** |
| K1 | kaya-raft cluster_config.rs:20-22 | `quorum = n.div_ceil(2)`, which is not a majority for even n | **Safety bug**: two leaders, divergent commits with 4 voters | **Confirmed by a test** (`repro/kaya/bughunt.rs::b1`) |
| K2 | kaya-raft log.rs:129-150 + node.rs:793 | Snapshot keeps a stale suffix, and the follower acks `last_index` | Safety bug | **Confirmed by a test** (`b2`) |
| K3 | kaya-raft node.rs:299-301 | ReadIndex with no current-term commit; learners and rejections count | Linearizability bug | **Confirmed by tests** (`b4`, `b5`) |
| K4 | kaya-raft cluster_config.rs:586-593 | Joint election quorum is not "both majorities" | Safety bug | **Confirmed by a test** (`b8`) |
| K5–K7 | kaya-raft / kaya-server | Stale snapshot re-emitted; persist-after-send; empty snapshot after restart | Bugs | K5, K7 confirmed by tests (`b3`, `b7`). K6's index-shift half is confirmed (`b6`); its double-vote half is by reading. |
| C1 | trembita node/append.rs:97-108, replicate.rs:40 | Success reply sets `match_index = sent_upper` (newest AE sent, not the one acked) | **Safety bug**: overwritten committed entry | **Confirmed by a test** (`repro/screen/trembita_screen_stale_ack.rs`) |
| C2 | trembita node/append.rs:22 | prev=0 skips the prev check; a delayed duplicate first AE after compaction re-appends old entries at the tail | Log corruption | **Confirmed by a test** (`trembita_screen_prev0.rs` asserts the correct behaviour and fails with last=8 ≠ 6) |
| A1 | Aditya-1304 core/replication.rs:489 | Same prev=0 pattern: the log tail regresses below commit | Log corruption | **Confirmed by a test** (`aditya_screen_prev0.rs`) |
| R1 | raftlog leader/follower.rs:177-187 | Leader trusts the reported tail index without the term; followers report a stale tail | **Safety bug** (two commits at index 1) plus livelock | **Confirmed by a test** (own DSL, `raftlog_screen_test.rs::screen_false_ack`) |
| R2 | raftlog leader/mod.rs:169 | `committed < commit_lower_bound` should be `<=` (Figure 8) | Rule violation | Witnessed with a test-only save-delay knob; the full loss was not built |
| T1 | toydb node.rs:480-484 | A restarted leader (now a follower in the same term) panics on an in-flight `AppendResponse` | **Panic** reachable with crash + in-flight message | **Confirmed by a test** (`repro/toydb/zz_restart_leader_stale_response`) |
| T2 | toydb node.rs:469 | A restarted follower panics on the `ClientResponse` for a request it forwarded before the crash | **Panic** | **Confirmed by a test** (`repro/toydb/zz_restart_follower_stale_client_response`) |

No issues were opened and nothing was pushed.

## Ranked top 3

1. **noraft.**
   - Why: the code shape is ideal (no_std, sans-I/O, 1.7K lines), the logic is all the author's own, and it has a joint-consensus plus learners plus snapshots feature set that maps onto A9-2 and A10.
   - Evidence: a confirmed, non-obvious safety bug (N1) that lives exactly at the persistence boundary our certificates cover, a PBT that structurally cannot see N1, and a fix history showing active bug discovery.
   - **Biggest risk:** weak user base (the author's own crates; about 3K recent downloads are probably mostly automated). Also, the spec needs three widenings: the implicit-term log, truncate-only repair, and the vote overwrite/reset (N2).
2. **nodedb-raft.**
   - Why: it covers the most of our spec (pre-vote, check-quorum, learners, snapshots, ReadIndex, leader transfer) and yields the most real-looking bugs (D1–D4). The project is visibly working on consensus safety (epic #165), and its claims there are contradicted by D2 and D3.
   - **Biggest risk:** single-server membership is applied at commit by an async host layer. That needs a spec variant, and part of the logic sits outside the crate. The core also reads `Instant::now()`, and the project churns fast (3.8K commits in 6 months), so the pin will drift quickly. The licence is BUSL.
3. **toydb.**
   - Why: the smallest (1.0K lines), the best known (7.3K★), the cleanest, and the closest to our spec.
   - **Biggest risk:** low bug yield. Only panic-freedom findings (T1/T2); protocol safety looks right, so it demonstrates the method rather than finding a safety bug.

kaya-raft has the richest bug list, but K1 is a textbook error in a 5-star project with no users. Keep it
as a secondary "even the obvious ones" example, not a headline.

trembita-core (C1, C2) and raftlog (R1, R2) also yield confirmed safety bugs. trembita has no users and is agent-written; raftlog is dead and poll-based. Both are fine as extra witnesses, not as case studies.

## Rejected candidates (one line each)

Wrappers of raft-rs, openraft or omnipaxos (Cargo.toml dependency):
- hiqlite, alopex-chirps, hermesmq, kacy/ember, KalamDB, jgarzik/roodb, nubskr/walrus, samyama-graph, FerrisSearch, tonbo-io/ursula, svix/diom, glennswest/fastetcd, witlox/hpc-core, lichuang/rockraft and coredb: openraft.
- prisma-risk/tsoracle: openraft + omnipaxos.
- hupe1980/rivven, BoatRamp: openraft + raft.
- w41ter/sekas: raft-rs + raft-engine.
- rmqtt-raft, raftify, riteraft, whispem/minikv (older versions): raft-rs.

Fails criterion 1 (shape), from `discovery/shape_rejects.txt` counts after test stripping:

| Repo | Counts |
|---|---|
| deventlab/d-engine core | 254 async fn, 254 atomic hits, 18.3K LOC. It has an authors' TLA+ spec, but is out on shape. |
| flashbots/mosaik raft groups | 9 `unsafe` raw-pointer derefs (shared.rs:143-342); poll-based futures with tokio timers |
| yantrikdb yrp | 36 async fn, 20 locks |
| inferadb consensus | 23 async fn, 24 atomics |
| spacewalkhq/raft-rs | 66 async fn |
| suraft | 81 async fn |
| josefine | 12 async fn, 34 tokio |
| minikv | 89 async fn, 28 locks |
| mosmeh/zakros | 42 async fn |
| sreniatnoc/rusd | 28 async fn, 52 atomics |
| WolfScale | 40 async fn |
| Migorithm/duva | 70 async fn |
| 0xReLogic/ChronosDB | async; 11★ |
| maxnilz/sboxdb | 10 async fn |
| DriftDB | 119 async fn, 258 atomics |
| ruvector-raft | 17 async fn, 15 locks |
| brittonr/aspen | 35 async fn |
| louisphilipmarcoux/raft | 10 async fn |
| akiradeveloper/sorock | 163 async fn |
| dennisss/dacha `pkg/raft` | 149 async fn, 31 locks |
| pinka_raft | 34 async fn |
| alexpovel/miniraft | 16 Mutex/RwLock, 3 atomics |
| andreev-io/little-raft | `Arc<Mutex<_>>` state machine and cluster (replica.rs:54-57); 0 revdeps; no membership |
| eatonphil/raft-rs | Mutex in core; inactive since 2024-02; educational |

Other rejects:
- robot-head/crabka `kraft-core`: sync, 1.9K LOC, KRaft (KIP-595/996). **Archived 2026-09**, and it already carries Creusot-verified pieces (`crates/verified`), which fails the "no prior verification" criterion.
- jackyzha0/miniraft: 1.1K lines, a toy (no persistence, membership or snapshots), no crate.
- YoEight/GethDB geth-consensus: 574 lines, 8★.
- matrixarkai/matrixraft: a 44.7K-line facade, created 2026-08, 10★.
- rk8s Xline CURP: not Raft, async.
- reifydb: `reifydb-sub-raft` is published on crates.io but its source is absent at the repo HEAD.
- tikv/raft-rs, openraft, async-raft: already covered (`../survey/*.md`); mature or async.
- The 2026 one-to-three-star student repos from the "updated" search (e.g. chadahoochie/flotilla, created 2026-09-29): no users.

## What I could not determine

- **Real user counts.** crates.io download totals include bots. GitHub dependents were not scraped. For noraft, nodedb-raft and kaya-raft every reverse dependency is the author's own crate.
- **Production reachability.**
  - N1 depends on the integrator batching several messages before draining actions. The README loop and raftpico do this; I did not check real deployments.
  - For T1 and T2 I relied on reading toydb's transport (`server.rs:148-166`: a bounded per-peer channel with reconnect). The end-to-end panic was not run on a real multi-process cluster.
- **raftpico end to end.** Whether raftpico, as deployed, turns N1 or N3 into an observable violation. raftbare 0.2.2 itself is confirmed at the single-node level.
- **Linearizability through the host.** Whether nodedb-cluster's routing of late responses (D1) and its read path (D2/D3) are exploitable end-to-end through the host, beyond the crate-level tests.
- **Shared cargo registry.** One subagent first built with `CARGO_HOME` pointing at the tla-rs session's shared cargo directory and extracted crates into its `registry/src`. The broken `errno-0.3.14` extraction found there dates from 2026-08-10, not from this run. No project files were touched.

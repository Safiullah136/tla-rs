# Round 7, consensus slice: bug potential of Rust consensus, replication, membership and CRDT code (2026-10-05)

**Question (user).** Which Rust systems would a refinement proof most likely find real bugs in? Ranked by
(1) historical bugs, especially safety bugs in the protocol core; (2) large recent changes; (3) churn in the
core; (4) known complexity. Fit with the method (selection.md §1–§2) is judged separately.

**Method.** All repositories were cloned in full at HEAD on 2026-10-05 (scratch `r7-consensus/repos/`).
For each core path we measured:
- size: `cloc` code lines with `#[cfg(test)]` modules and test files removed ("code"), plus shape greps
  (`selection-evidence/young-2026-09-30/other/tools/shape.sh`);
- history from `git log` on the core paths: commits since 2025-10-05 (c12), 2025-04-05 (c18) and 2023-10-05
  (c36), and "fix" commits (fix12, fix36) whose subject matches
  `fix|bug|panic|race|stale|lost|inconsisten|corrupt|crash|deadlock|safety|split.?brain|data.?loss|regress|wrong|incorrect`.

The keyword counts are only a rough guide. They include lint fixes and miss fixes titled "refactor:",
"[module] Harden …" or written in Chinese, so every section below triages them by hand from diffs, PR bodies
and issues (GitHub REST API). One bug was reproduced by us: chitchat #110 (§2). Two parts were delegated, each
to its own sub-agent, and the results were spot-checked here: the Raft family, and non-Raft consensus.
Nothing was reported upstream.

**Scores (1–5).**
- H: history of correctness bugs in the core. 5 means several safety bugs in 36 months that are still arriving.
- C: recent large change and churn. 5 means a rewrite or a major feature in 18 months and more than 100
  core commits a year.
- X: complexity and notoriety of the protocol and of the authors' extensions.
- Fit: criteria 1–4 of selection.md. 5 means a single-threaded sans-IO core of at most about 6K lines, no
  `unsafe` or atomics, and a spec source.

**Bug potential** is H + C + X.

## 1. Ranked table

The table is sorted by bug potential; ties are broken by the strength of the safety evidence.

| # | System | Core path | Core size (code) | H | C | X | Fit | Why |
|---|---|---|---|---|---|---|---|---|
| 1 | apache/iggy VSR | `core/consensus/src` (+ `core/shard`, `metadata`, `partitions` host) | 8,536 (+10,052 shard) | 5 | 5 | 5 | 1 | VSR written from scratch in 2025-11. About 18 safety-class fixes in 11 months, the latest on 2026-10-02. Open agreement violation #4284. Protocol steps are split across awaits |
| 2 | databendlabs/openraft (0.10 line) | `openraft/src/{engine,raft_state,vote,progress,membership,proposer,log_id,entry}` + crate `quorum-set` | ≈9.55K + 1.4K | 5 | 5 | 4 | 3 | #1802: commit without a quorum, latent since 2023 in every release up to 0.9.24. #1808 stale membership after snapshot. #1795 log gap. `cecb5de8d` stale acks. Synchronous Engine |
| 3 | loro-dev/loro | `crates/loro-internal/src` | 55,852 | 5 | 5 | 5 | 1 | 272 fix commits in 36 months, 68 in 12. Shallow snapshots, mergeable containers and movable list/tree are all new. Open import panics. Uses `unsafe` and locks; 56K lines |
| 4 | deventlab/d-engine | `d-engine-core/src` | 17,569 | 5 | 5 | 3 | 1 | Double vote in a term (fixed 2026-10-04, in every release since v0.2.1). Quorum counted before fsync (#446). Stale linearizable reads (#381). Concurrent atomic log |
| 5 | commonwarexyz/monorepo (Simplex) | `consensus/src/simplex/actors/voter/{state,round,slot}.rs` (+ batcher, types) | 1,714 (≈5K with batcher and types; 11,750 directory) | 3 | 5 | 5 | 3 | Two unproven Simplex extensions in Jul–Aug 2026 (stable-leader terms, optimistic views). #733 quorum bug. #4666 validity bug. Sans-IO voter `State` |
| 6 | robustmq/robustmq | `src/storage-engine/src/isr`, `src/meta-service/src` | 2,907 ISR / 14,558 meta | 4 | 5 | 4 | 1 | Own Kafka-style ISR (2026-06), with an HW-exposure lead. Raft glue wrote log and vote without fsync until 2026-08. Async snapshot install. Runs `loosen-follower-log-revert` |
| 7 | y-crdt/y-crdt (yrs) | `yrs/src` | 20,465 | 4 | 4 | 5 | 1 | 2026 data-loss fixes (delete set lost, swallowed pending update). "ai-gen" transaction rewrite in May 2026. 70 `unsafe` |
| 8 | automerge/automerge | `rust/automerge/src` (sync: 1,677) | 36,366 | 3 | 5 | 4 | 2 | Automerge 3 columnar rewrite and hexane migration. Patch/marks bugs. The sync protocol assumes reliable FIFO delivery |
| 9 | circlefin/malachite | `code/crates/core-{consensus,driver,state-machine,votekeeper}/src` | 5,887 | 4 | 3 | 4 | 4 | Lost-lock bug (`e19d266a`, 2026-04, audit). Polka not matched to value (`3c9d5e97`). Own vote equivocation after restart (#864). WAL gap #1445 open. Public tree frozen since 08-27 |
| 10 | superfly/corrosion | `crates/corro-types/src/{bookie,sync,change}.rs` + `corro-agent` | 1,468 (+17K agent) | 4 | 4 | 3 | 2 | Bookkeeping marked an incomplete change complete, hiding it from anti-entropy (#436). Open #577 drops a failed batch. Plumtree added 2026-08 |
| 11 | xline-kv/Xline (CURP) | `crates/curp/src` | 10,317 | 5 | 1 | 5 | 1 | Rich safety record and open fast-path bug #583 (`xline.md`). No master commit since 2024-12-03. rk8s's vendored copy only changed transport |
| 12 | heqingpan/rnacos | `src/raft` (on async-raft-ext), `src/naming` (Distro-like) | 7,595 / 7,270 | 4 | 3 | 3 | 1 | Writes acked before they were written (fixed 2026-07). Field divergence (#322 open). Inherits async-raft's protocol bugs unchanged |
| 13 | ruma/ruma `ruma-state-res` (discovered) | `crates/ruma-state-res/src` | 2,656 | 3 | 3 | 4 | 4 | Matrix state resolution: protocol "state reset" CVE-2025-49090 (room v12). Code fixes in tiebreaking and auth rules. Normative spec |
| 14 | al8n/memberlist | `memberlist-proto/src`, SWIM part | 3,856 (of 23,744) | 3 | 5 | 2 | 3 | Sans-IO rewrite 2025–26. Aug 2026 fixes for stale-Alive resurrection (#197) and self-leave takeover (#200). Few users |
| 15 | quickwit-oss/chitchat | `chitchat/src/{state,delta,digest,types,failure_detector,lib}.rs` | 2,052 | 4 | 2 | 3 | 5 | Monotonicity assertion failed **in production** (#195, 2026-07) and twice more in 2026. Open #110 (deleted key resurrected) **reproduced by us** at HEAD |
| 16 | haraldng/omnipaxos | `omnipaxos/src` | 3,700 | 4 | 1 | 4 | 5 | Two agreement/snapshot bugs confirmed by our tests (selection.md §5b). Core unchanged since 2025-02. Already planned |
| 17 | n0-computer/iroh-gossip | `src/proto` | 2,691 | 3 | 3 | 3 | 4 | Open PR #163: broadcast peers drift outside the active view on main (an overlay invariant). Most other faults are liveness |
| 18 | kanidm/kanidm replication (discovered) | `server/lib/src/repl` | 2,175 | 3 | 2 | 4 | 3 | Own multi-master replication. Desync and RUV bugs in 2023–24 (#2174, #2211, #2466, #3089). Quiet since |
| 19 | josephg/diamond-types | `src` | 16,982 | 2 | 2 | 5 | 2 | Eg-walker reference. Merge-plan assertion fires on legal graphs (PR #54, 2026-09). Decode panics. Uses `unsafe` |
| 20 | sebadob/hiqlite | `hiqlite/src/store` (+ `dlock`, `hiqlite-wal/src`) | 4,135 (+2,018 WAL) | 5 | 4 | 3 | 2 | Host, WAL and state machines on openraft. Vote-durability fixes #357/#361 (2026-08), WAL truncation #212; outside contract review #369 (95 findings), open #372 (reads served before log replay). Triaged after the first pass (§2); by H+C+X it would rank near 6, kept here for its low fit
| 21 | slawlor/ractor (`ractor_cluster`) | `ractor_cluster/src` | 2,931 | 2 | 2 | 2 | 2 | "Not production ready" per its README. Fixes for session dedup and frame bounds |
| 22 | tikv/raft-engine | `src` | 7,553 | 3 | 2 | 2 | 2 | Log storage, not consensus. #400 (2026-05: `sync()` never fsynced). Older data-loss bugs #290/#314; open #141. Concurrent memtables and purge; only memtable/replay (≈1.5K) is sequential
| 23 | tqwewe/kameo (remote) | `src/remote` | 3,015 | 2 | 2 | 1 | 1 | Remote actors over libp2p. Lifecycle fixes only |
| 24 | caio/foca | `src` | 2,676 | 1 | 1 | 2 | 5 | Cleanest SWIM core, but no correctness fix since 2024 |

**Top three when bug potential and fit are combined** (Fit ≥ 3, then bug potential):
1. **openraft's Engine.** Safety bugs keep landing in exactly the code a refinement covers: the progress and
   quorum ordering (#1802), snapshot and membership (#1808), and ack and inflight handling (`cecb5de8d`).
2. **Commonware's Simplex voter `State`.** A 1.7K-line sans-IO core carrying fresh, unproven protocol
   extensions.
3. **chitchat.** A 2K-line synchronous core with a safety bug reproduced here and production assertion failures.

Malachite (Fit 4) and omnipaxos (Fit 5) follow. Neither is currently changing.

Measured history (core paths as in the table; `scratchpad/r7-consensus/history.out`):

| Core | c12 | fix12 | c18 | churn18 (+/−) | c36 | fix36 |
|---|---|---|---|---|---|---|
| openraft engine / runtime | 204 / 277 | 24 / 39 | 214 / 295 | 19,669/12,772 · 22,336/9,084 | 355 / 477 | 42 / 65 |
| d-engine-core (moved 2026-01) | 43 | 28 | 43 | 131,123/32,328 | 43 | 28 |
| iggy consensus / shard | 101 / 95 | 35 / 46 | 101 / 95 | 23,353/4,602 · 25,090/4,898 | 101 / 95 | 35 / 46 |
| malachite core / sync+wal+engine | 41 / 54 | 23 / 28 | 77 / 100 | 5,384/2,291 · 13,136/4,842 | 114 / 141 | 45 / 49 |
| commonware simplex / marshal+aggregation / p2p | 237 / 206 / 98 | 14 / 9 / 3 | 280 / 226 / 148 | 104,352/51,003 · 80,374/27,481 · 43,003/21,394 | 312 / 226 / 196 | 23 / 12 / 13 |
| omnipaxos | 1 | 0 | 1 | 109/4 | 15 | 4 |
| Xline curp | 0 | 0 | 0 | 0 | 156 | 46 |
| loro-internal | 95 | 68 | 132 | 38,515/11,172 | 618 | 272 |
| automerge | 92 | 12 | 131 | 37,292/19,491 | 186 | 42 |
| yrs | 77 | 22 | 103 | 11,125/8,863 | 276 | 65 |
| diamond-types | 15 | 6 | 22 | 1,599/1,513 | 185 | 33 |
| corrosion agent+types | 136 | 13 | 228 | 19,743/10,599 | 449 | 65 |
| chitchat | 19 | 7 | 26 | 1,850/781 | 77 | 27 |
| memberlist-proto (created 2025-03) | 119 | 34 | 120 | 140,058/52,434 | 123 | 34 |
| foca | 15 | 2 | 22 | 349/389 | 73 | 10 |
| iroh-gossip proto / net | 4 / 13 | 2 / 2 | 19 / 29 | 1,675/824 · 2,529/1,796 | 30 / 112 | 12 / 23 |
| hiqlite store | 19 | 9 | 56 | 5,509/4,420 | 176 | 40 |
| robustmq meta / storage | 121 / 86 | 17 / 9 | 143 / 86 | 41,560/20,630 · 37,945/20,276 | 143 / 133 | 19 / 9 |
| rnacos raft / naming | 23 / 32 | 5 / 1 | 30 / 41 | 1,392/544 · 3,346/1,087 | 107 / 87 | 19 / 11 |
| raft-engine | 5 | 1 | 7 | 1,033/225 | 12 | 3 |
| kanidm repl | 12 | 0 | 17 | 536/181 | 53 | 7 |
| ruma-state-res | 24 | 2 | 48 | 8,658/7,220 | 88 | 8 |
| ractor_cluster / kameo remote | 12 / 8 | 5 / 4 | 16 / 18 | 2,765/503 · 4,116/2,235 | 33 / 37 | 10 / 7 |


## 2. Per-system sections

### Apache Iggy VSR (rank 1)

**Prior note.** `selection-evidence/young-2026-09-30/nonraft/iggy-vsr.md` (pinned `3a00b5ba`, 2026-09-29)
rejected Iggy on shape and size. This section adds the full triage at HEAD `2d7fddba` (2026-10-03).

**Scope of the triage.** It covers all five crates that hold VSR logic: `consensus`, `shard`, `metadata`,
`partitions` and `journal`. Since 2025-11 they have 194 commits and 71 keyword hits, of which about 45 are
real correctness fixes. About 18 of those are safety-class:

- #3824 (08-10): view change truncated committed, client-acknowledged ops.
- #4073 (09-08): a replica was promoted with a hole under its commit point.
- **#4365 (10-02, new since the prior pin):** two failures in recovery and view change.
  - Recovery below the creation view installed an empty primary behind acknowledged writes.
  - A backup in Normal status re-adopted a late duplicate StartView and truncated prepares it had acknowledged.
- #3918 (08-20): state transfer applied a pre-crash WAL suffix as committed.
- #3934 (08-25): the dedup fence was dropped on client-table eviction, so a committed request re-executed.
- #3859: offsets diverged after a view change.
- #4007: a late materialiser's StartView reset heads under the commit floor.
- #4005: an old prepare was applied to a recreated partition.
- #3907: two partitions were aliased onto one VSR instance.
- #4024: read-your-writes was violated on backups.
- #3975: a solo node acknowledged offsets before they were durable.
- #3761, #4063, #3870, #3946, #4253: data loss and resurrection in the WAL and partitions.

**Crash fixes.** #4364 (10-01) the token cleaner panicked shard 0, and the primary and a backup fell on the
same op. #3978 repaired prepares rewound the WAL parent, so nodes could not restart. #3692.

**Open issues.**
- **#4284 (2026-09-24):** "Partition replica commits its own stale prepare after rejoining a newer view
  (committed logs diverge)". It was reproduced in Iggy's simulator with only a network partition, and
  root-caused to `handle_start_view`. The failing test is in the unmerged PR #4285.
- #4294: a primary panics with "committed prepare … must be in journal".
- #3793: journal repair resurrects purged data.

#4284, #4292 and #4294 were filed by one outside party (almostintuitive, aperiodic.io) who is bug-hunting
Iggy actively.

**The prior note's leads.**
- I7 (`handle_start_view` adoption) is now effectively confirmed upstream, by #4365 and #4284.
- I3 (`assert!(header.replica < replica_count)` at `impls.rs:4012`, reachable from the wire) is still present.
- I5 (the TODO that a partition prepare's checksum covers only its header, `impls.rs:4187`) is still present.

**External evidence.** In-repo deterministic simulator (about 9.3K lines) and SIGKILL durability tests. No
GHSA or RustSec entry; no TLA+.

**Fit 1, unchanged.** Protocol state sits in `Cell`/`RefCell` behind `&self`. The decisive truncation,
persistence and commit-walk steps are spread across awaits in a 10K-line host. There are two consensus planes.

**Scores.** H 5, C 5, X 5. This is the bug-density benchmark of the slice, not a case study.

### openraft, 0.10 line (rank 2)

**Prior notes.** `openraft.md` covers the shape and Specula's null result. `openraft-popular-slot.md`
(2026-09-08) scored bug likelihood 2/5. **This round revises that score sharply.**

**Measuring the core.**
- HEAD is `49488dd5` (2026-10-04, 0.10.0-alpha.36). The stable line is 0.9.25. Downloads are 1.80M in total,
  812K recent.
- Since `7c9d04bc6` (2026-09-03), `openraft/src/quorum` is 3 lines. `VecProgress` and the quorum sets live
  in the external crate `quorum-set` 0.2.0 (1,416 code lines, created 2026-07-06), so any port must include it.

**Triage of the fix history.**
- Keyword hits: 49 in 12 months and 82 in 36 months.
- Several real fixes are titled "refactor:" or "change:" and do not match the keywords.
- Real correctness fixes in the core: about 30 in 12 months (about 6 safety, 9 crash, 13 liveness or
  availability) and about 45 in 36 months (about 10 safety).
- Most of the 2026 safety reports came from outside users testing their own deployments. Openraft's
  Jepsen suite found liveness bugs only (#1960, #2080).

**Safety-class bugs:**
- **#1802 / `f076cf6f2` (2026-06-26): "Commit index can increase without actual quorum".**
  - Cause: `VecProgress::update_with` skipped `move_up` for a voter already above the quorum value. That
    broke the descending-order invariant, and a later scan committed a value that 2 of 5 voters held.
  - Latent since `295487a68` (2023-01), so present in 0.8.x, in 0.9.0–0.9.24, and in 0.10 up to alpha.24.
    Backported to 0.9.25 on 2026-07-28.
  - The sub-agent's random simulation (`agent-raft/vecprog/sim.py`) finds counterexamples with 4 and 5 voters,
    and none with 3.
- **#1808 / `01e813a58` (2026-06-27):** snapshot install kept a stale uncommitted effective membership,
  giving disjoint quorums.
- **#1795 / `19f2f0371` (2026-06-25):** after a log read error, the leader sent AppendEntries with
  `prev_log_id=None`, leaving a gap in the follower's log.
- **`cecb5de8d` (2026-07-09):** stale pipelined acks after a log reversion could advance `matching`. The
  commit message calls this a possible "false quorum".
- **#1892 / `ac3e5a898` and `61586bf54`:** a higher-term snapshot at a lower index was accepted while the
  conflicting committed tail was kept. This ended in a production abort.
- **#2095 → `54094270e` (2026-09-15):** truncated entries returned `ForwardToLeader`, so clients retried
  writes that might commit. Duplicate execution.
- **#2118 → `91298ba3f`:** an acknowledged entry was reported lost in a load test. The maintainer disputes it.
- **2024:** blank-log flush on a new leader (`a9f696a91`); `Respond` sent before IO completed (`ee460f376`);
  vote updated from a RequestVote response; an equal vote treated as a grant.

**Crash and open issues.**
- Crash fixes: #1500, #1601 (an `unwrap` in production), #1805, #1872 (found with the hegel property tester),
  #2120.
- **Open #2116:** an `unwrap` at `raft_core.rs:2493` panics on a race between snapshot purge and apply. It is
  reproducible under load and kills 2 of 3 nodes.

**Recent large changes.** Pipelined and `stream_append` replication (2025-12); the `LogIdList` format
(2025-12); entry, membership and log types decoupled from `RaftTypeConfig` (2026-03); joint quorum as
`Vec<BTreeSet>` (2026-06); **Pre-Vote** (2026-06-12); leader restore; a linearizable-read queue (2026-08,
1,224 lines); `change_membership_if` and single-step `append_membership` (2026-08); the `quorum-set` crate
(2026-09). Over 12 months there were 204 engine commits and 277 runtime commits, about 99% by one maintainer.

**Fit 3.** The Engine is synchronous and sans-IO, with no `unsafe` or atomics. The costs are about 11K lines
including `quorum-set`, heavy generics, the adv-mode vote order, and about 250 lines of decisions in
`raft_core.rs` (`openraft.md` §2).

**Scores.** H 5, C 5, X 4. The stale-ack and quorum-order classes are exactly what we found by hand in
nodedb-raft D1, trembita C1 and raftlog R1 (`selection-evidence/young-2026-09-30/raft/README.md`), and
exactly where a matchIndex/commit refinement obligation fails.

### d-engine (rank 4)

**Prior note.** It was rejected on shape (`rust-raft-impls.md`, `raft/README.md`). This round confirms that.

**Project.** HEAD `e0242b1` (2026-10-04). 53★, one maintainer. The public history starts 2025-03-13, and the
core crate was split out in 2026-01 (`799ed01`).

**Commits.** Every commit is titled "fix #N", so the keyword count means nothing. In 12 months there were
about 10 real safety fixes, 3 crash fixes and about 6 liveness fixes. Safety:
- **`e0242b1` (2026-10-04): a double vote in one term.** `BecomeFollower` always reset `voted_for`. A node
  stepping down within the same term forgot its vote and could grant a second candidate, giving two leaders
  in one term. Present since v0.2.1. Established from the code and the fix.
- #329: the leader counted its in-memory last index toward the quorum.
- **#444/#445/#446 → `1d65aae` (2026-10-02):** entries counted toward the quorum before fsync. Data loss on a
  process crash.
- **#381 → `e4654a1` (2026-05):** linearizable reads served without quorum under a partition.
- #418: a snapshot label one retention window behind its data, causing double apply.
- #439: purge/read torn reads.
- #242: data loss on restart.

**Open issues.** #448 (snapshot install keeps the suffix, judged against `last_applied`), #431 (membership
is not durable), #433.

**Large changes.** Four rewrites, each over 10K lines, in 9 months: v0.2.3, v0.2.4, `4835225` and `1d65aae`.
`e0242b1` adds +6.3K lines, and admits "lease can run up to one heartbeat interval too long".

**Spec.** `tla/Raft.tla` (661 lines, 2025-03) has no snapshots, membership or reads, and its "Safety"
invariant checks nothing useful.

**Fit 1.** The log is a lock-free `SkipMap<u64, AtomicU64>` shared with fsync threads (114 atomic sites), the
role handlers are async, and the core is 17.6K lines.

**Scores.** H 5, C 5, X 3.

### Commonware Simplex (rank 5)

**Core.** The 11,750-line `consensus/src/simplex` directory includes mocks and actors. Measured precisely:

| Part | Code lines | Notes |
|---|---|---|
| Voter state machine (`actors/voter/{state,round,slot}.rs`) | 1,714 | 0 async, `unsafe`, atomics or locks; 14 `expect` |
| Voter actor | 1,188 | 43 awaits |
| Batcher core (`{round,votes,verifier}.rs`) | 1,007 | |
| `types.rs` + `elector.rs` | 2,114 | |
| marshal | 15,369 | 684 awaits |
| `ordered_broadcast` | — | removed in v2026.9.0 |

`voter::State` (`state.rs:123`) is a synchronous machine over a clock and an RNG. The actors are single-task
`select_loop!`s, so there is no interleaving inside a step. Persist-then-publish ordering sits in the voter
actor's `on_end`.

**Bug history.** Commits use "[module] Verb …" titles, so the keyword log undercounts. By hand: about 22
real correctness fixes in simplex in 12 months (keyword count 14) and about 32 in 36 months (keyword count 23).
- **#733 (2025-04-15):** `quorum(n)` returned 2f+1 instead of n−f for unaligned n. With n=5 the quorum was 3,
  so two quorums could intersect in one possibly Byzantine node. Safety.
- **#4666 (2026-09-03):** glue treated replayed ancestors as verified and certified a block the application
  would reject. Safety (validity).
- #4038: aggregation acks did not sign the epoch, allowing cross-epoch replay.
- #4979: a block acked before it was durable, and a panic on every restart.
- #2075/#2199: an equivocating leader could crash honest voters through an `assert_eq!`.
- #2070, #2131, #2001: panics on duplicate signers, out-of-bounds indexing and division by zero.
- #4374: a vote reported before fsync.
- #4275, #4317, #4625: liveness wedges and deadlocks.
- #2999: conflicting-vote evidence did not require the two votes to differ.

**Open issues.**
- **#4409:** the batcher's `expect("verified quorum must assemble")` panics on arrival order alone for
  share-weighted schemes.
- #2797: proposals are not journaled, so equivocation detection is lost across a restart.

There is an ongoing review and fuzzing engagement by Asymmetric Research (206 issues labelled
"asymmetric research") and by QED. There is a deterministic runtime and a Twins framework. GHSA has no
entries.

**Users.** Alto, and Tempo (tempoxyz/tempo depends on commonware-consensus 2026.9.0). Simplex is labelled
BETA and marshal ALPHA in the code.

**Recent large changes.**
- Simplex and threshold Simplex merged (#1824, 2025-10).
- The voter refactor that created `state.rs` (#2199, 2025-11).
- Auto-certify plus durability (#3543, 2026-04).
- **Stable leaders with terms (#3352, 2026-07-20, 8.5K lines), where one nullification covers the rest of
  its term.**
- **Optimistic proposal and validation (#3416, 2026-08-10, 8.3K lines).**
- Optimistic certificate assembly (#4800, 2026-09-22).

The voter state files alone had 54 commits in 12 months (+14.6K/−4.2K). The release notes say a term-length
mismatch between nodes "is not detected".

**Spec.** The published Simplex (Chan and Pass) and its short agreement proof. The authors' extensions are
unspecified; Asymmetric Research's #1102 states the modified protocol "has not been formally verified,
proven, or widely used". There is no TLA+ or Quint for Simplex.

**Scores.** H 3, C 5, X 5, Fit 3. Fit would be 4 if the study is scoped to `State` plus the batcher's
`Round`. The batcher↔voter mailbox and the persistence ordering would have to be lifted into effects.

### RobustMQ (rank 6)

**Meta-service.** It runs openraft 0.9.24 as multi-Raft, with the features `storage-v2` and
`loosen-follower-log-revert`. Fixes in its own Raft glue, all in 2026:
- **`c74868c66` (2026-08-16):** log, vote and committed index were written without fsync. The commit message
  names a double vote and the loss of acknowledged entries on power loss.
- **`57fce0eba` (2026-06-04), two bugs:**
  - `install_snapshot` returned `Ok` while the import ran in a detached task, so openraft could purge logs the
    snapshot had not replaced.
  - A RocksDB prefix extractor made `get_log_state` report an empty log after a reopen.

**What the flag does.** In 0.9 it only turns the leader's detection of a follower log reversion from a
`debug_assert` into a log message. It relaxes no vote or append rule. But it hides exactly the second bug
above: lost durable state.

**Missing backports.** The pinned 0.9.24 predates the 0.9.25 backports of #1802 and #1808.

**ISR.** `src/storage-engine/src/isr` is new since 2026-06-05: 2,907 code lines, 62 `async fn`, state in
`DashMap`s. Fixes #1955, #1956 and #1960 (replica epochs) landed in June. The design is Kafka-like (leader
epochs, KIP-101 truncation, high watermark). The design documents (Chinese, `docs/.design/storage-engine/isr*.md`)
list known deviations: no `min_insync_replicas` check, the HW not filtered by epoch, and the follower fetching
before truncation.

**Lead (not established): HW exposure on leader change.**
1. On a leader change, `isr/apply.rs` (around lines 118–136) seeds each ISR follower's LEO with the new
   leader's LEO, on the stated assumption that "all ISR members were caught up".
2. But followers are only guaranteed to be at the old HW.
3. `committable_hw` (`isr/follower.rs:66-77`) therefore jumps at once and is persisted.
4. A sibling that never fetched those entries can then be elected, and data that consumers already read
   disappears.

Kafka avoids this by treating follower LEOs as unknown until they fetch.

**Scores.** H 4, C 5, X 4, Fit 1 (async with shared `DashMap` state; the Raft core is openraft's).

### Malachite (rank 9)

**Prior note.** `selection-evidence/young-2026-09-30/nonraft/malachite.md` (leads M1–M3; #1445).

**No new code.** circlefin/malachite has **no commits since 2026-08-27** (HEAD `72143f6c`). The public tree is
a periodic mirror of Circle's internal tree, and outside fix PRs (#1592, #1594, #1602) were closed unmerged.
The core has not changed since the prior note, so M1–M3 still stand.

**Fix history.** About 14 real correctness fixes in 12 months and about 28 in 36 months. The April–May 2026
batch is labelled "security audit finding", although the README still says "has not been externally audited".
- **`e19d266a` (2026-04-30):** `Driver::apply_input` takes `round_state` with `mem::take`, and an early `?`
  return silently reset `locked`, `valid` and `decision`. A lost lock: safety.
- **`3c9d5e97` (2026-01-20):** a polka certificate was not matched against the proposal's value. Safety
  (the justification for locking).
- **#864 (2025-02):** a node's own votes could equivocate after a restart.
- #921: multiple commits for one height.
- #1177, #1111: panics.
- `fabbbc13` and `d1aae817`: liveness.

**Open issues.** #1445 and #1434 (the WAL), #1555 and #1580 (panics). #1563 and PR #1562 (machine-check
`AgreementInv`) have been untouched since 2026-06-08.

**Lead (not established).** Other driver paths with fallible calls between state mutations, of the class
`e19d266a` fixed.

**Scores.** H 4, C 3 (77 core commits in 18 months, but frozen in public since August), X 4, Fit 4.

### Xline CURP (rank 11)

`xline.md` stands. The 46 keyword hits all predate 2024-10; triaged, about 13 are real CURP fixes. Master
has not been touched since `71479a4f` (2024-12-03), and Xline is CNCF-archived.

rk8s-dev/rk8s vendored Xline at `project/Xline` (2026-01-20). It has 16 commits since, all transport work
(QUIC/HTTP3); 3 touch `crates/curp` and none change the protocol. So it is not a live successor.

**Scores.** H 5 (historical), C 1, X 5, Fit 1 (166 `async fn`, 64 `Mutex`).

### rnacos (rank 12)

**Algorithm.** The Raft algorithm is the crate `async-raft-ext` 0.6.3 (3,187 code lines, frozen since
2023-09-26). It is async-raft 0.6.1 plus a configurable first election timeout, a `Result` from
`send_append_entries`, and formatting, so `survey/async-raft.md` applies line for line.

**Inherited protocol leads (not reproduced):**
- The follower sets `commit_index = leader_commit` before the consistency check (`core/append_entries.rs:28`)
  and applies up to `min(commit, last_log_index)` on a heartbeat. It can apply a divergent suffix.
- The follower truncates after a matching `prev_log` even when the incoming entries already match. A stale
  AppendEntries can cut committed entries.
- Snapshot install never raises `commit_index`.
- The read quorum is N/2−1. Dormant, because rnacos never calls `client_read`.

**rnacos's own storage (`src/raft/filestore`).**
- Append, replicate and delete returned `Ok` once the request was queued. Index-mismatch writes were dropped
  silently.
- Fixed by `6491bd46` → `e806ae19` → `f90a5385` (2026-07-20/21, v0.8.5); the maintainer reproduced the field
  divergences with error injection.
- Field reports: #322 (open; a follower at index 62.9M while the leader is at 552K), #309 (three versions of
  one config on 3 nodes), #277, #217.
- #282: a torn record stopped log loading on restart (fixed 2026-07, issue still open).
- The filestore never calls `sync_all`.

**Naming (Distro-like, the author's own design).**
- Lead: the range index is computed over all nodes but the range length over valid nodes, so some services
  have no owner.
- Most naming properties are convergence.

**Users.** 1,590★, 110K crates.io downloads, 116.8K Docker Hub pulls.

**Scores.** H 4, C 3, X 3, Fit 1.

### omnipaxos (rank 16)

Nothing new. The core has not changed since `bd234be` (2025-02-15). PR #170 (`omnipaxos_runtime`, an async
host, +3,110 lines) merged on 2026-09-19 and is additive and feature-gated. Version 0.2.3 was released on
2026-09-24. Open issues are unchanged: #152 (root cause confirmed by our earlier test) and #136.

**Scores.** H 4 (two agreement-class bugs confirmed by our tests), C 1, X 4, Fit 5. It stays in the plan
for its fit, not for churn.

### hiqlite (rank 20) and raft-engine (rank 22)

Both were triaged after the first version of this file (HEADs: hiqlite `e0a6a8e` 2026-09-25, raft-engine
`097c499` 2026-09-10); the scores below replace the first-pass ones in §1.

**hiqlite.**
- **Core.** `hiqlite/src/store` 4,135 code lines (`hiqlite/src` 20.4K), plus `hiqlite-wal/src` 2,018 code lines
  (created 2025-05-21; 4 `unsafe` for mmap and `sync_file_range`, 23 Mutex/RwLock). Consensus is openraft
  (async, trusted); hiqlite's own code is host, WAL and state machines around it.
- **openraft version.** The workspace asks for `0.9.21`; with no Cargo.lock a fresh resolve picks 0.9.25
  (2026-07-28), which has the #1802 and #1808 fixes, and Rauthy's lockfile pins 0.9.25. Deployments of
  hiqlite ≤ 0.14 with older lockfiles may still be on ≤ 0.9.24. Real exposure: not determined.
- **Vote and log persistence.** With `cache_storage_disk=true` (the default) the cache group shares the DB's
  `hiqlite_wal::LogStore`, and the vote is persisted by temp → `sync_data` → rename → dir-fsync (after
  #357/#361). With `false`, `LogStoreMemory` keeps vote and log in memory and deletes snapshots at start: full
  amnesia on restart, guarded only by leave-on-shutdown and leave-before-rejoin; `loosen-follower-log-revert`
  only stops the leader from panicking when it sees the revert. A crashed in-memory member that never left is
  a documented "known bug… lock up" (`config.rs:139–142`).
- **History.** About 10 real correctness fixes in 12 months and 28 over the repo's life (since 2024-07).
  Safety-class: #212 (2025-06, WAL truncation shifted the wrong end; divergent logs after a deposed leader
  truncates), #357 (2026-08, vote file recreated without fsync: a crash forgets the vote), #361 (2026-08, by
  the openraft maintainer: Vote/Remove/rollover not fsynced, `msync(MS_ASYNC)` a no-op), #188 (counters
  missing from cache snapshots), #358 (wall-clock timestamps inside apply; purge frontier persisted after
  deletion). Crash: #260, #359. Rework: #368 (2026-09-24, +10K/−4K).
- **Outside review.** #369, a line-by-line pass against openraft's storage-trait contract: 95 findings, six
  sent to private advisories (none published). #372 (open, 2026-09-27) lists what remains: F-134 (a node
  serves reads before replaying its log; seen in Rauthy after SIGKILL, reproduced through the public API),
  F-135 (new WAL file's directory entry never fsynced), F-002 (writer continues after a failed flush), F-004
  (`install_snapshot` publishes before restoring).
- **Durability by design.** The default `wal_sync=IntervalMillis(200)` acks before fsync; kept and documented
  by the maintainer (`config.rs:91–117`).
- **`split_brain_check.rs`** only logs membership differences every 60 s; it cannot detect two leaders.
- **Leads (none established).** L-hq1: `is_remote_cluster_member` (`init.rs:576–694`) returns false when all
  peers are unreachable for two rounds, so an amnesiac in-memory node can skip the leave and vote with an empty
  log (double vote); needs `cache_storage_disk=false` plus a crash. L-hq2: nondeterministic apply (#358, TTL
  expiry by local wall clock in `kv_handler.rs:125–188`, dlock H1/H2); a refinement obligation "apply is a
  function of the log" would catch the class. L-hq3: `writer.rs:624` still `.expect`s inside the SQL writer
  thread after #359.
- **Verifiable islands.** The dlock handler (536 lines; H1 in `hiqlite-dlock.md`), the WAL writer loop
  (~560 lines + `wal.rs` 1.7K) against openraft's `RaftLogStorage` contract with a trusted file/crash model,
  `LogStoreMemory` (263 lines).

**Scores (hiqlite).** H 5, C 4, X 3, Fit 2 (async, multi-threaded host; the dlock handler alone is Fit 4–5).

**raft-engine.**
- The WAL engine TiKV uses for Raft logs: 7.5K code lines (1,266 in the optional swappy allocator). Real
  `unsafe` is in `write_barrier.rs` (group-commit list), `codec.rs`, `log_batch.rs` (`transmute`) and the
  allocator; most of the 79 "atomic" hits are `AtomicGroup*` names. Memtables sit behind sharded `RwLock`s and
  purge/rewrite runs concurrently with writes.
- **History.** 12 months: #400 (2026-05, `Engine::sync()` never fsynced because an empty batch returned early)
  and #405 (fd leak). 36 months adds #343 (panic on rewrite failure) and #370 (panic on a stale index after a
  concurrent purge: a multi-threaded race). Older data-loss bugs: #290 (aborted rewrite-rewrite), #314 (atomic
  group partially purged), #319 (tail-record corruption). Open: #141 (2021: a KV tombstone lost in rewrite, a
  deleted key resurfaces), #407, #350, TiKV #15751 ("file seqno out of range" panic).
- 7 commits in 18 months; last release 0.4.2 (2024-04). About 30 failpoint tests; no fuzzing or spec.
- In scope at most: the sequential `MemTable` and replay / atomic-group recovery (≈1.5K lines), where #290,
  #314 and #141 live, against a per-group log+KV spec of our own with a trusted file model. The headline
  property (no acknowledged write lost on crash) needs a multi-threaded crash model, outside the method.

**Scores (raft-engine).** H 3, C 2, X 2, Fit 2 (at most a memtable/recovery side study).

### Gossip, membership and actors: chitchat (rank 15), Corrosion (rank 10), memberlist (rank 14), foca, iroh-gossip, ractor, kameo

### chitchat (quickwit-oss/chitchat) — scuttlebutt membership and KV gossip

- **Core.** `chitchat/src/{state,delta,digest,types,failure_detector,lib}.rs`: 2,052 code lines, 0 `async fn`,
  0 `unsafe`, 0 atomics (the crate's `server.rs` and transports add the async host; whole `chitchat/src` is
  3,587 code lines with 32 `async fn`). `ClusterState::apply_delta` and
  `compute_partial_delta_respecting_mtu` (`state.rs:594`, `:633`) are plain `&mut self` functions.
  HEAD `eaa921d3` (2026-10-01). 378★; crate 248,875 downloads (110,836 recent); the membership layer of
  Quickwit.
- **Bug history.** 27 keyword hits on the core in 36 months, 7 in 12. Triaged, the safety- and crash-class
  ones are:
  - #195 (2026-07-02) "We observed an assert failure of the monotonic assert **in prod**": a gRPC reset raced
    with gossip and could move a node back to an older GC version; and a node whose max-version KV had been
    GC'ed lost its max version. Crash (the `monotonic_property` assertion at `state.rs:603-605`), caused by a
    state regression.
  - #179 (2026-04-17) the same assertion, from a race between two gossip exchanges that produced a reset
    delta from a stale digest; #176 (2026-04-17) an off-by-one (`<` vs `<=`) in `check_delta_status` sent a
    valid delta into reset handling and decreased `max_version`. Crash, from a version regression.
  - #144 (2024-03-29) "Major bugfix": digest deserialization was wrong. #122 (2024-02-19) key-deletion
    logic. `cc12036` (2024-01-17) "fix correctness issues around node reset". #133 (2024-02-28) reset nodes
    briefly reported alive. `739b2e0` (2025-03-10) LRU cache of GC'ed nodes. #170 (2026-04-20) delta built
    from the received instead of the local digest overran the MTU.
  - Open: **#110** (2024-01-25, by a maintainer) "a node can think a key is still alive despite it having
    deleted after a partition"; **#127** (2024-02-27) "if a node to reset state exceeds the MTU, reset might
    not bring us to a version that exceeds other nodes' last_gc".
- **#110 reproduced (established, by us).** Patch and output: `repro/chitchat-110/chitchat-issue110-repro.{patch,out}`
  (a `#[cfg(test)]` module appended to `state.rs`, no protocol code changed). Three `ClusterState`s view one
  node X. B holds X's current state (`a@1`, `k@2` deleted at v3 and GC'ed so `last_gc=3`, `b@4`); C holds an
  older legal view (`a@1`, `k@2`); A holds `a@1`. B answers A's digest with a reset delta that the MTU
  (100 bytes, the minimum) truncates after `a@1`; A resets to `gc=3, max=1`. C answers A's new digest with
  `k@2` (`from_version_excluded=1`); `NodeState::apply_delta` skips a stale entry only when it is a
  tombstone (`state.rs:223-227`), so the live `k@2` is accepted although `2 <= last_gc_version`. B then sends
  `b@4`; A and B now have the same `max_version=4`, B sends nothing more, and A keeps `k` forever while B,
  the owner's view, does not. This is a safety violation of the scuttlebutt contract (a GC'ed deletion is
  undone), reachable with legal messages and the MTU, not liveness.
- **Recent changes.** Small: digest compression (2026-08-03, 1,013 lines), stricter gRPC-gossip trigger
  (2025-12-19), extra cluster IDs (2026-09-30), adaptive failure-detection timeouts. 19 core commits in 12
  months.
- **External evidence.** Quickwit's production (#195). No Jepsen, fuzzing or model checking found; proptest
  is a dev-dependency. `ALGORITHM.md` (64 lines) and the Scuttlebutt paper (van Renesse et al., LADIS 2008)
  are the spec sources. No public code-level proof found.
- **Fit.** Good. The reconciliation core is synchronous and small; time (`Instant`) and the failure
  detector are inputs. The safety properties are crisp: per-owner monotonicity of `(last_gc_version,
  max_version)` (the assertion the code already has), no resurrection of a GC'ed deletion, and a replica's
  KV map for owner X is always a state X actually had (a prefix of X's history, modulo GC). The latter needs
  a spec with GC and reset, which ALGORITHM.md describes in prose only.
- **Scores.** H 4 (prod assertion failures in 2026 and an open, now reproduced, resurrection bug); C 2
  (light churn); X 3 (scuttlebutt plus own GC/reset/MTU extensions); Fit 5 (2K-line synchronous core,
  crisp invariants, spec source).

### Corrosion (superfly/corrosion) — Fly.io's gossip-replicated SQLite

- **Core.** Version bookkeeping and sync: `crates/corro-types/src/{bookie,sync,change}.rs` (1,468 code
  lines, sync code over `rangemap` sets; the bookie is behind `ArcSwap`/locks since "Make bookie lockless",
  2026-03-04), plus change application and broadcast in `crates/corro-agent/src/{agent,broadcast,api/peer}`.
  Agent and types together are 18,658 code lines with 105 `async fn`, 182 `tokio::` hits, 7 `unsafe`,
  16 atomics. CRDT merging is delegated to cr-sqlite (a C/Rust SQLite extension; Fly maintains the
  `superfly/cr-sqlite` fork). HEAD `ef243dd1` (2026-09-21). 1,860★; runs Fly.io's global routing state.
- **Bug history.** 65 keyword hits in 36 months, 13 in 12 (many are lint/test fixes). Correctness bugs in the
  bookkeeping, which decides which versions a node still needs:
  - #436 (2026-03-05): "a partial change with range 1..=1 would be seen as completed (and not requested
    during syncs) even though it is missing the change with seq 0". A lost change hidden from anti-entropy:
    safety-class.
  - #437 (2026-03-06): the local node's booked versions were not loaded at startup (`WHERE ordinal > 0`
    left over). #438 (2026-03-09) empty seqs in partials. #446 (2026-03-25, +1,357/−992) partials in the
    database and in the in-memory bookie could disagree; now updated together. #422 stale partials rows.
  - `05832b3f` (2025-06-09) "update crsqlite to fix decreasing db_version on restart"; `6363bb45`
    (2025-06-25) bookkeeping switched to cr-sqlite's `db_version`; `0a76a4d3` (2025-07-28) an admin command
    "to reconcile gaps". #116 (2023-12) partials inconsistencies; #96 (2023-11) corrupt changeset; #90
    (2023-11) changes skipped on re-subscription.
  - #549 (2026-08-31, +588) validate inverted ranges in sync state, requests and changes before
    processing (crash/robustness).
  - Open: **#577** (2026-09-17, external reporter): when a batch fails on a SQLite interrupt or OOM, the
    emergency halving path drops the popped batch (`// TODO: requeue the changes`, `handlers.rs:851`) while
    the `seen` cache still filters rebroadcasts, so the node lags until anti-entropy notices. The halving
    path was added on 2026-04-22 (`18f6b2d9`). #566 plum-foca maintenance tick misses departures; #569
    `Members::add_member` does not re-key by address.
- **Recent large changes.** Plumtree broadcast (#492, 2026-08-19, 2,122 lines; #525 priority dropping);
    lockless bookie (2026-03-04, 1,125); batched bookkeeping updates (#448); burstable change processing;
    cr-sqlite `db_version` bookkeeping (2025-06-25, 2,977); Antithesis integration (2025-05-27).
- **External evidence.** Fly.io's own write-up ("Corrosion", fly.io/blog/corrosion) describes the
  2024-09-01 fleet-wide outage (a `parking_lot` `RwLock` deadlock in an `if let`, in fly-proxy's use of the
  state), the nullable-column backfill storm and the Consul certificate storm; infra-log entries
  (2024-05-19 schema not reloaded; a 2025 migration that broke query plans). None is a bookkeeping bug.
  Antithesis runs against Corrosion. No formal model found; #120 (2023, open) proposes testing plum-foca with
  stateright.
- **Fit.** Poor as a whole: tokio throughout, SQLite in every transition, cr-sqlite underneath. The
  bookkeeping (needed/partial range sets per actor and `compute_available_needs`) is a synchronous kernel
  worth a sub-study, with a crisp property: a version is recorded as complete only if every seq of it was
  applied, so anti-entropy never stops asking for a missing change. It would need the database writes it
  mirrors as host contracts.
- **Scores.** H 4 (a lost-change bookkeeping bug in 2026 and a cluster of consistency fixes); C 4 (plumtree,
  lockless bookie, batch processing in 18 months); X 3; Fit 2.

### memberlist (al8n/memberlist) — Rust port of HashiCorp memberlist, rewritten sans-IO

- **Core.** Rewritten in 2025–2026 into `memberlist-proto` (sans-IO, `no_std`): 23,744 code lines in all,
  but most is transport (QUIC 4,485, endpoint 2,851, streams 2,485, TLS 2,095, TCP 1,264). The SWIM part
  (`members`, `probe.rs`, `suspicion`, `awareness`, `broadcast`, `node.rs`, `endpoint`) is 3,856 code lines,
  0 `unsafe`, 1 atomic hit. HEAD `2156126` (2026-09-15). 140★; `memberlist` 42,990 downloads (9,801 recent).
- **Bug history.** The crate is young in its present form (`memberlist-proto` first commit 2025-03-04;
  restructure `c6d589d`, 2026-06-05, 51K lines). 34 keyword hits in 12 months, nearly all in an
  August 2026 wave of fixes for findings from the author's own audits (#157, #158, #162). Protocol-relevant:
  #197 "advance stored incarnation on higher failure evidence to block stale-Alive resurrection" and #200
  "close the self-leave member-ID takeover" (membership safety: a dead or left member re-admitted by stale
  evidence); #188 broadcast-GC and probe single-flight; #202 handshake refutation ordering. The rest are
  resource bounds and driver lifecycle.
- **External evidence.** A VOPR-style simulator gate (#207); fuzzing in CI (#211). The algorithm is
  HashiCorp memberlist (SWIM + Lifeguard), which is battle-tested in Go.
- **Fit.** Shape good (sans-IO core), size of the SWIM part acceptable, but users are few and the
  safety properties (incarnation monotonicity, no resurrection) are local. Not a priority.
- **Scores.** H 3; C 5; X 2; Fit 3.

### foca (caio/foca) — sans-IO SWIM

Prior note: selection.md §5b. 2,676 code lines, `no_std`, no `unsafe`. Only 10 keyword hits in 36 months,
all lints and docs; no correctness fix since 2024. 238★, 232,882 downloads; used by Corrosion (through
`plum-foca`). **Scores.** H 1; C 1; X 2; Fit 5. Clean, but little bug potential.

### iroh-gossip (n0-computer/iroh-gossip) — HyParView + Plumtree

- **Core.** `src/proto` (sans-IO): 2,691 code lines, 0 `async`, 0 `unsafe`; `src/net` is the async host
  (1,625). 145★; 782,731 downloads (398,083 recent), pulled in by iroh.
- **Bug history.** Protocol fixes in May 2025: #56 "only add peers to active view after receiving neighbor
  messages", #57 shuffle replies, `0abface7` "ensure eager relation is symmetrical", `b65cdcea` graft timer.
  Open PR **#163** (2026-09-22, +2,231/−73) tests HyParView and Plumtree against their papers and reports
  that on main "a Graft, Prune, IHave, or payload that arrives from a former neighbor puts it back into the
  broadcast peers for good" (the invariant eager ∪ lazy ⊆ active view fails), "a failed neighbor request
  ends the refill of the active view", and isolated peers are never reconnected. Other open items are net-layer
  liveness and resource issues (#140 actor panics on `JoinError::Cancelled`, #145 leak, #172 a shared
  connection closed by one topic).
- **Fit.** Good shape; the safety content is the overlay invariants (#163's first one is genuinely safety:
  a bad state is reached in a finite prefix); most of what is wrong is liveness. Default `metrics` feature uses
  atomics (selection.md §5b).
- **Scores.** H 3; C 3; X 3; Fit 4.

### ractor_cluster (slawlor/ractor) and kameo remote (tqwewe/kameo)

- **ractor_cluster**: 2,931 code lines, 34 `async fn`, 40 `tokio::`; node sessions, authentication handshake
  and process groups. The README says it "shouldn't be considered production ready". Fixes: #451
  (2026-07-28) deterministic deduplication of node sessions, #448 bounded frame allocation, #269 (2024)
  remote actors joined into the wrong PG scope. ractor itself is widely used (1.25M downloads; Meta's
  Thrift overload protection), ractor_cluster much less (89K, 6.6K recent). **Scores.** H 2; C 2; X 2; Fit 2.
- **kameo remote**: 3,015 code lines over libp2p (Kademlia registry, request/response); 16 `async fn`.
  Fixes are actor-lifecycle (#254 actors not unregistered on stop; a supervisor deadlock). No protocol of its
  own beyond registration. **Scores.** H 2; C 2; X 1; Fit 1.

### CRDT libraries

**What a safety property is here.** Convergence in the limit is liveness. Three safety forms are in reach:
(a) two replicas that have applied the same set of operations are in the same state (a finite bad prefix:
same set, different state); (b) a sync protocol never treats a change as known by the peer when it is not;
(d) save/load and encode/decode round-trip, and no panic on any valid or malformed input. Algorithm-level
proofs of (a) exist for RGA and other CRDTs in Isabelle (Gomes, Kleppmann, Mulligan, Beresford, OOPSLA 2017)
and for OpSets; no public code-level proof of any of these four libraries was found.

#### loro (loro-dev/loro)

- **Core.** `crates/loro-internal/src`: 55,852 code lines; 18 `unsafe` (string arenas, rich-text slices,
  `lib.rs`), 100 atomic hits, 64 `Mutex<` (the document is `Send + Sync` behind locks). 6,189★; `loro` crate
  770K downloads (467K recent), `loro-crdt` npm 765K/month.
- **Bug history.** The highest fix rate in this slice: 272 keyword hits in 36 months, 68 in 12 (triaged: the
  12-month list is almost entirely real bugs, not chores). September 2026 alone: #1172 inconsistent stored
  data after shallow re-export, #1169 imported Text ops past the end accepted, #1159 a container's parent
  resolved from the wrong change, #1153/#1134 deleted containers restored wrongly by move/undo, #1138
  multi-child MovableList diffs "losing elements", #1119/#1123/#1124 shallow-snapshot exports keeping or
  dropping the wrong containers, #1090 shallow-snapshot concurrency boundaries. Earlier: #952 (2026-04) imports
  made atomic with rollback, #943 "production panic regressions", #965 "remove unsound memory usage",
  #1066 `import_batch` exiting detached mode, #1058 false concurrent import replay. Open: #1068 `import()`
  panics when a remote update depends on ops folded into a shallow snapshot and "the panic poisons the doc
  mutex"; #1046 MovableList panic on a delete and a concurrent edit+move imported as separate batches
  (a 1.13.7 regression); #907 `forkAt` during a `checkout` event corrupts the document.
- **Recent large changes.** Mergeable containers (2026-06), shallow snapshots and their export modes,
  JSON-path and typed container trees (2026-09), version 1.x releases every few weeks.
- **External evidence.** A fuzzing crate (`crates/fuzz`; #953 "improve fuzzing coverage and fix discovered
  bugs"). Spec sources: Fugue (Weidner and Kleppmann) for text, Kleppmann's move operation for trees,
  Loro's own documents for the rest.
- **Fit.** Poor: 56K lines, `unsafe`, shared-state document. The bug potential is real but the
  closure is far beyond a case study.
- **Scores.** H 5; C 5; X 5; Fit 1.

#### Automerge (automerge/automerge)

- **Core.** `rust/automerge/src`: 36,366 code lines, 1 `unsafe`, 0 atomics. The sync protocol
  (`sync.rs`, `sync/{bloom,state,message_builder}.rs`): 1,677 code lines, synchronous. 6,637★; crate
  666K downloads, npm 277K/month.
- **Bug history.** 42 keyword hits in 36 months, 12 in 12. Mostly patch and marks/spans correctness
  (wrong patches emitted for conflicts and multi-unit replacements, July 2026), #1083 (2025-05) log migration
  under transaction isolation, `3df5fb633` (2025-10) clock caching, `f354efc95` (2024-05) "corruption caused by
  missing actor indexes". Sync: `bbe10889f` (2026-07-07) "avoid stale orphan sync needs"; #821 (2023-12)
  backward incompatibility of new sync messages. Open: #1284 and #772 (sync loops forever if a message is
  lost; the protocol assumes reliable in-order delivery), #760 (a peer generates no sync message after list
  changes), #1270 duplicate splice results after `changeAt` + clone (3.0+), #1351 decode panic at 2^23 bytes,
  #1187 panic in `migrate_actors`.
- **Recent large changes.** Automerge 3: in-memory columnar compression (2025-05-08, 22,799 lines); migration
  to the `hexane` v1 API (2026-07-06); read-only sync (2026-04-14); diff unification (2025-09).
- **Fit.** The sync protocol alone is a reasonable target (synchronous, 1.7K lines, spec in Kleppmann and
  Howard's "Byzantine Eventual Consistency and the Fundamental Limits of Peer-to-Peer Databases", 2020),
  with property (b) under a FIFO reliable-channel contract. But its closure reaches the change graph and
  storage, and the open sync issues are liveness under loss, which the method does not cover.
- **Scores.** H 3; C 5; X 4; Fit 2.

#### yrs (y-crdt/y-crdt)

- **Core.** `yrs/src`: 20,465 code lines, **70 `unsafe`** (raw block pointers), 40 atomic hits. 2,173★; 3.8M
  downloads (1.9M recent); the Rust port of Yjs (yjs: 38M npm downloads/month).
- **Bug history.** 65 hits in 36 months, 22 in 12. Data-loss and divergence class in 2026: `648e7fe4`
  (2026-06-12) "delete set can be lost after apply update", `c93820da` "swallowed pending update", `97095f2e`
  (2026-05-04) "apply delete skips over blocks", `ed78a052` (2026-07-13) missing right neighbour when
  inserting at index 0, `eecf48a7` malformed updates abort the process. Open: #679 client IDs ≥ 2^53 panic in
  debug and are truncated in release (2026-09-29), #407 inconsistencies when removing from maps, #373 memory
  safety issues (heap corruption, segfaults), #221 incorrect merged text with big client IDs.
- **Recent large changes.** A May 2026 refactor, much of it labelled "ai-gen" in the commit titles:
  transactions and update integration rewritten (2026-05-25), `IdMap`/`IdSet`, `move_to` removed,
  53-bit client IDs.
- **Fit.** Fails criterion 1 on `unsafe` alone.
- **Scores.** H 4; C 4; X 5; Fit 1.

#### diamond-types (josephg/diamond-types)

- **Core.** `src`: 16,982 code lines, 20 `unsafe`. 1,841★; crate 49K downloads, last release 2022 (1.0.0).
  The reference implementation of Eg-walker (Gentle and Kleppmann, EuroSys 2025).
- **Bug history.** 33 hits in 36 months, 6 in 12: decode panics on malformed input (#51, 2026-07), a merge
  plan walker `debug_assert` firing on legal graph shapes (PR #54, 2026-09, found by a downstream simulation
  harness), content-tree rewrite bugs in 2024. Open: #50 `OpLog::load_from` panics on malformed bytes.
- **Fit.** Single-threaded, but `unsafe` and size. **Scores.** H 2; C 2; X 5; Fit 2.


### Discovered: Kanidm replication (kanidm/kanidm)

- **What.** Kanidm (5,441★, identity management server, Rust) has its own multi-master replication since
  2023: change IDs (CIDs), a replication update vector (RUV), tombstones and conflict entries, modelled on
  389-DS. Core `server/lib/src/repl/{consumer,supplier,ruv,cid,entry,proto}.rs`: 2,175 code lines,
  0 `async fn`, 0 `unsafe`, 0 atomics; it runs inside a single write transaction. Conflict resolution also
  lives in `entry.rs` and the value sets, which the closure must include.
- **Bug history.** 53 core commits in 36 months, 7 keyword hits. Real replication-consistency bugs:
  #2174 (2023-10) "Consumers that do not receive any changes in an extended period will cause replication
  desync"; #2203/#2211 (2023-10) RUV rebuilt wrongly at startup, tombstone purge failed; #2182 "check
  incoming RUV that the current server's id has not advanced"; #2466 (2024-02, +1,017/−626) "Fix RUV trim":
  "fixes two major issues with replication" (a refreshed server keeping its id made its supplier believe it
  was lagging); #3089 (2024-10) incremental replication after an upgrade produced conflicts on migrated
  entries. Quiet since: 12 commits in 12 months, no fix.
- **Fit.** Good shape (synchronous, inside one transaction, small module); the spec would be ours (the
  389-DS/LDAP MMR design, Kanidm's design documents in `book/src/developers/designs/replication*.{rst,md}`), with crisp
  properties (no change applied twice or skipped across the RUV, a purged tombstone never resurrected,
  convergence of entries with equal change sets as safety). The closure through `entry.rs` and the backend
  is the cost.
- **Scores.** H 3; C 2; X 4; Fit 3. A sleeper: real users, own protocol, a past cluster of desync bugs.

### Discovered: Matrix state resolution (ruma/ruma `ruma-state-res`)

- **What.** The Rust implementation of Matrix state resolution v2/v2.1, used by the Conduit family of
  homeservers (continuwuity 1,094★, tuwunel 2,587★ maintain forks). `crates/ruma-state-res/src`: 2,656 code
  lines, synchronous, 0 `unsafe`. 126,718 downloads.
- **Why it matters.** State resolution is the Matrix room's replication merge rule, and it is notoriously
  bug-prone: Project Hydra (matrix.org, 2025-08) fixed "state resets" at the protocol level
  (CVE-2025-49090, state resolution v2.1, room version 12). Code-level fixes in ruma: `22b8519c9`
  (2024-11) tiebreaking comparisons, `5307daf90` (2025-03) `auth_check` for third-party invites,
  `1df8253db` (2026-05) knock authorization in room versions 7–9, the room v12 changes (2025-08).
- **Fit.** A pure function over an event DAG, with a normative spec (the Matrix specification). The
  property is functional conformance (and determinism), not a distributed safety property; it fits the method
  as "code departs from the protocol", not as a protocol proof.
- **Scores.** H 3; C 3; X 4; Fit 4.

### Discovered, briefly

| System | Why it is not higher |
|---|---|
| vlcn-io/cr-sqlite (3,806★; Rust and C SQLite extension; Corrosion's CRDT layer, Fly maintains a fork) | FFI and `unsafe` throughout; the upstream is slow (last commits are build fixes); a Corrosion bug fixed by upgrading it: "decreasing db_version on restart" (2025-06) |
| hyperledger-iroha/iroha (489★; Sumeragi BFT, permissioned ledger) | blockchain-family, async, large; outside the paper's set |
| openebs/mayastor (1,070★; NVMe-oF nexus replicas and rebuild) | SPDK reactor with FFI `unsafe`; storage slice |
| p2panda (575★), iroh-docs (75★), holochain kitsune2 (23★) | log or set reconciliation; few users or early |
| ShisoftResearch/bifrost, spacewalkhq/raft-rs, little-raft, dacha | no users, or already rejected on shape in `selection-evidence/young-2026-09-30/raft/README.md` |

## 3. Concrete leads

"Established" means reproduced by us or confirmed by an upstream fix or an upstream reproduction; everything
else is a lead.

| # | System | Where | What | Status |
|---|---|---|---|---|
| L1 | chitchat | `state.rs:223-227` (`NodeState::apply_delta`), `:633` (`compute_partial_delta_respecting_mtu`) | A reset truncated by the MTU, followed by an older peer's delta, resurrects a key whose deletion was GC'ed. A and B then agree on `max_version` and never repair it (open #110) | **Established by us**: `repro/chitchat-110/chitchat-issue110-repro.{patch,out}`, HEAD `eaa921d3` |
| L2 | chitchat | open #127 | A reset that exceeds the MTU may not bring a node past other nodes' `last_gc`; this is a sibling of L1 | lead |
| L3 | openraft | crate `quorum-set` (`VecProgress`, rewritten 2026-07: `4270082d8`, `bbc1a951f`) | The ordering invariant behind the commit scan, whose violation was #1802, now lives in a new external crate | lead (proof target) |
| L4 | openraft | `engine/handler/leader_handler/mod.rs:79-82` | Caller obligations ("the previous membership is committed", and `TODO(xp): … refuse append`) are enforced in `raft_core.rs`, outside the Engine. The new `append_membership` and `change_membership_if` paths (2026-08) are siblings | lead |
| L5 | openraft | `raft_core.rs:2493` | `get_log_id(..).unwrap()` races snapshot purge against apply (open #2116) | established upstream (reproduced by the reporter); in scope only if the command executor is modelled |
| L6 | Iggy | `handle_start_view` (`impls.rs` ~3329) | A replica commits its own stale prepare after rejoining a newer view (open #4284) | established upstream (simulator) |
| L7 | Iggy | `impls.rs:4012`, `:4187` | `assert!(header.replica < replica_count)` is reachable from the wire; a partition prepare's checksum covers only its header | lead |
| L8 | d-engine | `raft_log_core.rs:297-299` + `replication_handler.rs:389-404` | When the prev check fails, the follower returns its own tail as the verified match point, and that point is used for both the success reply and the commit | lead |
| L9 | d-engine | open #448, #431 | Snapshot install keeps the log suffix after a check against `last_applied`; membership is not durable | lead |
| L10 | RobustMQ | `isr/apply.rs` ~118-136, `isr/follower.rs:66-77` | On leader change, follower LEOs are seeded with the new leader's LEO, so the HW jumps and a later election can lose data that was already read | lead |
| L11 | RobustMQ, hiqlite | `Cargo.toml` features | `loosen-follower-log-revert` silences openraft's detection of a follower's lost log. Pinned openraft versions below 0.9.25 still carry #1802 and #1808 | established (versions); impact is a lead |
| L12 | Commonware | `simplex/actors/voter/state.rs:712-735`, `:1430` | The same-term vote exception, term-wide nullification coverage and optimistic views (2026-07/08) rest on an agreement argument that is sketched but not proved. A mismatch in term length between nodes is not detected | lead (best agreement-bug candidate in the slice) |
| L13 | Commonware | batcher `verifier.rs:220` | `expect("verified quorum must assemble")` panics on vote arrival order alone for share-weighted schemes (open #4409) | established upstream |
| L14 | Malachite | `core-driver` | Other fallible calls between state mutations, of the lost-lock class fixed in `e19d266a`; M1 (#1445), M2 and M3 from the prior note still stand | lead |
| L15 | rnacos (async-raft-ext) | `core/append_entries.rs:28`, `:110-113`, `install_snapshot.rs:135-138` | async-raft's commit-before-check, stale-AppendEntries truncation and snapshot commit bugs, inherited unchanged | lead (known in async-raft) |
| L16 | Corrosion | `agent/handlers.rs:851` | The emergency batch-halving path drops a popped batch while the `seen` cache filters rebroadcasts (open #577). The path was added in 2026-04 | lead |
| L17 | Corrosion | `corro-types/src/bookie.rs` | After #436 (an incomplete partial marked complete), other range edges in the gap and partial bookkeeping are siblings of that fix | lead |
| L18 | iroh-gossip | `proto/plumtree.rs` | Messages from a former neighbour put it back into the broadcast peers (eager ∪ lazy ⊄ active view). Open PR #163 fixes this | established upstream (simulation tests in #163) |
| L19 | yrs | `update.rs`, `transaction.rs` | The May 2026 "ai-gen" transaction rewrite was followed by delete-set loss and swallowed-update fixes in June. Further siblings in the integration path are likely | lead |
| L20 | loro | open #1068, #1046, #907 | Import panics on shallow-snapshot dependencies and poisons the doc mutex; a MovableList panic on concurrent move imports; `forkAt` during `checkout` corrupts state | established upstream (issue repros) |

## 4. Not done, and caveats

- **Partial work.** hiqlite's and raft-engine's histories were triaged after the first pass (§2). Commonware's GHSA
  list is empty (`gh api`), but its audit reports were not read.
- **Possibly underestimated.** The keyword counts miss fixes titled "refactor", "[module] Harden" or written
  in Chinese. Openraft, Commonware and rnacos are probably undercounted.
- **Sources of the delegated sections.** The Raft-family and non-Raft consensus sections condense two
  sub-agents' reports. Their key claims were spot-checked here: openraft `f076cf6f2` and #1802, d-engine
  `e0242b1`, Iggy #4284, Commonware #733.
- **Reproduced bugs.** L1 is the only reproduction in this round. It builds the three views directly with
  crate-internal APIs; it was not run through the UDP or gRPC host.
- **Absence claims.** "No public code-level proof found" is a search result for every system here.

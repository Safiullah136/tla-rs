# async-raft/async-raft — case-study suitability

Scratch paths used below:
- clone: `scratchpad/repos/async-raft` (`git clone --depth 1`, HEAD `bcc246ccf8fa2858baf8e07bf760ee6db4d85cf6`, 2021-05-26, crate version 0.6.1)
- Specula record: `scratchpad/specula-cs/systems/async-raft/modules/core/runs/case-studies-async-raft/`

## 1. Identity

- Repo: https://github.com/async-raft/async-raft — "An implementation of the Raft distributed consensus protocol using the Tokio framework." Rust only (crate `async-raft` + reference store `memstore`).
- `gh api repos/async-raft/async-raft`: 1092 stars, 85 forks, `archived: false`, `pushed_at: 2023-02-12` (CI/metadata only; last code commit 2021-05-27 per `gh api repos/.../commits?per_page=1`), 21 open issues.
- Maintenance: **abandoned since mid-2021** (Specula's analysis-report §"Project Status": maintainer confirmed in issue #140). Not formally archived; successor is **databendlabs/openraft** (fork by @drmingdrmer, see `repos/openraft/derived-from-async-raft.md`, which lists 23 bugs fixed while carrying the code forward).
- Which commit Specula used: the instrumentation patch (`harness/patches/instrumentation.patch`) carries pre-image blob ids `cf3594a` (core/append_entries.rs), `011ae4a` (core/client.rs), `6cb1a4e` (core/mod.rs), `fc198d1` (core/replication.rs), `ba9ff68` (core/vote.rs), `eaa1681` (lib.rs), `4d717cf` (replication/mod.rs). `git hash-object` on the upstream clone reproduces all seven ⇒ Specula evaluated **upstream master = v0.6.1, commit bcc246cc** (no fork, no local patches). The `.record` manifest itself does not name a commit (`identity.confidence: low`).

## 2. Core protocol module(s)

Crate layout (`wc -l async-raft/src/**/*.rs`, 4821 raw lines):

| file | raw lines | role |
|---|---|---|
| `core/mod.rs` | 962 | RaftCore struct, `main()` loop, per-role `run()` loops (`tokio::select!` at lines 623/801/865/926), state transitions, `save_hard_state` |
| `core/append_entries.rs` | 305 | AppendEntries RPC handler + apply-to-SM |
| `core/vote.rs` | 161 | RequestVote handler + candidate response handling |
| `core/client.rs` | 372 | client write/read (linearizable read quorum) |
| `core/admin.rs` | 268 | membership change / joint consensus |
| `core/install_snapshot.rs` | 141 | InstallSnapshot handler |
| `core/replication.rs` | 370 | leader-side replication bookkeeping, `calculate_new_commit_index` |
| `replication/mod.rs` | 838 | per-follower `ReplicationCore` task (line-rate / lagging / snapshotting sub-states) |
| `raft.rs`, `storage.rs`, `network.rs`, `config.rs`, `error.rs`, `metrics.rs`, `lib.rs` | 1404 | public API, `RaftStorage` (13 async methods) / `RaftNetwork` (3) traits |

cloc (`cloc async-raft/src memstore/src`): **3863 code lines** (17 files). Core = `core/` + `replication/`: `cloc async-raft/src/core async-raft/src/replication` ⇒ **2498 code lines** (8 files).

Separability from I/O: **not separable as written.** There is no `step(msg) -> outputs` object. Every handler is an `async fn` on `RaftCore` that awaits the storage trait in-line (`self.storage.save_hard_state(..).await`, `append_entry_to_log`, `apply_entry_to_state_machine`, `get_log_entries`) and talks to per-follower tasks over `mpsc`/`watch` channels. The leader's commit-index computation depends on `ReplicaEvent`s arriving from those tasks. Protocol decisions are, however, all made on the single RaftCore task (`&mut self`, no concurrent handler execution — Specula analysis-report §"Concurrency Model"), so a sync core *could* be extracted by turning each `.await` on storage into an emitted command — i.e. by rewriting it into the openraft Engine/Runtime shape. That is a restructuring, not a near-verbatim port.

## 3. Code-shape metrics (core = `async-raft/src/core async-raft/src/replication`, run from `async-raft/src`)

| metric | grep | count |
|---|---|---|
| `async fn` | `grep -rn 'async fn' core replication` | **42** (per file: mod.rs 6, client.rs 7, replication/mod.rs 9, admin.rs 5, core/replication.rs 5, append_entries.rs 4, install_snapshot.rs 4, vote.rs 2) |
| `.await` | `grep -rn '\.await'` | **115** (mod.rs 30, replication/mod.rs 19, append_entries.rs 15, client.rs 15, install_snapshot.rs 13, core/replication.rs 11, admin.rs 7, vote.rs 5) |
| `tokio::`/`futures::` | `grep -rnE 'tokio::\|futures::'` | 38 |
| channels (`mpsc`/`oneshot`/`watch::`) | | 42 |
| `select!`/`spawn` | | 28 |
| `unsafe` | | 1 (a comment, `core/mod.rs:171`) — **0 real** |
| `Atomic*`/`Ordering::` | | 0 |
| `Arc<Mutex`/`RwLock` | | 0 |
| `unwrap()` / `expect(` / `panic!` | | 0 / 0 / 0 |
| `assert!`/`debug_assert` | | 2 |
| `dyn` trait objects | | 0; generics: every impl block is `impl<D: AppData, R: AppDataResponse, N: RaftNetwork<D>, S: RaftStorage<D,R>>` (17 such headers) — storage/network are generic trait params with `async_trait` methods |
| crypto | `ed25519\|blake\|sha[0-9]\|bls\|hmac\|ring::` | 0 |
| serialization in logic | `serde\|Serialize\|bincode` | 2 (derive on message types only) |
| `HashMap`/`HashSet` | | 7 (`nodes`, `non_voters` replication maps; iteration in `calculate_new_commit_index` collects into a Vec and sorts ⇒ order-insensitive); `BTreeMap`/`BTreeSet` 6 |
| wall clock | `Instant::now()` for election timeout inside `select!` timeout branch | host-side |

Awaited callee histogram (top): `save_hard_state` 8, per-role `run` 7, `send_append_entries` 5, `replicate_client_request` 4, `handle_*_request` 4 each, `append_payload_to_log` 4, `replicate_to_state_machine_if_needed` 3 — i.e. the awaits are storage-trait calls and hand-offs, not protocol computation.

Blockers for Verus: (a) 42 `async fn` in the core — hard constraint violated; (b) storage state is external (`RaftStorage` trait, `memstore` reference impl) so log/hard-state must be modeled as a ghost view of the trait; (c) leader/replication split across tasks via channels (matchIndex updates arrive as `ReplicaEvent::UpdateMatchIndex`).

## 4. Spec & proof availability

- Published spec/proof for **this** code: none found (WebSearch; the only references are the generic Raft TLA+ specs — ongardie/raft.tla, Vanlightly's raft-tlaplus — and the Antithesis 2026 post which tests other implementations).
- Specula's generated spec (`spec/`): `base.tla` 949 lines, `MC.tla` 285, `Trace.tla` 519 (1753 total). Invariants in `.cfg`: `MC.cfg`: ElectionSafety, LogMatching, CandidateVotedForSelfStructural, LeaderTermPositiveStructural (LeaderCompleteness disabled — violated by modeled bug family 3); hunt configs: `MC_hunt_commit.cfg` (CommitIndexSafety, CommitIndexBoundStructural), `MC_hunt_election.cfg` (LeaderCompleteness), `MC_hunt_linearizable_read.cfg` (LinearizableRead), `MC_hunt_quorum.cfg` (QuorumConfirmation), `MC_hunt_snapshot.cfg` (SnapshotConsistency). Note the spec deliberately **models the buggy code** (unconditional commit update, optimistic matchIndex, N/2 read quorum) and then checks Raft invariants against it.
- Our repo: `src/protocol/Raft/raft_refinement.rs::LNextAtomic` — 17 actions (Timeout, StepDown, GrantVote w/ `candidate_log_ok`, ReceiveVoteGranted, BecomeLeader, ClientRequest, SendAppendEntries, FollowerAppendEntries/Heartbeat/StaleAppend/Reject, HandleAppendResponse/Reject, …) + full inductive safety proof. **Not covered** (grep count 0 in `raft.rs`/`raft_refinement.rs` for each): snapshots, membership change / joint consensus, learners/non-voters, linearizable reads / ReadIndex, PreVote, leases. async-raft's Specula bugs 1, 4, 5 and the two membership bugs live exactly in those uncovered features.

## 5. Specula's bug list (overview.md: "8 new bugs"; spec/bug-report.md: 5 via TLC; the other 3 from code review; paper Table 1 not available in the checkout)

| # | bug (overview.md wording) | how found | class | our method would surface? |
|---|---|---|---|---|
| 1 | Client-read quorum uses `N/2` not `(N+1)/2` (`client.rs:109-113`); isolated leader confirms a read alone. Open, PR #143 (2026-03-25, unmerged) | TLC, `MC_hunt_quorum`, 8-state cex | **safety** (linearizability) | Yes **if** the spec has a ClientRead/ReadIndex action with a majority guard — ours does not. With such an action: unclosable `ClientReadConfirm` segment. |
| 2 | Client read keeps counting confirmations after a higher-term response deposes the leader (`client.rs:181-184`, no `return`) | TLC, `MC_hunt_linearizable_read`, 21 states | **safety** (linearizability) | Same as 1: needs a read action; then surfaces as an action whose guard `state == Leader` fails. |
| 3 | Client-read path updates term without `save_hard_state` ⇒ crash can lose vote record, double vote | code review | **crash-recovery** | No (no crash model). A persistent-state refinement obligation would catch it, but that is outside the current method. |
| 4 | `commit_index = leader_commit` unconditionally, before consistency check (`append_entries.rs:28`) + optimistic `match_index = last_log_index` (`core/replication.rs:27-28`) | TLC, `MC_hunt_commit`, 65 states (+59-state LeaderCompleteness cex during convergence) | **safety** (State-Machine Safety) | **Yes, directly**: our `LFollowerAppendEntries`/`LRejectAppendEntries` bound the carried commit (`alc` ≤ leader commit, reject leaves commit unchanged) and `LBecomeLeader` fixes initial match/next — the ghost-log segment for the reject path cannot be closed. This is the clearest win. |
| 5 | Snapshot install updates `last_applied`/`snapshot_index` but not `commit_index` (`install_snapshot.rs:135-138`) | TLC, `MC_hunt_snapshot`, 41 states | **safety-ish state invariant** (`commitIndex >= snapshotIndex`) | Only after adding an InstallSnapshot action + invariant to the spec (~1-2 wk). Then yes (state invariant violated after the action). |
| 6 | Promoted non-voter never moved from `non_voters` to `nodes` ⇒ omitted from commit quorum (`admin.rs:195-229`) | code review | **liveness** (entries cannot commit) — arguably also a quorum-counting deviation | No as liveness. If membership were in the spec, the *count* would still be a subset of a real majority, so no safety obligation fails. |
| 7 | Removed members keep replication streams (issue #112, open since 2021-04) | code review | **liveness/resource** | No. |
| 8 | Vote up-to-date check uses `&&` instead of lexicographic compare (`vote.rs:53`) | TLC, `MC_hunt_election`, 51 states | **liveness / spec-conformance**, not safety (see note) | No as an unclosable segment. The code grants iff `term >= myTerm && index >= myIndex`, which is a strict *subset* of the Raft grant condition, so every actual grant refines `LGrantVote` (guard `candidate_log_ok`); the deviation only *rejects* a more-up-to-date candidate. Specula's LeaderCompleteness counterexample has s1's term-1 entry unreplicated (uncommitted), a schedule standard Raft also admits — the violation comes from their weakened invariant. Our proof would pass; a liveness argument would not. |

Totals: 5 found by model checking, 3 by code review; 4 safety-typed (1, 2, 4, 5), 1 crash-recovery, 3 liveness/conformance (6, 7, 8 — 8 is presented by Specula as safety but is not, see row). Upstream status: #112 open; PR #143 open/unmerged; none of the others has an upstream issue (project abandoned). Historical fixed bugs Specula mined (14 commits, 13 issues incl. #108 prior-term commit, #62 joint-consensus single counter, #98 heartbeat deleting entries) are listed in `analysis-report.md` §Phase 2.

Panic surface: 0 `unwrap`/`expect`/`panic!` in the core ⇒ panic-freedom obligations would find nothing here.

## 6. Effort estimate

| stage | estimate | notes |
|---|---|---|
| spec writing | 0 for elections/replication (reuse `LNextAtomic`); **+1-2 wk** for InstallSnapshot; **+1-2 wk** for linearizable-read actions & invariant; membership/joint consensus **+3-4 wk** (skip) | needed to reach bugs 1, 2, 5 |
| safety proof | 0 for the base; +1-2 wk per added feature (snapshot is mostly a log-prefix abstraction; reads need a linearizability invariant, which our proof does not currently state) | |
| Verus port | **2-3 wk** — not a port: 2.5K LOC core must be de-asynced (42 `async fn`, 115 awaits) into a sync `step`-style core that emits storage/network commands; `RaftStorage` becomes a ghost log view; replication tasks (838 LOC) become host. Result would be ~40-60% rewritten, killing the "near-verbatim" claim | blockers from §3 (a)(b)(c) |
| ghost-log instrumentation | ~1 wk (same 17 actions as raft-rs; fewer handlers) | |
| composition | reusable (~days) | |
| **total** | **~5-7 wk** with snapshot+read extensions; ~3-4 wk without (then only bug 4 is reachable) | raft-rs: ~1 wk given spec+proof |

## 7. Story value

- Family: Raft (same as raft-rs) — no diversity gain.
- Notability: 1.1K stars but **dead since 2021**; every finding is "unfixed because nobody is home". Reviewers will ask why verify an abandoned crate.
- Specula overlap: **direct** — same commit, Specula's headline Rust case (8 bugs, 5 by TLC). Rediscovering bug 4 (and 1/2/5 with spec extensions) as *proof failures* on the same code would be a clean head-to-head. But the code must be restructured first, which Specula did not have to do.
- Safety-typed bugs: yes, 4 of 8; the best of any Rust system in the Specula set.

## 8. Verdict: **Optional (as a bug-rediscovery appendix), No as a headline case**

The bugs are real and safety-typed, and the strongest one (unconditional commit / optimistic matchIndex) is caught by our existing 17-action spec with no spec work, which makes a compelling "TLC found it in 65 states, we fail to close one segment" comparison. But the code violates the method's hard constraint everywhere (42 async handlers, storage awaited inline, per-follower tasks), so the "port" is a rewrite into an Engine/Runtime shape; the resulting artifact is arguably a verified re-implementation, not a verification of async-raft. Combined with the project being abandoned and the protocol family being Raft again, it does not earn a headline slot. Biggest risk: the de-async rewrite invalidates the near-verbatim story and the reviewer reads the bug rediscovery as "you rewrote it and found the bugs while rewriting".

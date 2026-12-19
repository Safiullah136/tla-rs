# databendlabs/openraft — case-study suitability

Scratch paths used below:
- clone: `scratchpad/repos/openraft` (`git clone --depth 1`, HEAD `bbdda7c65cbeac22662b550e2fe88308954536d6`, 2026-09-08, workspace version `0.10.0-alpha.34`)
- Specula records: `scratchpad/specula-cs/systems/openraft/modules/core/runs/case-studies-openraft/` (validated run) and `.../case-studies-without-validation-openraft/` (code-analysis-only run)

## 1. Identity

- Repo: https://github.com/databendlabs/openraft — "rust raft with improvements"; consensus engine of Databend's meta-service, also used by CnosDB (Specula modeling-brief §1). Correction 2026-10-05: GreptimeDB does not depend on openraft (its workspace `Cargo.toml` at HEAD lists only `raft-engine`); Specula's brief was wrong on this point. Fork of async-raft (2021) by @drmingdrmer; `derived-from-async-raft.md` lists 23 bugs fixed during the fork.
- `gh api repos/databendlabs/openraft`: **2045 stars**, 243 forks, `archived: false`, `pushed_at: 2026-09-08` (active daily), 29 open issues; latest tag `v0.10.0-alpha.34`, latest release `v0.10.0-alpha.33` (2026-08-05). Stable line is 0.9; `main` is the 0.10 alpha.
- Language mix (`cloc --include-lang=Rust .`): 746 Rust files, **69,901 code lines** in the workspace (crate `openraft/` alone: 449 files, 42,268 code incl. docs-as-rustdoc and tests; runtime adapters `rt-tokio`/`rt-compio`/`rt-monoio`; `stores/`, `examples/`, `tests/`, `tests-turmoil/`, `jepsen/`). Pure Rust; Jepsen suite in Clojure.
- Which commit Specula used: not recorded in the sparse checkout. The instrumentation patch only touches `tests/tests/elect/main.rs` (pre-image blob `80f7a33a`, does not match today's `91e63300`) and adds the repro test; the source snapshot tarball (`artifact-openraft-ad205bc1025b.tar`) is not checked out. File mtimes in `.record/files.tsv` place the run between 2026-03-17 and 2026-05-07, and the analysis-report already cites PR #1501 / issue #1601 (2026) as historical ⇒ **0.10.0-alpha, main circa March-April 2026**, ~100+ commits behind today's HEAD. Specula's own modeling-brief counts "~6,000 LOC core logic".

## 2. Core protocol module(s)

Openraft's own docs (`openraft/src/engine/mod.rs` header; `openraft/src/docs/components/engine-runtime.md`): "Engine is an abstracted, complete raft consensus algorithm implementation … Every time Engine receives an event … it updates its internal state and emits several `Command`s to let the underlying `Runtime` take place the state changes." `engine_impl.rs:59-69`: "It implement the complete raft algorithm except does not actually update any states … Protocol state transitions should still go through `Engine` or its handlers."

### Where the protocol logic lives (cloc, non-test files only: `find <dir> -name '*.rs' ! -name '*_test.rs' ! -path '*/tests/*'`)

| module | code lines | files | content |
|---|---|---|---|
| **`engine/`** | **3,929** | 25 | `engine_impl.rs` 1139 raw (elect/pre_elect, handle_vote_req/resp, handle_append_entries, install_full_snapshot, establish_leader, step-down, startup/initialize), `handler/` 1150 code (replication 538 raw, following 354, vote 275, leader 172, log 128, snapshot 79, server_state 53, establish 48), `command.rs` 593 raw (the `Command` enum: 18 variants matched in `run_command`), `log_id_list.rs`, `leader_log_ids*.rs`, `pending_responds.rs`, `command_scheduler.rs`, `engine_output.rs` |
| engine's state/type deps: `raft_state/` | 1,213 | | `RaftState` (vote, log ids, committed, membership_state, io progress) |
| `vote/` | 1,199 | | `Vote`, `LeaderId` (std/adv), `Leased<Vote>`, partial order |
| `progress/` | 994 | | quorum-set progress tracker (`Progress`, `Inflight`) |
| `membership/` | 744 | | `Membership`, `EffectiveMembership`, joint configs (`Vec<BTreeSet>`) |
| `proposer/` | 550 | | `Leader`, `Candidate`, `PreCandidate` |
| `log_id/`, `entry/`, `quorum/` | 456 + 399 + 3 | | |
| **sum "pure protocol"** | **~9.5K** | | what a Verus port would have to cover |
| **`core/`** | **6,801** | 53 | runtime: `raft_core.rs` **2,026 code** (2831 raw), `tick.rs`, `sm/worker.rs` (state-machine worker), `heartbeat/worker.rs`, `merged_raft_msg_receiver.rs`, `io_flush_tracking/`, `linearizable_read/`, `runtime_stats/` |
| `replication/` | 1,453 | | per-target `ReplicationCore` async task (host) |
| `raft/` (public API) | 3,469 | | `Raft<C>` handle, message types |
| `storage/` | 1,269 | | `RaftLogStorage`/`RaftStateMachine` traits (host) |
| engine tests | 5,517 (34 files) | | `engine/tests/*_test.rs` + `handler/*/…_test.rs` — pure-state unit tests of the engine, no I/O |

**Engine vs raft_core split.** By code lines: engine 3,929 vs raft_core.rs 2,026 (≈ 66 % / 34 % of the two), or ~9.5K pure-protocol vs 6.8K `core/` runtime. By *decisions*: `raft_core.rs` has 116 `self.engine.` call sites and 42 `pub(crate) fn` on `Engine`; its handlers are thin (`handle_vote_request` 20 lines, `handle_append_entries_request` 18 lines — build `LogSegment`, call `engine.handle_append_entries`, then **`self.engine.state.update_committed(committed)` directly at `raft_core.rs:1662`**, a protocol step executed outside Engine). Protocol-relevant logic that remains in `raft_core.rs`:

| fn | lines | what |
|---|---|---|
| `handle_tick_election` | 87 | election-timeout / lease-expiry decision, single-voter shortcut, pre-vote in-flight guard; then calls `engine.pre_elect()`/`elect()` |
| `handle_get_linearizer` | 76 | ReadIndex / lease-read decision (`last_quorum_acked_time`, `ensure_leader_log_committed`) |
| `change_membership` + `append_membership` | 44 + 64 | membership-change admission checks before `engine` |
| `does_vote_match` | 35 | vote-response matching |
| `process_pending_reads` | 30 | read-queue release |
| `run_engine_commands` / `run_command` | 59 + 98 | command executor (18 arms) |
| direct `engine.state` writes | 4 sites | `update_committed` (1662), `apply_progress_mut().submit/try_flush` (2095, 2447, 2564) |

So ≈ 250-300 lines of genuine protocol decision-making sit in the runtime; the rest of `raft_core.rs` is dispatch, metrics, channel plumbing and command execution. Verdict on separability: **yes, and by design** — the same `step(event) -> Vec<Command>` shape as raft-rs `RawNode::step/ready`, with `EngineOutput` (`push_command`/`pop_command`/`take_commands`) as the outputs queue, and ~250 lines of runtime-side decisions that would have to be pulled into the verified region (or treated as extra atomic steps).

## 3. Code-shape metrics

### Engine (25 non-test files, 3,929 code; commands run from `openraft/src` with `E=$(find engine …)`)

| metric | grep | count |
|---|---|---|
| `async fn` | `grep -n 'async fn' $E` | **1** — `log_id_list.rs:100 get_key_log_ids` (a storage-read helper used at startup; host) |
| `.await` | | 1 (same fn) |
| `tokio::`/`futures::` | | 0 in logic (2 hits are `openraft_rt_tokio` in `testing.rs` / inline test module) |
| channels `mpsc`/`oneshot`/`watch::` | | 3 (comments + `Respond` command carries a `oneshot::Sender`-like `ValueSender` — opaque payload, host) |
| `unsafe` | | **0** |
| `Atomic*`/`Ordering::` | | **0** |
| `Arc<`, `Mutex<`, `RwLock<` | | **0** |
| `unwrap()` / `expect(` / `panic!` / `unreachable!` | | **21 / 0 / 3 / 3** (sites listed: `vote_handler` 3, `engine_impl` 10, `replication_handler` 2+1, `following_handler` 1, `log_handler` 1, `log_id_list` 1; `panic!` ×3 in `command_scheduler.rs` "Expected AppendEntries") |
| `assert!/assert_eq!` (line-start) / `debug_assert` | | 165 / 26 — the 165 are dominated by inline `#[cfg(test)] mod tests` (pending_responds 48, command_name 46, leader_log_ids 34+28); ~15 are real runtime asserts |
| trait objects `dyn` / `Box<dyn` | | 0 / 0 |
| generics | `grep -nE 'C: RaftTypeConfig\|<C>'` | **266** lines — everything is generic over `C: RaftTypeConfig` (associated types `NodeId`, `Node`, `Entry`, `LeaderId`, `Vote`, `AsyncRuntime`, …) |
| crypto | | 0 |
| serialization in logic | | 1 (`cfg_attr(feature="serde")` derive in `testing.rs`) |
| `HashMap`/`HashSet` | | **0** in engine; `BTreeMap/Set` 0 in engine (membership uses `BTreeSet`, ordered) |
| wall clock | `C::now()` | **9 sites** (`engine_impl.rs` 132/155/201/242/318/387/463, `vote_handler` 140/144) — lease bookkeeping; time must become an explicit input |
| randomness | `engine_config.rs:83` election timeout jitter via `AsyncRuntimeOf::<C>::thread_rng()` | 1 site, host |

### `core/raft_core.rs` (2,026 code)

`async fn` 22, `.await` 54, `spawn` 11, `select!` 1, `Atomic` 3 (`runtime_config.enable_heartbeat/enable_elect/enable_pre_vote.load(Ordering::Relaxed)` — feature flags, not protocol state), `unwrap` 14, `expect` 3, `assert` 11, `Mutex/RwLock` 0. Whole `core/` (non-test): 49 `async fn`, 189 `.await`, 12 `Atomic` (all config flags/counters), 3 `Mutex/RwLock`, 0 `unsafe`.

### Whole crate

`unsafe`: 1 real site, `log_id/std_log_id.rs:17` (`&*(addr_of!(self.0) as *const CommittedLeaderId)` — a repr cast in the std-LeaderId mode; the other 3 grep hits are prose). `Atomic*`: 11 hits crate-wide, all runtime config/metrics.

Blockers: (i) `RaftTypeConfig` generic with many associated types — Verus trait support is OK for this but every struct/impl needs view functions per associated type; (ii) `Vote`/`LeaderId` **partial order** (`PartialOrd` with two modes) — the spec must be written against that order, not `(term, votedFor)`; (iii) `C::now()` at 9 sites and `Leased<Vote>` — leases are part of the vote-granting guard, so time must be modeled as an input parameter of the step (safety-wise the lease only *adds* rejections, so a spec that ignores leases is a sound over-approximation for safety); (iv) `update_committed` and the read/election/membership decisions in `raft_core.rs` need to be pulled inside the gate; (v) 0.10 is alpha and moves daily (pushed 2026-09-08) — pin a commit.

## 4. Spec & proof availability

- Published spec/proof for openraft: **none found** (WebSearch). Openraft ships no TLA+; its `tests-turmoil/` deterministic simulator checks 12 invariants tagged to Ongaro's dissertation and Vanlightly's `raft-tlaplus` (`tests-turmoil/README.md`: Election Safety per `CommittedLeaderId`, Log Matching, Leader Completeness, State Machine Safety, Committed-On-Quorum, Committed-Immutable, State-Ordering `purged ≤ snapshot ≤ applied ≤ committed ≤ last_log`, Monotonic term/commit/applied/vote/SM keys) — a good invariant checklist for a Verus proof. A Jepsen suite runs 8 nemeses on every push to `main`. Antithesis (blog, 2026) reports finding bugs in openraft but publishes no details.
- Specula's generated spec (`spec/`): `base.tla` 1046 lines, `MC.tla` 215, `Trace.tla` 578 (1839 total). Invariants: `base.cfg` ElectionSafety, LogMatching, VoteStateConsistency, CommitIndexBound, NoCommittedLogDeletion; `MC.cfg` MCCommitSafety, MCLogMatching, MCVoteStateConsistency, MCCommitIndexBound, MCNoCommittedLogDeletion, MCAtMostOneUncommittedMembership (optional: MCLeaseImpliesLeadership — removed as wrong, MCSnapshotLogConsistency, MCLeaderCompleteness, MCRestartedLeaderSafety); hunt configs `MC_hunt_vote/snapshot/membership/restart.cfg`. Notably `Trace.cfg` dropped ElectionSafety because "openraft allows multiple leaders per term via vote ordering" (changelog).
- Our repo: the 17-action `LNextAtomic` + safety proof is for **standard** Raft `(term, votedFor)` votes. Openraft deviations that break direct reuse (analysis-report §1.4; `docs/data/vote.md`, `docs/protocol/leader_lease.md`, `docs/protocol/commit.md`): (1) vote = `(LeaderId, committed)` with a partial order; in the default `leader_id_adv` mode two leaders per term are legal and leader identity is `(term, node_id)` — our ElectionSafety invariant and its proof do not transfer as-is; (2) leader lease gates vote granting (safe to drop for a safety spec); (3) leader survival across restart (crash model — outside our method); (4) joint consensus with `Vec<BTreeSet>` of N sub-configs (not in our spec); (5) local-committed vs cluster-committed distinction under out-of-order RPCs (`commit.md`); (6) no blank-log heartbeat; PreVote present (`pre_elect`, not in our spec). Using the `leader_id_std` type-config reduces (1) to standard Raft, which is the pragmatic choice for a first port. **Correction 2026-10-05** (`../../openraft/roadmap.md` §2): adv mode is an order embedding into integer ballots (`enc(T,N) = T·|U| + rank(N)`), so ElectionSafety does transfer; the only widening is a timeout to any higher term. Every user checked runs adv.

## 5. Specula's bug list

`overview.md`: **"Specula found no bugs for this system in the recorded experiments."** The validated run's `bug-report.md` nevertheless records one low-severity code-audit finding; the un-validated run's analysis-report lists 14 "findings" that are mostly TODO-acknowledged or already-fixed items. Model checking: 447M+ states across 5 configs, **0 violations**.

| # | finding | how found | class | our method would surface? |
|---|---|---|---|---|
| A | `establish_leader()` calls `update_vote(committed)` and checks the result only with `debug_assert!` (`engine_impl.rs:691-692`); after a same-node higher-term *uncommitted* vote (from `to_non_committed()` on a rejection) the update fails silently in release. Repro `repro/t12_bug5_update_vote_debug_assert.rs` (state-reversion scenario). Not filed upstream as far as the record shows | code audit + test | **panic** (debug) / silent metadata inconsistency (release); Specula: "No protocol safety violation" | **Yes** as a panic obligation if `debug_assert` is treated as `assert` in the port; and as a refinement obligation — `EstablishLeader` would need the `vote` post-state to equal the committed self-vote, which the segment cannot establish. Caveat: the trigger requires *state reversion* (a node restarting with older persisted state), i.e. outside a no-crash spec; under our model the precondition is unreachable, so the proof would go through (the obligation is satisfiable only because the bad state is unreachable). |
| B | LeaseRead stale read after restart | code audit | crash-recovery | dismissed by Specula as false positive; no |
| C | Transient SM + default no-op `save_committed()` loses state on crash (issue #1511, open) | code audit | crash-recovery / documented | no |
| D (unvalidated run F1) | linearizer quorum confirmation spawned fire-and-forget can complete after leadership loss (`raft_core.rs:509`, developer TODO) | code review | **safety** (linearizability), latent | only with a ReadIndex action in the spec **and** the read path inside the gate — it is runtime code (`C::spawn`), so the ghost log would have to model the spawned confirmation as a step; feasible but this is precisely the part not in Engine |
| E (F3/F4/F5) | command-ordering asymmetries (`establish_leader` rebuilds replication before persisting vote; candidate state not cleared on `become_leader`; snapshot state updated before install) | code review | other (ordering/robustness) | ordering across commands is host-side; no |
| F (F12/F14) | `debug_assert`-only guards (`engine_impl.rs:833`, `replication_handler:177`, `following_handler:168`, `leader_handler:53`); `unwrap()` in `rebuild_replication_streams` (`replication_handler/mod.rs:376` today) | code review | panic | **yes** — exactly the panic-freedom obligations (21 `unwrap`, 26 `debug_assert` in engine) |
| historical, fixed | PR #1146 vote updated from a non-granting response; PR #159 candidate not reverting on higher vote; PR #512 purged prev_log_id treated as conflict ⇒ committed log deleted; PR #561 conflicting logs not deleted before snapshot install; PR #1220 equal vote treated as grant; #1500/PR #1501 heartbeat prev_log_id race ⇒ assertion panic; #1601 `unwrap` on empty `limited_get_log_entries` (production crash) | git history | 4 safety-typed (#1146, #159, #512, #1220), 2 panics, 1 crash-window | the four safety ones are engine-side vote/log steps that a refinement to our spec would have rejected (e.g. #512 truncating at/under commit violates our `LFollowerAppendEntries` truncation bound; #1220/#1146 are vote-ordering steps outside `LGrantVote`/`LReceiveVoteGranted`) — good *retrospective* material, but all fixed before the studied commit |

Counts: 0 bugs by model checking; 1 low-severity by code audit (validated run), 14 code-review "findings" in the un-validated run of which 1 open upstream issue (#1511), 2 already fixed, the rest TODO/robustness. No safety violation confirmed on the studied commit. Paper Table 1 numbers: not available in the checkout (overview.md says none).

## 6. Effort estimate

| stage | estimate | notes |
|---|---|---|
| spec writing | **1-2 wk** in `leader_id_std` mode: fork `LNextAtomic` to openraft's vote/`LogId=(LeaderId,index)` representation, add `PreVote` (2 actions, safety-trivial), drop leases (over-approximate), add `EstablishLeader` blank-entry append; **+3-4 wk** for `leader_id_adv` (multi-leader-per-term) and joint membership if wanted | not "near zero": the vote type and leader identity differ from our spec |
| safety proof | **~1 wk** to re-check the existing inductive invariant under the std-mode remap; **+3-5 wk** if adv-mode (ElectionSafety must be restated per `CommittedLeaderId`; `commit.md`'s local-vs-cluster committed needs a new invariant) | |
| Verus port | **3-4 wk**: 3.9K engine + ~5.5K deps (`raft_state`, `vote`, `progress`, `membership`, `proposer`, `log_id`, `entry`) = ~9.5K LOC, verbatim-friendly (0 async, 0 unsafe, 0 atomics, 0 HashMap); cost drivers are the `RaftTypeConfig` associated-type generics (views per type), `C::now()` → explicit time param (9 sites), pulling ~250 lines of `raft_core.rs` decisions (`update_committed`, tick-election, read admission) into the gate, and 21 `unwrap` + 26 `debug_assert` as obligations | roughly 1.5× raft-rs by LOC, plus generics |
| ghost-log instrumentation | **1-2 wk**: Specula's `INSTRUMENTATION.md` already maps 15 engine points to actions (Elect, HandleVoteRequest/Response, EstablishLeader, HandleAppendEntries, HandleInstallSnapshot, LeaderStepDown, ClientRequest, SendHeartbeat, ReplicateEntries, HandleAppendEntriesResponse, AdvanceCommitIndex, PurgeLog, TriggerSnapshot) — a ready-made action/handler table | |
| composition | reusable; the Engine's `Command` stream is the natural "outputs" (~days) | |
| **total** | **~7-9 wk** (std mode, no membership), **~12-16 wk** for full adv-mode + joint consensus | raft-rs: ~1 wk given spec+proof |

## 7. Story value

- Family: Raft again (with non-standard vote ordering, leases, pre-vote, N-way joint consensus). A second Raft with a *different* vote/leader-identity semantics is more interesting than async-raft but still not a new family.
- Notability: high — 2K stars, production consensus of Databend/GreptimeDB/CnosDB, active daily, Jepsen + deterministic-simulation CI. The Engine/Runtime architecture is the textbook shape for our method, and the maintainers already think in "pure state machine + commands", so a verified Engine is a plausible upstream artifact.
- Specula overlap: direct, but Specula found essentially nothing (0 by TLC, 1 low by audit). Our result would be "the Engine refines a Raft spec, 0 safety bugs, N panic obligations discharged / not" — the same shape as the raft-rs result, so it strengthens the "0 safety bugs in mature Raft engines" claim rather than adding a bug-finding headline. The prove-or-find targets would be the `debug_assert`-only guards (F above) and `update_committed` living outside Engine.
- Safety-typed bugs: none confirmed on the studied commit; historical fixed ones (#1146, #159, #512, #1220) are safety-typed and engine-side.

## 8. Verdict: **Optional** (best code shape of any async Raft crate; weak as a second headline)

Openraft's `engine/` is exactly the separable, synchronous, unsafe-free core the method needs (3.9K code, 1 async fn, 0 unsafe/atomics/HashMap, 34 pure-state test files), and Specula's instrumentation table hands us the action mapping. But the premise "spec/proof cost near zero" does not hold: openraft's vote is a partially ordered `(LeaderId, committed)` pair, leader identity is `(term, node_id)` in the default mode, leases gate vote granting, and ~250 lines of protocol decisions (including the follower's `update_committed`) sit in `raft_core.rs`, so a std-mode spec fork plus proof re-check is 2-3 weeks before porting starts, and ~9.5K LOC must be ported behind heavy `RaftTypeConfig` generics. With Specula having found no safety bugs, the payoff is a second "0 safety bugs" data point on a more notable, still-Raft system — worth doing after a non-Raft case study, not instead of one. Biggest risk: 0.10 is an alpha that changes daily (HEAD 2026-09-08); pin the commit Specula used (≈ 2026-03/04) or accept a moving target, and expect the adv-mode vote order to need a genuinely new ElectionSafety invariant if the std-mode simplification is rejected by reviewers.

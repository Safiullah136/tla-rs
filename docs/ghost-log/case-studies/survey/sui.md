# Sui consensus (Mysticeti-C, `consensus/core/`) — case-study suitability

Survey date: 2026-09-09. Upstream checkout: `scratchpad/repos/sui` (sparse: `consensus/{core,config,types}`), HEAD `5be216e39f25` (2026-09-08 23:55 UTC).
Specula record: `scratchpad/specula-cs/systems/sui/modules/core/runs/case-studies-sui/`.

## 1. Identity

| Item | Value | Source |
|---|---|---|
| Repo | https://github.com/MystenLabs/sui | — |
| What | Sui blockchain monorepo; `consensus/core` is the production implementation of **Mysticeti-C** (uncertified-DAG BFT, arXiv 2310.14821), successor of Narwhal/Bullshark in Sui since 2024 | `consensus/README.md` |
| Stars / forks | 7,744 / 11,653 | `gh api repos/MystenLabs/sui` |
| Last push | 2026-09-09T01:19Z; not archived; actively developed (consensus files touched in the last days) | same |
| Successor | none — this *is* the current engine (Bullshark retired) | — |
| Language mix (bytes) | Rust 46.9M, Move 8.3M, C 2.3M, TypeScript 0.67M, Solidity 0.29M | `gh api repos/MystenLabs/sui/languages` |
| tokio | `=1.52.1` (workspace) | root `Cargo.toml` |

## 2. Core protocol modules

Crates: `consensus/core` (protocol), `consensus/config` (committee/params, 1,038 LOC), `consensus/types` (94 LOC).

`cloc consensus/core/src`: **66 Rust files, 38,819 code LOC** (inline `#[cfg(test)]` modules included — the crate is roughly half tests: `core.rs` is 3,461 code lines of which ~1,000 are non-test).

Protocol state machine (15 files I classify as "core"; `cloc` code lines, full / **production-only** after cutting each file at its first `#[cfg(test)] mod`):

| File | full | prod | Role |
|---|---|---|---|
| `dag_state.rs` | 2,605 | **1,116** | `DagState`: recent blocks, threshold clock, commits, GC round, flush to `Store` |
| `core.rs` | 3,461 | **1,024** (incl. ~150 lines of test fixture) | `Core`: `add_blocks` → `try_commit` → `try_propose`; `add_certified_commits`; `new_block(force)` |
| `proposer.rs` | 784 | 694 | ancestor selection (`smart_ancestors_to_propose`), block creation/signing |
| `block.rs` | 688 | 638 | `Block`/`VerifiedBlock`/`BlockRef`, digest, signature |
| `flex_committer.rs` | 524 | 523 | newer commit rule (v3 path) |
| `commit.rs` | 604 | 496 | `Commit`, `CommittedSubDag`, digests |
| `block_manager.rs` | 863 | 444 | accept/suspend blocks, ancestor-presence enforcement |
| `base_committer.rs` | 330 | 300 | direct/indirect decision, `find_supported_block`, `is_certificate` |
| `leader_schedule.rs` | 736 | 292 | leader per round, reputation scores |
| `linearizer.rs` | 703 | 244 | sub-DAG linearization |
| `ancestor.rs` | 325 | 221 | ancestor inclusion/exclusion state |
| `universal_committer.rs` | 169 | 168 | `try_decide` over leader slots |
| `leader_slot_decider.rs` | 139 | 138 | slot decision helper |
| `stake_aggregator.rs` | 128 | 82 | quorum counting |
| `threshold_clock.rs` | 178 | 79 | round clock (`add_block` catch-up) |
| **Total** | **12,237** | **6,459** | (`cloc` on `scratchpad/prod_sui/`) |

Host/IO around it (not core): `authority_node.rs` 1,372 lines, `authority_service.rs` 1,505, `synchronizer.rs` 2,424, `commit_syncer.rs` 1,339, `commit_finalizer.rs` 1,653, `block_verifier.rs` 1,157, `network/` (tonic), `storage/` (rocksdb/mem), `observer_*`, `subscriber.rs`, `round_prober.rs`, `leader_timeout.rs`, `transaction*.rs`.

**Separability — mostly `step(msg) -> outputs`, with one structural wrinkle.**
- `Core` is a plain sync struct driven by a single task: `CoreThread::run_inner` (`core_thread.rs:109-140`) dispatches commands `AddBlocks / CheckBlockRefs / AddCertifiedCommits / NewBlock(round, force) / GetMissing` to `Core`. The only prod `async fn` on `Core` is `stop` (`core.rs:340`). Outputs leave via `CoreSignals` (`tokio::sync::broadcast`/`watch`, `core.rs:1148-1185`) and via the returned `BTreeSet<BlockRef>` of missing refs (`core.rs:378-426`) — the same host-boundary shape as raft-rs `RawNode::ready()`.
- However the node state is **not owned by `Core`**: `DagState` lives in `Arc<parking_lot::RwLock<DagState>>` (`dag_state.rs:40`) and is mutated from outside the core thread. Prod writers by file (`grep -c 'dag_state.write()'` restricted to non-test regions): `core.rs` 29, `block_manager.rs` 1, `proposer.rs` 3, `linearizer.rs` 2, `leader_schedule.rs` 1, **`commit_finalizer.rs` 1** (separate task). Readers on other tasks: `authority_service.rs` 2, `synchronizer.rs` 3, `commit_syncer.rs` 3, `block_sync_service.rs` 3, `subscriber.rs` 1, `ancestor.rs` 1. So a Verus port must either (a) move the finalizer write into a core command, or (b) treat the lock as a host boundary and prove per-critical-section refinement.
- Storage is behind `trait Store` (`storage/mod.rs:23`, sync `write/read_blocks/scan_*`) — trivially `external_body`.

## 3. Code-shape metrics (production-only core, `scratchpad/prod_sui/*.rs`, `grep -cE` summed)

| Pattern | Count | Notes |
|---|---|---|
| `async fn` | 5 | `Core::stop` + 4 test-fixture constructors that survived the cut; **0 in protocol logic** |
| `.await` | 5 | same sites |
| `tokio::` | 4 | `broadcast`/`watch` channel types in `CoreSignals` |
| `futures::` | 0 | |
| `unsafe` | **0** | |
| `Atomic*` / `Ordering::(SeqCst\|Acquire\|Release\|Relaxed)` | **0 / 0** | (`Ordering::Less/Greater` hits are `std::cmp`) |
| `Arc<RwLock` / `.read()` / `.write()` | 30 / 52 / 16 | all `parking_lot::RwLock<DagState>`; no `Mutex` |
| `.unwrap()` / `.expect(` / `panic!` / `assert!`,`assert_eq!` / `debug_assert` | 22 / 49 / 38 / 48 / 1 | ≈157 abort sites in 6.5K LOC; `dag_state.rs` alone has 45 (storage-error panics, "should exist in DAG", "no quorum in last two rounds") |
| `dyn` trait objects | 9 | `Arc<dyn Store>`, `Arc<dyn TransactionPool>`, `Box<dyn Proposer>` — clean boundaries |
| generics `impl<T` | 1 | |
| `HashMap` / `HashSet` | 4 / 0 | only `base_committer.rs` memo map `all_votes` (no iteration) |
| `BTreeMap`/`BTreeSet` | 64 | pervasive; Verus has no verified `BTreeMap` — needs a spec-level replacement or `external_body` wrapper |
| crypto (`fastcrypto`, `Signature`) | 7 | `compute_block_signature` / `verify_block_signature` in `block.rs:471-496`; signature verification otherwise isolated in `block_verifier.rs` (host) |
| serialization in logic (`bcs::`, `serde`) | 11 | block/commit digest = hash(bcs bytes) (`commit.rs:82-83`, `block.rs`) — treat `serialize+digest` as an `external_body` pure function |
| wall clock in logic | 7 | `Instant::now()` in `threshold_clock.rs:30,41,74`, `block_manager.rs:34,401`; `context.clock.timestamp_utc_ms()` in `dag_state.rs:326,409` — block timestamps and quorum timestamps are protocol state → must be a host input in the spec |
| `HashMap` iteration-order dependence | none found | |

Blockers summary: shared `RwLock<DagState>` across tasks; BTreeMap everywhere; ~160 abort sites (good for the panic story, costly for the port); time as state.

## 4. Spec & proof availability

- **Paper**: Mysticeti (Babel, Chursin, Danezis, Kokoris-Kogias, Sonnino; arXiv 2310.14821) — hand-written safety/liveness proofs.
- **Machine-checked proof (protocol level, not this code)**: *"Mechanized Safety and Liveness Proofs for the Mysticeti Consensus Protocol under the LiDO-DAG Framework"*, IEEE S&P 2026 paper #131, artifact Zenodo record 17267594 (Rocq/Coq). Builds on LiDO-DAG (Qiu et al., PACMPL/PLDI 2025, doi 10.1145/3729306) which mechanizes Narwhal, Bullshark and Sailfish. The artifact description states it also contains "a testcase for the Mysticeti implementation used by the Sui blockchain" showing "the current implementation may be incorrect and could lead to liveness attacks" (Zenodo listing; I could not fetch the record body — HTTP 504 — so the exact claim is quoted from search snippets).
- **Executable spec**: `informalsystems/mysticeti-spec` — unofficial **Quint** spec of Mysticeti-C from the paper (5 stars, pushed 2026-06-23; files `mysticeti_c.qnt`, `dag_evolution.qnt`, `main.qnt`, `mysticeti_paper_test.qnt`). README: "written as an exercise and should not be used to inform production-level usage".
- **TLA+ in upstream**: none (`gh api search/code repo:MystenLabs/sui extension:tla` → 0; `.qnt` → 0).
- **Specula's generated spec** (`.../case-studies-sui/spec/`): `base.tla` 980 lines, `MC.tla` 217, `Trace.tla` 418; cfgs `base.cfg`, `MC.cfg`, `MC_hunt_family{1,2,3,4,4_multileader}.cfg`, `Trace.cfg`, `TraceByz.cfg`. Variables: `Messages, dag[s], clockRound[s], gcRound[s], …`; MC actions `MCByzPropose, MCCrash, MCRecoverAmnesia, MCAddCertifiedCommit, MCForcePropose, MCHonestPropose, MCDeliverBlock, MCTryDirectDecide, MCTryIndirectDecide, MCLinearize`. Invariants named in `.cfg`: `TypeOK, NoOwnEquivocation, ClockGCConsistency, CommittedBlocksRoundOK` (base/MC) plus hunt invariants `CommitAgreement, CommitDigestAgreement, LeaderCommitMonotonic, CommitRecursionDecidable, ForcePropose2f1Parents, MultiLeaderCommitOrdering`; properties `DecisionPermanence, MonotonicCommitSeq`. Config `Server={s1..s4}, Byzantine={s4}, WaveLength=3, GCDepth=2, MaxRound=4-5`. Note the spec deliberately **removed the ancestor-presence check from `DeliverBlock`** (`spec/changelog.md` round 1) to match a harness that calls `DagState::accept_block` directly — the relaxation that produces Bug 1.
- **Our repo**: nothing reusable beyond the generic composition skeleton (rank index space / routed entries / causal schedule); the Raft atomic spec and proof do not transfer.

## 5. Specula's bug list (Table 1: Sui — 2 new, 0 confirmed by developers)

Source: `spec/bug-report.md`, `spec/confirmed-bugs.md`, `systems/sui/overview.md`. Both bugs found by **TLC model checking** (BFS, depth 3-4) then reproduced as `#[should_panic]` Rust tests (`repro/test_bug1_find_supported_block.rs`, `repro/test_bug2_force_propose.rs`). Confirmation status: "Tier B" self-classified; **no upstream issue/PR found** (`gh api search/issues repo:MystenLabs/sui find_supported_block|smart_ancestors_to_propose|"quorum not reached for parent round"` → only unrelated PRs #21184/#20896). All three panic sites are **still present at HEAD**: `base_committer.rs:209` (`unwrap_or_else(|| panic!("Block not found in storage…"))`), `dag_state.rs:617/632` (`panic!("Block {:?} should exist in DAG!")`), `proposer.rs:348-351` (`assert!(parent_round_quorum.reached_threshold(…))`).

| # | Bug | Class | Found by | Would our method surface it? |
|---|---|---|---|---|
| 1 | `find_supported_block` / `DagState::ancestors_at_round` panic when a block above `gc_round` references an ancestor absent from `DagState`; reachable via `try_accept_one_committed_block` (certified-commit fast-sync bypasses the ancestor check in `block_manager.rs`) | **panic** (defensive-gap; not an agreement violation) | MC (`CommitRecursionDecidable`, 4-state cex) + code review CR1 | **Yes, via panic-freedom.** The `panic!` becomes a proof obligation requiring the invariant "every block in `DagState` with round > gc_round has all round > gc_round ancestors present". That invariant is re-established by `try_accept_one_block` but *not* by the `add_certified_commits` handler, so the inductive step fails exactly on the buggy path. Requires the spec to include the certified-commit ingestion action (Specula's `AddCertifiedCommit`). |
| 2 | Force-propose (`LeaderTimeout` → `Core::new_block(round, force=true)` → `smart_ancestors_to_propose(.., smart_select=false)`) asserts a 2f+1 parent quorum, but `ThresholdClock::add_block`'s `Ordering::Greater` branch (`threshold_clock.rs:65-80`) and `add_certified_commits` advance the clock without a quorum at `round-1` | **panic** (`assert!`; process crash → liveness) | MC (`ForcePropose2f1Parents`, 3-state cex, honest-only) | **Yes, via panic-freedom.** The `assert!` needs invariant "clockRound = r ⇒ ≥2f+1 stake accepted at r−1"; the threshold-clock catch-up branch violates it, so the obligation is unprovable. Alternatively surfaces as an unclosable `ForcePropose` action if the spec's `ForcePropose` guard requires the quorum. |

Not bugs / not selected: CR2-CR7 hygiene items, Family 5 timestamp-bound items (filtered by the brief as "implementation hardening"); F1 `CommitAgreement` / F2 `NoOwnEquivocation` — **no violation found** (45M / 2.5M states). I.e. Specula found no safety violation in Mysticeti; both findings are crash-type.

## 6. Effort estimate

| Phase | Estimate | Basis / blockers |
|---|---|---|
| Atomic spec (Verus TLA-style) | 3–5 weeks | DAG with per-validator views, threshold clock, GC round, direct/indirect decision with `WaveLength=3`, linearizer, certified-commit ingestion, force-propose, equivocation (Byzantine authors). Specula's `base.tla` (980 lines) and the Quint spec are good starting material; must be re-derived in Verus. |
| Safety proof (inductive invariant ⇒ commit agreement) | **8–12 weeks** (dominant) | No TLA+/Ivy proof exists; the only mechanized proof is the Rocq LiDO-DAG development (framework-heavy, not portable). Mysticeti's safety argument (certificate patterns across 3-round waves, indirect decisions via anchors, GC) is considerably harder than Raft's log-matching. Compare: our Raft spec+proof took several weeks. |
| Verus port | 4–6 weeks | ~6.5K prod LOC. Blockers from §3: `Arc<RwLock<DagState>>` shared with `commit_finalizer`/syncers (needs a refactor into core commands or a lock-as-host discipline); pervasive `BTreeMap`/`BTreeSet` (no verified impl — write a vstd-backed sorted-map wrapper); ~160 abort sites become obligations; `Instant::now`/`timestamp_utc_ms` as host inputs; `bcs`+`fastcrypto` digest/sign as `external_body`. Sync `Core` API is the good news (no async in logic). |
| Ghost-log instrumentation | 2–3 weeks | Handlers: `add_blocks` (accept → commit → propose segments), `add_certified_commits`, `new_block(force)`, `check_block_refs`; commit path closes `TryDirectDecide/TryIndirectDecide/Linearize` actions. More actions per handler than Raft (one `add_blocks` call can close dozens of spec steps). |
| Composition | 2–4 weeks | Our theorem assumes every node runs verified code; a BFT target needs adversarial nodes (arbitrary but signature-valid blocks) in the schedule and a stake-weighted quorum lemma. Reusable: rank index space, routed entries, causal schedule. |
| **Total** | **~5–7 months** | vs raft-rs ≈ 1 week port+instr+comp with spec+proof pre-existing. |

## 7. Story value

- **Protocol family**: DAG-based BFT (Mysticeti-C) — a genuinely different family from Raft (Byzantine, leaderless DAG, wave-based commit rule, GC).
- **Notability**: high — Sui mainnet consensus; 7.7K-star repo; active academic interest (S&P'26 mechanized proof, Quint spec).
- **Overlap with Specula**: direct — same code (`consensus/core`), same two bugs; we can compare "model-checked TLA+ with harness relaxation" vs "verified port with panic-freedom" on identical sites.
- **Bug typing**: both Specula bugs are **panics**, not safety violations; both fall squarely inside our (b) obligation class and both are unfixed upstream, so the "our obligations would have caught exactly these" story is clean. No safety bug is known; the S&P'26 artifact claims a liveness issue (outside our method).

## 8. Verdict: **Optional**

The code shape is better than it first looks — `Core` is a sequential command-driven state machine with zero `async`/`unsafe`/atomics in the protocol logic, and both Specula findings are `panic!`/`assert!` sites that our panic-freedom obligations would turn into unprovable invariants on the exact buggy paths (certified-commit ingestion, threshold-clock catch-up). The cost is on the spec-and-proof side: no TLA+/Ivy safety proof of Mysticeti exists, the only mechanized proof is a large Rocq framework development, and writing an inductive commit-agreement invariant for a 3-round-wave DAG protocol with GC and indirect decisions in Verus is a multi-month research task, on top of a port that must tame a cross-task `RwLock<DagState>` and BTreeMap-heavy state. Worth choosing if the goal is the strongest "different family + same bugs as Specula" story and the schedule tolerates 5+ months. **Biggest risk**: the Mysticeti safety proof itself (plus Byzantine composition) — everything else is engineering.

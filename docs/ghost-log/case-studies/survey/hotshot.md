# HotShot (EspressoSystems) — case-study suitability

Survey date: 2026-09-09. `SCRATCH` =
`/tmp/claude-1017/-home-users-zihao-ghost-log-refinement/0bbff9dc-7f7b-4b52-b2f7-6dddf2968cf2/scratchpad`.
Clones: `SCRATCH/repos/hotshot` (archived repo, HEAD `4706499` 2025-02-27) and
`SCRATCH/repos/espresso-network` (live monorepo, HEAD `0f8f168` 2026-09-08; the code Specula analysed).
Specula record: `SCRATCH/specula-cs/systems/hotshot/modules/core/runs/case-studies-hotshot/` (+ `experiment-reruns-hotshot-r2`, `-r3` raw logs).

## 1. Identity

| Item | Value | Source |
|---|---|---|
| Repo (as asked) | https://github.com/EspressoSystems/HotShot — **archived** 2025-02-27 ("all HotShot code has been moved to the Espresso Sequencer monorepo"); 161 stars; Rust 44,343 LOC in `crates/` (task-impls 8,966, types 8,060, hotshot 5,365) | `gh api repos/EspressoSystems/HotShot`; README |
| Live code | https://github.com/EspressoSystems/espresso-network, `crates/hotshot/*`; 192 stars; pushed 2026-09-09; 96 commits touching `crates/hotshot/task-impls/src` since the move (latest consensus fix 2026-07-17 "cutover QC handling and parent proposal fetch", #4702) | `gh api` |
| What | HotStuff-2 (Malkhi–Nayak 2023) BFT consensus library for Espresso's shared sequencer, with Naor–Keidar view-sync pacemaker, epochs with stake-weighted membership, dual/extended QCs at epoch boundaries, DRB leader rotation, in-protocol upgrades | Specula `modeling-brief.md` §1 |
| Maintenance | Active, but **being superseded**: `crates/hotshot/new-protocol/` ("Fast Finality Protocol", 20,930 LOC, protocol version V0_6, new `cliquenet` mesh transport) is where 2026 development goes (commits 2026-08-26/27); the HS2 `task-impls` core is in maintenance/cutover mode | `doc/agents/architecture.md` "Fast finality"; `git log` |
| Version Specula analysed | espresso-network `main` @ `3038613` (2026-05-15) | `modeling-brief.md` L5 |
| Language mix (monorepo) | Rust 508K LOC (incl. generated contract bindings; `crates/` alone 231,891), Solidity 16,194, Python 3,785, Nix 455 | `cloc --exclude-dir=target,node_modules,lib,out` |
| Audits | in-tree internal reviews `audits/internal-reviews/EspressoHotstuff2-2025internal.pdf`, `EspressoHotshot-2024internal.pdf` (not read) | `audits/README.md` |

## 2. Core protocol module(s)

`cloc --include-lang=Rust crates/hotshot/<sub>`: task-impls 11,396 (24 files); types 13,238 (49); hotshot (runtime/tasks wiring) 4,231; testing 11,482; new-protocol 20,930; libp2p-networking 3,639; example-types 3,194.

Consensus-relevant core (17 files, **10,548 code LOC**, `cloc` on the exact list):

| File | LOC | Role |
|---|---|---|
| `task-impls/src/helpers.rs` | 1,112 | `validate_proposal_safety_and_liveness`, `validate_qc_and_next_epoch_qc`, `update_high_qc`, `fetch_proposal`, `verify_drb_result` |
| `task-impls/src/view_sync.rs` | 822 | Naor–Keidar pacemaker, per-`(epoch,view,relay)` accumulators |
| `task-impls/src/quorum_proposal/{handlers,mod}.rs` | 788 / 649 | leader-side proposal creation, dependency tasks, `handle_eqc_formed` |
| `task-impls/src/quorum_vote/{mod,handlers}.rs` | 685 / 464 | replica vote pipeline, `submit_vote`, `update_shared_state` |
| `task-impls/src/vote_collection.rs` | 662 | QC/TC/VSC accumulators |
| `task-impls/src/consensus/{handlers,mod}.rs` | 472 / 250 | `handle_view_change`, `handle_timeout`, vote receivers |
| `task-impls/src/quorum_proposal_recv/{handlers,mod}.rs` | 361 / 176 | proposal receipt, `validate_current_epoch`, liveness path |
| `task-impls/src/upgrade.rs` | 319 | upgrade certificates |
| `types/src/consensus.rs` | 1,440 | `Consensus` safety state (`locked_view`, `high_qc`, `validated_state_map`, `last_actions`), `OuterConsensus` lock wrapper |
| `types/src/simple_certificate.rs` / `simple_vote.rs` / `vote.rs` / `utils.rs` | 833 / 818 / 269 / 428 | certificate types, `is_valid_cert`, `Committable` digests |

**Separability: no.** The protocol is a set of async actors (`ConsensusTaskState`, `QuorumProposalTaskState`, `QuorumVoteTaskState`, `QuorumProposalRecvTaskState`, `ViewSyncTaskState`, …) each consuming `Arc<HotShotEvent>` from an `async_broadcast` channel and emitting events (`broadcast_event`: 55 sites in the core). Safety state is shared through `OuterConsensus<TYPES>` = `Arc<RwLock<Consensus<TYPES>>>` (`types/src/consensus.rs:72`), taken with `consensus.write().await` / `read().await` inside handlers (43 sites in the 9 largest files). Per-view proposal/vote logic runs in spawned `DependencyTask`s (`spawn`: 24 sites). Storage (`storage.update_high_qc2().await`, `update_eqc`, `append_vid`) is awaited inline and **not transactional with the in-memory update** (bugs 1/6 below). There is no `step(msg) -> outputs`; state transitions are spread across tasks, futures and the lock.

## 3. Code-shape metrics (the 17 core files; `grep -cE` summed)

| Pattern | Count | Notes |
|---|---|---|
| `async fn` / `\.await` | **96 / 272** | e.g. `helpers.rs` 18 async fn / 52 awaits; `view_sync.rs` 8 / 45 |
| `tokio::` / `futures::` / `spawn` | 13 / 1 / 24 | `tokio::spawn`, `async_broadcast`, `async_lock::RwLock` |
| `unsafe` | 3 | `types/src/consensus.rs:225,246`: `ManuallyDrop::take/drop` on the `RwLock` write guard inside `OuterConsensus` (lock-hand-off trick) |
| `Atomic*` / `Ordering::` | 0 / 3 | `Ordering::` hits are `cmp::Ordering` |
| `Arc<Mutex` / `RwLock` | 0 / **24** | all protocol state behind `Arc<RwLock<Consensus>>` |
| `.unwrap()` / `.expect(` / `panic!` / `assert!` | 22 / 4 / 0 / 19 | validation is `ensure!`/`bail!` (94 / 36) returning `Result` — good for obligations |
| trait objects / generics | `dyn` 22; `TYPES: NodeType` bounds **224**; `impl<` 144 | everything is generic over `NodeType`/`NodeImplementation`/`Versions` associated types; `Membership`, `Storage`, `SignatureKey` are traits |
| crypto | BLS (`jf_signature::bls_over_bn254`, `types/src/signature_key.rs:15`) behind `SignatureKey` trait; digests via `committable` (`Committable`/`commit()`: 61 sites) | clean trait boundary; the bugs are in *what* `commit()` covers (`simple_vote.rs:460-468`) |
| serialization inside logic | `bincode` 5, `serde` 16 | mostly derives |
| `HashMap` / `BTreeMap` | 44 / 41 | `Consensus` uses `BTreeMap` for view-indexed maps; `saved_da_certs: HashMap`; view-sync relay maps are `BTreeMap` (order-safe) |
| `storage.` | 12 | persistence awaited inside handlers |

## 4. Spec & proof availability (and the HotStuff-family proof landscape)

**Published machine-checked safety proofs for HotStuff-style protocols** (searched TLA+/TLAPS, Ivy, Coq, Agda, Dafny, Verus):

| Work | Protocol | Tool | Size | Notes |
|---|---|---|---|---|
| Jehl, *Formal Verification of HotStuff*, FORTE 2021; repo `leandernikolaus/hotstuff-ivy` (cloned at `SCRATCH/repos/hotstuff-ivy`) | "simplified HotStuff" (every block carries its parent's certificate; tree model; **no view change, no message passing**) | TLAPS **and** Ivy | TLA+ 1,310 + `Tree.tla` 302 lines; Ivy 337 lines (3 files) | Safety only; view-change/liveness rules explicitly excluded |
| Kukharenko et al., *Verification of HotStuff with TLA+/TLC in an industrial setting*, 2021 | basic HotStuff | TLA+/**TLC** | — | model checking, not a proof |
| Carr, Jenkins, Moir, Miraldo, Silva, *Towards formal verification of HotStuff-based BFT in Agda*, NFM 2022; repo `oracle/bft-consensus-agda` (cloned) | abstract chained HotStuff / LibraBFT (single epoch) | Agda | 16,964 Agda LOC (173 files) | abstract-model safety proved; concrete handler proofs incomplete; **project discontinued/archived** |
| Praveen, Ramesh, Doidge, *Formally verifying the safety of Pipelined Moonshot*, FMBC 2024; repo `Entropy-Foundation/suprabft-fv` (cloned) | Pipelined Moonshot (Supra; optimistic-proposal 2-chain pipeline, HS2-like) | Ivy | 2,564 lines (types 338, network 110, protocol 642, quorum 165, **safety 1,309**), **190 invariants, 23 monitors, ~140 person-hours** after the spec stabilised, model:proof ≈ 1:3 | safety only; signatures abstracted as "honest messages cannot be forged" |
| Qiu et al., *LiDO*, PLDI 2024 (Coq) | unpipelined + pipelined **Jolteon** (2-chain HotStuff with TC view change — the closest published mechanised proof to HotStuff-2's core) | Coq | sizes not extracted (artifact zenodo 10909272) | safety **and** liveness |
| Qiu et al., *LiDO-DAG*, PLDI 2025 (Coq) | Narwhal / Bullshark / Sailfish | Coq | 2.3–9.7K proof lines per protocol | DAG family |
| Losa & Razet, Tendermint Ivy proofs (`tendermint/tendermint/spec/ivy-proofs`) | Tendermint | Ivy | 1,154 lines (7 files) | classic + accountable safety; useful template for a Byzantine network model in Ivy style |
| Gaddamadugu et al., DAG-based protocols, NFM 2025 | DAG-Rider, Bullshark, … | TLAPS | 11,299 TLA+ lines total | DAG family |

**Nothing exists for HotStuff-2 itself**, and nothing for HotShot's deviations (epochs with changing stake tables, dual/extended QCs, DRB rotation, view-sync relays, upgrades) — which is exactly where its bugs are. No verified BFT *implementation* in Verus or Dafny (IronFleet-style) was found; the SoK arXiv 2608.21935 lists none. A web claim that "HotStuff-2 has been TLA+-verified over 34M states" traces to a marketing page, not a proof.

**Size comparison to Raft.** Our Raft atomic spec is 445 LOC (`src/protocol/Raft/raft.rs`) + 361 (`raft_refinement.rs`, 17-branch `LNextAtomic`) + 278 (`raft_composite.rs`); the safety proof is ≈ 8.4K LOC in `src/protocol/Raft/refinement_proof/` (invariants.rs 1,894, log_induction_* 3,737, …) and took several weeks with the Raft invariant known. Published BFT data points are of the same order for the *protocol-only* part (Moonshot 2.6K Ivy lines / 140 h; Jehl 1.6K TLAPS lines for a protocol without view change), but they abstract signatures, have no epochs/stake, and are in provers with stronger automation for quantified quorum reasoning than Verus. Expect a Byzantine-network HotStuff-2 spec + proof in Verus to be 2–3× the Raft artefact (roughly 2–3K spec + 15–25K proof LOC) *before* HotShot's epoch/dual-QC extensions, which have never been proved anywhere.

**Specula-generated spec** (`case-studies-hotshot/spec/`): `base.tla` 995 lines, `MC.tla` 229, `Trace.tla` 398, 7 `.cfg` (~450), total 2,054. 22 `VARIABLE`s (in-memory vs persisted state split, `qcWitnessed`, `relayPool`, `crashed`); ~27 actions incl. `Crash/Recover`, `HandleQuorumProposalRecv`, `SubmitVote`, `FormQC`, `FormTC`, `ProposeLeader`, `CommitLeaf`, `ViewSyncVote/FormViewSyncCert`, and Byzantine `ByzReplayTcAcrossEpoch`, `ByzDoubleVote`, `ByzProposeMisdeclaredEpoch`, `ByzForceLockedViewAdvance`. Invariants: `base.cfg`: `TypeOK, ElectionSafety_HS2, HighQCMonotonic_InMem`; `MC.cfg` adds `MCTypeOK, MCFaultCtrsBounded, QcSignersWithinStakeTable` and per-family hunts `NoEpochReplayedTC, NoEquivocationGoesUnflagged, LockedViewBelowOrEqualHighQC, UniqueFinalizeCertPerView, FinalizeCertImpliesCommitCert, HighQC_PersistedConsistent, ProposalEpochMatchesView`. Model: 3 honest + 1 Byzantine, `MaxView=3`, `MaxEpoch=1`, and **`StakeTable(e) == AllReplicas`** (stake weighting and membership change abstracted away). Note `ElectionSafety_HS2` was never violated; the three MC hits are on the family-specific invariants.

**Our repo:** nothing reusable beyond the generic ghost-log/composition layer.

## 5. Specula's bug list

Sources: `systems/hotshot/overview.md` (6 bugs, **none marked approved**), `case-studies-hotshot/spec/{bug-report,confirmed-bugs,bug-severity}.md` (5 bugs, all "REPRODUCED" by in-tree tests), reruns r2/r3 (`run.out`: 3 and 6 repro tests). Upstream links: HotShot issue **#3918** "pass `membership` to `is_valid_cert`" (open) and closed-unmerged PR **#3971** "Double Voting Prevention"; PRs #2921/#3544/#3596 (view-sync). I found no upstream issue filed by Specula; confirmation status is "reproduced by test", not maintainer-acknowledged.

How found: **MC 3** (TC epoch retag via `MC_hunt_familyA` 8-state BFS; epoch mis-declaration via `MC_hunt_familyE` 7-state BFS after adding a genesis QC; relay uniqueness via `MC_hunt_familyC` simulation 58 states) — each on an invariant/Byzantine action the modeling brief pre-specified from code review; **code review 3–4** (equivocation invisibility, `handle_eqc_formed` atomicity, and the two upgrade-related bugs from the reruns). Families B and D were *not* reproduced by MC (bounds / spec collapsed the persist gap).

| # | Bug (overview.md) | Class | Ours? | Obligation |
|---|---|---|---|---|
| 1 | Decided upgrade certificate installed in memory before async persistence whose error is discarded | crash-recovery | no | persistence is not in the safety model |
| 2 | `TimeoutData2::commit` omits epoch → TC signature retaggable across epochs (#3918) | safety (certificate binding) | conditional | C: surfaces only if the trusted `commit()` spec states covered fields; then coupling impl-TC to spec-TC(view, epoch) fails. HotShot's `Committable` impls are 10-line functions, so stating this is cheap |
| 3 | Upgrade null window enforced only by proposer; voter-side check regressed | protocol-rule (upgrade) violation | conditional | G only if the upgrade sub-protocol is in the spec (it is not consensus safety) |
| 4 | `validate_current_epoch` one-sided → accepts arbitrary future epochs (#3918) | safety (membership binding) | **yes** | G: `HandleProposal` guard `epoch(p) = realEpoch(view)`; needs epochs in the spec |
| 5 | Independent view-sync relay accumulators each form a finalize cert for the same view | pacemaker-certificate uniqueness (safety-typed, not agreement) | conditional | S: the accumulator forming a second cert is an unallowed step — but only if view-sync (liveness machinery) is modelled in the atomic spec |
| 6 | `handle_eqc_formed` advances in-memory high QCs before persistence, broadcasts on storage failure | crash-recovery | no | — |
| (7) | `update_high_qc`/`update_locked_view` silently drop same-view equivocation evidence (`confirmed-bugs.md` Bug 4, not in overview) | accountability / other | no | missing evidence emission is not a forbidden step |

Tally: clearly safety 2 (#2, #4), safety-typed-but-pacemaker 1, upgrade-rule 1, crash-recovery 2, accountability 1. Definitely surfaced by our method: 1 (#4); conditionally 3; not 3. Note also that none of these is a panic; HotShot's `ensure!`-style validation leaves few panic obligations to find (22 `unwrap` in 10.5K LOC).

## 6. Effort estimate

| Stage | Estimate | Basis / blockers |
|---|---|---|
| Atomic spec | 4–6 weeks | HS2 core alone is Raft-sized, but the bugs live in the extensions: epoch-indexed stake tables and thresholds, dual QC + next-epoch QC on the transition leaf, eQC 3-chain, DRB leader function, view-sync certs, upgrade certs. Specula's 995-line TLA+ collapses stake to `AllReplicas` and epochs to 1 — insufficient for #2/#4 as safety properties. |
| Safety proof | 10–16 weeks | No mechanised HS2 proof exists; nearest (LiDO Jolteon, Moonshot Ivy 190 invariants/140 h) cover neither epochs nor weighted quorums. Quorum-intersection with per-epoch stake tables and the epoch-transition dual-QC argument are new proofs. |
| Verus port | **3–4 months, not near-verbatim** | Hard-constraint violations: 96 `async fn` / 272 `.await` in the core; all state behind `Arc<RwLock<Consensus>>` with an `unsafe ManuallyDrop` lock hand-off (`consensus.rs:225,246`); logic split across spawned dependency tasks and a broadcast event bus; storage awaited mid-handler. A sequential `step(event) -> events` core would have to be *re-derived* from ~10K LOC of generic (`TYPES: NodeType`, 224 bounds) code; the result would not be HotShot's code and the "port existing code" claim would not hold. Verus's trait/associated-type support makes the generic surface itself costly. |
| Ghost-log instrumentation | 3–4 weeks | ≥ 20 closing paths across proposal/vote/timeout/view-sync/epoch transition; only meaningful after the re-architecture above. |
| Composition | 3–4 weeks | Byzantine generalisation as for Autobahn, plus stake-weighted quorums; crash-recovery (2 of 6 bugs) is outside the model unless the spec is extended with persistence. |
| **Total** | **≈ 8–11 months**, with the port step not matching the method's premise | vs. raft-rs ≈ 1 week for port+instrumentation+composition. |

## 7. Story value

- **Family:** HotStuff-2 (chained BFT, rotating leader, pacemaker) — different from Raft and the most "industrial" BFT family (LibraBFT/DiemBFT/Jolteon lineage).
- **Notability:** production consensus for Espresso's mainnet sequencer; 161/192 stars; internal audits exist. Strong name recognition.
- **Specula overlap:** same code (`crates/hotshot` @ 3038613), so a direct comparison is possible in principle; but Specula's own findings here are 6 bugs, none maintainer-approved, mostly crash-recovery/epoch-binding rather than agreement violations.
- **Bug typing:** only 1–2 are agreement-safety-typed in a way our method surfaces without extending the model (epochs must be in the spec). No panics.
- **Timing:** the HS2 core is being replaced by the Fast Finality protocol (`new-protocol`, 20.9K LOC, V0_6); by the time a verified port exists it would target legacy code.

## 8. Verdict: **No**

Justification: HotShot violates every hard constraint of the method at once — the protocol logic is `async` end to end (96 async fn / 272 awaits in the 10.5K-LOC core), the safety state lives behind `Arc<RwLock<Consensus>>` (with an `unsafe` `ManuallyDrop` guard hand-off) and is mutated from spawned dependency tasks, and persistence is interleaved with in-memory updates. Extracting a sequential core would be a re-implementation, not a port, so the "verify existing code near-verbatim" story disappears. No machine-checked proof of HotStuff-2 exists to start from, and HotShot's epoch/dual-QC/view-sync extensions — where 5 of the 6 Specula bugs live — have never been specified formally by anyone; two of the six bugs are crash-recovery, one is accountability, and only one is surfaced by our method without extending it. The active codebase is also migrating to a new "Fast Finality" protocol. A HotStuff-2 case study is still attractive as a *family*; a better vehicle would be a small synchronous HotStuff core (e.g. the 328-LOC `hotstuff/src/core.rs` baseline in the Autobahn artifact, or a purpose-built one), not HotShot.

**Biggest risk:** the async/actor/shared-lock architecture makes the sequential-handler premise unsatisfiable without rewriting the system, invalidating the method's central claim on this target.

# AptosBFT (Jolteon 2-chain HotStuff, `aptos-core/consensus/`) — case-study suitability

Survey date: 2026-09-09. Upstream checkout: `scratchpad/repos/aptos-core` (sparse: `consensus/`), HEAD `860f9b7c8ab5` (2026-09-09 01:15 UTC).
Specula records: `scratchpad/specula-cs/systems/aptos/modules/aptos-bft/runs/case-studies-aptosbft/` (run 1, "partial-reports") and `.../case-studies-aptosbft_2/` (run 2, "report-present").

## 1. Identity

| Item | Value | Source |
|---|---|---|
| Repo | https://github.com/aptos-labs/aptos-core | — |
| What | Aptos L1 monorepo; `consensus/` implements **AptosBFT** = Jolteon 2-chain HotStuff (arXiv 2106.10362) + order votes (AIP-89) + optimistic proposals (AIP-131), epochs, decoupled execution pipeline | `consensus/README.md` |
| Stars / forks | 6,429 / 3,913 | `gh api repos/aptos-labs/aptos-core` |
| Last push | 2026-09-09T01:15Z; not archived; active | same |
| Successor | none (DAG-based "Raptr"/Shoal++ work lives in `consensus/src/dag/`, not the mainnet path) | tree listing |
| Language mix (bytes) | Rust 31.8M, Move 18.1M, Python 2.0M, TypeScript 0.66M | `gh api .../languages` |
| tokio | `1.35.1` (workspace) | root `Cargo.toml:850` |

## 2. Core protocol modules

`cloc consensus/` (all three crates): **303 Rust files, 77,584 LOC**; `consensus/src` 67,172; `consensus/safety-rules/src` 3,101 (25 files); `consensus/consensus-types/src` 7,428 (35 files); `consensus/src/quorum_store` 9,958 (surveyed separately).

Protocol core I selected (22 files; `cloc` full / **production-only** after cutting at the first `#[cfg(test)] mod`), from `scratchpad/prod_aptos/`:

| File | full | prod | Role |
|---|---|---|---|
| `src/round_manager.rs` | 2,244 | **2,134** | orchestrator: proposal/vote/order-vote/timeout/sync handlers (async) |
| `src/block_storage/sync_manager.rs` | 894 | 894 | state sync / block retrieval (host-ish) |
| `src/block_storage/block_store.rs` | 762 | 762 | `BlockStore` (RwLock over `BlockTree`, pipeline hookup) |
| `src/liveness/proposal_generator.rs` | 757 | 757 | proposal construction (payload pull is async) |
| `consensus-types/src/block.rs` | 596 | 596 | `Block`, `verify_well_formed`, signatures |
| `src/block_storage/block_tree.rs` | 464 | 464 | in-memory block tree, commit/prune (sync) |
| `src/pending_votes.rs` | 688 | 420 | vote → QC/TC aggregation (sync) |
| `safety-rules/src/safety_rules.rs` | 500 | 414 | `SafetyRules`: epoch init, sign proposal/commit vote (sync) |
| `consensus-types/src/block_data.rs` | 394 | 394 | block body, `CryptoHash` |
| `consensus-types/src/timeout_2chain.rs` | 406 | 314 | timeout + TC aggregation |
| `src/liveness/round_state.rs` | 387 | 282 | round/timeout state machine (sync) |
| `consensus-types/src/sync_info.rs` | 182 | 182 | |
| `safety-rules/src/safety_rules_2chain.rs` | 215 | **167** | the voting rules: `guarded_construct_and_sign_vote_two_chain`, `..._order_vote`, `guarded_sign_timeout_with_qc`, `safe_to_vote`, `safe_for_order_vote` |
| `safety-rules/src/persistent_safety_storage.rs` | 278 | 149 | `SafetyData` persistence |
| `src/pending_order_votes.rs` | 396 | 144 | order-vote aggregation (sync) |
| `consensus-types/src/{quorum_cert,vote,wrapped_ledger_info,order_vote,vote_data,safety_data}.rs` | 560 | 560 | certificates/votes |
| `safety-rules/src/t_safety_rules.rs` | 38 | 38 | `TSafetyRules` trait |
| **Total** | **9,401** | **8,671** | |

**Separability — two layers with different shapes.**
- *Sequential, raft-rs-like layer*: `SafetyRules` (`&mut self`, trait `TSafetyRules` with `sign_proposal / sign_timeout_with_qc / construct_and_sign_vote_two_chain / construct_and_sign_order_vote / sign_commit_vote`, `t_safety_rules.rs:20-67`) — **0 async, 0 locks, 0 atomics** across the whole `safety-rules` crate; plus `PendingVotes`, `PendingOrderVotes`, `RoundState`, `BlockTree` (all 0 `async fn`/`.await`). ≈3.5K prod LOC of pure state machine + ~1.9K LOC of certificate types.
- *Interleaved layer*: `RoundManager` is `async` end-to-end — 38 prod `async fn`, awaits on `network.broadcast_*`, `block_store.insert_block` (which builds execution-pipeline futures), `wait_for_payload`, `sync_up`; state held in `Arc<Mutex<MetricsSafetyRules>>`, `Arc<BlockStore>` (internal `aptos_infallible::RwLock`), `Arc<dyn PersistentLivenessStorage>`, `Arc<dyn ProposerElection>`, `FuturesUnordered<Pin<Box<dyn Future…>>>` for delayed proposals (`round_manager.rs:433-452`). There is no `step(msg) -> outputs` function; a port has to carve a sync "round step" out of `process_proposal_msg / process_vote_msg / process_order_vote_msg / process_round_timeout_msg / process_local_timeout` (≈1K LOC of decision logic between the awaits).

## 3. Code-shape metrics (production-only core, `grep -cE` summed over `scratchpad/prod_aptos/*.rs`)

| Pattern | Count | Notes |
|---|---|---|
| `async fn` / `.await` | 64 / 115 | `round_manager.rs` 38 async fns; `block_store.rs` 10; `sync_manager.rs` 12; `proposal_generator.rs` 4; **safety-rules crate 0**, `pending_votes/pending_order_votes/round_state/block_tree` 0 |
| `tokio::` / `futures::` | 10 / 4 | plus `aptos_channels` |
| `unsafe` | **0** | |
| `Atomic*` / `Ordering::Relaxed` | 3 / 2 | `block_store.rs:45,104,599,711` `back_pressure_for_test: AtomicBool` — test-only flag |
| `Arc<Mutex` / `Mutex<` / `RwLock` / `.lock()` | 13 / 15 / 4 / 17 | `aptos_infallible::{Mutex,RwLock}` (std wrappers); `Arc<Mutex<MetricsSafetyRules>>` guards every SafetyRules call |
| `.unwrap()` / `.expect(` / `panic!` / `assert!` / `debug_assert` | 6 / 43 / 5 / 29 / 2 | `debug_assert_eq!` in `timeout_2chain.rs` TC aggregation (Specula "Bug 5"); `block_tree.rs` asserts on tree shape; `pending_votes.rs:374` assert |
| `dyn` trait objects | 43 | storage, proposer election, payload manager, futures |
| generics `impl<T` | 0 | |
| crypto (`bls12381`, `aptos_crypto`, `Signature`, `verify(`) | 199 | BLS sign/verify and `ValidatorVerifier` threaded through all certificate types; `CryptoHash` derive = bcs+SHA3 (`block_data.rs:105-130`) — all `external_body` candidates behind clean methods |
| serialization in logic (`bcs::`, `serde`) | 26 | hashing only (block id, vote data digest) |
| `HashMap` / `BTreeMap` | 19 / 19 | `pending_votes.rs:526` iterates `li_digest_to_votes` (HashMap) — order-insensitive aggregation, but a Verus port would switch to `Map`; `BTreeMap<Round, OptBlockData>` for buffered opt proposals |
| wall clock in logic | yes | `round_state.rs` timeouts, `block_data` timestamps (`Instant`, `Duration`) — host inputs |

Blockers: async `RoundManager`; `Arc<Mutex<_>>` around SafetyRules (fine as host, but the ghost log must live inside the lock); BlockStore ↔ execution pipeline coupling (`insert_block_inner` builds pipeline futures); BLS/`CryptoHash` derive macros (`external_body`); epochs/reconfiguration (spec must include epoch change or freeze to one epoch).

## 4. Spec & proof availability

- **Paper**: Jolteon/Ditto (Gelashvili et al., arXiv 2106.10362; FC'22) — hand proofs of 2-chain safety/liveness. AIP-89 (order votes) and AIP-131 (optimistic proposals) are Aptos-specific extensions with informal arguments only.
- **Mechanized (protocol level)**: **LiDO** (Qiu, Kim, Shin, Kim, Honoré, Shao; PLDI 2024, doi 10.1145/3656423, artifact Zenodo 10909272) — Coq safety **and liveness** proofs of unpipelined and pipelined Jolteon; the closest existing machine-checked proof of this exact protocol (without order votes / optimistic proposals). **Oracle `bft-consensus-agda`** (13 stars, discontinued/archived per README; NFM 2022, arXiv 2203.14711): abstract LibraBFT/DiemBFT model with Theorem S5 (committed blocks are chain-related); the concrete-implementation link was never finished, and it targets the 3-chain-era DiemBFT. HotStuff (not chained/2-chain) safety has been checked in Ivy + TLAPS (Jehl, "Formal Verification of HotStuff", FORTE 2021) and TLA+/TLAPS (SHS Web Conf. 2021).
- **TLA+ in upstream**: none (`gh api search/code repo:aptos-labs/aptos-core extension:tla` → 0).
- **Specula's generated specs**:
  - Run 1 (`case-studies-aptosbft/spec/`): `base.tla` 992, `MC.tla` 280, `MC_epoch.tla` 118, `Trace.tla` 439; cfgs `MC.cfg, MC_epoch.cfg, MC_gap.cfg, MC_hunt1.cfg, MC_hunt2.cfg, MC_sim.cfg, Trace.cfg`. Invariants: `VoteSafety, OrderVoteSafety, CommitSafety, CommitVoteConsistency, NoDoubleVoteAfterCrash, PipelineMonotonicity` (+ `EpochIsolation`, retracted as a spec bug; `OrderVoteGap` structural probe). ~716M states, **0 bugs**.
  - Run 2 (`case-studies-aptosbft_2/spec/`): `base.tla` 1,290, `MC.tla` 332, `Trace.tla` 466; variables `persistedSafetyData, volatileSafetyData, inflightSignedVote, currentRound, alive, crashed, highestQCRound, highestTCRound, highestOrderedRound, …`; `MC.cfg` invariants `RoundPositive, LVRBound, HTRBound, LastVoteShape, PipelineMonotone, PersistMonotone, NoNegativeCounters, Agreement, CommitSafety`; hunt invariants `NoDoubleVote, NoCrossPathSign, OrderVoteAggregatorDedup, QCValueBound, TCQuorumPower, CommitEpochBound, OrderVoteEpochBound, RecoverPreservesLastVote`. Constants `Server={s1..s4}, Faulty={s4}, Quorum=3, MaxRound=3, MaxEpoch=2`. The run-2 spec is explicitly a **crash-window model** (volatile vs persisted `SafetyData`, crash/recover actions).
- **Our repo**: only the generic composition skeleton; Raft spec/proof not transferable (but the "quorum intersection ⇒ at most one certified value per round" lemma shape is familiar).

## 5. Specula's bug list (Table 1: AptosBFT — 1 new, 0 confirmed)

Sources: run 2 `spec/bug-report.md` (3 MC counterexamples), `spec/confirmed-bugs.md` (6 findings reviewed), `systems/aptos/overview.md`; run 1 `bug-summary.md` (0 bugs). All MC findings are from **TLC BFS**; the Tier-C items are **code review**.

| # | Finding | Class | Found by | Status upstream | Would our method surface it? |
|---|---|---|---|---|---|
| 1+2 | `guarded_construct_and_sign_vote_two_chain` signs (`safety_rules_2chain.rs:88`) **before** `set_safety_data` (`:92`); `OnDiskStorage::write` does `rename` without `fsync`. Crash in the window + Byzantine equivocating proposer ⇒ the recovered validator votes twice at the same round (`NoDoubleVote`). Same pattern in the order-vote path (`:115-117`); the timeout path persists first (fix `f58e184471`). | **crash-recovery** (durability ordering); the *consequence* is a safety violation, the *cause* is a crash+non-durable-store window | MC (`RecoverPreservesLastVote` 3-state, `NoDoubleVote` 8-state cex); reproduced in `repro/test_bug1_2_double_vote.rs` by re-creating storage from pre-crash state | **Aptos Issue #18298** "[Safety Bug] Non-atomic SafetyData persistence enables double-voting after crash recovery" (opened 2025-12-09, closed 2025-12-17); maintainer `danielxiangzl`: "your attack is not valid, because in the implementation the vote is persisted before being sent to the network." Code unchanged at HEAD (sign at `:88`, persist at `:92`). Table 1: not confirmed. | **No, under our default model.** Handlers are atomic and crash-free in our method, so sign-then-persist inside one handler refines a single `SignVote` action. It becomes findable only if (i) the spec has a `Crash` action that restores persisted state and (ii) the ghost segment for `SignVote` is closed at `self.sign(...)` with the persist as a separate spec step — then the segment `sign; (crash)` cannot be closed against a spec whose `SignVote` updates persisted state atomically. Also note the fsync gap is a storage-host property outside any Verus TCB. |
| 3 | `guarded_sign_commit_vote` lacks `verify_epoch` (`CommitEpochBound` 12-state cex) | **other — false positive**; blocked by `match_ordered_only` (`block_info.rs:196-204`) | MC | n/a | Our proof would establish the epoch equality from `match_ordered_only` + signature verification — no bug, consistent with Specula's retraction. |
| 4 | Order-vote path checks only `highest_timeout_round`, not `last_voted_round`; `PendingOrderVotes` has no per-author dedup (`NoCrossPathSign`) | **other** (defense-in-depth; no safety harm under honest-quorum overlap) | code review; BFS incomplete | none | Not a violation of agreement; would not surface. |
| 5 | `TwoChainTimeoutWithPartialSignatures::add` uses `debug_assert_eq!` for epoch/round (`timeout_2chain.rs:248-257`); `verify_order_vote` does not bind epoch to the inner QC | **other** (hygiene) | code review | none | If `debug_assert` is promoted to an obligation, the invariant is provable from the upstream epoch gating — no finding. |
| 6 | Commit-vote persist gap (Family 5) | **crash-recovery / other** | code review; BFS incomplete | none | Same as #1+2: requires a crash model. |
| run 1 | MC-1..MC-6 (independent round tracking, commit-vote TODOs, `debug_assert`, crash window, cross-epoch): **0 safety violations** in ~451M BFS + ~265M sim states | — | MC | — | — |

Net: Specula's single reported AptosBFT bug is a **crash/durability-ordering bug disputed by the maintainers**; no safety violation of the 2-chain rule was found by either run.

## 6. Effort estimate

| Phase | Estimate | Basis / blockers |
|---|---|---|
| Atomic spec | 2–3 weeks | Rounds, QC/TC formation with stake, 2-chain commit + order-vote commit, `SafetyData` (last_voted_round, preferred/one-chain round, highest_timeout_round), timeouts, optionally epochs. Specula's two `base.tla` files (992 / 1,290 lines) and LiDO's Coq model are usable references. Freeze to one epoch initially. |
| Safety proof | 4–6 weeks | Well-trodden: quorum intersection ⇒ unique QC per round; lock/preferred-round rule ⇒ 2-chain commit agreement; order-vote commit reduces to the same lemma. LiDO's Coq proof gives the invariant structure. Byzantine signers (up to f stake) instead of crash faults changes the quorum lemma but not its shape. |
| Verus port | 4–6 weeks | ≈3.5K prod LOC of sync state machine (`SafetyRules`, `PendingVotes`, `PendingOrderVotes`, `RoundState`, `BlockTree`) ports near-verbatim; certificate types (~1.9K LOC) need `external_body` BLS + `CryptoHash`; the hard part is extracting a sync `RoundManager` step (~1K LOC) from 2.1K lines of `async` code and replacing `Arc<Mutex<SafetyRules>>`/`Arc<BlockStore>` with owned state — a refactor, not a verbatim port. |
| Ghost-log instrumentation | 1–2 weeks | Handlers map 1:1 to spec actions already named by Specula's harness (`ReceiveProposal, SignVote, ReceiveVote, FormQC, SignOrderVote, FormOrderingCert, ReceiveTimeout, FormTC, EpochChange`). |
| Composition | 2–3 weeks | Byzantine-node extension of the composition theorem (shared with any BFT target); stake-weighted quorums. |
| Crash-recovery extension (only if the #18298 story is wanted) | +2–3 weeks | Add `Crash/Recover` and persisted-vs-volatile state to spec and proof; close `SignVote` at the sign point. |
| **Total** | **~3.5–5 months** | vs raft-rs ≈ 1 week with spec+proof pre-existing. |

## 7. Story value

- **Family**: leader-based chained BFT (HotStuff/Jolteon) — different from Raft, and the most-studied BFT family (LiDO, Agda, Ivy/TLAPS precedents make the safety proof credible).
- **Notability**: Aptos mainnet; 6.4K stars; the `SafetyRules` crate is explicitly designed as an auditable, isolated voting-rule module — a natural verification target.
- **Overlap with Specula**: direct — same code, two Specula runs; our result would be "verified safety of the voting rules Specula could not break" plus, with the crash extension, a verdict on the disputed #18298.
- **Bug typing**: the only Specula bug is crash-recovery/durability, not a safety-rule violation; the rest are hygiene. Weak bug story, strong "prove it correct" story.

## 8. Verdict: **Recommended (conditional)**

AptosBFT is the best fit of the three for our method's shape: the protocol-critical logic (`SafetyRules`, vote/timeout aggregation, block tree) is sequential, lock-free, `unsafe`-free and already isolated behind a trait, and the 2-chain HotStuff safety invariant is well understood with a Coq proof of the very same protocol (LiDO) to crib from, so spec+proof effort is bounded rather than open-ended. The condition is scope: port the sync core plus a sync "round step" extracted from the async `RoundManager` (treating network, pipeline, `Arc<Mutex>` and storage as host), and add a crash/persist model to the spec if we want to adjudicate the disputed Issue #18298 — otherwise the Specula bug is outside what we prove. **Biggest risk**: the refactor of `RoundManager` (2.1K lines of `async` with `Arc<Mutex<SafetyRules>>` and pipeline futures) drifts far enough from upstream that the "near-verbatim port" claim weakens, and the bug story reduces to "no bug found" unless the crash-recovery extension is done.

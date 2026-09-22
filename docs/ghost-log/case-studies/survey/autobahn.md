# Autobahn (neilgiri/autobahn-artifact) — case-study suitability

Survey date: 2026-09-09. Paths below are absolute; `SCRATCH` =
`/tmp/claude-1017/-home-users-zihao-ghost-log-refinement/0bbff9dc-7f7b-4b52-b2f7-6dddf2968cf2/scratchpad`.
Clone: `SCRATCH/repos/autobahn-src` (branch `autobahn`, `git clone --depth 1 --branch autobahn`);
`SCRATCH/repos/autobahn` is the default `overview` branch (docs only).
Specula record: `SCRATCH/specula-cs/systems/autobahn/` (30 run dirs; the curated ones are
`modules/consensus/runs/case-studies-autobahn/` (spec + bug reports) and `case-studies-autobahn_3/`
(analysis/archaeology)).

## 1. Identity

| Item | Value | Source |
|---|---|---|
| Repo | https://github.com/neilgiri/autobahn-artifact | Specula `case-studies-autobahn/modeling-brief.md` L5; SOSP'24 artifact README |
| What | Artifact of "Autobahn: Seamless high speed BFT" (Giridharan, Suri-Payer, Abraham, Alvisi, Crooks; SOSP 2024, doi 10.1145/3694715.3695942). Rust prototype forked from the Narwhal-HotStuff (asonnino) codebase. | README on branch `autobahn` still says "prototype of Sailfish, based on the Narwhal HotStuff prototype" |
| Stars / forks / issues | 17 stars, 14 forks, 0 open issues, 0 PRs ever | `gh api repos/neilgiri/autobahn-artifact` |
| Default branch | `overview` (fabfile + experiment configs + paper PDF; **no Rust**). Code lives on branch `autobahn` (HEAD `6d77e03`, 2024-08-21). Other branches: `bullshark`, `vanilla-hs`, `batched-hs`, `*-blips`, `autobahn-blips`. | `git ls-remote --heads` |
| Last push | 2024-09-09 (`pushed_at`); last code commit on `autobahn` 2024-08-21 | gh api / git log |
| Maintenance | **Unmaintained research artifact** (no commits in 2 years; issue tracker never used). | — |
| Successor | None official. Same authors' Sailfish lives in `sailfish/` in the same workspace (1,932 LOC). Only downstream fork with activity: `polinikita/vantage-bft` (2026-08-31, "signature-free BFT ... fork of autobahn-artifact"). | `gh search repos autobahn bft` |
| Language mix (branch `autobahn`) | Rust 12,970 LOC (94 files); Python 2,467 (fabfile benchmark driver); Text 8,978 (experiment configs); TOML 202 | `cloc autobahn-src` |
| Version Specula analysed | fork `specula-org/autobahn-artifact`, branch `autobahn`, commit `bf897ef` (= upstream `6d77e03` + Specula's `tla_trace.rs` and repro tests) | `case-studies-autobahn_3/analysis-report.md` L5 |

## 2. Core protocol module(s)

Workspace members (`Cargo.toml`): `primary, node, store, crypto, worker, consensus, network, config, hotstuff`.
The consensus state machine is entirely in **`primary/src/`** (the DAG "primary" and the slot-consensus are fused into one `Core`).

`cloc --by-file primary/src` (code LOC, excluding tests):

| File | LOC | Role |
|---|---|---|
| `core.rs` | 1,325 (2,202 raw lines) | `Core` struct + all handlers: DAG headers/votes/certs, Prepare/Confirm/Commit, fast path, timeouts/TC, tickets, GC |
| `messages.rs` | 1,052 | Header/Vote/Certificate/ConsensusMessage/QC/Timeout/TC + `verify_*` + `digest()` (inline SHA-512) + `TC::get_winning_proposals` |
| `aggregators.rs` | 167 | VotesAggregator / QCMaker (fast+slow) / TCMaker |
| `committer.rs` | 155 | slot-ordered commit, lane flattening → output |
| `proposer.rs` | 162 | header construction (separate task) |
| `synchronizer.rs` | 174 | missing-proposal/parent fetch |
| `header_waiter.rs` | 334 | pending sync requests, retries (separate task) |
| `leader.rs` / `timer.rs` / `garbage_collector.rs` / `primary.rs` / others | 33 / 82 / 76 / 270 / ~200 | leader elector, timers, dead GC task, wiring |
| **primary crate total** | **5,863** (incl. 1,720 in `tests/`) | |

**Consensus core proper (core.rs + messages.rs + aggregators.rs + committer.rs + leader.rs) = 2,732 LOC.**
Other crates: `hotstuff/` 2,202 (vanilla-HotStuff baseline, separate small core: `core.rs` 328 LOC), `sailfish/` 1,932, `worker/` 1,047, `network/` 510, `consensus/` 459 (**dead**: `Consensus::spawn` is commented out in `node/src/main.rs`, per Specula analysis-report §4.6), `crypto/` 317 (ed25519-dalek wrapper), `config/` 273, `node/` 259, `store/` 136 (RocksDB).

**Separability.** Single-threaded actor: `Core::run()` is one `tokio::select!` loop (`core.rs:2068`) over mpsc channels (`rx_primaries`, `rx_proposer`, `rx_header_waiter`, `rx_header_waiter_instances`, `rx_request_header_sync`) plus three `FuturesUnordered<Pin<Box<dyn Future>>>` timer queues (`core.rs:99,131,132`). All protocol state is plain fields of `Core` (`views`, `last_voted_consensus`, `high_qcs`, `high_proposals`, `qc_makers`, `tc_makers`, `committed_slots`, ... `core.rs:42-141`); **no `Arc<Mutex>`/`RwLock`**. So it is "event loop around a core", **but the core handlers themselves are `async fn` on `&mut self`** (26 `async fn`, 88 `.await` in `core.rs`). The awaits inside logic are: network sends (`self.network.broadcast/send`, 5 sites via `ReliableSender`), `self.store.write` (2 sites, `core.rs:379,955`), `self.synchronizer.get_proposals` (2), async signing via `SignatureService` (`core.rs:925`), channel sends to committer/proposer, and ~60 internal async-recursive calls (`process_header` → `process_vote` → `process_consensus_message` …, using `async-recursion`). There is no `step(msg) -> outputs` function; a port must de-async the whole handler tree and turn sends/stores/sync-requests into an output queue. Handler shape is otherwise clean (message in → state update → sends out), and Specula's own harness instrumented it as such.

## 3. Code-shape metrics (primary/src, non-test files; `grep -cE` per file summed)

| Pattern | Count | Notes |
|---|---|---|
| `async fn` | 58 (core.rs 26) | every protocol handler is async |
| `\.await` | 155 (core.rs 88) | see §2 for categories |
| `tokio::` / `futures::` | 34 / 9 | select!, mpsc, time; `FuturesUnordered` timers |
| `unsafe` | **0** | |
| `Atomic[A-Z]` / `Ordering::` | 11 / 3 | one `Arc<AtomicU64>` (`consensus_round`) shared with dead GC task; never written (Specula F1-G) |
| `Arc<Mutex` / `RwLock` | 0 / 0 | |
| `.unwrap()` / `.expect(` / `panic!` / `assert!` | 79 / 68 / 9 / 0 | core.rs: 34/26/4; messages.rs: 22/0/2 (`panic!("ids don't match")` at `messages.rs:159`); `core.rs:2177 panic!("Storage failure")` |
| `dyn ` / generics | 6 / 1 | `Box<dyn Future>` timers only; code is monomorphic |
| crypto | `ed25519-dalek` via `crypto/` crate (2 refs in messages.rs); `Sha512` **20 sites in messages.rs** (digests computed inline, not behind a trait); `bls`/`blake`: 0 | digest functions must be ported with a per-field spec (see §5) |
| serialization inside logic | `bincode` 29 (core.rs 9: serialises headers/certs for `store.write` and network) ; `serde` derive 2 | trusted `external_body` OK |
| `HashMap` / `HashSet` / `BTreeMap` | 77 / 22 / 5 | **iteration-order dependence**: `committer.rs:132` iterates `HashMap<PublicKey, Proposal>` to emit commit order (bug DA-27); `messages.rs:214 proposal_digest()` iterates a HashMap; 36 HashMaps in `core.rs` |
| `mpsc` / `select!` / `sleep` | 10 / 9 / 21 | `sleep` mostly in timer.rs (16) |

## 4. Spec & proof availability

**Published spec/proof for Autobahn: none.** The SOSP'24 paper has hand-written safety/liveness proofs only. Nearest machine-checked work on protocols in the same family:

- **LiDO-DAG** (Qiu et al., PACMPL/PLDI 2025, doi 10.1145/3729306; Coq): mechanized safety *and* liveness for Narwhal, Bullshark and **Sailfish** (same authors as Autobahn). Sizes (their Table 2): LiDO-DAG model 747 spec / 1,500 proof lines; Narwhal 2,307 / 9,697; Bullshark 603 / 4,343; Sailfish 270 / 3,479 (Sailfish-modified 339 / 3,040). Autobahn is not covered, and LiDO-DAG models the DAG-ordering family (anchors/waves), not Autobahn's slot-based Prepare/Confirm/Commit consensus over lane tips.
- **Reusable TLAPS verification of DAG-based protocols** (Gaddamadugu et al., NFM 2025, arXiv 2407.02167; repo `pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus`, cloned at `SCRATCH/repos/dag-tlaps`): 11,299 lines of TLA+ total; per protocol ≈ 220–500 spec + 640–850 proof lines (e.g. Bullshark 392 + 643). Only the DAG-construction pieces are relevant to Autobahn's dissemination layer.
- HotStuff-family proofs (Jehl TLAPS/Ivy, Moonshot Ivy, LibraBFT Agda, LiDO Jolteon) — see `hotshot.md` §4. Autobahn's per-slot consensus is a 2-round (Prepare→Confirm→Commit, with 3f+1 fast path) protocol with TC-carried locks; it is closer to a per-slot PBFT/2-chain-HotStuff instance than to chained HotStuff, and no existing proof can be ported as-is.

**Specula-generated spec** (`case-studies-autobahn/spec/`): `base.tla` 735 lines, `MC.tla` 213, `MC_hunt_safety.tla` 219, `MC_noDA1.tla` 142, `Trace.tla` 388; 12 `.cfg` (2,112 lines total). Model: `Server={s1..s4}`, `Byzantine={s4}`, `MaxSlot=1`, `MaxView=3`, `K=1`, `Values={v1,v2}`. 15 actions (`SendPrepare, ByzantinePrepare, ReceivePrepare, SendConfirm, ByzantineConfirm, ReceiveConfirm, SendCommit, SendFastCommit, ByzantineCommit, ReceiveCommit, SendTimeout, AdvanceView, GeneratePrepareFromTC, EnterSlot, LoseMessage`). Invariants in `base.cfg`: `AgreementSafety, CommitValidity, TypeOK, ViewBound`; `MC.cfg`: `MCAgreementSafety, MCCommitValidity, MCTypeOK, MCViewBound` (+ commented `MCViewChangeSafety, MCFastPathCorrectness`); `base.tla` also defines `NoDoubleVotePrepare, FastPathCorrectness, ExecutionOrderAgreement, CommitStability`. Important caveats: it (a) abstracts the entire DAG/lane layer (proposals are opaque `Values`), (b) deliberately encodes the *buggy* guards (no leader check, no Confirm dedup, QC not value-bound), (c) has a byzantine-vote-injection model rather than a signature model. Usable as a skeleton for action names/variables, not as a correct spec.

**Our repo:** nothing protocol-specific; only the generic ghost-log layer (`src/protocol/Raft/ghost_log.rs`, 1,391 LOC) and composition (`ghost_log_compose.rs`, 659 LOC) are reusable, and the composition theorem currently assumes *all* nodes run certified code (no Byzantine nodes).

## 5. Specula's bug list

Source: `systems/autobahn/overview.md` (21 bugs, **15 marked "Approved"**), `case-studies-autobahn/spec/bug-report.md` (DA-numbered), `case-studies-autobahn_3/analysis-report.md` (32 findings A1..G3), `bug1-report.md`/`bug2-report.md`/`additional-issues-report.md` (the letters sent to the authors). Upstream has **zero issues/PRs**, so "Approved" = author acknowledgement by e-mail; the only explicit quote is for DA-27 ("proposals should be a BTreeMap instead of a HashMap", `bug-report.md`). The Specula paper's Table 1 is not in the checkout; I could not verify the 16-vs-21 discrepancy beyond overview.md's 21/15.

How found (from `bug-report.md` "Found by"): **model checking found 3** (DA-1 QC binding, DA-27 HashMap order, DA-28 view-advance side effect); **MC confirmed 3 code-review findings** (DA-2/DA-3 via `MC_hunt_da23`, DA-5 via `MC_hunt_da5v2`); the remaining ≥15 are code review / LLM analysis (some with unit-test repros in `primary/src/tests`). One MC finding was retracted as a spec-fidelity false positive (`bug-report.md` "DA-28 RETRACTED", missing lock check).

Classification and whether our method would surface it (assuming a *correct* atomic spec of Autobahn consensus; obligations: (G) segment cannot close because the spec action's guard fails, (S) state write that no spec action allows, (P) Verus panic-freedom, (O) output-refinement of delivered commit sequence, (C) crypto-boundary assumption stated per field):

| # | Bug (overview.md wording, abbreviated) | Specula id | Approved | Class | Ours? | Obligation |
|---|---|---|---|---|---|---|
| 1 | Prepare-vote dedup keyed by (slot,view) → honest node votes different values across views of same slot | `bug1_multi_view_voting` test | yes | safety | **yes** | G: ReceivePrepare guard requires lock/TC-consistent value |
| 2 | Commit lacks view-monotonic / already-committed guards → stale lower-view commit overwrites | DA-14 | yes | safety | **yes** | S: `committed[s][sl]` overwritten with different value — no action allows |
| 3 | `clean_slot_periods()` `&&` predicate deletes in-progress future-slot state | DA-17 / F1-C | yes | liveness | maybe | S: only if `qc_makers`/`consensus_instances` are coupled to spec vote-collection state; otherwise a liveness bug we don't cover |
| 4 | Commit waiting on missing proposals not persisted before async retrieval | DA-20 | yes | liveness / crash-recovery | no | — |
| 5 | `enough_coverage()` unwraps attacker-controlled map → panic | DA-23 / E2 | yes | panic | **yes** | P |
| 6 | TC handling neither verifies cert nor updates view / restarts timer | DA-7 (+DA-3) | yes | safety (unverified TC) + liveness (stuck) | **yes** (verification part) | G: GeneratePrepareFromTC needs a quorum-backed TC; timer/view part is liveness (no) |
| 7 | Commit order depends on `HashMap` iteration | DA-27 | yes (author-confirmed) | safety (ExecutionOrderAgreement) | **yes** | O: delivered sequence must equal spec's deterministic order; Verus gives no iteration-order spec for `HashMap`, so the obligation is unprovable (surfaces at port time) |
| 8 | `Header::digest()` omits embedded consensus messages | DA-9 | yes | safety (equivocation) | conditional | C: only if the trusted digest spec lists covered fields (cheap here: `digest()` is 20 lines of inline SHA-512 with the omission commented as `//TODO`) |
| 9 | Prepare validation does not check sender is leader | DA-4 / B3 | yes | safety | **yes** | G: `sender = Leader(sl,v)` |
| 10 | Slow-path commit verification `panic!` on id mismatch | DA-11 / G3 | yes | panic | **yes** | P |
| 11 | QC signatures do not bind proposal value | DA-1 / A1 | yes | safety (critical) | conditional→yes | C: coupling impl QC (votes over `H(slot,view,0)`) to spec QC-for-value needs "digest covers proposals"; the `FIXME: ADD THIS AND DEBUG` lines make the failure immediate when porting `messages.rs` |
| 12 | `TC::verify()` always succeeds (`PartialEq` = `true`, genesis bypass) | DA-3 / A4 | yes | safety | **yes** | G: verify() must establish 2f+1 distinct timeout signers; it establishes nothing |
| 13 | `Timeout::digest()` hashes nothing | DA-2 / A2 | yes | safety (replay) | conditional→yes | C (as #11) |
| 14 | `tokio::select!` priority starves timers | DA-22 | yes | liveness (host) | no | select! lives in the host loop |
| 15 | View-change selection records `timeout.view` instead of QC view | DA-5 / D1 | yes | safety (wrong locked value) | **yes** | G: GeneratePrepareFromTC guard = proposals of highest-view QC in TC |
| 16 | Prepare validation advances local view before validation completes | DA-28 / B1 | no | safety-typed state corruption (→ liveness) | **yes** | S: rejected message must be a stutter; `views[slot]` write is unallowed |
| 17 | Embedded parent certs accepted without signature/uniqueness/quorum checks | A3 / D4 | no | safety | conditional | G only if the DAG certificate layer is in the spec (Specula's spec omitted it) |
| 18 | Prepare validation unwraps missing TC winner-map entry | D5 | no | panic | **yes** | P |
| 19 | Proposal retrieval unwraps genesis-header lookup before committee validation | F2 / F4 (synchronizer.rs) | no | panic | yes if `synchronizer.rs` is inside the verified region | P |
| 20 | Slot cleanup leaves several per-slot maps unpruned → unbounded memory | F2 (family 6) | no | resource leak | no | — |
| 21 | Prepare validation unwraps missing QC ticket | E1 | no | panic | **yes** | P |

Tally: safety-typed 12 (incl. 3 crypto-binding), panic 5, liveness/crash-recovery 3, resource 1. Our method surfaces **11 definitely** (6 safety + 5 panics), **7 conditionally** (3 need a per-field digest spec at the crypto boundary, 1 needs the DAG-cert layer in spec, 1 needs instance-map coupling, plus #6/#19 partially), **3 not at all**. Findings in Specula's records that are *not* in the 21 (DA-6 no Confirm dedup, DA-8 voting on committed slots, DA-13 `QC::PartialEq` always false, C1 insert-before-validate) would also be G/S obligations.

Caveat for story: DA-1/DA-2/DA-3 are code the authors *knowingly* left disabled (`FIXME: ADD THIS AND DEBUG`, commented-out hashing); a reviewer may discount "finding" them.

## 6. Effort estimate

| Stage | Estimate | Basis / blockers |
|---|---|---|
| Atomic spec (Verus) | 3–4 weeks | Slot×view consensus with Prepare/Confirm/Commit, 3f+1 fast path, Timeout/TC view change with carried high-QC/high-proposal, k-parallel slots with `qc_ticket` chaining, plus a Byzantine network model (honest-signed message set; Byzantine nodes may emit anything not requiring an honest signature). Specula's 735-line TLA+ gives variable/action names but encodes buggy guards. Raft's atomic spec is 445 + 361 + 278 LOC (`src/protocol/Raft/{raft,raft_refinement,raft_composite}.rs`); expect 2–3× that. Decide up front whether the DAG/lane layer is in the spec (needed for #8/#17) — it roughly doubles the spec. |
| Safety proof | 8–12 weeks | Raft's proof is ≈ 8.4K LOC in `src/protocol/Raft/refinement_proof/` and took "several weeks" with a known invariant. BFT adds quorum-intersection over signed votes, fast/slow-path interplay (3f+1 unanimity vs 2f+1), TC-lock transfer across views, and per-slot independence. Reference points: Moonshot Ivy safety = 2,564 lines / 190 invariants / 140 person-hours after the spec stabilised; Jehl simplified-HotStuff TLAPS = 1,612 lines (no view change); LiDO Sailfish = 3.5K Coq proof lines. No existing invariant to copy. |
| Verus port | 4–6 weeks | 2.7K LOC core is small, but: (i) de-async 26 handlers / 88 awaits and move network/store/signing/synchronizer/timers to the host (breaks "near-verbatim"); (ii) 147 `unwrap/expect` + 9 `panic!` become obligations; (iii) 77 `HashMap` uses → Verus-supported ordered maps (Verus `HashMap` lacks iteration specs; forced for `committer.rs`); (iv) port `messages.rs` digest/verify with per-field specs; (v) `hotstuff/`-style `Committee`/`config` types are simple. `async-recursion` call tree flattens fine. |
| Ghost-log instrumentation | 2–3 weeks | ~15 closing paths (Prepare/Confirm/Commit × send/receive, fast commit, timeout, TC, enter-slot, loopback). Raft took ~1 week for 11 actions on a sync core. |
| Composition | 2–3 weeks | Reusable machinery, but the theorem must be generalised to "≥ 2f+1 nodes certified, ≤ f arbitrary, signatures unforgeable" — a new trusted axiom at the crypto boundary and a Byzantine-network refinement not present today. |
| **Total** | **≈ 4.5–6 months** | vs. raft-rs ≈ 1 week port+instrumentation+composition on top of a multi-week spec+proof. |

## 7. Story value

- **Family:** BFT (Byzantine, partially synchronous) — a different family from Raft; DAG-style dissemination (lanes/cars) + slot-pipelined leader consensus. Story-wise this is the "BFT case study".
- **Notability:** SOSP'24 paper is well cited (Sailfish/Shoal++/Angelfish/Clownfish lineage), but the artifact itself is a 17-star, unmaintained prototype with self-admitted disabled crypto.
- **Specula overlap:** maximal — this is Specula's flagship system (30 recorded runs, 21 bugs / 15 approved). A head-to-head on identical code is possible, and the 12 safety-typed bugs are exactly the kind an unclosable-action obligation exposes.
- **Bug typing:** 12/21 safety, 5/21 panics → ~80% of the list is in our method's scope (with 4 depending on stating the digest coverage at the crypto boundary).

## 8. Verdict: **可选** (optional; the best BFT option if one is required)

Justification: it has the smallest, lock-free, monomorphic BFT core we found (2.7K LOC, no `unsafe`/atomics/RwLock), maximal overlap with Specula's headline results, and a bug list dominated by safety violations and panics that map cleanly onto guard/state/panic obligations. Against it: no spec or proof exists for this protocol and none can be ported, so a Byzantine atomic spec plus safety proof (fast path, TC-lock transfer, parallel slots) is 3–4 months of work before any implementation result; the handlers are `async` end to end, so the port is a restructuring rather than a near-verbatim copy; and the headline crypto-binding bugs are code the authors themselves marked `FIXME`, which weakens the "found a bug" narrative. Choose it only if a BFT case study is mandatory and the budget allows ≥ 5 months.

**Biggest risk:** the Byzantine spec + inductive safety proof (no reusable artefact exists; Moonshot's 190-invariant Ivy proof is the closest data point) consumes the schedule before the implementation-level result — the part that is actually new — is reached.

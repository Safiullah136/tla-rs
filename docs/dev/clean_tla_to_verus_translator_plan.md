# Clean-Subset TLA+ → Verus (tla-rs) Translator — Project Plan

## 0. Vision and scope

**Vision**: a **deterministic, AST-level translator** that automatically translates global multi-server TLA+ specs written in a "clean subset" into tla-rs **single-process Verus specs** (`LInit`/`LNext`/action predicates).

**Why it is feasible** (earlier conclusion): going from a global spec to a single-process one **cannot** be automated in general, because the "message-ification decisions" are human design choices; information-theoretically, the original spec simply does not contain that information. But **if the input is restricted to a "clean subset that has already been message-ified"** (no instantaneous cross-node reads, no history vars, messages treated by convention as the network), the remaining transformations (projecting away `[i]`, messages → framework send/receive, quorum → counting, frame generation) are **largely mechanical and can be automated**. This project turns "the automatable half" into a tool.

**Scope boundaries**:
- ✅ In scope: clean TLA+ → single-process Verus **spec** (protocol layer).
- ❌ Out of scope: generating refinement / safety **proofs** (still manual, as in RSL); also "automatically rewriting a dirty spec into a clean one" (the rewriting is manual, see §3).
- ✅ Decided: rule-based, not learning-based (see Q1); the corpus is dev/test/eval material, not a training set.

## Phase structure: 53 (dataset) → 52 (translator) → 51 (reference)

```mermaid
flowchart LR
  P53["Phase 53<br/>Corpus &amp; Golden Dataset<br/>(tiered clean.tla + golden)"] -->|supplies the dataset| P52["Phase 52<br/>Translator<br/>(clean TLA+ → single-process Verus spec)"]
  P51["Phase 51 (PAUSED)<br/>Jetpack R1, hand-written<br/>51.1–51.8"] -.->|design reference P1–P5| P52
  P51 -.->|half a Jetpack golden| P53
```

**Interlock** (each dataset tier must come before the corresponding translator milestone):

| Phase 53 (dataset) | precedes | Phase 52 (milestone) |
|---|:---:|---|
| 53.2 Tier-0 simple | → | 52.M1 projection |
| 53.3 Tier-1 Paxos/2PC | → | 52.M2 messages/quorum |
| 53.4 Tier-2 Raft/EPaxos | → | 52.M4 |
| 53.5 Tier-3 Jetpack | → | 52.M4b |

- **Phase 53 is the foundation**: without a dataset, the translator has nothing to drive TDD, regression testing or validation.
- **Phase 52 is the main project**: it consumes the dataset and produces the translator (**which generates specs only, no proofs**).
- **Phase 51 PAUSED**: it will no longer be finished by hand, but 51.1–51.8 are kept as (a) a **reference** for designing the projection passes (P1–P5) and (b) **half a golden** for Jetpack (feeding 53.5).

---

## 1. Clean TLA+ Subset (input contract) + Linter

This is the foundation of the whole project: define precisely which TLA+ is "projectable", and build a linter that gates the input.

**Contract (first version)**:
- **C1 per-node state**: every `VARIABLE` is `[Node -> T]` (one copy per node), or a global constant.
- **C2 no instantaneous cross-node reads**: an action `Action(self, ...)` may read only `x[self]` (its own node), the action parameters and the received message `m`; reading `x[other]` (other ≠ self) is forbidden.
- **C3 no history variables**: ghost variables that aggregate several nodes (e.g. `allLogs == UNION {log[i] : i \in Server}`) are forbidden.
- **C4 messages treated as the network**: exactly one designated variable (`messages`/`sentMsg`/...) is the global message set; it is manipulated only through whitelisted operators (Send/Reply/Discard/Receive), and every message carries `src`/`dst`.
- **C5 actions are parameterized by node**: `Next == \E self \in Node : Action(self)` (+ environment actions such as message delivery).

**Linter**: statically checks C1–C5 and reports a **precise error** on a violation (e.g. `line X: action reads state[j] where j != self — not projectable; message-ify it first`). This draws the boundary between "manual rewriting" and "automatic translation" **in executable form**.

**Deliverables**: a document specifying the subset + the linter (reusing the tla parser of tla-rs + an AST walker).

---

## 2. Translator architecture

**Reuse**: tla-rs already has `transpiler/src/tla/` (tokenizer/parser/ast/translator; AST-based; it can already translate single-process `s/s_`). **Extend it rather than build a new one.**

**Core new pass: Projection** (the technical heart of the project):
- **P1 state projection**: `[Node -> T]` arrays → the single node's `s.field`, dropping the Node dimension.
- **P2 action de-indexing**: in action bodies, `x[self]` → `s.x` and `x'[self]` → `s_.x`; `\E self : Action(self)` → a single-node `Next(s, s_)`.
- **P3 messages → framework send/receive**: `Send(m)` → the action outputs an out-message (which the framework sends); `Receive(m)`/`\E m \in messages` → the action takes `m` as a **parameter** (which the framework receives). Messages are no longer part of the verified state.
- **P4 quorum → counting**: `S \in Quorum` / `Cardinality(S)*2 > N` (where S is the set of responses this node has accumulated) → `s.responses.len()*2 > N` (a local count).
- **P5 automatic frame-condition generation**: a step changes only a few fields of the node, and `s_.x == s.x` is filled in automatically for the rest. This is exactly what hand-written specs most often miss, so automating it pays off the most.

**Passes that need small extensions**: type inference (aided by the clean subset), the existing TLA+→Verus expression mapping (`/\`→`&&&` etc.), and adding the `@@`/`:>` tokens the messages bag needs.

**Deliverable**: a `clean-tla` subcommand that outputs single-process Verus specs.

---

## 3. Corpus (dataset)

**Role** (see Q1): by default it is the **dev/test/eval corpus** for a rule-based translator (TDD + regression + coverage), not a training set.

**Each entry has four parts**:
1. `original.tla` — the original spec as found online.
2. `clean.tla` — the version manually rewritten into the clean subset.
3. `rewrite.md` — notes on the rewrite (which history vars were deleted, which instantaneous reads were message-ified and into what messages, which variable is the messages variable).
4. `golden.rs` — the expected single-process Verus spec output.

**Tiered corpus** (from the corpus survey, 2026-08; main entry point = `tlaplus/Examples`, 1550★, about 100+ specs, whose README records the author and whether TLC/TLAPS is included):

- **Tier 0 — simple/micro** (clean-distance **low**; for getting the translator working first + regression smoke tests):
  mutual exclusion (**Bakery / Peterson / Dijkstra**), **DiningPhilosophers**, **BlockingQueue** (producer-consumer), **Readers-Writers**; **TeachingConcurrency** (ships with a TLAPS proof, so it can also exercise the "spec → Verus proof" chain along the way). Finite-state, with a clean language subset.
- **Tier 1 — medium consensus** (clean-distance **medium**; hand-written tla-rs specs exist for comparison):
  **Paxos** (single-decree, tlaplus/Examples), **TwoPhase / transaction_commit** (2PC), **MultiPaxos-SMR** (RSM-oriented, with a TLAPS proof).
- **Tier 2 — complex, already message-ified** (clean-distance **medium**; the rewrite ≈ deleting history vars + marking messages):
  **Raft** (ongardie 517★ / Vanlightly variants, including KRaft), **EPaxos** (egalitarian-paxos, Moraru), **CCF ccfraft** (engineering-grade, 870★, optional). The earlier survey of modeling paradigms confirmed that **these have no instantaneous cross-node reads**; the rewriting is mainly deleting history vars (allLogs/elections/voterLog).
- **Tier 3 — hard** (clean-distance **high**; last):
  **Jetpack** (instantaneous global reads + a 3-D log + INSTANCE composition; **the R1 spec hand-written in Phase 51 is its golden**), and the BFT family (byzpaxos/BPCon, the PBFT tutorial; optional extensions).

> The full list (7 families) is in the corpus survey results; `gh api repos/tlaplus/Examples/contents/specifications --jq '.[].name'` lists all of them. ⚠️ Exclude directories that have only a PDF and no machine-readable `.tla` (**fastpaxos / naiad / losa_rda**).

**Acquisition process**:
1. **Main entry point**: `tlaplus/Examples` (the most systematic); supplementary sources: `ongardie/raft.tla`, `fpaxos/*`, `Vanlightly/{raft,vsr}-tlaplus`, `microsoft/CCF`, `ailidani/paxi`, `tlaplus/awesome-tlaplus`, `tlaplus/DrTLAPlus`.
2. **For each candidate**: download the `.tla` → **pre-check its clean distance with the linter** → rewrite it manually into the clean subset (following the playbook) → **strong-tier TLC fidelity check (vs the original, see §4 V2)** → `golden.rs`.
3. **Priority**: Tier 0 (smoke/regression) → Tier 1 (has a reference for comparison; includes the Paxos used by the MVP) → Tier 2 (Raft → EPaxos) → Tier 3 (Jetpack).

**Rewrite playbook**: a specification of "how to rewrite arbitrary TLA+ into the clean subset". This is a **manual step** (earlier analysis argued that it cannot be automated), but it has to be repeatable and reviewable.

---

## 4. Evaluation and correctness

- **V1 translation correctness**: the Verus spec that the translator outputs passes `verus` (at least it type-checks and LInit/LNext are well-formed).
- **V2 semantic fidelity (the most critical)**: `clean.tla` and `original.tla` give **the same TLC model-checking results** (reachable-state counts/invariants), which ensures that **the manual rewrite did not change the semantics**. The rewrite is done by hand and is error-prone, so QA hinges on this layer.
- **V3 golden regression**: compare the translator's output against `golden.rs` to catch regressions.
- **V4 end-to-end spot checks**: clean.tla → translator → Verus spec → (by hand) add impl + refinement → verify (at least one or two specs from Tier 1).

---

## 5. Milestones

| M | Content | Acceptance |
|---|---|---|
| **M0** | Clean subset specification + Linter | The linter correctly accepts/rejects the clean/dirty samples in the corpus |
| **M1** | Projection pass (P1/P2/P5) | Tier 0 micro specs translated end to end, output passes verus |
| **M2** | messages → framework (P3) + quorum → counting (P4) | Tier 1 (Paxos/TwoPhase) translated and compared against the hand-written tla-rs specs |
| **M3** | Semantic fidelity (V2 TLC comparison) + golden regression (V3) | Tier 0/1 all green |
| **M4** | Tier 2: Raft → EPaxos | Both complex examples translated + pass verus + TLC fidelity |
| **M4b** | Tier 3: Jetpack (hardest, last; heavy rewrite: strip the 3-D log / INSTANCE / cross-node reads) | Translated + passes verus + TLC fidelity |
| **M5** | Documentation (subset specification, rewrite playbook, evidence) + integration into the tla-rs pipeline | — |

---

## 6. Risks and open questions

- **R1 the rewrite is a manual bottleneck**: the quality of the clean-up depends on the person doing it; QA comes from the playbook + the V2 TLC fidelity check.
- **R2 the subset boundary will need iteration**: too strict → many specs do not satisfy it; too loose → specs cannot be projected. M0–M2 will expose where the boundary lies.
- **R3 scope creep**: stick to "generate specs only, not proofs".
- **Q1 → decided: rule-based** (a deterministic AST translator; the corpus is dev/test/eval, not a training set).
- **Q2 → decided: rule out reconfig for now** (the clean subset does not cover membership changes; the view/epoch parts of Raft/Jetpack are stripped out during the rewrite).
- **Q3 → decided: the strong tier** (V2 uses an exact-state/behavior comparison, reusing the exact-state parity infrastructure from Phase 36 to compare observables between clean.tla and original.tla).

---

## 7. Positioning against related work

- **PGo / MPCal** (the closest): MPCal goes PlusCal → Go, relying on archetypes (localization) + mapping macros (the network is marked by hand). We go **TLA+ → Verus spec**, make the clean subset explicit and project automatically. We can borrow its ideas about constraints.
- **IronFleet / tla-rs**: we **automate part of IronFleet's hand-written protocol layer** (when the input is already clean).
- **Choreography / endpoint projection**: the only global → local projection that is provably automatic, but it deals only with control flow; we handle data/quorums.

---

## 8. MVP proposal

Do **M0–M2** first (subset + linter + projection + messages/quorum), and get Tier 0 + **Paxos** working as the killer demo (with the hand-written tla-rs spec for comparison). That proves the core claim: "clean global TLA+ can be automatically projected into single-process Verus specs". Then do Raft (little rewriting), and leave Jetpack for last (the heaviest rewrite; R1 already provides a golden).

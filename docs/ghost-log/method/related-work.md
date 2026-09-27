# Related Work: A Map of Prior Work for the Ghost-Log Refinement Method

> Survey document, 2026-08-26
> Bottom line first: every **component** of the core has a precedent at a top venue (state=replay(log) ←
> CCAL; traces as the model–code interface ← Igloo; reduction to atomic steps ← IronFleet/CIVL; ghost event
> histories ← FCSL), but nobody has done the **combination**: a log serving as the bridge between "an
> independent, atomic, TLA-style spec" and "an existing implementation of arbitrary shape", with all five
> pieces together: full coupling of state + I/O, a theory of Close/segment alignment, a reusable
> serialization theorem blind to the implementation, the same artifact downgradable to runtime checking, and
> instrumentation that adds lines without changing any.
> When writing the paper, every characterization here must be rechecked against the cited paper itself; this
> document was compiled from memory, and some technical details need to be calibrated against the originals.

---

## 0. Summary comparison table

| Work | Domain | Components shared with the core | Key gaps (relative to this method) |
|---|---|---|---|
| Igloo (OOPSLA'20) | Distributed protocols → C/Java | Traces as the spec↔code interface | Events are I/O only; alignment proved by hand for each system; no runtime tier; two-tool seam |
| CCAL / CertiKOS (PLDI'18) | Concurrent OS kernels | **state = replay(ghost log)** | The log is the spec (not a bridge to an independent atomic spec); no segment-alignment/serialization theorem; code written anew, layer by layer |
| IronFleet (SOSP'15) | Distributed systems (this repository's lineage) | Event traces + Lipton reduction | The reduction is a pen-and-paper meta-argument (in the TCB); every impl handler is atomic (no cross-call debt / conflicting interleavings) |
| CIVL (CAV'15+) / Armada (PLDI'20) | Concurrent programs | Mechanized mover reduction, reusable strategies | No trace artifact; code must be written in their language; proof only |
| FCSL histories (ESOP'15) / Linked-in-Time (ECOOP'17) | Concurrent data structures | Ghost event histories / **reordering events on the ghost side** | Single-object linearizability; no protocol spec, replay bridge or runtime tier |
| IronSync/VerusSync (OSDI'23) | Shared-memory concurrency (Verus ecosystem) | Refinement to an atomic state machine | Tokenized ghost state, no trace artifact; the spec must be rewritten in token form; targets thread concurrency |
| TaDA/Iris logical atomicity, prophecy (ECOOP'14 / POPL'20) | Program logics | Commit point = Close, late choice | Theoretical building blocks, not a systems method |
| MongoDB XM (VLDB'20) / etcd TLA+ validation / ShardStore (SOSP'21) / Elle (VLDB'20) | Industrial practice | Validating traces against a spec / searching histories for a serialization | **Not formal proofs**; the alignment problem is not formalized; no path up to a stronger tier |

---

## 1. The two walls we must confront head-on

### 1.1 Igloo (Sprenger et al., OOPSLA'20): architectural isomorphism

The chain: abstract protocol —Isabelle refinement→ component interface models whose behaviors are **event
traces** → I/O specifications (in the style of Penninckx–Jacobs, POPL'15) → discharged against C/Java code
by VeriFast and similar tools. "Using event sequences as the interface that connects model verification with
code verification" is isomorphic to this method; it is the closest **architecture** in the published
literature.

Five substantive differences:
1. **Events are I/O only** (sends/receives/system calls), with no internal state writes: there is no replay
   and no state coupling. Actions whose guards/effects depend on internal state are not expressed through
   its interface.
2. **The atomicity mismatch is absorbed on the spec side**: the interface models are designed at event
   granularity from the start, and "the fine-grained model refines the atomic protocol" is **proved by hand
   in Isabelle for each system**; there is no reusable serialization theorem and no mover machinery. This
   method turns alignment into a theory (Close/projection/open segments) + a theorem proved once and blind
   to the implementation.
3. **No runtime form**: it is a pure proof chain; in this method, the same artifact can be downgraded to ③b
   checking.
4. **Two-tool seam**: the soundness link between Isabelle and VeriFast is both its contribution and a seam in
   the trust story; this method closes the loop within a single verifier.
5. Code is re-annotated against the io-spec; there is no add-lines-without-changing-lines discipline.

### 1.2 CCAL / CertiKOS (Gu, Shao et al., PLDI'18): replay isomorphism

Certified concurrent abstraction layers: the state of a shared object is **literally defined as the replay
of a global ghost event log**; the spec of each primitive appends events to the log; events from the
environment (other CPUs) are inserted by an oracle. "state = replay(ghost log)", the most distinctive
building block of this method, has a precedent here and must be cited by name.

Substantive differences: in CCAL, **the log is the spec**. The layered interfaces are written in terms of
the log, and the code is **written anew** against the interfaces. There is no gap to bridge between "an
independent, atomic, TLA-style spec" and "an existing implementation of arbitrary shape", and hence none of
the problems of segment alignment, mover serialization or cross-call debt, nor any theory for them. There is
no runtime tier, and the domain is a single-machine shared-memory kernel rather than message-passing
protocols. In one sentence: CCAL uses the log to **define** objects; this method uses the log to **judge**
implementations.

---

## 2. Lineage and the reduction tradition

**IronFleet (SOSP'15; this repository descends from its Verus port)**: every impl handler corresponds
atomically to one protocol action (receive-compute-send completes within a single call, `fully_closed` by
construction, which is precisely the discipline that this method's specimens deliberately imitate and then
deliberately break). Its Lipton reduction deals with **the interleaving of a single handler's multiple I/O
events in the real-time trace across hosts**. It relies on the syntactic discipline that "all receives come
before sends", and the reduction argument lives in the paper's appendix, **not in the verifier** (it is part
of the TCB). Positioning in one sentence: this method moves IronFleet's pen-and-paper reduction meta-argument
into the verifier, and extends its scope from "disciplined I/O granularity" to "arbitrary decomposition
within calls, including cross-call debt and non-commutative interleavings".

**CIVL (CAV'15 onward) / Armada (PLDI'20)**: mechanized, layered atomicity refinement (yield points, mover
analysis, reduction strategies proved once and reused), the methodological predecessors of this method's
mover engine (`deposit_settle`). They lack a trace artifact and a runtime tier; the code must live in their
language (Boogie/the Armada dialect); proof only.

**IronSync/VerusSync (OSDI'23; same Verus ecosystem, so reviewers are sure to ask)**: tokenized state
machines, used to prove that code refines an atomic state machine under thread concurrency. Differences: it
targets shared-memory thread interleaving; the ghost state is tokens, not a trace; the spec must be
rewritten in token form; there is no runtime form. It complements this method rather than competing with it
(the multi-threading deferral in `design.md` §8 may borrow from it in the future).

---

## 3. Program-logic building blocks (theoretical foundations; no threat to novelty, but must be cited)

- **Abadi–Lamport (1991)**: the necessity and sufficiency of history/prophecy variables. The log is a
  systematic history variable, and attaching the label at Close is a deferred resolution of prophecy (see
  the three-ingredient table in `failure-patterns.md` §2).
- **Lipton (1975)**: the original source of movers/reduction.
- **Herlihy–Wing (TOPLAS'90)**: linearizability; linearization points that are decided late are the classic
  source of the need for prophecy.
- **TaDA (ECOOP'14) / Iris logical atomicity, prophecy (POPL'20)**: the commit point of a logically atomic
  triple is this method's Close; a mechanized precedent for prophecy.
- **FCSL "histories and subjectivity" (ESOP'15)**: timestamped ghost event histories as auxiliary state, with
  specifications written over the histories; a close program-logic relative of the ghost-log core (scope: a
  single concurrent object).
- **Linked-in-Time (ECOOP'17)**: **reorders** events on the ghost side to fix the linearization order after
  the fact; "swaps happen only in the ghost world, and the real record stays put" is in the same spirit as this
  method (scope: a single data structure).
- **Perennial/GoJournal/Grove (SOSP'19/21/23)**: systems verification for concurrency + crash safety
  (Go/Iris); their crash semantics are what this method's deferred panic/crash-cut item will engage with
  in the future.

---

## 4. Runtime practice (not formal proofs; cited as evidence of demand)

- **Specula (arXiv 2607.25333, 2026-07)**: spec generation by LLM agents + trace validation; 48 systems / 7
  languages / 249 bugs. By its own admission, all 48 systems needed model fixes, and "a model can remain
  inconsistent with the implementation in ways we did not catch". Its negative results are therefore vacuous
  (model checking may pass only because the model is missing the relevant action), and only 47.5% of the
  violations that went on to reproduction were real bugs. In this method the guards are over-approximations
  (behaviors(impl) ⊆ behaviors(model)), so the model satisfying an invariant ⟹ the implementation really
  does satisfy it. **The advantage is on the negative side, not the positive side**, and bug count is not the
  selling point. On raft-rs, all four of its findings are liveness / panic issues, and all lie outside our
  gate; our two A5 findings are also panics, of the same kind and two fewer in number. Where the story
  differs is in "unbounded proofs + every implicit assumption made explicit".

- **MongoDB eXtreme Modelling (VLDB'20)**, **etcd TLA+ trace validation (2023–24)**: record implementation
  events and have TLC replay and check them against the TLA+ spec; this is ③b without a theorem behind it.
  The biggest pain point both report is **event↔action alignment** (how many steps one event corresponds
  to, and where to cut), which is exactly what this method formalizes with Close/projection/serialization.
  How to cite them: not as competitors, but as evidence of demand, showing that "industry already does ③b
  of its own accord, without a theorem".
- **Amazon S3 ShardStore (SOSP'21)**: conformance checking against a reference model (lightweight formal
  methods).
- **Elle (VLDB'20)**: searches execution histories for a serialization, or reports a counterexample; a
  runtime relative of the serialization theorem (in the transactional domain).
- **Verdi (PLDI'15)**: network semantics and system transformers; cited for the lineage of distributed-system
  verification.
- **CompCert**: the largest-scale practice of "behavior = trace of observable events" (the source of the
  stance that traces serve as the semantic interface).

---

## 5. Net novelty statement (can be adapted directly for the paper)

Prior work has shown that each component is feasible on its own: state can be defined as the replay of a
ghost log (CCAL); event traces can serve as the interface between model and code (Igloo); fine-grained
executions can be reduced to atomic steps (IronFleet on paper / CIVL mechanized); ghost histories can carry
specifications (FCSL); events can be reordered on the ghost side (Linked-in-Time); and practitioners already
validate traces without any guarantee (MongoDB/etcd). **What nobody has done is combine them into a single
artifact**: one ghost log, produced by instrumentation that adds lines without changing any, that
simultaneously (i) is tied to the implementation's state and I/O by coupling that the verifier enforces;
(ii) formalizes event↔action alignment head-on through the theory of Close/projection/open segments;
(iii) connects to an **independently existing atomic spec** through a serialization theorem that is proved
once and blind to the implementation (including a mover engine for non-commutative interleavings); and
(iv) remains a data object outside the verifier, one that can be downgraded to runtime checking (③b) and
upgraded back to a full proof (③c). Machine-verified evidence:
`src/examples/deposit{,_batch,_settle}/` (27+28+37 items) and
`src/{protocol,implementation}/Raft/ghost_log*` (full coverage of Raft's 11/11 actions).

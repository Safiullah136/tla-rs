# Ghost-log refinement

Ghost-log refinement is a method for proving that an existing implementation of a distributed protocol
refines a hand-written TLA+-style specification, without rewriting the implementation for verification.
We develop it in [Verus](https://github.com/verus-lang/verus) and apply it to two Raft implementations: a
small Raft node of our own, and a port of [tikv/raft-rs](https://github.com/tikv/raft-rs), the consensus core
of TiKV. This page explains the idea (§1), the architecture (§2) and how the method is applied (§3), and
summarizes the two case studies (§4). The map of the other documents and the numbering tables they share
follow in §5–§7.

## 1. The idea

**Why the obvious routes fail.** Generating the implementation from the spec, as tla-rs does, yields code
that reaches 80–85% of the performance of hand-tuned code, keeps the event loop (`LNext`) outside the
verified region, and forces the spec to be as concrete as the code. Extracting a spec from an implementation
fails in principle: a trace is one behavior while a spec is a set of them, and a guard ("under what
conditions may this happen") is counterfactual, so no trace contains it. And proving refinement directly,
function by function, breaks on real code because the spec's atomic actions do not line up with the
implementation's functions. In raft-rs, an incoming RequestVote runs `step → become_follower → reset`: three
call levels each change protocol state, and only the top one knows where an action ends. A function's
`requires`/`ensures` pair relates only its entry and exit states, so it cannot say "this call did half an
action". `method/failure-patterns.md` catalogues eight such patterns.

**The ghost log.** We leave the code as it is and add ghost instrumentation that records what the code does:

```rust
enum Entry {
    Recv(src, Message),     // an action starts on a received message, which supplies its parameters
    Tick,                   // a spontaneous action starts (timer, client request)
    Set(Field, Value),      // one change to protocol state, with the concrete new value
    Send(dst, Message),     // a message the action sends
    Close(label),           // the action ends; the label names the spec action and its arguments
}
```

The log splits into segments, each running from a `Recv` or `Tick` to its `Close`. Because `Set` records
concrete values, folding the log gives the abstract state, `replay(log)`. Refinement then becomes a statement
about the log alone: for every closed segment, the spec action named by its label holds between `replay` of
the log at the segment's start and at its end, with the segment's `Send`s as the action's messages. Only
closed segments have to refine. A helper can leave half an action in the log for its caller to finish, and a
single call can close several actions or none; this is exactly what direct refinement could not express.

**Two halves, proved differently.**

```
   the implementation, instrumented with ghost operations
          │   code ↔ log: interface contract P, discharged at each site in the code
          ▼
   the ghost log: segments of Recv/Tick, Set, Send, Close(label)
          │   log ↔ spec: one theorem, proved once and blind to the implementation
          ▼
   the hand-written atomic spec, one node at a time
          │   composition: N node certificates + a causal message schedule
          ▼
   a behavior of the distributed model, which satisfies Raft's safety properties
```

- *code ↔ log* is a local obligation, stated as three clauses: ① **well-formedness**: segments are opened,
  labeled and closed properly (typed ghost operations plus a `wf` invariant); ② **coupling**: every write to
  protocol state is followed by its log entry, so `α(self) == replay(log)` holds, where α is the abstraction
  of the implementation's state; this is part of the invariant, so the log cannot be fiction; ③ **guards**:
  at each `Close`, the path condition at that point in the code proves the action's guard. In this project
  Verus enforces all three for every execution; for ③ this is the "③c" tier of `method/design.md` §4. The
  ghost code is erased at compile time and costs nothing at run time.
- *log ↔ spec* is `theorem_log_refines` in the method layer, proved once for any log that satisfies P.
- *Composition*: N per-node certificates plus a causal message schedule give a behavior of the distributed
  Raft model, which carries the safety invariant proved for the spec (`theorem_compose_safety`).

**What this buys.** It does not make the hard part of a refinement proof easier; it makes the hard part the
only part left. A failed refinement used to have two possible causes, "the shape is wrong" (granularity, call
structure, auxiliary state) and "the behavior is wrong". The log and α absorb the first, so only the second
remains to be proved. Two things stay out of reach: Verus's own limits (unsafe, async, trait objects,
third-party crates), which we handle by porting, and optimizations that change observable atomicity, which
the spec itself has to allow. The full account is in `method/design.md`.

## 2. Architecture

The artifacts form four layers. The spec and its safety proof are written once per protocol, the method
layer is generic, and the coupling layer is what a new implementation has to supply:

```
  atomic spec, TLA+-style, in Verus               src/protocol/Raft/{raft,read_index,types}.rs
    + its safety proof, once per protocol         src/protocol/Raft/refinement_proof/
      (election safety, log matching, state machine safety, linearizable reads)
                ▲
  method layer, generic                           src/protocol/Raft/ghost_log.rs          log, segments, replay, wf,
                                                                                          theorem_log_refines
                                                  src/protocol/Raft/ghost_log_compose.rs  theorem_compose(_safety)
                ▲
  coupling layer, one per implementation          src/ports/raftrs/{coupling,alpha,compose_bridge}.rs
      (views α of state and messages, the emission rule E1, per-path lemmas, the node certificate)
                ▲
  instrumented implementation                     src/ports/raftrs/*.rs   original code + added ghost lines
```

Sizes, as measured at A8 (`raftrs/port-audit.md` §10, lines including comments):

| Layer | Lines | Reused for another implementation of Raft? |
|---|---|---|
| Atomic spec | 2,323 | Yes |
| Safety proof | 12,582 | Yes |
| Method layer | 2,801 | Yes; its 46 lemmas are generic |
| Coupling layer | 3,357 | No: this is where the method meets the implementation |
| raft-rs port | ≈16,500 | No: 7,265 lines of original non-test code plus porting and instrumentation |

**What is trusted.** Verus itself; the storage implementation; the host calling the verified entry points as
documented; two capacity `debug_assert`s; and the boundary conditions in `raftrs/coupling.md` §5, each of
which is either checked at run time by the checked entry points (`RawNode::step_checked` and friends) or
stated as a caller contract. Liveness is not proved. `raftrs/coupling.md` §7 spells out what a caller must
do for the proof to apply.

## 3. How the method is applied

The raft-rs case study went through the following steps; the A labels are its phases (§6).

1. **Spec.** Write an atomic spec, one guarded transition per action, abstract enough to model-check. Harden
   it against raft.tla and against what the implementation actually does, and prove its safety once (A0).
   Since 2026-09-24 the spec has been simplified back toward raft.tla's shape: `LNextAtomic` now has 24
   branches.
2. **Port.** Bring the implementation into Verus with only the changes the Verus subset forces. Each change is
   a registered, semantics-preserving transformation (T1–T9, recorded in the diff-1 ledger); structure, call
   graph and statement order stay as they are (A1). Then discharge the executable obligations (overflow,
   bounds, `unwrap`; A2) and prove panic-freedom, with every abort carrying `requires false` (A5).
3. **Instrument and couple.** Add ghost operations next to the code's own statements. These are pure
   additions (diff-2); a lint in CI flags any change to executable code that is not a registered
   transformation. Define the views α of state and messages, and at every site that closes a segment,
   prove that the named action holds (A3). Where the code does something the spec does not allow, either
   widen the spec action (when the behavior is safe and general) or record a boundary condition that the
   entry point checks at run time or the caller must guarantee.
4. **Compose.** Take the per-node certificates and a causal schedule to distributed safety (A4).
5. **Show fidelity.** Differential testing runs the port and the unmodified original on the same inputs and
   requires identical formatted traces (field by field, not wire bytes); benchmarks compare their performance (A6). Together with the ledgers,
   this is the bridge from "the port is verified" to "raft-rs is verified".
6. **Widen the gate.** Features start behind a configuration gate and are brought in one at a time
   (A7–A10). Each feature brought in deletes a row from the gate table in `raftrs/port-audit.md` §3.3.

Bugs are reported in a fixed order: the verifier flags a site that needs a precondition the code does not
guarantee, and only then does a test on unmodified upstream code show that the site is reachable
(`raftrs/findings.md`).

## 4. Case studies

### 4.1 A simple Raft node

`src/implementation/Raft/ghost_log_exp.rs` (with `ghost_log_support.rs`, about 2,200 lines) is a Raft node of
our own, written in Verus in the shape of a real implementation and verified against the same atomic spec.
It is the minimal demonstration of the two things direct refinement cannot do:

- the `step → become_follower → reset` chain, where three call levels change state and one incoming
  RequestVote closes zero, one or two actions;
- the event loop `next()` (message dispatch, timeouts, client requests) inside the verified region, whereas
  tla-rs keeps `LNext` outside it for every protocol.

The node closes the same general spec actions as the raft-rs port, and `demo_certificate` issues its
certificate. Its instrumentation is the template the raft-rs port follows (`raftrs/port-audit.md` §7). It
simplifies the network: a send is the handler's return value, not a message on a wire. Even smaller specimens
for single failure patterns are in `src/examples/deposit{,_batch,_settle}/` (`method/failure-patterns.md`).

### 4.2 tikv/raft-rs

The target is raft-rs 0.7.0 (commit `ad13f3d9`), the Raft library inside TiKV: 7,265 lines of non-test code,
ported into `src/ports/raftrs/` with 98% of its lines kept verbatim (A1).

- **What is proved.** Every step the port takes is a step the spec allows; any number of nodes under any
  causal schedule satisfy Raft's safety properties (at most one leader per term, log matching, committed
  entries never lost or changed, linearizable reads); and every `panic!`, `assert!`, `unwrap()` and `fatal!`
  in the verified code is unreachable.
- **Coverage.** Inside the gate: elections with pre-vote, priority, check-quorum and leader transfer; log
  replication with batching and flow control; commit, including group commit; proposal forwarding; ReadIndex
  reads in Safe mode; membership changes (A9: single voter changes, joint consensus, learners), including a
  follower applying its own removal; snapshots and log compaction (A10); crash and restart from persisted
  storage (A11: the persistence boundary as certificates, restart as `LStepAside`); apply-unpersisted at a
  leader (A12).
  Still outside: a leader applying its own removal (raft-rs aborts on it; the host must step it down first),
  `request_snapshot`, asynchronous log fetching, a leader's sends before its Ready is persisted, a restart
  whose applied index is ahead of the stored commit index (Finding 1's state), `batch_append`, and
  lease-based reads (permanently).
- **Fidelity and cost.** Differential testing gives identical formatted traces in all 192 scenarios (3 and 5
  nodes, twelve configurations, eight seeds each). With the ghost code erased, the verified port runs 16–23%
  faster than the original on the cluster benchmarks; the gains come from no-op logging, storage without a
  lock and cheaper message construction, not from the verification. A five-node host runs the port over TCP.
- **Findings.** The work turned up eight problems in raft-rs, all flagged by the verifier. Six are witnessed by
  tests on unmodified upstream code: an abort in the first `advance()`, a leader abort on a `MsgReadIndex`
  without entries, two aborts of a leader that applied its own removal, an abort of a removed node that
  was asked to campaign, and a non-linearizable read at a deposed leader when a read context is reused
  (Finding 9; the same mechanism was fixed in etcd/raft in 2026-03) (`raftrs/findings.md`).
- **Where to read more.** Status and plan: `raftrs/roadmap.md`. The port and its fidelity evidence:
  `raftrs/port-audit.md`. The coupling and the boundary conditions: `raftrs/coupling.md`. The spec and the
  safety proof: `spec/raft-spec.md`.

### 4.3 rust-libp2p Kademlia

The third mature-system study is the Kademlia DHT of rust-libp2p (`libp2p-kad` 0.49.0, commit
`4c083786`): a routing table, iterative lookups and a record and provider store, driven by timers and by
replies from untrusted peers.

- **First cut (Shuai, 2026-10-04/05).** Standalone ports of the lookup iterators, query phases, response
  handling, routing table, record and provider store and maintenance jobs, each verified against its own
  model, plus conditional composition theorems: 456 items, no `assume`. The ports are of a corrected fork,
  and the models follow the code's structure (`libp2p/first-cut.md`).
- **Findings.** Ten defects, KAD-01 to KAD-10, each with a witness on the unmodified crate; all ten still
  reproduce on upstream `master` and on the crates.io release as of 2026-10-05 (`libp2p/findings.md`).
  KAD-11 (a zero or overflowing job interval panics the node), KAD-12 (an overflowing bucket pending timeout
  panics the node when a peer arrives) and KAD-13 (an overflowing record or provider TTL lets any peer panic the
  node with an ordinary request) came out of K2 obligations of the unmodified port; KAD-11's zero case was
  already noted downstream.
- **The abstract spec (K line).** A Kademlia node spec written from the paper and the libp2p
  specification, proved first and committed before a port of the unmodified code, so that the findings
  appear as failed obligations of the original code (`libp2p/roadmap.md`). It is verified
  (`libp2p/spec.md`, `src/protocol/Kademlia/`): records, providers, requests and queries, the routing
  table and lookups, with theorems on record lifetime, response binding, the PUT quorum, provider intent,
  the routing table, lookup results and, under navigability, exact global results. The unmodified upstream
  code is ported into the crate (K1, `libp2p/port-audit.md`, 98.1% verbatim); next are its exec obligations
  and the coupling, with a blind review of the spec alongside.

Further case-study candidates, and the reasons for choosing them, are in `case-studies/selection.md`.

## 5. Docs map

| Directory | File | Contents | Read it |
|---|---|---|---|
| `paper/` | [paper/naming.md](paper/naming.md) | Project-name candidates GLIDER and REFLEX, their meanings, paper titles, and naming-conflict notes | When choosing the paper title |
| | [paper/abstract-intro.md](paper/abstract-intro.md) | Draft abstract and introduction (2026-10-02): the one-line story, hook/claim/evidence, the six-paragraph intro, contributions, and notes on `story.md` | When writing the paper's front matter |
| `method/` | `method/design.md` | The ghost-log method itself: motivation, the formal correspondence between log and spec, the interface contract, what it buys, what can be claimed, its limits | First |
| | `method/failure-patterns.md` | Why direct refinement fails: eight classes of pattern, three ingredients (history / prophecy / mover), three machine-verified specimens | For the paper's motivation |
| | `method/related-work.md` | Map of prior work and the net novelty statement | For the paper |
| `theory/` | [theory/README.md](theory/README.md) | Existing theoretical contributions, evidence boundaries, and candidate rules for constructing abstract executions while preserving observable behavior (discussion notes, in Chinese) | For theory development |
| | [theory/rule-based-refactoring.md](theory/rule-based-refactoring.md) | Candidate framework refactoring, evidence across case studies, potential benefits, review obligations, and comparative evaluation (2026-10-09, in Chinese) | For framework design and paper positioning |
| | [theory/log-abstraction.md](theory/log-abstraction.md) | What abstraction the ghost log is (a history variable with open segments and after-the-fact reduction), compared with ghost-state refinement (Bílý et al. 2021, 2025); levels of reuse and the idea of a protocol-generic ghost-log library | For positioning against related work |
| | [theory/storyline.md](theory/storyline.md) | Working paper storyline (2026-10-13): refinement as an explanation of the implementation's state; why optimizations make the proof keep evidence of execution; the ghost log as that evidence; a running example (regrouping recent effects, compaction, recovery), what carries over, scope and evidence | For the paper's framing |
| | [theory/storyline-zh.md](theory/storyline-zh.md), [evidence and scope](theory/storyline-zh-notes.md) | Chinese storyline: batching, snapshot and recovery as a common motivation for effect histories and reusable proof interfaces | For the paper's framing |
| | [theory/library-audit.md](theory/library-audit.md) | The common library (eight modules, what each states once) and the four refactored instances by lines: spec and safety proof, protocol-side instance, implementation proof split into faithful / valid trace / composition, ordinary verification apart (2026-10-16) | For the cost figures |
| | [theory/contract-framework.md](theory/contract-framework.md) | Target proof framework: coupling, exchange, segment and close contracts; invariant composition; batching, snapshot and recovery examples | For proof refactoring |
| `spec/` | `spec/raft-spec.md` | The atomic Raft spec: action-by-action table against raft.tla, modeling choices, history of the three hardening rounds, architecture of the safety proof, gaps | Before reading the proof |
| | [spec/timely-spec.md](spec/timely-spec.md) | The Timely progress-tracking spec (2026-10-04): the model-checkability review by inspection (state finiteness, every action's parameters/guard/update, the operator shapes a model checker needs, `propagate_all` as the one closure), the direction of every departure from the Isabelle model (none tightens), a concrete small instance, and the Isabelle ↔ Verus invariant name table | Before reading `src/protocol/Timely/` or judging what the spec admits |
| `raftrs/` | `raftrs/roadmap.md` | The raft-rs line: claims, A0–A10 progress and schedule, technical points of the remaining phases, non-goals | To see what comes next |
| | `raftrs/port-audit.md` | The port ledger: discipline, allowed transformations T1–T9, the configuration gate, the item-by-item ledger of diff-1, A2 contracts, the A5 contract ledger, differential tests, benchmarks | To look up what was changed |
| | `raftrs/coupling.md` | A3's coupling design: field correspondence table and views V1–V5, message field mapping and E1, per-path sites, boundary conditions B1–B49, grouped by origin (§5), usage conventions and trusted base (§7: what the caller must satisfy for the proof to hold) | When reading the proof; read §7 before using the port |
| | `raftrs/composition.md` | The A4 composition theorem: the rank index space, routing, `theorem_compose`, the list of assumptions | When reading the proof |
| | [raftrs/views.md](raftrs/views.md) | Generated (A16) from `src/ports/raftrs/surface/view_schema.json`: the node as the spec's state and a wire message as the spec's, field by field (the tables `coupling.md` §1 and §2.1 kept by hand) | What every comparison in the theorem means |
| | [raftrs/gate.md](raftrs/gate.md) | Generated (A16) from `src/ports/raftrs/surface/gate_schema.json`: the gate clause by clause (feature gates with the B row that explains each, state invariants apart) and the wire message types the spec models | What the theorem covers |
| | [raftrs/audit-surface.md](raftrs/audit-surface.md) | Generated (A16): every definition the raft-rs theorem's statement depends on, by category (views, scope, coupling, bindings, trusted contracts, structural, instance, library, spec), one row per item with file, line and doc comment | The reviewer's entry point |
| | `raftrs/findings.md` | raft-rs defects flagged by the verifier and witnessed upstream (fit to share outside the project) | For outside readers |
| | [raftrs/historical-bugs.md](raftrs/historical-bugs.md) | Survey of tikv/raft-rs's issue history (2026-10-01): which historical bugs a refinement proof flags (one protocol fix, one sentinel family, one host flag; the rest liveness or host misuse), and the five re-injection experiments E1–E5 | For the bug-hunting evaluation |
| | [raftrs/audit-2026-09-30.md](raftrs/audit-2026-09-30.md) | Audit of proof contracts, feature coverage, host outputs and crash certificates, with runtime and mutation witnesses (in Chinese) | For the limits of the current proof claims |
| `timely/` | [timely/roadmap.md](timely/roadmap.md) | The Timely line (started 2026-10-01, **closed 2026-10-08**: status and outcome in §0.1): claims, the spec ↔ code correspondence for `timely/src/progress/`, the gate and boundary rows G1–G8, the D0–D8 schedule, phase-1 deliverables and stop condition | Before working on the Timely case study |
| | [timely/gate.md](timely/gate.md) | Generated (A16) from `src/ports/timely/surface/gate_schema.json`: the timestamp laws (`laws_hold`) clause by clause, with the configuration gate and `view_exact` named | What the theorem assumes of a timestamp type |
| | [timely/audit-surface.md](timely/audit-surface.md) | Generated (A16): the Timely port's audit surface, same categories | The reviewer's entry point |
| | [timely/historical-bugs.md](timely/historical-bugs.md) | Survey of timely-dataflow's issue history (2026-10-05): no historical bug falls in the root-scope progress core; the bugs cluster in nested scopes (#654, #383, #360: D7) and the capability layer (#186, #134, #327: D6), the rest are liveness or outside; four re-injection experiments T-E1–T-E4 planned, T-E1 and T-E2 run (2026-10-05: both historical `summarize_outputs` bugs fail the output-summary contract) | For the bug-link evaluation and for deciding D6 vs D7 |
| | [timely/findings.md](timely/findings.md) | timely-dataflow defects confirmed by the verifier and witnessed upstream (2026-10-07: D6-1, records sent under an empty capability set through an exchange are never delivered; PR #813, unreleased) | For outside readers |
| | [timely/port-audit.md](timely/port-audit.md) | The Timely port ledger: discipline, transformations T1–T24 with the pre-port probe, what is ported and what is a shim, the diff-1 ledger, the D2 ledger (every module inside `verus!`, the trusted child interface T13, findings D2-1–3), the D3 ledger (the abstraction, the contracts, the ghost log, the constructors' contracts, finding D3-1, mechanism notes), the harness with the differential test and the benchmark baseline (T10 attributed) | To look up what the port changed, what is trusted, and what it costs |
| `libp2p/` | [libp2p/roadmap.md](libp2p/roadmap.md) | The libp2p-kad line (2026-10-05): claims, what the first cut established and why the spec is redone, the abstract Kademlia node spec with its sources and theorems, the finding-to-clause table, the boundary rows KG1–KG9, the evidence protocol for detection, the K0–K8 schedule | Before working on the libp2p case study |
| | [libp2p/views.md](libp2p/views.md) | Generated (A16) from `src/ports/kad/surface/view_schema.json`: a `Behaviour` as the spec's `Node`, field by field | What `inv`'s equation means |
| | [libp2p/gate.md](libp2p/gate.md) | Derived (A16) from the trusted manifest: the KG host assumptions that enter the proof, by row (the port has no gate predicate) | What the theorem assumes of the host |
| | [libp2p/audit-surface.md](libp2p/audit-surface.md) | Generated (A16): the kad node port's audit surface, same categories as raft-rs's | The reviewer's entry point |
| | [libp2p/spec.md](libp2p/spec.md) | The abstract Kademlia node spec as built (K0, 2026-10-05): files, every action as built with its source, the theorems with their Verus names and premises, the model-checkability review by inspection | Before reading `src/protocol/Kademlia/` |
| | [libp2p/coupling.md](libp2p/coupling.md) | The K3 design (2026-10-06): the ghost log, the state and message views, the request identity as a ghost field, the sites of each action, what each known finding should violate, the work order K3-1 to K3-9 and the open questions | Before any K3 work |
| | [libp2p/failure-log.md](libp2p/failure-log.md) | The K3 failure log: every failed obligation as it fails, classified (spec too strict / code violates / proof incomplete) | For the detection record (K6) |
| | [libp2p/port-audit.md](libp2p/port-audit.md) | The K1 port ledger (2026-10-05): discipline, transformations with the pre-port probe, the file disposition and the shims (faithful vs. signature-level), the seed counts and the seven let-chain edits, the compile status and verbatim share, the K5 fidelity plan | To look up what the port changed |
| | [libp2p/findings.md](libp2p/findings.md) | KAD-01 to KAD-13 with witnesses, their replay on the newest upstream, their weight, and what the current proof shows about how they were found | For outside readers and the bug evaluation |
| | [libp2p/first-cut.md](libp2p/first-cut.md) | Shuai's first proof on a corrected fork (2026-10-04): local contracts, the correction changelog, conditional composition, the fidelity gate | To look up what the first cut proved |
| | [libp2p/survey.md](libp2p/survey.md) | The selection survey (2026-10-04): measurements, criteria, candidate safety properties R1–R4 / L1–L3 / P1–P3, the bug history | For the case for choosing libp2p-kad |
| `mako/` | [mako/roadmap.md](mako/roadmap.md) | The Mako line (opened 2026-10-05): Mako's Raft core verified in place (`src/ports/mako/`, a separate crate) against the Raft spec of `d7e04ed7` plus S1; claims, artifacts, how to reproduce, next steps | Before working on the Mako case study |
| | [mako/findings.md](mako/findings.md) | All 19 defects found during the Mako work, protocol and implementation, each with how it was found: two flagged by the proof (a round end that commits after a step-down; entries without a value), the rest by reading, tools or review | For outside readers |
| | [mako/audit-surface.md](mako/audit-surface.md) | Generated (A16): every definition Mako's theorem depends on, by category, one row per item | The reviewer's entry point |
| | [mako/gate.md](mako/gate.md) | Generated (A16) from `core/src/surface/gate_schema.json`: the premise of each event (`coupled`, `coupled_checked`), feature premises with their rows | What the theorem covers |
| | [mako/views.md](mako/views.md) | Generated (A16) from `core/src/surface/view_schema.json`: the core as the spec's state, field by field | What `ginv`'s equation means |
| | [mako/host-contract.md](mako/host-contract.md) | What the certificate assumes of Mako's shell, transport and deployment: the message views, each event's premise, the known gaps | Before relying on the proof |
| `tikv/` | [tikv/roadmap.md](tikv/roadmap.md) | The TiKV transaction-layer line (opened 2026-10-20, branch `tikv-txn`): Percolator 2PC and its concurrency control, verbatim port, one claim T1+T2 (the verbatim decision core run by the verbatim latch layer, the latch queue proved to yield the framework's ownership tokens, the engine's write-effect event as the log's commit point); a thin end-to-end slice with three interleavings before any bulk port; T3 (async commit, the concurrency manager) a separate project; the spec reused from `work/tikv-2pc`; the audit surface built from the first commit; §9 the review that reshaped the draft | To see the plan and where a reviewer starts |
| | [tikv/coupling.md](tikv/coupling.md) | The spec side (projections, evidence, the supported actions and their guards), the Couple (the applied MVCC state as the store projection), the code of each command action by action with its outcome and certificate, the chain as segments, the frame table | How the port is coupled to the spec |
| | [tikv/gate.md](tikv/gate.md) | The gate rows G1–G12 / RL1–RL3 / C1–C4 / H1: what each certificate assumes of the requests, the store's state, the codec and the host, with how each is discharged; traced to the boundary study | What the theorem covers |
| | [tikv/host-contract.md](tikv/host-contract.md) | What the verified region takes from the host (the engine, the codec, the scheduler and the concurrency manager, the client and the TSO), grouped by component and pointed at the gate rows and the manifest | Before relying on the proof |
| | [tikv/port-audit.md](tikv/port-audit.md) | The port ledger: every edit to the seeded TiKV code (the T3 syntax ports, the T9 forwards and visibility changes, the trusted helpers), step by step, with verification counts | How verbatim the port is |
| | [tikv/audit-surface.md](tikv/audit-surface.md) | Generated: the visible closure of the final theorem (definitions, entry points and their premises, host-trait methods, the trusted manifest) | What a human must read |
| | [tikv/boundary-study.md](tikv/boundary-study.md) | The boundary study of TiKV's transaction layer: the two lock tables, `update_max_ts`, snapshot isolation, command preparation vs durable commit, region storage, the client's gates, the historical regressions | Where the gate rows come from |
| | [tikv/findings.md](tikv/findings.md) | Findings in TiKV's transaction layer: T-1, a live transaction commits below the GC safe point once its instance's etcd session lapses (row resurrection) — the unprovable premise P-GC1, the witness on v8.5.8 with the full trace (2026-10-27) | The findings record, as `raftrs/findings.md` |
| | [tikv/gc.md](tikv/gc.md) | GC: the survey (TiKV's `gc` action and compaction filter, the safe point's life in TiDB/client-go/PD), the premises P-GC1..4, where a bug can hide (§5), the spec and ghost-log steps GC-2/GC-3, the cluster experiment (§9) | The GC line's record |
| | [tikv/client-model.md](tikv/client-model.md) | The client side as spec functions (C-1): the min-start-ts reports, the safe point computation, the schema validator; `theorem_report_protects` (P-GC1 while the session holds) and `theorem_lapse_witness` | The client side's record |
| `case-studies/` | `case-studies/selection.md` | Case-study selection: the fixed criteria, how they are applied, every candidate with its evidence, the recommendation and the pilot plan (2026-09-30; merges rounds 3–4 and the independent survey) | Before choosing a case study |
| | `case-studies/slate.md` | The 2026-09-09 slate and the reasons behind it (history) | |
| | `case-studies/spec-sourcing.md` | Where the spec comes from: route A (prove it ourselves) vs route B (plug in the authors' model-checked TLA+) | |
| | `case-studies/survey-specula-rust.md`, `case-studies/survey/` (including `rust-raft-impls.md`: immature Rust Raft implementations, for bug hunting) | A system-by-system survey of the 12 Rust systems in the Specula table and of the candidates | For evidence |
| | [case-studies/survey/round7/README.md](case-studies/survey/round7/README.md) | Round 7 (2026-10-05): ~120 Rust distributed-system cores ranked by bug-finding potential (bug history, recent change, churn, notoriety) with fit scored separately; a combined shortlist, links to the current plan, cheapest checks, three witnesses | When looking for a case study with a bug story |

Counterparts in the code: the method layer is `src/protocol/Raft/ghost_log.rs` and
`ghost_log_compose.rs`; the spec is `src/protocol/Raft/raft.rs` (plus `raft_composite.rs` and
`raft_refinement.rs`); the safety proof is `src/protocol/Raft/refinement_proof/`; the port is
`src/ports/raftrs/` (coupling layer `coupling.rs`, bridge `compose_bridge.rs`, α view `alpha.rs`);
the witness tests are in `scripts/bench/raftrs/origbench/tests/`.

**Reading order** (for the structure of the whole proof): `method/design.md` §2–§3 →
`spec/raft-spec.md` §1 → `raftrs/coupling.md` §1–§4 → `raftrs/composition.md` → in the code,
`inv` in `coupling.rs` and `theorem_compose` in `ghost_log_compose.rs`.

## 6. The only phase numbering: the A line

All work on the raft-rs line is laid out in time order as a single A line. The old numbers (Phase 0,
A0.5, M1–M4, 0/0b/0b-0/0b-1) are no longer used; read the old labels in code comments using the key
below.

| ID | Content | Status | Recorded in |
|---|---|---|---|
| A0 | Three rounds of spec hardening: filling gaps against raft.tla, adding the actions raft-rs needs to close, truncation and old-term replication; rebuilding the safety proof | Done 2026-09-08 | `spec/raft-spec.md` §3–§4 |
| A1 | Port: raft-rs compiles inside the crate, with 98% kept verbatim | Done 2026-09-07 | `raftrs/port-audit.md` §1–§4 |
| A2 | Move into `verus!` and discharge the exec-level obligations (overflow, out-of-bounds, unwrap); refinement not proved | Done 2026-09-07 | `raftrs/port-audit.md` §5 |
| A3 | Instrumentation and coupling: the ghost log is embedded in the code, and all 17 actions close | Done 2026-09-08 | `raftrs/coupling.md` |
| A4 | Composition theorem: N per-node certificates + a causal schedule ⇒ distributed safety | Done 2026-09-08 | `raftrs/composition.md` |
| A5 | Panic-freedom (`abort` carries `requires false`) + witness tests for the sites the verifier flagged | Done 2026-09-22 | `raftrs/port-audit.md` §6, `raftrs/findings.md` |
| A6 | Runnable host (five processes over TCP) + diff-2 lint (CI) + final ledger + measured burden | Done 2026-09-23 | `raftrs/port-audit.md` §7, §10, §11 |
| A7 | Cheap extensions outside the gate: relaxing the rule for gated-out messages, pre-vote + priority, group commit, forwarding / transfer / check_quorum, batching | Done 2026-09-22 (`batch_append` stays outside the gate; `skip_bcast_commit` came inside on 2026-09-24, `raftrs/port-audit.md` §6.9) | Same as above; ledger in `raftrs/port-audit.md` §6.1–§6.5 |
| A8 | ReadIndex (Safe mode, the strong tier: the spec gains read actions and linearizable reads are proved as `ReadsLinearizable`; `read_only.rs` enters the verified region) | Done 2026-09-23 (lease read permanently out of scope) | Same as above; ledger in `raftrs/port-audit.md` §6.6, theorem in `spec/raft-spec.md` §4 |
| A9 | Membership change + learners (touches the foundations: the rank index space, c_bound) | A9-1 (single-node changes) done 2026-09-27: spec, composition and safety proof, three cuts into the port (static configuration, dynamic changes, a node's own removal); A9-2 (joint consensus) and learners to do | `spec/raft-spec.md` §7; ledger in `raftrs/port-audit.md` §6.7–§6.8, §6.13 |
| A10 | Snapshot / compaction (depends on A9) | Done 2026-09-28 (`request_snapshot` and asynchronous log fetching left outside) | Same as above |
| A11 | Crash and restart: the persistence boundary as certificates in the node's invariant, a verified restart constructor, restart read as `LStepAside` (no spec change) | Done 2026-09-28 (a leader's early send left outside) | `raftrs/port-audit.md` §6.17, `raftrs/coupling.md` B45–B47, `raftrs/composition.md` §6 |
| A12 | Apply-unpersisted (`max_apply_unpersisted_log_limit`): B44 lifted at a running leader; the restart from a store behind the applied index stays outside (B49) | Done 2026-09-28 | `raftrs/port-audit.md` §6.19, `raftrs/coupling.md` B48–B49, `raftrs/findings.md` (Finding 1 update) |
| A16 | The audit surface: what a human must read to trust the theorem, measured as the final theorem's visible closure (≈900 raft-rs lines + the spec), indexed, moved into one directory, and shrunk to ≈400 (views from a schema, the gate as a feature table, coupling slimming, a `trusted.txt` manifest) | Started 2026-10-17 (steps 1–4 and 6 done: the index and its budget, `src/ports/raftrs/surface/`, the trusted manifest, the gate and the two views from schemas with `gate.md` and `views.md`; 5 assessed, two reductions deferred; 7 subsumed by 1; own surface 940 → 665 + the two tables, 93 + 47 lines). Applied to Mako (`mako/roadmap.md` §7) and to the kad node port (`libp2p/roadmap.md` §12) the same day. 2026-10-18 (A17, after an outside review): the index unfolds the ports' own opaque predicates, roots the public entry points and the host-implemented traits, and compares definition sets; the honest own figures are raft-rs 1,071, kad 1,301, Timely 804, Mako 273; kad's nine inconsistent environment axioms replaced (`libp2p/roadmap.md` §12.1). A17b, the same day, after a second review: kad's tenth (`axiom_response` → the premise `response_premise`), the index resolves trait declarations to the instances' implementations and checks its two tables, raft-rs's `Ready` getters bound to the certified outbox, Mako's receiver's column proved (`recvs_from_input`), Timely's D6-1 `assume` in the manifest; figures raft-rs 1,090, kad 1,347, Timely 804, Mako 375 | `raftrs/roadmap.md` §3 A16; the indexes `raftrs/audit-surface.md`, `libp2p/audit-surface.md`, `timely/audit-surface.md` |

Key to code labels: `[A2 R1]` is the A2-era marker for "function body not yet verified"; `R2c` is the
third batch of A2 records (the ReadIndex entry precondition takes its name from it); `[A3]` and
`[A4 …]` mean A3 and A4; `[0b-0 …]` and `[0b-1 …]` mean A5. These labels stay in the code unchanged.

## 7. Other numbering schemes (each a separate system, no overlap)

| Scheme | Meaning | Source |
|---|---|---|
| B1–B49 | Trust boundary conditions: points where the code and the spec do not line up and that are handled by an assumption or by the choice of view. Grouped by origin in `raftrs/coupling.md` §5: raft-rs's own requirements, always true in a correct run, introduced by the proof's scope, where raft-rs aborts, not a constraint. Often cited: B1, the vote-rejection guard relaxed to `true`; B6, one entry per append (retired in A7-5); B7, trusted abort (withdrawn in A5); B12, wire messages carry the term; B20, modeled messages come from a configured voter; B22, the heartbeat commit stays in bounds; B23, the log is already persisted when an election is won; B24, a granting pre-vote response carries commit 0/0; B25, raft-rs #511 (a term-0 node rejecting a pre-vote); B26, commit-by-vote from a higher-term PreVote; B27, `group_id > 0` for `assign_commit_groups`; B28, a transfer message's term is not above this node's; B29, a forwarded TransferLeader reaches only the named leader; B30, `batch_append` stays outside the gate; B31, a read context is used once per term (caller precondition); B32, the read context is non-empty; B33, LeaseBased reads are out of scope; B34, the nodes a configuration proposal names belong to the initial configuration (caller contract); B35, a leader does not apply its own removal, and the last voter is not removed (host contract); B36, `MsgHup` at a node that applied its own removal is refused | `raftrs/coupling.md` §5 |
| T1–T9 | Categories of transformation allowed in the port (T3 equivalent rewrite, T4 monomorphization/Deref, T5 removing unsafe, T9 one-off rewrites) | `raftrs/port-audit.md` §2 |
| E1 | Emission rule: every component of every wire message of a **modeled type** in the queue has a matching Send in the ghost log whose content equals the view of the state at that time; messages of unmodeled types are zero-semantics messages and lie outside the certificate (A7-1); an append carrying k entries is k components (A7-5 BR1) | `raftrs/coupling.md` §2 |
| V1–V5 | View conventions: role-frozen votes_granted, leader-frozen match_index, next_index as a ghost shadow, (A8) the `ReadOnly` queue ↦ `pending_reads` with `served_ctxs` as a ghost shadow, (A9) the configuration as the ranks of its voters with `conf_index` as a ghost shadow | `raftrs/coupling.md` §1 |
| H1–H8 | Eight raft-rs behaviors uncovered by the third hardening round of A0 | `spec/raft-spec.md` §3 |
| BR1–BR3 | The three method-level rules for batching: bundle view, ghost decomposition, modify-is-resend (formerly R1–R3, renamed BR because the names clashed with the A2 record numbers) | `raftrs/roadmap.md` §3 |
| diff-1 / diff-2 | Port diff (original code → compilable version) / instrumentation diff (added lines only) | `raftrs/port-audit.md` |
| ③a / ③b / ③c | The three tiers of guarantee for the third clause of the interface contract: static analysis / runtime assertions / Verus proof. This project does only ③c; the first two tiers are the method's fallback paths to a weaker guarantee | `method/design.md` §4 |
| D0–D8 | The phases of the Timely line (spec and proof, port, exec obligations, coupling, composition, fidelity, capability discipline, nested scopes, evaluation); separate from the A line | `timely/roadmap.md` §1, §4 |
| G1–G8 | Boundary rows of the Timely port (G1 no zero-summary cycle, G2 FIFO transport, G3 `results_in` overflow, G4 timestamp trait laws, G5 the operator contract, G6–G7 scope, G8 scheduling); separate from B1–B49 | `timely/roadmap.md` §3.2 |
| T10–T14 | Transformation categories the Timely port adds to T1–T9 (`SmallVec`, columnar tables, the worklist heap, the `Rc<RefCell>` child interface, peekable iteration) | `timely/roadmap.md` §4 D1 |
| K0–K8 | The phases of the libp2p-kad line (abstract spec and proof, port of the unmodified code, exec obligations, coupling, composition, fidelity, the detection record, widening, evaluation); separate from the A and D lines | `libp2p/roadmap.md` §1, §7 |
| KG1–KG9 | Boundary rows of the libp2p-kad port (KG1 hash injectivity, KG2 the stream transport contract, KG3 the clock, KG4 application choices, KG5 other record stores, KG6 scheduling, KG7 the codec, KG8 resource limits, KG9 the timely-delivery premise); separate from B and G | `libp2p/roadmap.md` §5 |
| KAD-01–KAD-13 | Findings in rust-libp2p's Kademlia crate | `libp2p/findings.md` |

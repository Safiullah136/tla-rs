# What abstraction the ghost log is, compared with ghost-state refinement

Recorded 2026-10-08, from a discussion with the project lead. It complements [README.md](README.md)
(2026-09-29, in Chinese), which lists the existing evidence and the open theoretical questions; this note
places the log among known refinement techniques, compares it with the closest related work, and records
an engineering idea (a protocol-generic ghost-log library) that follows from the comparison. Nothing here
is a new proof. Claims about our artifacts point to the code; claims about the two papers point to their
sections. Both papers are in [`../paper/`](../paper/).

## 1. Summary

- The ghost log is a **history variable** in the sense of Abadi and Lamport: a proof-only record of the
  protocol-relevant effects of the execution. The abstract state is `replay(log)`, a function of the
  history, not of the current concrete state.
- On that history the proof does two things a per-step abstraction function cannot. It allows **open
  segments**, actions that are half done across calls, so code and spec only have to agree where segments
  close. And it **regroups and reorders** the recorded events, when they commute, into a serial sequence of
  spec actions: a Lipton-style reduction done on recorded events rather than on program text, and across
  function boundaries.
- The closest related work, Bílý, Matheja and Müller (2021) and Bílý, Pereira and Müller (2025), keeps the
  abstract model's variables as ghost state. Each annotated block must execute atomically and perform
  exactly one model transition (or stutter). They loosen how code organises state and concurrency; they
  keep the one-atomic-action-per-block rule. Our log loosens exactly that rule.
- In principle the two approaches are equally expressive: with unrestricted auxiliary ghost state
  (history, and prophecy where needed), a per-step simulation exists by the Abadi–Lamport completeness
  result. Under the papers' published discipline, however, two kinds of optimisation cannot be verified
  without changing the spec or the code (§4). The difference is where the complexity goes and what can be
  reused, not what is possible in the limit.
- Reuse is real at two levels today (one spec, several implementations; one mechanism, several
  optimisations) and not yet at the third (one framework, several protocols). §6 records how to get there.

## 2. The log as an abstraction

### 2.1 What is recorded

The Raft log ([`src/protocol/Raft/ghost_log.rs`](../../../src/protocol/Raft/ghost_log.rs)) is a sequence of
`Recv` / `Tick` (an action starts), `Set(field, value)` (one change of protocol state, with the concrete
new value), `Send` (a message the action sends) and `Close(label)` (the action ends; the label names the
spec action). Segments run from a start entry to its `Close`. Three properties make it an abstraction of
the execution rather than a trace of the code:

- **Effects, not structure.** Only protocol-relevant state changes and messages are recorded. Which
  function made them, in which data structure, and in how many calls does not appear.
- **Replay defines the abstract state.** Folding the `Set` entries gives `replay(log)`. The coupling
  invariant is a single, implementation-independent statement: replaying the log equals the view of the
  concrete state.
- **Legality is a property of closed segments.** `log_inv` asks that every closed segment satisfies the
  spec action its label names, between `replay` at its start and at its end, with its `Send`s as the
  action's messages. Open segments carry no obligation until they close.

### 2.2 The three obligations

1. **Faithful recording.** Every protocol-relevant effect appears in the log with its actual values, and
   nothing else does. This is enforced by the replay invariant, not trusted: an omitted or invented effect
   breaks `replay(log) == view(state)`. The residual risk is a view that leaves out protocol-relevant state.
2. **Legal actions.** Each closed segment, after regrouping, is a legal spec action. Only commuting events
   may change places.
3. **Distributed composition.** The nodes' logs combine into a legal execution of the distributed spec,
   keeping each node's action order and placing every receive after its send
   ([`ghost_log_compose.rs`](../../../src/protocol/Raft/ghost_log_compose.rs), `theorem_compose_safety`).

### 2.3 Relation to known techniques

| Technique | How the log relates |
|---|---|
| Refinement mappings and history variables (Abadi and Lamport) | The log is a history variable that makes a refinement mapping exist: `replay` is the mapping, defined on the history |
| Prophecy variables | Not used. Where the abstract action is only known later, the log defers the decision to the segment's `Close`, where it is known. This covers deferral, not every use of prophecy: an execution whose correct abstraction depends on information that is never recorded would still need one. README §3.3 states the same boundary |
| Lipton reduction (movers) | Applied to recorded events, after the fact, across calls; not to program statements inside one block. `deposit_settle` shows an explicit mover argument |
| Stuttering simulation | Steps that close no segment are stutters; one call that closes several segments maps to several abstract steps |
| IronFleet's host-step reduction | IronFleet reduces one host step to an atomic action under a receives-before-sends discipline. The log needs no such discipline, and segments may span host steps |

The new element is therefore not a new kind of auxiliary variable. It is the packaging of history plus
reduction into a fixed, implementation-independent interface between code and spec, with the
composition proved once on that interface.

## 3. The ghost-state approach: Bílý et al.

### 3.1 Flexible Refinement Proofs in Separation Logic (Bílý, Matheja, Müller; arXiv 2110.13559, 2021)

- **Model as ghost state.** Each variable of the abstract transition system is a ghost variable of the
  program, protected by a ghost lock (§2 of the paper).
- **`Next` blocks.** A block acquires the ghost lock, runs, releases it, and must perform one transition
  of the model or stutter between the state at acquire and the state at release. The body must be atomic;
  the paper enforces this syntactically: at most one atomic statement plus ghost code.
- **Flexible coupling.** The relation between concrete and abstract state is not prescribed. It can be a
  combination of lock invariants and local assertions; the running example uses an Owicki–Gries encoding
  for two threads printing even and odd numbers.
- **Evidence.** Trace inclusion is proved for a concurrent toy language; the examples are encoded in Viper.

### 3.2 A Refinement Methodology for Distributed Programs in Rust (Bílý, Pereira, Müller; OOPSLA 2025)

- **Transition blocks.** `next { ... }` blocks, as above: at the end of a block the model is unchanged or
  has taken exactly one transition (§2.4). Observable model variables (the network) change only through
  I/O calls with trusted specifications (§2.3).
- **Guards and locally inductive invariants.** Guards are affine resources (Rust ownership) that grant
  the right to perform certain actions. A locally inductive invariant (LII) relates the model to local
  concrete state; it holds at the start of a block because it held at the guard's `last_model` and no
  action the environment could take without the guard breaks it (§2.5–2.6). LIIs replace a global
  coupling invariant.
- **Atomicity by Lipton reduction** (§3.1). A block may contain at most one non-mover. The paper's own
  example: `recv; send` is a valid block, `recv; send; send` is not.
- **Evidence.** Implemented as a library for Prusti. The case studies are implementations written for the
  evaluation: a simplified Memcached (117–181 lines in three versions), a producer/consumer queue, Paxos
  (105 lines) and a lock-free hash set.

### 3.3 What they loosen and what they keep

| | Bílý et al. | Ghost log |
|---|---|---|
| Program structure, concurrency, data representation | Loosened (their main contribution) | Loosened through the view and the coupling |
| Where the coupling lives | Lock invariants, local assertions, LIIs per guard | One invariant: `replay(log) == view(state)` |
| Code-to-action correspondence | Kept: each block is atomic and performs exactly one transition | Loosened: a call may open or close several segments, and a segment may span calls |
| Order of effects | Discarded; only `last_model` per guard is kept in the code (the soundness proof keeps a trace in the metatheory) | Kept in the log; used for composition, persistence and outputs |
| Spec-side proof | Per application | Shared by every implementation of the same spec |
| Subjects | Implementations written for the paper | Existing production code, ported with syntax-only changes (raft-rs: 98% verbatim) |

## 4. The two cases their discipline does not cover

### 4.1 One atomic step performs several actions

Example: one raft-rs `MsgAppend` carries several entries, which the spec sends as several
`LSendAppendEntries` (the BR1 bundle view, `raftrs/coupling.md` §2.2); or one flush persists several
entries. A block may perform only one transition, so the model needs a batch action, which puts an
implementation choice into the spec.

**What it would take.** Allow a block to perform a finite sequence of transitions (`Next*` instead of
`Next`); the soundness proof appends several states instead of one. This is a small extension and needs
no prophecy: the abstract intermediate states are never visited by the code, but every abstract state
satisfies the invariants, so safety carries over. It is not part of the published methodology.

### 4.2 One action spreads over several atomic steps, with other actions in between

Example (the paper's group commit, `Reflex/Figure/group-commit.tex`): a flush persists `e1..e3`, request
`B` is answered from the stored entries, and only then are `e1..e3` acknowledged. In the spec, `A(e)`
persists and acknowledges in one step.

- Putting the flush and the acknowledgements in one block makes it non-atomic (several non-movers).
- Two blocks must each be a complete transition, so `A` would have to be split into "persist" and "ack"
  actions in the spec.
- Linearising `A` at the flush (the acknowledgement counts as sent and later sending it is a stutter) is
  safe, since a sent message may be delayed or lost, but it violates the rule that observable variables
  change only through I/O calls. Working around it means modelling the node's unsent buffer as part of
  the abstract network: an implementation detail in the model.
- Linearising `A` at the acknowledgement fails because `B`'s reply already depends on the persisted
  entries.

**What it would take.** A history variable recording what happened, plus a reduction argument across
blocks that moves the acknowledgements ahead of `B`. Their Lipton reduction works only inside one block,
on program statements. Built as a general, reusable mechanism, this is the ghost log. If the correct
linearisation depended on future events that are never recorded (an optimistic execution that is later
rolled back, for instance), a prophecy variable would be needed in either approach; SMT-based verifiers
such as Viper, Prusti and Verus offer no general user-level prophecy variables, to our knowledge.

Our repository has a formal instance of the limitation for a restricted direct mapping:
[`no_direct.rs`](../../../src/examples/deposit/no_direct.rs) proves that no reachable atomic-spec state
matches a concrete state that has sent an `Intent` but not yet a `Receipt` (README §2.5).

### 4.3 Position

The fair statement is not that the ghost-state approach cannot handle these cases. It is that handling
them requires history variables and cross-block reduction, or else implementation detail in the model,
and that the ghost log packages the former into one uniform mechanism. This is harder to refute than an
impossibility claim, and README §1 already asks for the same care.

## 5. What the log buys, concretely

1. **No optimisation-specific coupling.** In a ghost-state proof each optimisation (batching, deferred
   acknowledgement, pipelining) needs its own clauses describing half-finished actions, valid at every
   program point. With the log a half-finished action is an open segment, and the coupling invariant does
   not change.
2. **No choice of an atomic point in the code.** The decision of which action a set of effects
   constitutes, and where it sits in the serial order, is taken when the segment closes, with full
   information. As a consequence, proof obligations stay per action even where the code's structure does
   not match the spec's actions, so a failed proof still names the action, the condition that fails and
   the code site where the segment closes. The Mako negative controls (`docs/ghost-log/mako/review-2026-10-07.md`
   §1.2, on branch `work/mako-raft-log-refinement`) show each reverted fix failing there. This is not an
   advantage where code and actions line up: direct refinement and transition blocks then localise
   failures equally well, at the function or block that should have performed the action.
3. **Order and provenance for free.** Several proofs need the history, not just the current abstract
   state:
   - composition: every received message must come from a send at a definite spec state;
   - crash and restart: the persisted certificate is a prefix of the log (raft-rs A11);
   - outputs: every read answered is matched to the point where it was linearised (raft-rs A13).

   A ghost-state proof needs extra history variables for each of these.
4. **Reuse** of the spec-side proof (§6).

The costs: the instrumentation effort; the commutation obligations when events are reordered; the residual
risk of a view that omits protocol-relevant state; and, as for every safety method, no coverage of
liveness defects (a dropped message is always safe).

## 6. Reuse, and the protocol-generic library

### 6.1 Three levels

| Level | Status | Evidence |
|---|---|---|
| One spec, several implementations | Done | raft-rs and Mako share the Raft spec, `ghost_log.rs` and `theorem_compose_safety`; Mako's cluster theorem instantiates it without new composition proof. openraft forked the spec (`RaftOR/`), so it copies rather than reuses until the O9 subsumption is proved |
| One mechanism, several optimisations | Done | Batched sends, multi-action calls and deferred persistence in raft-rs use the same `replay`/open-segment invariant |
| One framework, several protocols | Not done | Each protocol has its own log: Raft (`protocol/Raft/ghost_log.rs`, 2,014 lines, plus composition 1,006), libp2p-kad (`ports/libp2p_kad/ghost_log.rs`, 220), TiKV 2PC (`ports/tikv/ghost_log.rs`, 269), Timely (`ports/timely/compose.rs`, 1,114). What is shared across protocols is the pattern, not code or proof |

### 6.2 The idea

Factor the protocol-independent part of the log into a library, prove it once, and have each protocol
instantiate it.

- **Core.** Entries, `replay`, segment boundaries, `log_inv`, `fully_closed`, and the standard lemmas
  (append an entry, close a segment, take a prefix), parameterised by the state, field, value, action
  label and message types. A protocol supplies the initial state, the effect of a field write, and the
  predicate "this segment is this action". In Verus this can be a trait with spec functions, or, with less
  risk, a record of `spec_fn` values passed to every lemma.
- **Composition.** "Node certificates compose into a legal global behaviour", generic in the protocol but
  specialised by network model. A single universal theorem is unlikely, because the network models
  differ: Raft and Kad use an unordered, lossy, duplicating message set; Timely's exchange is closer to
  ordered queues; TiKV 2PC has one store and serial commands and no messages. Two or three network
  variants are the realistic target.
- **Bridges, not rewrites.** raft-rs has over two thousand verified items. Rather than port it onto the
  library, prove that Raft's existing `log_inv` is the generic `log_inv` instantiated at Raft. Existing
  proofs stay untouched.

### 6.3 Feasibility, risks, effort

**Commonality.** The core is common to Raft, Kad and Timely: a log of writes, sends, receives and closes
that replays to a state, with every closed segment an action. TiKV 2PC is the degenerate one-node,
no-message case.

**Risks.**
- Generic code with higher-order spec functions may be harder for the SMT solver; `opaque` definitions and
  split lemmas are the known remedy from raft-rs.
- Raft's composition may rely on Raft-specific facts (for example how ranks index the nodes) that have to
  be separated out.
- Timely's exchange semantics may need its own composition variant.

**Effort** (a rough estimate, not a plan):

| Step | Estimate |
|---|---|
| Generic core and the Raft bridge | 1–2 weeks |
| Generic composition over an unordered network, instantiated for Raft and Kad | 2–3 weeks |
| Kad instantiation | about 1 week |
| Timely's queue variant | 1–2 weeks |
| TiKV instantiation (degenerate) | a few days |

**Order.** Core, then the Raft bridge, then Kad. Two protocols sharing one core and one composition
theorem are enough to claim cross-protocol reuse. A few-day prototype (core plus the Raft bridge) would
show early whether Verus handles the generic encoding.

The work needs fluency in Verus proofs and in the method; a junior collaborator could take an
instantiation once the core exists.

**Status.** An idea, not started.

## 7. Consequences for the paper

1. Answer the question "isn't this ghost state plus linearisation points?" directly:
   - concede that the two are equally expressive in the abstract;
   - name the discipline the closest work keeps: one atomic transition per block, and observables changed
     only by I/O;
   - show the group-commit example, which that discipline cannot verify without changing the spec.
2. Support the claim with data where possible. For example, count the half-finished-action clauses a
   ghost-state proof of raft-rs would need, against none with the log.
3. Lead with what the log buys that is not just expressiveness: one coupling invariant regardless of the
   optimisation, and a spec-side proof reused across implementations.
4. Claim cross-protocol reuse only after §6.2 is built. Until then, claim reuse across implementations of
   one spec, with raft-rs and Mako as the evidence.
5. Describe the theory honestly as known ingredients (history variables, reduction, stuttering simulation)
   assembled into a reusable interface that works on unmodified production code. Do not present it as a
   new kind of auxiliary variable.

## References

- Abadi, Lamport. The existence of refinement mappings. TCS 1991.
- Lipton. Reduction: a method of proving properties of parallel programs. CACM 1975.
- Bílý, Matheja, Müller. Flexible Refinement Proofs in Separation Logic. arXiv 2110.13559, 2021.
  [`../paper/Bily-Matheja-Muller-2021-Flexible-Refinement-Proofs-in-Separation-Logic.pdf`](../paper/Bily-Matheja-Muller-2021-Flexible-Refinement-Proofs-in-Separation-Logic.pdf)
- Bílý, Pereira, Müller. A Refinement Methodology for Distributed Programs in Rust. PACMPL 9 (OOPSLA2),
  2025, doi:10.1145/3763119.
  [`../paper/Bily-Pereira-Muller-2025-A-Refinement-Methodology-for-Distributed-Programs-in-Rust.pdf`](../paper/Bily-Pereira-Muller-2025-A-Refinement-Methodology-for-Distributed-Programs-in-Rust.pdf)
- Hawblitzel et al. IronFleet: proving practical distributed systems correct. SOSP 2015.

# What abstraction the ghost log is, compared with ghost-state refinement

Recorded 2026-10-08, from a discussion with the project lead. It complements [README.md](README.md)
(2026-09-29), which lists the existing evidence and the open theoretical questions; this note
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
- Interleaving must be supported, but as the introduction describes it, it has gaps: reordering is
  demonstrated only on toy examples, its observational guarantee is unstated, and it is unsound when a
  segment is observed and then never closes (a crash). §8 proposes a rule set, "a segment may read
  uncommitted state but may not expose it", modelled on conflict serializability and recoverability from
  database theory, with one soundness theorem to prove once.
- §9 records an outside critique of the motivation (2026-10-09). Mechanical consistency comes from Verus
  and refinement in general, not from the log; a uniform interface is a weak sell for one-off systems;
  "logs are hard to prove on" is unshown. What survives: unmodified code with an unchanged spec, a
  principled boundary for interleaving, and bugs found, each still needing evidence.
- §9.6 (2026-10-12): the introduction's group-commit example does not defeat direct refinement. A
  forward mapping with a ghost outbox proves it, and stays the same under out-of-order acks and deferred
  replies. The approaches separate only where an output depends on uncommitted data (O4′) or where the
  linearisation point is decided after the fact (O5). §6.4 represents deferred work as linear ghost
  tokens; §8.11 lists the deferral patterns by effect class, with a proposed retroactive-commit rule for
  O5.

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

### 6.4 Deferred work as tokens (2026-10-12)

**The problem.** When a segment commits early with sends in flight (§8.3), the code that later performs
the physical send must show that the send is owed. Written as a quantified invariant over the
implementation's pending structure, for example `forall i ∈ to_ack ⇒ Ack(i) ∈ log.in_flight`, the fact
is per system (it names `to_ack`), and it must be re-established at every push and every removal. It
cannot go into `log_wf`, which names no implementation structure. Yet every sound method needs it
somewhere, because it is why the code is correct: the code acknowledges only entries it has persisted
(§9.6).

**The design.** The library hands out a linear ghost token for what a segment still owes, and the
implementation keeps the token next to the work item.

```rust
tracked struct Pending  { seg: SegId, rest: Seq<Effect> }   // what an open segment still owes
tracked struct InFlight { msg: Msg }                        // a committed send not yet performed

proof fn open(tracked log: &mut Log, label: Label) -> (tracked p: Pending)
proof fn perform(tracked log: &mut Log, tracked p: &mut Pending, e: Effect)   // record e, drop it from rest
proof fn commit_early(tracked log: &mut Log, tracked p: Pending) -> (tracked t: Seq<InFlight>)
    requires only_sends(p.rest)                                               // R4
proof fn redeem(tracked log: &mut Log, tracked t: InFlight, m: Msg)
    requires t.msg == m                                                       // R5
proof fn close(tracked log: &mut Log, tracked p: Pending)
    requires p.rest.len() == 0
```

`log_wf` gains one generic clause: the outstanding tokens correspond one to one to the log's open
segments and in-flight sends. Tokens are minted only by `open` and `commit_early`, so holding one proves
that the work is owed. For group commit with out-of-order acknowledgements:

```rust
fn flush(&mut self) {
    // ... append the batch, sync ...
    for e in batch {
        let tracked t = commit_early(&mut self.log, seg_of(e));   // A(e) commits, Ack(e.index) in flight
        self.to_ack.push((e.index, Tracked(t)));
    }
}
fn ack_any(&mut self, k: usize) {
    let (i, Tracked(t)) = self.to_ack.swap_remove(k);
    self.net.send(Ack(i));
    proof { redeem(&mut self.log, t, Ack(i)); }
}
```

The semantic fact, that only persisted entries are acknowledged, is proved once, where the token is
minted. The rest is linear bookkeeping, with no quantified invariant over the queue. The same pattern
covers every kind of deferral: a deferred work item carries the token for what remains. §8.11 lists the
kinds and the rule each one needs.

**Costs and limits.**
- The element type of the implementation's queue changes, from `Vec<u64>` to
  `Vec<(u64, Tracked<InFlight>)>`, and so do the lines that push and pop. `Tracked` is zero-sized and
  erased, so neither the run-time behaviour nor the layout changes, but the source text does. Whether this
  is acceptable under the port discipline (ports change only Verus-rejected syntax) is still to decide.
  The alternative keeps a separate ghost map keyed by value, `tracked tokens: Map<u64, InFlight>`. It
  costs one bookkeeping equation per system, `tokens.dom() == to_ack@.to_set()`, which is not a semantic
  invariant.
- Tokens are not specific to the log. A direct refinement with a ghost outbox can split the outbox into
  the same tokens (§9.6). The design shrinks the system-side work in both approaches; it does not separate
  them.
- The idea is known in separation logic: TaDA's atomicity tokens, the atomic updates of Iris's
  logically atomic triples (whose linearisation point may come later), and VerusSync's tokenized state
  machines. Any novelty lies in the combination: tokens that cross calls and nodes, with crash rules per
  effect class (§8.11), in an SMT-based verifier, on unmodified code.

**Status.** A design, not started. It belongs in the generic core of §6.2.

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
6. Do not let the introduction rest on reordering alone. Under the rules of §8.3 the group-commit example
   needs no swap: the flush makes the entries durable, so each `A(e)` commits there with its
   acknowledgement in flight. Present the example together with its faulty variant (§8.5), which the
   rules reject, to show where the method draws the line. Back it with the real instances of §8.10:
   openraft's pipelined follower append and TiKV's write pipeline as positive cases, KAD-04 and Mako
   B17 as interleavings the method rejects. Until the rules are built, say that interleaving is
   supported in design, and that the case studies today either avoid it (raft-rs, Mako, smoltcp, Timely)
   or handle it by early commit or by assumption (openraft, TiKV).

## 8. Interleaving: gaps and a proposed rule set

Recorded the same day as the rest of this note and revised after further discussion. Sections 8.3–8.9
are designs, not proofs.

Interleaving must be supported: group commit, pipelining and multithreaded hosts such as TiKV interleave
the effects of several actions, even though raft-rs does not. The question is which interleavings
preserve the atomicity of spec actions, in the sense that matters for refinement: no observer, including
the node that recovers after a crash, can see a state that no serial order of atomic actions explains.

### 8.1 Where interleaving and reordering are used today

- **raft-rs and Mako do not interleave segments at all.** In the Raft log a segment is everything between
  two consecutive `Close` entries (`adjacent_boundaries` in `ghost_log.rs`), and at most one segment is
  open: the tail after the last `Close` (`last_boundary`). A segment may span helper calls, but no other
  action's events fall inside it. With a single-threaded node, and all visible boundaries (handler
  return, persistence at Ready) fully closed, atomicity holds by construction.
- **Batches are decomposed, not reordered.** A batched append unfolds into several segments that close
  in order (README §2.2).
- **Reordering exists only in the deposit examples** (`deposit_batch`, `deposit_settle`), each with its
  own lemma (README §2.3). `theorem_compose` composes the nodes' logs in log order.
- **The introduction's group-commit example** interleaves segments and reorders them: it goes beyond
  what the case studies do.

### 8.2 Gaps in the interleaving story as written in the introduction

1. **No general rule and no soundness theorem.** Each reordering is justified by a lemma about one
   example.
2. **The observational guarantee is unstated.** State invariants of the spec carry over, but
   order-sensitive properties may not. Linearizability's real-time precedence breaks if an output moves
   later, or earlier than its own invocation. README §4.2 asks for the observation semantics.
3. **A segment that is observed and then never closes.** The theory checks only closed segments. If an
   action writes durable `x`, then durable `z`, and the node crashes in between, the recovered state is
   torn, and no rule checks it. README §4.3 and §4.5 raise the same point.
4. **Equal replay is not enough for a swap.** The moved action's guard must hold at its new position,
   its outputs must not depend on what it jumps over, and nothing in between may have been observed
   (README §4.4).
5. **Composition.** Rearranged node logs must still compose into a global execution in which every
   receive follows its send and no causal cycle appears.
6. **Inherent limits.** Information that is never recorded needs a prophecy variable in any approach;
   faithful recording depends on a view that covers all protocol-relevant state.

### 8.3 The rule set: a segment may read uncommitted state, but may not expose it

**Visibility.** A segment's effects become visible only when they can outlive a crash or reach an
outside observer:
- it sends a message;
- it writes durable state.

Writing volatile state, and having that state read by another segment, are not visibility events.

**Committable.** An open segment is committable when its recorded writes, plus the messages it has not
yet sent, satisfy its spec action from its serial pre-state, and nothing else remains: no state change
and no durable write. A committable segment can close early, with the messages not yet sent recorded as
abstract sends in flight. This is sound for a spec with an asynchronous network, where a sent message may
be delayed arbitrarily or lost: a crash before the physical send reads as a lost message.

**Rules on the implementation side,** each discharged by Verus at a specific code site:

| Rule | Statement | Where checked |
|---|---|---|
| R1, faithful recording | `replay(log)` equals the view of the concrete state (exists today) | every function |
| R2, dependency | When a segment reads a field whose last writer is an open segment, record that it depends on that segment. Dependencies are transitive | reads of protocol state; ghost bookkeeping |
| R3, no exposure before commit | At every physical send and every durable write by a segment `S`, `S` and every segment it depends on, directly or transitively, are committable; they commit there, in an order consistent with the dependencies | sends and durable writes |
| R4, committability | As defined above: recorded writes plus pending sends satisfy the action; the remainder is only sends | where R3 commits a segment |
| R5, in-flight sends | A later physical send must match an in-flight abstract send of a committed segment | sends |
| R6, read validation | When `S` commits, every field it read still has, in the committed state, the value it read | where R3 commits a segment |

R6 rules out this case: `S` reads `x`, then `T` overwrites `x` and commits before `S`. In commit order `T`
precedes `S`, so `S` should have seen the new `x`, but it saw the old one. This is a read-write conflict;
optimistic concurrency control validates reads at commit for the same reason. In a single-threaded
implementation R6 holds almost trivially.

**On the protocol side:**
- the spec actions and `action_holds` (exist today);
- which state is durable, and a crash action in the spec that keeps durable state and drops volatile
  state; without it the faulty variant of §8.5 is not even wrong in the spec's semantics;
- optionally a commutation table (§8.6), which relaxes R6.

**Ghost state needed:** segment identifiers on log entries; for each field, the segment that last wrote
it; for each segment, its dependency set; the set and order of committed segments. Raft's fields already
form a finite enumeration (`LogField`).

### 8.4 The soundness theorem to prove once

For every log that satisfies R1–R6 and every cut point (the end of an execution, or a crash), there is
a sequence of spec actions, namely the committed segments in commit order, such that:

1. every action in it is legal;
2. at a crash point, the durable part of its replay equals the actual durable store; at the end of an
   execution, its replay equals the view of the concrete state;
3. every message physically sent so far is an output of one of its actions; messages still in flight may
   be counted as lost;
4. segments that did not overlap in real time keep their real-time order;
5. composed across nodes, every receive follows its matching send.

**Proof sketch.** Induction over the log, maintaining:
- the committed sequence is legal;
- open segments have written only volatile state and exposed nothing;
- the dependency relation is closed.

At a crash, open segments are dropped with the volatile state they wrote. The theorem belongs to the
protocol-generic library of §6.2: it is proved once and reused by every protocol and implementation.

**What it gives.** For every prefix, the abstract history is the committed segments, and a segment never
leaves the committed set. Each prefix's history therefore extends the previous one, which is the
compatibility of witnesses across prefixes that README §4.3 asks for. It closes gaps 1, 3 and 5 and, with
item 4, part of gap 2.

### 8.5 Group commit and its faulty variant

The spec action `A(e)` persists `e` and acknowledges it; `B`'s reply depends on the stored entries.

| Version | At the check points | Result |
|---|---|---|
| The introduction's version: flush `e1`–`e3`, `B` reads the durable entries and replies, then the acknowledgements | At the flush (a durable write) each `A(e_i)` has only its acknowledgement left: committable, so it commits with the acknowledgement in flight. At `B`'s reply, its dependencies are committed | Accepted |
| `B` reads the entries from the in-memory buffer and replies only after the flush | `B`'s read records a dependency on the open `A(e_i)`. At the flush they become committable and commit. At `B`'s reply they are committed | Accepted |
| Faulty: `B` reads the in-memory buffer and replies at once, and the flush comes later | At `B`'s reply, R3 requires `A(e_i)` to be committable, but `A(e_i)` still has its durable write to do | Rejected at `B`'s send |

The faulty version is correct in a run without crashes. If the node crashes after `B`'s reply and before
the flush, `B`'s client has seen `e1` and `e1` is lost. Because `A` persists atomically in the spec, no
serial order explains this; it is the database anomaly of releasing uncommitted data. The rules that only
check closed segments accept it, because in crash-free runs every segment eventually closes and moving
`A` before `B` replays consistently. R3 rejects it at `B`'s send.

With the expected Verus report:

```
precondition not satisfied  --> the line where B sends its reply
  committed(A(e1))                  ✘
    durable_store contains e1       ✘   (A still has its durable write to do)
```

The same rule also catches a torn durable update. If `A` writes durable `x` and later durable `z`, its first
durable write is a visibility event at which `A` is not committable. The two writes must be one atomic
write, or the spec must allow the intermediate state.

The example is worth showing in the paper: it shows where the method draws the line, accepting the
correct versions and rejecting a nearly identical faulty one.

### 8.6 Semantic commutation as an extension of R6

R6 compares values, as syntactic read and write sets would. It can be relaxed for conflicting segments
that commute semantically. A segment `S2` may be ordered before `S1` when:

- **C1, spec-level commutation.** From any state where `S1` then `S2` is legal, `S2` then `S1` is legal
  too, with the same final state and the same messages. C1 is proved once per pair of action labels, may
  be conditional (for instance, two appends commute when they write different indices), and is reused by
  every implementation of the spec. Bernstein's conditions are a sufficient case.
- **C2, no causal dependence.** `S2` does not depend on `S1` through a message, directly or through other
  nodes.
- **C3, real-time overlap.** `S2` started before `S1` committed. Segments that ran one after the other keep
  their order.

This replaces the earlier free-standing swap rule. The serial order is the commit order, and C1–C3 say
when a conflict between committed segments may be resolved by commuting them.

**Where commutation still matters.** Take an action that writes `x` and then `z`, with code "write `x`;
handle `B`; write `z`", where `B` reads only `x` and sends a reply. At `B`'s send, R3 needs `A`
committable, but `A` still has to write `z`, so `A` is not committable and `B` cannot expose its reply
yet. If `B` can wait, nothing more is needed. If the code really sends `B`'s reply before `z`, the proof
needs `A`'s pending write to `z` to commute with `B`. That is C1 applied to the remainder of an open
segment, which is a further extension and is not designed here.

### 8.7 Correspondence with database theory

| Database notion | Here |
|---|---|
| Transaction | Segment (one spec action instance) |
| Conflict serializability | R6, with the commit order as the serial order |
| Semantic or commutativity-based serializability | §8.6 |
| Recoverability; early lock release, which may read uncommitted data but must hold results until the dependency commits | R2 and R3: may read uncommitted state, may not expose it |
| Avoiding cascading aborts (no reads of uncommitted data at all) | Stricter than R2–R3; it would reject the second version of §8.5 |
| Durability and crash consistency | R3 on durable writes, with the spec's crash action |

This is the theoretical point to make: a mature correctness standard from concurrency control, applied to
the ghost records of protocol actions, gives refinement proofs a general and checkable account of
interleaving. That is harder to dismiss as "another kind of ghost state".

### 8.8 Boundaries

- The rules are local proof obligations at code sites, discharged by Verus; they are not checks that run
  without proof. Showing that a segment is committable still needs protocol reasoning.
- Liveness is not covered.
- Prophecy cases remain out of scope, except the retroactive commit proposed in §8.11, which covers a
  linearisation point decided after the fact from recorded history.
- The spec must distinguish volatile from durable state and model crashes.
- Ghost bookkeeping costs: last writer per field, dependency sets, the committed set and its order.

### 8.9 Plan and effort

Status: designs, not started. A rough estimate:

| Step | Estimate |
|---|---|
| R1–R6 on the deposit examples, with the three versions of §8.5 as tests (two pass, one fails at `B`'s send) | about 1–2 weeks |
| The soundness theorem of §8.4 on the generic core of §6.2 | 2–3 weeks |
| C1–C3 commutation tables, once the core exists | 1–2 weeks |
| A real interleaving case study; TiKV's multithreaded host is the natural candidate | not estimated |

Open question: whether any current case study needs commutation (§8.6). Search raft-rs, openraft,
libp2p-kad and Timely for it before deciding how the paper presents reordering.

### 8.10 Survey: interleaving in our case studies

A read-only survey on 2026-10-08 of the original code behind all seven case studies, made by four parallel
reviews and summarised here. The definition used: in the original code, the effects that the spec
attributes to one atomic action are spread over more than one atomic step (separate calls, threads, async
tasks, I/O completions, later rounds), and another action's effects or reads happen in between, so two
segments would have to be open at once. Not counted:
- one action spanning nested helper calls in one uninterrupted call chain;
- one call performing several actions in sequence (decomposition);
- effects the spec does not model.

Paths below are in the upstream sources pinned by each line, unless marked as port. The line numbers
come from the reviews and were not all re-checked.

**Result.** Real interleaving exists, and all three outcomes of the rule set occur in real code:
- a segment committed early with its sends in flight, accepted;
- a pending change that commutes with what runs in between, accepted;
- one that does not commute, rejected, and the rejection is a real bug.

#### Per case study

| Case study | Real interleaving in verified scope? | How it is handled today |
|---|---|---|
| raft-rs | No. One node runs one entry point at a time; reads, conf changes and async fetch are separate spec actions or a stutter followed by an atomic redo. Persistence lag spans several steps, but followers send nothing until the Ready is persisted | The `durable`/`pending` certificate chain (A11) is in effect "commit early with sends in flight" |
| Mako (verified core) | No. Every spec action closes inside one `step` under the node lock; the election and heartbeat phases map to separate actions | Covered |
| smoltcp | No. Every entry point runs to completion on `&mut self`. Deferred effects (queued data sent by a later `dispatch`, the delayed ACK, the queued FIN, the window update) are separate spec actions in the redo branch's spec (`Write`, `DataIn`, `Close`, then a wide `Emit`) | Not needed |
| Timely (progress core) | No. Views absorb every buffer (`local_pointstamp` is `temp`; `final_pointstamp` and the tracker's pending batches are folded into `prop`), so each action closes at the call that buffers it | Covered |
| **openraft** | **Yes.** A follower's AppendEntries is one action spread over three steps: the Engine handler changes the log, storage flushes asynchronously (`raft_core.rs:2397` submits, `:2067` completes), and the reply goes out in a later loop pass (`:1291`). In between, the same node runs a pipelined second append, whose prev check reads the unflushed entries, and a commit step that reads the unflushed accepted id. Snapshot install has the same shape | The segment closes at the handler and the reply is recorded there; durability is a ghost claim backed only by restart contract K row 41, which a follower crash between append and flush violates (probably benign, since no reply has left) |
| **TiKV 2PC** | **Yes.** A write command runs as an asynchronous pipeline: latch, async snapshot, `process_write`, Raft propose, apply, callback and latch release (`txn/scheduler.rs`, `raftstore` apply). Between the snapshot read and the apply, commands on other keys and regions commit, and lock-free reads take snapshots of the same keys | Avoided by the unproved assumption that whole commands run in a serial order (`certificate::linked`); latch exclusion and snapshot consistency are host obligations |
| **libp2p-kad** | **Yes.** The periodic jobs (`jobs.rs:198–245` for records, `:301–322` for providers) read the store into a snapshot at one poll and act polls later, while `record_received`, `put_record`, `remove_record` and `stop_providing` write the same store in between | The obligation fails: this is KAD-04 (cases A, B, D), found by the verifier (failure-log #32–#34) and witnessed upstream |

#### Real interleaving outside the current scope

- **raft-rs leader early send** (`raw_node.rs:553–555`, `is_persisted_msg == false`; gate row B45). The leader
  sends entries it has not yet persisted, while followers' acknowledgements and commit advance proceed.
  TiKV uses it. Bringing it in needs genuine commutation of a pending durable append past other nodes'
  actions, and a spec crash step that loses the leader's unpersisted suffix.
- **TiKV async-apply prewrite** (gated: classic path only). The reply leaves at Raft commit, before the
  write is applied. Its soundness rests on the concurrency manager's in-memory lock and `max_ts`.
- **Mako's original speculative persistence** (`server.h` speculative voting, asynchronous follower
  persistence). Votes and appends are acknowledged in memory and persisted by a detached thread. The
  verified branch removed persistence (Mako B6).
- **Timely input handle** (`dataflow/operators/core/input.rs:445,457`). Data is pushed between `worker.step()`
  calls, and the next step may receive another worker's report about that data before the input operator
  is scheduled. The review argues, from reading the code only, that the composition hypothesis then admits
  no linearisation. **Unconfirmed**: run a check before relying on it.

#### Interleavings that are bugs

| Instance | Shape | Status |
|---|---|---|
| **libp2p-kad KAD-04** (jobs) | A guard read from a snapshot, the effect applied polls later after other writes to the same store; case D republishes a record that was replaced or removed after the snapshot | Found by the verifier, witnessed upstream 5/5 |
| **Mako B17** (heartbeat round end, `server.cc:1707–1730` on `mako-dev`) | The guard "still leader" is read before taking the lock, and the commit is taken after; a step-down and a new leader's append can run in between | Flagged by the proof; witness test `core/tests/b17_round_end.rs`; negative control in `negative.py` |
| **Mako B5** (heartbeat phase 1, `server.cc:1385`/`:1398` on `mako-dev`) | Term and commit index read under one lock, the append built under a second; a step-down can run in between | Fixed in the verified branch (F3); negative control in `negative.py` |
| **openraft F-O1** (replication stream, `replication/stream_state.rs:66–98`) | One send's reads straddle a step-down, an election and a commit, so the request can carry term-t entries with a term-t+2 commit | Candidate, not witnessed |
| **openraft F-O3** (read acknowledgement, `inflight_append_queue.rs:81`) | An acknowledgement credited to a later pipelined send, so a read may be answered without a fresh quorum | Candidate, not witnessed |

These are time-of-check-to-time-of-use races, or stale-snapshot actions. The rule set rejects them because
the pending effect does not commute with what ran in between (R6 and §8.6). The method should refuse them,
not support them.

#### The three outcomes, with real examples

| Outcome | Rule | Examples |
|---|---|---|
| Remainder is only sends: commit early | R3–R5 | openraft follower append (in scope, needs it); raft-rs certificate chain and libp2p-kad pending requests (already work this way) |
| Pending state change commutes with what ran in between | §8.6 | TiKV write pipeline (disjoint keys, pure reads, key-local Prewrite guards; cheap commutation); raft-rs leader early send (out of scope) |
| It does not commute | R6 fails | KAD-04, Mako B17 and B5, openraft F-O1 and F-O3 (candidates) |

#### Examples for the paper

- **Positive, early commit: openraft's pipelined follower AppendEntries.** Correct code, in scope; other
  actions on the same node demonstrably read the pending effects; it needs exactly "reply and durability in
  flight", and making that explicit also repairs the restart contract.
- **Positive, commutation: TiKV's write pipeline.** A secondary Prewrite still between its snapshot and its
  apply, while a `Get` of the same key reads an older snapshot and CheckTxnStatus aborts the primary on
  another region. Both commute past the open Prewrite. This replaces the serial-order assumption.
- **Negative: KAD-04, case D.** The verifier found it, and it was witnessed upstream. It shows directly that
  an interleaving which does not commute is a bug, and here it exposes stale data to peers.
- **Negative: Mako B17.** A guard checked before the lock and an effect taken after it: the classic race,
  flagged by the proof and confirmed by a negative control.

Together these show the method drawing the line in real code: it admits the interleavings that are
correct and rejects the ones that are not. They are more convincing than the constructed group-commit
variant of §8.5, which can stay as the introductory illustration.

#### Follow-ups

1. **openraft:** repair restart contract K row 41 for a follower crash between append and flush, using
   early commit with durability in flight.
2. **TiKV 2PC:** replace the serial-order assumption with the commutation rule (§8.6), starting with
   disjoint keys and pure reads.
3. **Timely T5:** confirm or refute the input-handle gap with a run that checks the composition's
   linearisation clause.
4. **raft-rs B45:** keep as the motivating out-of-scope case for commutation of a pending durable change.

### 8.11 Deferral patterns, by effect class (2026-10-12)

The tokens of §6.4 give every deferral the same representation: the deferred work item carries a token
for what its segment still owes. What differs between deferrals is when a segment with a deferred
remainder may commit or expose anything, and why that is sound. Each row below is a
protocol-independent rule, proved once, but the rows do not collapse into a single rule.

| What is deferred | Example | The token owes | When the segment may commit or expose | Why it is sound |
|---|---|---|---|---|
| A send | group commit's acknowledgements (O1), out-of-order acknowledgements (O2), deferred replies (O4); §9.6 | the message | as soon as the remainder is only sends: commit early (R3–R5) | the network is asynchronous: a late send reads as a slow delivery, and a crash before it as a loss |
| A volatile state write | "write `x`; handle `B`; write `z`" (§8.6) | the write | the segment stays open; readers record a dependency (R2) and expose nothing before it is committable (R3) | no one reads `z` in between, or the remainder commutes with what ran (R6, C1) |
| A durable write | group commit before the flush | the write | nothing that depends on it is exposed before the write is done | the crash cut point (R3; the faulty variant of §8.5) |
| Handling a received message | receives batched and handled later | the handling action | the message affects no output before it is handled | a receive changes no protocol state until it is handled |
| A record of an effect already made | kad's table maintenance, done by the application's walks outside any entry point and logged by the next entry point that touches the table (`catch_up`, 2026-10-16: contract-framework §8.1 "deferred catch-up") | the segment itself | before the next entry point reads the table through the log | what is proved: the difference between the live and the logged table is a sequence of legal maintenance steps (`live_ok`), so `catch_up` can log it; what is not proved, and would make this a general rule: that the caught-up segment commutes with every segment logged in between |
| The linearisation point | speculative read with retry (O5, §9.6) | the read and its snapshot | decided at the send: the segment is placed back at its read (R7, below) | the retained history; not covered by R1–R6 |

**R7, retroactive commit (proposed, not proved).** R6 validates a segment's reads at its commit point.
A reply computed from a read of `len = 3`, and sent after `A(e4)` has committed, is therefore rejected.
A direct refinement cannot accept it without prophecy either: at the read it must decide whether this
read is the one that will be sent (§9.6). The log keeps the history, so the decision can wait until the
send. The candidate rule: a segment `S` with no visibility event before its final send may commit at the
position of its last read, provided

- `S`'s reads are valid at that position (R6, checked there), and
- no segment committed after that position reads a field that `S` writes.

**Soundness sketch.** Moving `S` earlier leaves the pre-state of every later segment unchanged on the
fields that segment reads. `S`'s output was not observed before its send. For linearisability, the new
position must also lie inside `S`'s invocation interval; it does, because `S` was invoked before its
read.

This is the rule that would make the log strictly more convenient than direct refinement. The paper can
rely on it only after it is proved and a real instance is found, for example a lease read or an
optimistic read-validate-retry path.

## 9. A critique of the motivation (2026-10-09), and an assessment

Feedback relayed by the project lead on 2026-10-09: partly the lead's own view, partly an evaluation by
someone outside the project. The lead also has a different idea for how the code is linked to the TLA
spec, not recorded here yet. This section records the critique as stated, then assesses it point by
point. The assessment is ours, not a settled position.

### 9.1 The critique

1. **Linking code to a TLA spec is surely possible, so it is not the question.** Layered refinement, as in
   IronFleet, can always get back to the spec. The question is why one should do it at all, and what the
   concrete benefit of refining to a TLA spec is.
2. **"Distributed protocols are hard to prove directly on a log" is not shown.** This is Shuai's stated
   motivation, but the critic does not see why it should hold, and expects proof sizes to be about the
   same. To make the point, one needs a case where describing or proving the system with a log is awkward
   or impossible, and with a TLA spec it is easy.
3. **A uniform interface is a weak sell.** For a large target system such as TiKV nobody needs
   uniformity: each system is verified once, on its own terms.
4. **TLA is natural for distributed-systems people,** who usually write a TLA spec first, but the proof
   advantage over a log is not stated.
5. **The motivation is fragile for reviewers who do verification but not distributed systems.** One or
   two of five reviewers will be such people. If everything can be refined back anyway, why not use TLA
   directly? The paper needs a very intuitive example of the benefit.
6. **The real difficulty of relating a system to a TLA spec is that there is no mechanical way to show
   the two agree.** Specula (Tianyin Xu's group) in effect relies on an LLM, plus finite trace
   validation, to judge consistency. Shuai's motivation is to find a mechanical method. But if a
   system's code is accepted by Verus, a mechanical check that it matches a TLA model certainly exists:
   generate the refinement proof from a template. **On this point the log adds nothing.** (This is the
   outside evaluation.)
7. The critic reads our own position as "everything should be proved directly on the log".

### 9.2 Assessment, point by point

**Point 6, mechanical consistency: largely right, with one conflation.**
- **Right.** What makes the check mechanical is Verus checking a refinement proof, not the log.
  Mechanical consistency must not be presented as a contribution of the log. Any Verus-accepted code with
  any refinement proof has it.
- **The conflation.** "Mechanically checkable" is not "mechanically generated by a template". A template
  works when code and model correspond structurally, one function per action, which is the tla-rs
  transpiler's setting and direct refinement. For existing optimised code the hard part is not the check
  but the proof itself: which code effects constitute which action, the abstraction function or
  intermediate layer, and the inductive invariants. Templates do not produce these.
- **Consequence.** The log's claim, if any, is about making that proof easier to write and to maintain for
  code that does not mirror the model. It is not about making it mechanical. Since our proofs are largely
  written by LLM agents, that claim could be measured: same code, same spec, an agent writing a direct or
  layered refinement against one writing a ghost-log refinement.

**Points 1 and 5, why refine to a TLA spec at all: the benefit must be argued, and it can be.** The
benefit of the abstract model is separation. Protocol reasoning, the global and inductive part, happens
over a small abstract state. Implementation detail, the local part, is absorbed per node by the coupling.

An intuitive instance for verification reviewers, from raft-rs:
- In the spec a node's log is a plain sequence of entries, and Raft's Log Matching is an invariant over
  pairs of sequences.
- In raft-rs a node's log is a `RaftLog` made of:
  - unstable entries with an offset and an optional pending snapshot;
  - a store that has compacted a prefix away;
  - separate committed, persisted and applied indices.
- Proving Log Matching directly on the code means stating it over pairs of these structures, for every
  pair of nodes, and handling compaction, snapshots and the unstable/stable split in a global inductive
  invariant.
- With refinement, the mapping from `RaftLog` to a sequence is a local, per-node fact, proved once. The
  global invariant stays over sequences.

This is the classical modularity argument. It is not specific to TLA; any abstract state machine would
do. It is not specific to the log either; any refinement method gives it.

What we lack is evidence. One way to supply it: list the Raft safety lemmas that would have to be restated
over raft-rs structures, and measure the coupling that absorbs those structures today.

**Point 2, "hard to prove on a log": agree, not shown, and probably not true as stated.** A proof
"directly on the log" still needs a state to state inductive invariants on, and that state is
`replay(log)`. In other words, it is the abstract spec's state. So proving the protocol on the log
collapses into proving it on the abstract state machine, the TLA-style model. In our design the log is
the link between code and spec, not an alternative to the spec. If Shuai's argument is that trace-based
specifications are harder to reason about than state-machine specifications, that is a different and
plausible claim: inductive state invariants are the standard tool, and history invariants are clumsier.
But it is not demonstrated here, and the critic expects equal proof size. A small controlled comparison
would settle it: one protocol property, proved once over a state-machine spec and once over a trace
spec.

**Point 3, uniform interface: agree for one-off systems.** For a single large target such as TiKV,
uniformity across protocols is no argument. Reuse is persuasive in two situations only:
- **one spec with several implementations,** as raft-rs, Mako and openraft share the Raft spec;
- **code that keeps changing,** where the protocol proof should not move when the implementation does.

For TiKV the stronger arguments are the second one, and bugs found in unmodified code (Finding 9).

**Point 4, TLA is natural: agree.** The specification side is not where the contribution lies. The
spec's readability, its model-checkability, and the fact that teams often already have one are reasons
to link code to a TLA-style spec. They are not reasons for the log.

**Point 7, our position: a correction.** This note does not argue that everything should be proved on
the log. It argues the opposite: protocol safety is proved once on the abstract spec (§2.2, obligation
3; §6), and the log only carries the code-to-spec link. The misreading suggests the paper must state the
three layers (code, log, spec) and what is proved at each much more plainly.

### 9.3 What the motivation can rest on

The critique removes three supports:
- mechanical consistency belongs to Verus plus refinement in general;
- a uniform interface is weak for one-off systems;
- "logs are hard to prove on" is unshown.

Supports that survive, each needing evidence:

1. **Unmodified, optimised code, and an unchanged abstract spec.**
   - The claim: code whose structure does not mirror the spec can be related to it without rewriting
     the code and without adding implementation detail to the spec.
   - The honest comparison is with layered refinement, which also succeeds. The log is a fixed
     intermediate layer whose upper link is proved once.
   - Evidence to collect: per case study, the intermediate layers and layer-to-layer proofs a layered
     approach would need, against the local obligations the log needs. A comparison of agent effort would
     also fit (§9.2).
2. **Interleaving with a principled boundary** (§8).
   - The claim: the rule set admits the interleavings that are correct and rejects those that are not.
   - The evidence already exists: openraft's pipelined follower append and TiKV's write pipeline are
     admitted; KAD-04 and Mako B17 are rejected, and both are real bugs (§8.10).
   - This is concrete, intuitive and relevant to verification reviewers, but it depends on building and
     proving the rule set.
3. **Bugs found in unmodified production code.** raft-rs Finding 9, KAD-04, Mako B17. The verifier's
   failures land on specific actions and conditions.
4. **Protocol proof stable under code change.** A testable claim, but no measurement exists yet: replay a
   real code change (an upstream commit) and measure which proofs move.

### 9.4 Cases to look for

- **Where a direct or template refinement fails and the log succeeds.** raft-rs is the candidate:
  - an action spanning `step → become_follower → reset`;
  - one `MsgAppend` carrying several entries;
  - persistence lag absorbed by certificates.

  Show the template's failure concretely (which functions have no action), and what a layered approach
  would have to add.
- **Where protocol reasoning on implementation state is painful and the abstract state is easy:** Log
  Matching over `RaftLog`, as in §9.2.
- **Whether trace-style reasoning is harder than state-machine reasoning:** a small controlled
  comparison, if Shuai's argument is to be kept at all.

### 9.5 Open

- The lead's different idea for the refinement step, to be recorded when stated.
- Whether to keep "logs are hard to prove on" in any form; the current assessment is to drop it unless
  the comparison in §9.4 supports it.
- Whether the introduction keeps Figure 2 as a warm-up and adds O4′ and O5 (§9.6), or switches to a
  different example.
- The framing developed from this discussion is to retain execution evidence through a common history
  interface for flexible implementations. The [contract framework](contract-framework.md) develops the
  proof interfaces, and the [verification guide](../verification-guide.md) explains how to use them.

### 9.6 The introduction's group-commit example against direct refinement (2026-10-12)

The lead asked whether the group-commit example of the introduction (`Reflex/Figure/group-commit.tex`)
can be proved simply by direct refinement. It can.

**The forward mapping.** The weak sentence in the introduction is "Mapping $c_1$ forward to $s_1$, $s_2$
or $s_3$ claims acknowledgments that were never sent." In the spec, `sent` is the set of messages in the
network, not the set delivered, and a message in `sent` may be delayed indefinitely. So α can count an
acknowledgement as sent from the flush on:

```
α(c) = (entries: the durable entries,  sent: net.sent ∪ P(c),  reqs: c.reqs)
```

Here `P(c)` is the set of acknowledgements committed but not yet sent. The flush maps to
`A(e1) A(e2) A(e3)`, `B` maps to `B`, and each acknowledgement maps to a stutter. A crash before an
acknowledgement reads as a lost message. The log moves `Ack_i` ahead of `B` on the same ground,
asynchrony, so the example does not separate the two approaches. §4.2 already noted this linearisation as
a workaround outside the discipline of Bílý et al.; for direct refinement it is a standard move.

**Three optimisations: three α, or one.** Stack optimisations on the example, and let `B` consume its
request, so that each request gets exactly one reply.

| Optimisation | Implementation | `P(c)` computed from implementation state | Invariant |
|---|---|---|---|
| O1, group commit, in-order acknowledgements | counter `acked` | `{Ack(i) : acked < i ≤ len(entries)}` | `∀ i ≤ acked. Ack(i) ∈ net.sent` |
| O2, out-of-order acknowledgements | completion queue `to_ack`, drained by `swap_remove` | `{Ack(i) : i ∈ to_ack}` | `∀ i ≤ len(entries). i ∈ to_ack ∨ Ack(i) ∈ net.sent` |
| O4, deferred replies | `b_read` queues `(r.id, answer)` in `replies`; `b_send` sends later | O2's set ∪ `{Reply(id, a) : (id, a) ∈ replies}` | as for O2 |

Computed from implementation state, α and its invariant change with every data structure. A ghost outbox,
however, makes α uniform: `sent = net.sent ∪ outbox`, where the flush and `b_read` add to the outbox and
the physical sends move messages out of it. What remains per system is one coupling invariant per pending
structure, such as `∀ i ∈ to_ack. Ack(i) ∈ outbox`.

The log needs the same invariant, with `log.in_flight` in place of `outbox`. R5 requires the physical
send in `ack_any` to match an in-flight send, and only the implementation knows that the index taken from
`to_ack` came from a flush. The invariant states why the code is correct, namely that it acknowledges only
persisted entries, so every sound method must state it somewhere. It is not part of `log_wf`, which names
no implementation structure. §6.4 turns it into generic bookkeeping with tokens, in either approach.

**Conclusion for O1, O2 and O4.** Here the log is isomorphic to direct refinement with a ghost outbox.
Presenting the three as "a new α trick per optimisation" would be refuted by a single remark.

**Where the two separate.**
- **O4′, a reply that depends on volatile data** (§8.5, second version). `B` reads the in-memory buffer,
  the flush follows, and then the reply goes out. At `b_read`, α's entries are still the durable prefix,
  so `B` cannot happen there; it has to happen at the flush, after the `A`s it depends on. Direct
  refinement needs a dependency-aware clause, for example
  `sent ⊇ {Reply(id, a) : (id, a, dep) ∈ replies, dep ≤ len(entries)}` and
  `reqs ⊇ {r : (r, _, dep) ∈ replies, dep > len(entries)}`. The clause grows when dependencies chain
  through other uncommitted readers. The log handles the case with R2 and R3, unchanged.
- **O5, a speculative read with retry.** `B` reads `len = 3`; the second batch commits and is
  acknowledged. Then one of two things happens:
  - the queued reply is sent, and `B` belongs before `A(e4)`; or
  - an internal event invalidates the read, `B` re-reads `len = 6`, and `B` belongs after `A(e6)`.

  Direct refinement must decide at the read. With one reply per request, either choice fails in one of
  the two cases, so it needs prophecy or a backward simulation, which Verus does not offer as a general
  user-level feature. The log can decide at the send, with R7 (§8.11), which is proposed and not proved.

**Consequences for the introduction** (not yet applied to `Reflex/`).
- Do not say that direct refinement is stuck on Figure 2. Either keep Figure 2 as the warm-up that
  introduces commit-early and add O4′ and O5 as the cases that separate the methods, or replace the
  example.
- O5 needs a real counterpart before the argument can rest on it. Lease-read and optimistic
  read-validate-retry paths in the case studies are where to look.
- Figure 3's `ack` requires only `log_wf`, which is not enough to prove `close_seg`: the verifier does not
  know that `e.index` names an open segment. It needs a precondition (`requires self.log.seg_open(e.index)`),
  a node invariant, or the token of §6.4.

**Evidence to collect.** Implement O1, O4′ and O5 both ways in `src/examples/deposit`, and count the
definitions and proof lines that change with each optimisation. O5 should fail on the direct side.

## References

- Abadi, Lamport. The existence of refinement mappings. TCS 1991.
- Lipton. Reduction: a method of proving properties of parallel programs. CACM 1975.
- Bílý, Matheja, Müller. Flexible Refinement Proofs in Separation Logic. arXiv 2110.13559, 2021.
  [`../paper/Bily-Matheja-Muller-2021-Flexible-Refinement-Proofs-in-Separation-Logic.pdf`](../paper/Bily-Matheja-Muller-2021-Flexible-Refinement-Proofs-in-Separation-Logic.pdf)
- Bílý, Pereira, Müller. A Refinement Methodology for Distributed Programs in Rust. PACMPL 9 (OOPSLA2),
  2025, doi:10.1145/3763119.
  [`../paper/Bily-Pereira-Muller-2025-A-Refinement-Methodology-for-Distributed-Programs-in-Rust.pdf`](../paper/Bily-Pereira-Muller-2025-A-Refinement-Methodology-for-Distributed-Programs-in-Rust.pdf)
- Hawblitzel et al. IronFleet: proving practical distributed systems correct. SOSP 2015.
- Herlihy, Wing. Linearizability: a correctness condition for concurrent objects. TOPLAS 1990.
- Mazurkiewicz. Trace theory. Advances in Petri Nets 1986, LNCS 255, 1987.
- Bernstein. Analysis of programs for parallel processing. IEEE Trans. Electronic Computers, 1966.
- Bernstein, Hadzilacos, Goodman. Concurrency Control and Recovery in Database Systems. Addison-Wesley, 1987.
- Johnson et al. Aether: a scalable approach to logging. VLDB 2010 (flush pipelining and early lock release).
- Lynch, Vaandrager. Forward and backward simulations, part I: untimed systems. Information and
  Computation 121(2), 1995.

The following entries, added for §6.4, are cited from memory; check them before citing in the paper.

- da Rocha Pinto, Dinsdale-Young, Gardner. TaDA: a logic for time and data abstraction. ECOOP 2014
  (atomicity tokens).
- Jacobs, Piessens. Expressive modular fine-grained concurrency specification. POPL 2011 (logically
  atomic specifications); Jung et al. Iris: monoids and invariants as an orthogonal basis for concurrent
  reasoning. POPL 2015 (logically atomic triples in Iris).
- Hance, Howell, Padon, Parno. Sharding the state machine: automated modular reasoning for complex
  concurrent systems. OSDI 2023 (tokenized state machines, the basis of VerusSync).

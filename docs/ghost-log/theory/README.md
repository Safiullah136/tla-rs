# Ghost-log refinement: established results and research directions

Recorded on 2026-09-29. This note captures a discussion of the method's positioning and theoretical
contributions as a starting point for further work. It adds no soundness proof and makes no claim of
priority over the literature. “Established” means that the repository contains a relevant definition,
proof, or instance; Verus was not rerun for this note. “Candidate” denotes a direction that still needs
precise definitions and proofs, not a guarantee already delivered by the implementation.

The later note on [rule-based refactoring and potential benefits](rule-based-refactoring.md)
(2026-10-09) examines templates across the case studies, developer and review interfaces, and controlled
experiments for evaluating the value of the log approach.

The [proof framework design](contract-framework.md) (2026-10-13) starts from faithful coupling to the
whole log and a valid spec execution for its closed prefix. It defines coupling, exchange, action/stutter
segment, and closure contracts, illustrates their composition with batching, snapshots, and recovery,
and treats completion of open prefixes as an optional extension. It is a target design for proof
refactoring. For a practical route through the current code and interfaces, see the
[verification guide](../verification-guide.md).

[Human review bottlenecks in LLM-driven testing and bug discovery](llm-testing-human-review-evidence.md)
(2026-10-23) collects primary evidence from companies, vulnerability platforms, and open-source
maintainers. Each item identifies the original wording, source, date, and scope, providing evidence for
the motivation behind human auditability.

## 1. Positioning: connecting real implementations to independent abstract specs

The method aims to accommodate differences in function structure, execution granularity, and optimization
strategy between code and spec. It does not remove the semantic difficulty of protocol refinement, and
its purpose extends beyond reducing proof code. The intent is to preserve:

- The implementation's existing call structure and optimizations.
- An abstract protocol spec that does not acquire details solely to simulate one implementation.
- A checkable connection from implementation state and observable effects to that spec.

Preserving the implementation is subject to the porting boundary. raft-rs still has to fit the subset
that Verus can handle; the transformations and fidelity evidence are documented in the
[port audit](../raftrs/port-audit.md).

Batching is a typical example. The spec processes one operation at a time:

```text
Spec:           s0 --op1--> s1 --op2--> s2
Implementation: c0 --------batch--------> c2
```

A discipline that requires one implementation call to match one spec action may have no match for this
batch. Adding a batch action to the spec is one option, but brings the implementation strategy into the
spec. Another is to construct `s1` in the proof and explain one concrete update through several abstract
actions. The implementation need never pass through `s1` itself.

A ghost log can therefore carry an **abstract execution witness**, in addition to recording actual
events. The execution and its proof need not have the same structure.

Failure of a one-call/one-step mapping does not imply that refinement is impossible in general.
Finite multistep matching, auxiliary state, or other proof logics may establish the relation. The project
should explain how it systematically constructs, maintains, and composes these witnesses, rather than
claiming that other refinement methods cannot do so.

## 2. Established contributions and evidence

### 2.1 Open segments separate function boundaries from action boundaries

The log's `Recv / Tick / Set / Send / Close` records delimit actions. `replay` reconstructs abstract
state, and `coupled` relates it to the implementation's state view. `inv_mid` permits an open segment;
the handler-boundary `inv` additionally requires `fully_closed`. A helper may perform part of an action
and leave its caller to finish and close it.

The preconditions of `close_seg` include `action_holds`, compatibility between the label and trigger
message, and correct send destinations. Close is a point at which proof obligations must be discharged;
a label alone does not certify the behavior.

Evidence: the [Raft log layer](../../../src/protocol/Raft/ghost_log.rs),
[raft-rs coupling](../../../src/ports/raftrs/coupling.rs),
[simple Raft implementation](../../../src/implementation/Raft/ghost_log_exp.rs), and
[deposit example](../../../src/examples/deposit/).

The contribution is a locally maintainable proof state for unfinished actions spanning functions.
In raft-rs, however, `inv_mid` primarily supports internal call chains. It does not establish that the
same rule already handles arbitrary open actions across host calls or arbitrary environmental
interleavings.

### 2.2 Batch decomposition constructs abstract states the code never visits

raft-rs's `ghost_accept_append` expands the receive group for one batched append into several
`FollowerAppendEntries` segments. `append_state` supplies intermediate states, and the final result is
coupled to the actual log and commit index. `lemma_append_decomposition` and `lemma_append_groups`
establish the decomposition and the validity of each segment.

Messages also need a correspondence. One physical `MsgAppend` can represent several abstract messages;
intermediate abstract responses need not have physically transmitted copies, while the final physical
response corresponds to its abstract Send. This relies on behavior allowed by the current network
model. An arbitrary spec need not permit omitted intermediate outputs.

Evidence: the [BR1/BR2 account](../raftrs/coupling.md) and
[coupling implementation](../../../src/ports/raftrs/coupling.rs).

This shows that batching need not always become a new spec action: a batch of runtime-determined size
can have a finite abstract execution as its explanation. The established result covers this append
decomposition, not batches that change transaction visibility, error behavior, or crash semantics.
This path also needs no mover reordering and should be distinguished from serialization of interleaved
execution.

### 2.3 Grouping and serialization recover abstract actions from interleaved records

- [deposit_batch](../../../src/examples/deposit_batch/log.rs) uses commutative structure and
  `lemma_replay_factors` to establish a serialization of the grouped records.
- [deposit_settle](../../../src/examples/deposit_settle/log.rs) has noncommuting `Add` and `Settle`
  operations. Explicit mover swaps and `lemma_serialize_suffix` preserve the data order of nonmovers
  while constructing a serial execution.

These examples show that the method can go beyond mapping contiguous segments directly to actions.
Their mover arguments depend on their state, message representation, and observation semantics; they
do not justify arbitrary reordering of messages on a real network. At the time of this note, these
examples and the Raft log layer did not form one generic framework.

### 2.4 Causal message composition and persistence certificates

`theorem_compose` constructs a distributed spec behavior from node certificates, a valid schedule, and
`causal`. `theorem_compose_safety` connects that behavior to the spec's safety invariant. On the
implementation side, E1 / `wire_ok` relates modeled physical messages to abstract Sends.

A11's `durable / pending` certificate chain records Ready persistence boundaries. Restart continues
from the durable certificate with a segment corresponding to `LStepAside`; the host contract constrains
send order. This distinguishes an effect recorded in the log from one that remains available as evidence
after a crash.

Evidence: the [composition theorem](../../../src/protocol/Raft/ghost_log_compose.rs),
[node-certificate bridge](../../../src/ports/raftrs/compose_bridge.rs),
[persistence certificates](../../../src/ports/raftrs/certs.rs), and
[composition documentation](../raftrs/composition.md).

The witness can thus support distributed safety and span restart under explicit persistence and host
assumptions. This is not a generic crash-consistency theory. Leader early sends, for example, remained
outside the gate in this account, and Storage and host contracts remained premises of the result. See
the [usage boundaries](../raftrs/coupling.md).

### 2.5 An impossibility example for a restricted direct mapping

[no_direct.rs](../../../src/examples/deposit/no_direct.rs) proves that, under its atomic spec, no
reachable abstract state preserving the exact send history can represent the concrete intermediate
state that has sent Intent but not yet Receipt.
[direct_deferred.rs](../../../src/examples/deposit/direct_deferred.rs) shows that a different abstraction
is available when only private state is involved.

This formally identifies a limit of a particular discipline for mapping states at function returns.
It is not an impossibility result for all definitions of refinement. Nor does preservation of an open
log's invariant establish that the intermediate point satisfies the atomic spec under the same exact
observation semantics. Clarifying that distinction is part of the work below.

## 3. Distinctions that matter to the theoretical claim

### 3.1 Log validity and faithful recording are separate obligations

`log_inv` requires the segments of the closed prefix to refine their actions. `theorem_log_refines`
composes these local facts into a valid spec behavior. This is not circular: the implementation must
establish and inductively preserve the theorem's premises. But the theorem does not itself show that
every actual execution can be faithfully recorded in such a log.

The implementations supply that evidence through coupling, closure obligations, message rules, and
other invariants. A potential theoretical contribution is to extract reusable witness-construction
rules from these proofs, rather than merely restating induction over a log.

### 3.2 Independence from an implementation differs from independence from a protocol

The Raft method layer is independent of the particular raft-rs implementation, but `LogField`,
`ActionLabel`, and `action_holds` still depend on Raft. There is evidence of reuse across Raft
implementations. In this research snapshot, a protocol-independent rule system remained a direction
to explore.

### 3.3 Choosing a label late is not necessarily prophecy

Providing an action witness at Close, once the relevant facts are known, differs from choosing an
abstract history using information that can only come from the future. A claim to support prophecy
needs precise semantics and an example that actually requires it. The snapshot prefix is currently
connected through ghost message payloads and causal composition; it should not be described as an
implemented prophecy variable.

## 4. Central question: how may a witness be constructed without rewriting observations?

### 4.1 Matching endpoints is not enough

Consider code that reports durability before performing the writes:

```text
Concrete: reply success → write a, b
Abstract: write a → write b → reply success
```

The two executions can end with the same data, but a crash after the reply and before the writes
distinguishes them. Moving the reply to the end in ghost code does not establish a refinement claim
that promises durability.

The principle to make precise is that internal execution may be decomposed, grouped, or reordered,
while the witness preserves the observable facts and ordering constraints required by the chosen spec.
What counts as observable must be explicitly defined.

### 4.2 Define observation semantics first

Possible observations include client calls and returns, messages and their causal relations, durable
effects, and recovery state. Different interfaces may use different correspondence relations: exact
ordered traces, network traces admitting loss or duplication, or decompositions of message bundles.
A weak observation projection must not silently yield a much weaker guarantee than the reader expects.

In particular, answer these questions:

1. Which internal fields or events may be hidden, and why does hiding them preserve the target safety property?
2. When may one concrete message represent zero or several abstract messages?
3. Which orders must be preserved: real-time call order, message causality, or writes before acknowledgments?
4. What contracts do the nodes, Storage, and host provide?

### 4.3 Open segments and arbitrary execution prefixes

A segment becoming a valid action when closed does not imply that every visible prefix before closure
has an atomic-spec explanation. The lone Intent in deposit is an existing concrete example.

The target semantics must be chosen and stated. Options include:

- Comparing states only at designated boundaries, while restricting environmental observations between them.
- Treating an abstract action's output sequence as an observable trace with explicitly defined prefixes.
- Using a history semantics with pending operations and rules for completing them.

These choices are not equivalent. The observation definition cannot be changed opportunistically to
avoid a counterexample. If every concrete prefix must have an abstract explanation, the witnesses for
different prefixes also need a compatibility condition: previously fixed observable history cannot be
rewritten each time. Extension, legal reordering, or another relation might provide that compatibility;
the precise form remained to be designed.

### 4.4 Candidate rules for constructing witnesses

| Rule | Local obligations | Existing evidence and remaining work |
|---|---|---|
| Open / extend / close a segment | Maintain coupling and validity of closed segments; establish the action at Close; explain observations while open | Raft and deposit instances exist; observation boundaries need a common treatment |
| Decompose a batch | Construct valid intermediate states, couple the final state, and relate outputs and errors | raft-rs append provides an instance; extract protocol-independent conditions |
| Reorder movers | Preserve relevant state and observations, guards, and required causal order | deposit_settle provides an instance; state-dependent movers need further study |
| Aggregate / duplicate / hide messages | Define a message abstraction compatible with receivers and the network model | E1 and BR1/BR2 provide evidence; a common interface remains to be developed |
| Truncate at crash / splice at restart | Give durable evidence for effects that must survive, and relate recovery state to the certificate | A11 provides an instance, not yet a generic rule |

These are candidate rules, not a claim that the existing code already implements one common interface.
Preserving the final replay under exchange is particularly insufficient: guards, intermediate
observations, and actions available to the environment also matter.

### 4.5 Shape of a candidate unifying theorem, not yet proved

Let C be a concrete transition system, A an independent abstract spec, and G the ghost witness state.
Define state coupling, observation correspondence, permitted witness transformations, and conditions
on boundaries and pending actions. The intended result would have roughly this form:

> Starting from a valid initial state, suppose concrete and environment steps satisfy their contracts,
> and witness transformations preserve their local obligations. Then a valid abstract execution can be
> constructed at the agreed boundaries, with states and observations corresponding to the concrete
> execution. Prefixes between boundaries have an explicit pending-operation interpretation, and crash
> points follow the crash rules.

This outlines a research goal. Defining its premise simply as the existence of a matching abstract
execution would not provide a construction method. The theoretical work lies in identifying locally
checkable conditions and proving that they suffice for the global result.

A further claim about every finite prefix or an infinite execution needs prefix compatibility or a
suitable existence argument. Correctness of every eventual Close does not imply that an action will
close; that requires progress assumptions and does not establish liveness on its own.

## 5. Suggested research sequence and acceptance criteria

These are candidate research steps, not a commitment to implement every direction.

1. **Start with observations.** Use batch append and lone Intent to distinguish state boundaries, event
   prefixes, pending actions, and crash observations. Do not try to unify every mechanism immediately.
2. **Extract a minimal rule set.** Formalize open segments and finite batch decomposition first, then prove
   a protocol-independent composition result. The rules should instantiate to existing code rather than
   require a replacement implementation that avoids its difficulties.
3. **Add negative examples.** Include acknowledgment before persistence, exchange that breaks a guard,
   and a read that exposes an inconsistent open state. Identify which premise rejects each case and
   check that the rules are not too weak.
4. **Add movers and crashes.** Investigate whether they can share an observation interface. If different
   theorem families are needed, separate them explicitly instead of forcing an overly broad theorem.
5. **Test reuse across protocols.** Use a new protocol to check independence from Raft, and assess
   maintenance costs as additional engineering evidence.
6. **Check the theoretical sources.** Compare each element with existing refinement, history/prophecy,
   reduction, and trace methods. [related-work](../method/related-work.md) explicitly notes that parts
   were written from memory; it cannot support a claim that no one has done the work before.

A useful result should identify which implementation changes preserve an abstract spec, which proof
obligations they require, and which changes alter external semantics enough to require modifying the
spec or the implementation. Clear limits matter as much as constructive theorems.

## 6. Contribution statements supported by the evidence

**A positioning supported by the artifacts described here:**

> Ghost-log refinement connects real implementations to independent atomic specs through open
> segments, abstract action decomposition, and instantiated serialization proofs. The implementation
> maintains state and message correspondence, and the log proof composes valid actions. In the Raft
> case, node certificates connect this reasoning to distributed safety and crash/restart under explicit
> contracts.

**A direction worth pursuing, but not an established result of this note:**

> A set of rules for constructing abstract execution witnesses while preserving observable behavior.
> The rules accommodate differences in function boundaries, execution granularity, and order, with
> local obligations ensuring that those differences can be soundly composed and explained.

The theoretical contribution depends on the precision, compositionality, and soundness of these rules,
not on the length of a log theorem. It need not establish that other methods are incapable of the task:
systematic applicability conditions, witness constructions, and guarantees are valuable in their own right.

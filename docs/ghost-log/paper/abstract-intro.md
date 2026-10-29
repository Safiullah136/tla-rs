# REFLEX: abstract and introduction

<!--
Version notes: the earlier text is the Fourth cut, before restructuring; the current text is the
Idea draft, written around the revised flow. Editorial notes and the earlier wording are grouped by
topic in comments below the current draft. The earlier text is preserved in full; its Question,
Insight, and Idea passages correspond to the current insight paragraph.
Only the current draft appears in the preview. In commented-out diagrams, the final > in ASCII arrows
is written as &gt; to avoid closing the HTML comment. When extracting the earlier text, restore
--&gt; to two hyphens followed by a greater-than sign.

Earlier version note:
Fourth cut, 2026-10-02. Follows the flow of `story.md`: background → motivation → question → insight
→ idea → method → impact. Written to be read by other researchers for feedback; not yet a submission.
-->

Idea draft, 2026-10-02. Organized around impl freedom, abstract specs, and
verified execution witnesses.

## Abstract

Refinement is a powerful way to verify a distributed system: prove the desired properties of an abstract, TLA-style spec, then show that every behavior of the impl has a legal counterpart in it.
Direct refinement proofs rely on one impl call corresponding to one spec action.
Production systems break this correspondence for performance, packing several actions into one call or spreading one action over several (batching, pipelining, deferred effects).
This makes refinement hard to establish, or even breaks it.
The challenge is to keep the spec abstract enough to verify and the impl flexible enough to optimize, and still connect the two.

We present REFLEX, which bridges this gap with a ghost log. The key insight is that an impl's execution and its correctness witness need not share the same structure. The ghost log is this witness: a proof-only record of the impl's protocol-relevant effects, such as state changes and messages, with the code's shape erased. The record can be rearranged into a serial sequence of spec actions; we call each action's portion of the log a segment. REFLEX establishes three machine-checked guarantees over the log: (1) the log faithfully reflects the code; (2) every segment is a legal spec action; and (3) the nodes' logs agree on every message, so together they form a legal execution of the distributed spec. The impl and the spec are thus formally connected without sharing a structure. The log is ghost state, erased at compile time, and adds no runtime overhead.

In practice, REFLEX supports both verifying existing optimized systems and developing high-performance systems from specs. We instantiate it in Verus for Rust and apply it to raft-rs, the consensus library of TiKV.
REFLEX proves that raft-rs refines an abstract Raft spec and inherits its safety properties.

## Introduction

In distributed systems development, we usually start with a TLA spec and implement the system according to it.
These two layers have different requirements.
The spec should be small and abstract, making the protocol's correctness understandable and amenable to proof.
The impl, meanwhile, must deliver high performance through optimizations that the spec usually does not describe.

Refinement connects the two layers by showing that all impl behaviors have legal counterparts in the spec. In a refinement-guarded workflow, such as those used in IronFleet and AutoMan, a distributed protocol spec is itself proved to refine a single logical state machine—the
service abstraction presented to users. A code-level refinement proof then connects the
impl to that protocol, forming a refinement chain (Figure 1a).
This workflow separates the argument that the protocol provides the right service from the argument that the code implements the protocol correctly.

[Figure 1: (a) the conventional refinement chain; (b) REFLEX inserts the ghost log between the spec and the impl. TikZ source: `Reflex/Figure/refinement-chain.tex`]



In this workflow, impls are developed to mirror the spec's structure: each spec action has a top-level impl function that carries it out. This alignment makes refinement straightforward. An abstraction function α maps each impl state to a spec state. It then suffices to prove, for each top-level function, that its pre- and post-states under α, together with its outputs, satisfy the corresponding action.

In production systems, however, code and spec actions rarely line up neatly.
A single call may perform several actions, while one action may be spread over several calls, each performing only part of it.
Moreover, optimizations such as batching further break the correspondence.
Consider Figure 2. In the spec, one action, A(e), persists an entry e and acknowledges it. The impl uses group commit to save I/Os: it persists three entries in one flush and then acknowledges them one by one. Before the first acknowledgment, another action B runs, whose reply depends on the log's contents.

[Figure 2: an optimized impl that defeats direct refinement. TikZ source: `Reflex/Figure/group-commit.tex`]

After the flush, three actions are each half done: the entries are persisted, but no acknowledgment has been sent. The spec has no such state, since A persists and acknowledges in one step, and no choice of α can hide it. Mapping c1 back to s0, as if nothing had been persisted, makes the next step illegal: at s0 the log is empty, so the spec would answer B differently. Mapping c1 forward to s1, s2 or s3 claims acknowledgments that were never sent. Direct refinement is stuck.
<!-- A proof matching one impl function call to one spec action therefore has nothing to say about the flush or about any single acknowledgment.  -->
One response is to enrich the spec with impl details; another is to
constrain the impl to follow the spec's structure. Both compromise the
separation between a protocol model designed for verification and code designed for performance.
Then there is a question: Can the proof absorb these structural differences instead?

Our insight is that **an execution and its correctness witness need not have the same structure**. The witness is the sequence of spec actions that explains the execution.
We present REFLEX, which makes this witness explicit as a ghost log maintained alongside the code (Figure 3).
The log records the impl's protocol state changes and messages, so replaying it reconstructs the abstract state.
Its events are grouped into segments, one per spec action, regardless of function boundaries: a segment may stay open across calls, and one call may open several segments.
In the example, the flush opens three segments, one per entry. B runs as a segment of its own, and each acknowledgment closes the segment of its entry.
Grouping the events by segment, with the acknowledgments moved ahead of B, yields three A actions followed by B (Figure 4).
Their replay passes through the intermediate states s1 and s2, which the impl never visits.

[Figure 3: the example of Figure 2: the spec actions A and B in TLA+, and the Verus impl with REFLEX's ghost instrumentation; the ghost lines produce the log of Figure 4. Source: `Reflex/Figure/instrumentation.tex`]

[Figure 4: the ghost log of Figure 2's execution, rearranged into four segments with the acknowledgments moved past B, replays to the serial spec execution. TikZ source: `Reflex/Figure/ghost-log.tex`]

The log connects the spec and the impl through three machine-checked proof obligations (Figure 1b).
First, **faithful recording**: every protocol-relevant state change, message send, and message receive
must appear in the log with its actual values. The log must neither omit an effect that occurred
nor record one that did not.
Second, **legal actions**: each completed segment must obey a spec action's constraints. Events may be regrouped or reordered, so the segments together describe a valid spec execution.
Third, **distributed composition**: the nodes' logs must combine into a legal execution of the distributed spec, keeping each node's order of actions and placing every receive after its matching send.
Together, these obligations ensure that the impl inherits the spec's safety guarantees.

The new chain in Figure 1b splits the proof work in two. The log ← impl step absorbs everything that depends on the impl, such as its data structures, batching, and call structure. There, the first two obligations together make the log well formed. REFLEX states them as an invariant that every function of the impl must preserve (`log_wf` in Figure 3). The spec ← log step is independent of the impl. The spec keeps its abstract actions, and the proofs that a well-formed log refines the spec and that the nodes' logs compose are done once and shared by different impls. And since the log is ghost state, erased at compile time, none of this costs anything at run time.

Practical impact: REFLEX brings refinement-based verification to two kinds of systems that could benefit. Existing systems can be verified as they are: a developer writes an abstract spec for the protocol and connects the optimized code to it, without changing the code's logic. New systems can be developed from a spec: start with a straightforward impl of the spec, then optimize freely, proving each optimization against the same spec.

In both cases the result is a proof that settles correctness once and for all. Afterwards, the correctness of the system rests on a trusted base small enough to read and audit, usually tens of lines of code; everything else is checked by the verifier for every execution. Testing-based assurance is different: developers are flooded with bug reports, increasingly generated by LLM-driven tools, and must triage and reproduce each one. Even then, there is no guarantee that the last report has been seen. We instantiate REFLEX in Verus and apply it to raft-rs, connecting the production consensus core of TiKV to an abstract Raft spec. More case studies are underway.

## Earlier versions of the introduction (kept in comments, for reference)

<!--
Comparison: Introduction / Requirements and background

Editorial notes:
Open with the system requirements, then explain the refinement workflow, rather than leading with
tool background. Retain the abstraction layer emphasized in the discussion. Replace "one node" with
"a single logical state machine": the service presented to users, not one replica in a cluster.
Define refinement through corresponding behaviors rather than through the legality of reachable
states alone. Move the brief qualification about liveness to the method paragraph.

Earlier text:
**Background.** Refinement is a powerful tool for proving distributed systems correct. The developer
writes a spec in the style of TLA+: an abstract state machine with a few atomic actions, each
a guard and a state update. Because the spec is simple and abstract, it is friendly to
verification: safety and liveness are proved on it, by model checking or by proof. The impl
is then shown to refine the spec, so that every state it can reach is a legal state of the
spec, and the properties proved above carry down to the code. The full chain is

```
    abstraction (one node)  ←  spec (distributed)  ←  impl
```

with a proof at each arrow.
-->

<!-- We instead want the proof to absorb this difference, so that the
spec and its correctness argument can be reused as the impl evolves. -->

<!--
Comparison: Introduction / The question, insight, and ghost log

Editorial notes:
Bring Question, Insight, and Idea together around one point: an execution and its correctness witness
can have different structures. The earlier text stresses that a faithful record can be split at any
point; the revision emphasizes constructing intermediate states and proving that the overall effects
agree. This is the distinction raised in the earlier discussion: one concrete batch write has no three
separate write instants. Splitting its record alone does not produce three steps; the proof must
construct a three-step abstract witness. Explain open segments through a helper and its caller.
Leave the details of swapping to the technical sections.

Earlier text:
**Question.** Can we extend the refinement chain with a layer in between: concrete enough to reflect
faithfully what the impl does, yet free of the impl details that are irrelevant
to the protocol, so that it can be proved to refine the spec?

**Insight.** Such a layer must not be another model written by hand; that only adds a second
spec to keep consistent with the code. It should be a *witness that the impl
produces as it runs*, a record of what the code did to the protocol state and to the network. If the
record is kept faithful to the real state and the real messages, which a verifier can enforce, then it
is a trustworthy stand-in for the impl. And a record has a property no abstraction function
has: it can be cut anywhere. The boundaries of the spec's actions can be drawn on the record
wherever they fall, regardless of where the impl's functions begin and end. Function
boundaries and action boundaries are decoupled, and the shape of the code stops mattering.

**Idea.** REFLEX makes this witness a ghost log. Every protocol-relevant, externally visible event in
the code, a change to protocol state or a message sent or received, is recorded faithfully in the log;
the record is ghost, checked by the verifier and erased by the compiler. The entries of the log are
organized into segments, by composing consecutive events and, where executions interleave, by swapping
commuting ones, so that each segment holds exactly the events of one action of the spec. In
Figure 1, the one call produces a log that splits into three segments, one per `Append`, and the
states s1 and s2 reappear as the log replayed up to each segment boundary; in the split-action case,
the segment simply stays open across the return and closes in a later call. Refinement is then a
property of the log alone: if, in every log the code can produce, the start and end states of every
segment satisfy the transition of some spec action, then every behavior the code can
produce refines the spec, and every reachable state is legal.
-->

<!--
Comparison: Introduction / Proof obligations and the refinement chain

Editorial notes:
Organize the method around faithfulness, action validity, and causal composition, retaining the full
chain to a single logical state machine. Replace the claim that implementation structure enters none
of the proofs with a precise division of work: implementation-specific reasoning belongs in coupling
and witness construction. Explain this directly. Ghost erasure accounts for the absence of additional
runtime work. Liveness can carry through a behavioral refinement that also meets the required fairness
and progress conditions. Segment validity alone does not exclude infinite stuttering, so a brief
sentence should state that progress requires a separate argument.

Earlier text:
**Method.** The refinement chain becomes

```
    abstraction (one node)  ←  spec (distributed)  ←  ghost log  ←  impl
```

and every arrow is a machine-checked proof. Between the impl and the log, the verifier checks
that the code records faithfully: every write to protocol state is logged, and the log's replay always
agrees with the real state and the real I/O, so the log cannot lie. Between the log and the
spec, a theorem proved once, independent of any impl, shows that a log whose
segments are all legal transitions refines the spec. Between the spec and the
abstraction, the protocol's safety properties are proved as usual. The impl's shape, its
function boundaries, its granularity and its optimizations, enters none of the proofs. Nor does it
enter the spec: no batch action, no pending buffer, no host protocol leaks into it. The
spec remains the small, abstract, model-checkable object the protocol community already has,
and the same spec serves every impl of the protocol.
-->

<!--
Comparison: Introduction / Applications and case study

Editorial notes:
Connect both applications through the same mechanism: keep the abstract protocol as the reference,
change the implementation, and prove its witness. Retain the development path from a generated
baseline to an optimized implementation, without making categorical claims about AutoMan's limits.
Remove the promise that a failed proof necessarily pinpoints a defect. End with the central benefit:
implementation freedom combined with verification of the code.

Earlier text:
**Impact.** Two kinds of work benefit. Existing industrial impls can be verified: one writes
an abstract spec for the code, proves it refines a higher-level abstraction or model-checks it,
and proves through the log that the code refines the spec, without rewriting the code; where
the code deviates from the protocol, the proof fails at the deviation, so verification also surfaces
defects. And spec-driven development can be strengthened: pipelines that generate verified
impls from TLA specs, such as AutoMan, require the code to follow the spec
faithfully and cannot admit optimizations like batching; with REFLEX, the optimizations can be added
and proved against the same spec, giving systems that are both formally verified and
high-performance. We demonstrate REFLEX in Verus on tikv/raft-rs, the consensus library inside TiKV,
with the code left essentially unchanged and no run-time cost, and prove Raft's safety properties for
it.
-->

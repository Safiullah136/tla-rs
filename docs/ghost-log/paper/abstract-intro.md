# REFLEX: abstract and introduction

Fourth cut, 2026-10-02. Follows the flow of `story.md`: background → motivation → question → insight
→ idea → method → impact. Written to be read by other researchers for feedback; not yet a submission.

## Abstract

Refinement is a powerful way to verify a distributed system. One starts from an abstract, TLA-style
specification, proves the desired properties on it, and then proves that the implementation refines
it: every state the implementation can reach is one the specification allows. The method works when
the implementation mirrors the specification. Production implementations do not. They are built for
performance, with optimizations such as batching that have no counterpart in the specification, and
the gap between the two is too wide for a direct proof.

We present REFLEX, which closes the gap with a new layer in the refinement chain: a ghost log that
the implementation writes about its own execution. The log is not a model written by hand; it is a
witness the code produces, kept faithful to the real state and messages by a coupling the verifier
enforces. Refinement is judged on the log, one action at a time, so the implementation's function
boundaries, granularity and order are free to differ from the specification's, and the specification
stays abstract. Each link of the extended chain, abstraction ← specification ← log ← implementation,
carries a machine-checked proof.

REFLEX lets existing, optimized implementations be verified against abstract specifications, and lets
specification-driven development produce systems that are both verified and fast. We demonstrate it
on tikv/raft-rs, the consensus core of TiKV, proving Raft's safety properties for the library as
written.

## Introduction

**Background.** Refinement is a powerful tool for proving distributed systems correct. The developer
writes a specification in the style of TLA+: an abstract state machine with a few atomic actions, each
a guard and a state update. Because the specification is simple and abstract, it is friendly to
verification: safety and liveness are proved on it, by model checking or by proof. The implementation
is then shown to refine the specification, so that every state it can reach is a legal state of the
specification, and the properties proved above carry down to the code. The full chain is

```
    abstraction (one node)  ←  specification (distributed)  ←  implementation
```

with a proof at each arrow.

**Motivation.** The specification stays abstract: it models only the basic actions of the protocol.
The implementation does not: for performance it batches, pipelines, defers work to the host and
truncates its history. Take batching. The specification appends one entry at a time; the
implementation appends a whole batch in one call:

```
    specification:   s0 --Append(e1)--> s1 --Append(e2)--> s2 --Append(e3)--> s3

    implementation:  c0 ---------------- append_batch([e1, e2, e3]) ---------------> c3
```

[Figure 1: batching defeats direct refinement.] A direct refinement proof relates the entry and exit
states of each call through an abstraction function α. Here α(c0) = s0 and α(c3) = s3, but the call
must be shown to be *one* action of the specification, and no action takes s0 to s3. The intermediate
states s1 and s2 exist only in the specification; the implementation never passes through them.

One could change the specification instead: add a batch action. But that is not what we want. The
specification would grow with every optimization, its verification would grow with it, and no
specification can model in advance every optimization an implementation may adopt; the point of the
specification is to stay small and abstract. And the mismatch is not only a matter of granularity.
When the implementation splits one action across several calls, a return point in the middle of the
action has no legal state to map to; and once that half-done action has already sent a message, no
abstraction function can map the state honestly at all, because the message is out and the
specification has no state in which it was sent alone. We prove this impossibility for a two-line
example. For a production-grade implementation such mismatches are everywhere, and this is why such
systems have not been verified by refinement: the proofs that exist are for implementations written
to mirror the specification, at a cost in performance, and often at a cost in the abstraction of the
specification itself.

**Question.** Can we extend the refinement chain with a layer in between: concrete enough to reflect
faithfully what the implementation does, yet free of the implementation details that are irrelevant
to the protocol, so that it can be proved to refine the specification?

**Insight.** Such a layer must not be another model written by hand; that only adds a second
specification to keep consistent with the code. It should be a *witness that the implementation
produces as it runs*, a record of what the code did to the protocol state and to the network. If the
record is kept faithful to the real state and the real messages, which a verifier can enforce, then it
is a trustworthy stand-in for the implementation. And a record has a property no abstraction function
has: it can be cut anywhere. The boundaries of the specification's actions can be drawn on the record
wherever they fall, regardless of where the implementation's functions begin and end. Function
boundaries and action boundaries are decoupled, and the shape of the code stops mattering.

**Idea.** REFLEX makes this witness a ghost log. Every protocol-relevant, externally visible event in
the code, a change to protocol state or a message sent or received, is recorded faithfully in the log;
the record is ghost, checked by the verifier and erased by the compiler. The entries of the log are
organized into segments, by composing consecutive events and, where executions interleave, by swapping
commuting ones, so that each segment holds exactly the events of one action of the specification. In
Figure 1, the one call produces a log that splits into three segments, one per `Append`, and the
states s1 and s2 reappear as the log replayed up to each segment boundary; in the split-action case,
the segment simply stays open across the return and closes in a later call. Refinement is then a
property of the log alone: if, in every log the code can produce, the start and end states of every
segment satisfy the transition of some specification action, then every behavior the code can
produce refines the specification, and every reachable state is legal.

**Method.** The refinement chain becomes

```
    abstraction (one node)  ←  specification (distributed)  ←  ghost log  ←  implementation
```

and every arrow is a machine-checked proof. Between the implementation and the log, the verifier checks
that the code records faithfully: every write to protocol state is logged, and the log's replay always
agrees with the real state and the real I/O, so the log cannot lie. Between the log and the
specification, a theorem proved once, independent of any implementation, shows that a log whose
segments are all legal transitions refines the specification. Between the specification and the
abstraction, the protocol's safety properties are proved as usual. The implementation's shape, its
function boundaries, its granularity and its optimizations, enters none of the proofs. Nor does it
enter the specification: no batch action, no pending buffer, no host protocol leaks into it. The
specification remains the small, abstract, model-checkable object the protocol community already has,
and the same specification serves every implementation of the protocol.

**Impact.** Two kinds of work benefit. Existing industrial implementations can be verified: one writes
an abstract specification for the code, proves it refines a higher-level abstraction or model-checks it,
and proves through the log that the code refines the specification, without rewriting the code; where
the code deviates from the protocol, the proof fails at the deviation, so verification also surfaces
defects. And specification-driven development can be strengthened: pipelines that generate verified
implementations from TLA specifications, such as AutoMan, require the code to follow the specification
faithfully and cannot admit optimizations like batching; with REFLEX, the optimizations can be added
and proved against the same specification, giving systems that are both formally verified and
high-performance. We demonstrate REFLEX in Verus on tikv/raft-rs, the consensus library inside TiKV,
with the code left essentially unchanged and no run-time cost, and prove Raft's safety properties for
it.

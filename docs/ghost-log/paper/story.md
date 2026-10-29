# Paper argument: working notes

## Background

Refinement is a powerful tool for verifying distributed systems. A typical workflow starts with an
abstract, TLA-style specification and develops a concrete implementation. Keeping the spec small and
abstract makes it amenable to verification: establish the desired safety or liveness properties at
that level, then prove that the implementation refines it. Under the abstraction used by the proof,
reachable implementation states must have valid counterparts in the spec.

## Motivation

An abstract spec usually describes a few basic actions. A production implementation introduces
optimizations such as batching, which break the simple correspondence between code steps and spec
actions. A figure can illustrate this mismatch. Establishing refinement for a complex production
system therefore requires more than checking each function against a single action.

## Question

Can we extend the refinement chain with an intermediate layer that captures the implementation's
execution faithfully, retains the protocol-relevant effects, and abstracts away incidental details?
Such a layer would give the proof a representation that can be related to the spec.

## Idea

REFLEX introduces a ghost log. It records protocol-relevant effects, including state updates and
message sends and receives. The proof groups these effects into consecutive segments, using
composition and, where justified, swaps. Each segment represents the effects of one spec action.
For every log the code can produce, show that each completed segment's initial and final states
satisfy the transition relation of its action. Coupling this interpretation to the implementation
establishes a valid spec explanation of the code's behavior.

## Method

The refinement chain becomes:

```text
service abstraction ← distributed protocol spec ← ghost log ← implementation
```

Every arrow requires a machine-checkable proof.

## Impact

The approach can support two development paths.

1. **Verify existing industrial Rust systems.** Abstract the protocol behavior into a spec, establish
   its relationship to a higher-level service abstraction or check its properties with a model checker,
   and use the ghost log to prove that the implementation refines that spec.
2. **Optimize systems developed from a spec.** AutoMan (SOSP '25) illustrates a workflow that generates
   verified implementations from TLA specs; this repository's tla-rs transpiler follows that approach
   in Verus. Generated code closely follows the spec. REFLEX provides a path from that baseline to an
   optimized implementation, including batching, while continuing to prove correctness against the
   same abstract protocol.

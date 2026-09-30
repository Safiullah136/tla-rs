# Flexible Paxos (FPaxos)

## Paper

Howard, Malkhi, Spiegelman, "Flexible Paxos: Quorum Intersection Revisited", OPODIS 2016 (LIPIcs vol. 70, paper 25; arXiv 1608.06696).

What it adds: phase-1 and phase-2 quorums only need to intersect *each other* (|Q1|+|Q2|>N). They do not need to be majorities. This allows small phase-2 (replication) quorums and larger, rarely used phase-1 (election) quorums, as well as grid and other quorum systems. The core algorithm is otherwise unchanged; it is a parameterization of Paxos.

## Spec

`fpaxos/fpaxos-tlaplus` (44★, last push 2026-09-14, HEAD `a6baf4a0f55799dc5fa413ffa073489808925889`).

- **`FPaxos.tla`, 127 lines.** Single-decree only, derived from Lamport's `Paxos.tla` in tlaplus/Examples.
  - Constants: `Quorum1`, `Quorum2` with `QuorumAssumption` (every Q1 intersects every Q2).
  - Variables: `maxBal`, `maxVBal`, `maxVal`, and 4 message sets.
  - Actions: Phase1a/1b/2a/2b.
  - Invariants: `TypeOK`, `SafeValue` (Agreed(v,b) ⇒ no different proposal at a higher ballot), `Safety` (at most one decided value).
- **Model checking:** TLC runs in CI (`.github/workflows/tlatools.yml`) with configs of 2, 3 and 4 acceptors. `MCFPaxosFourAcc.tla`: Q1={{a1,a2},{a3,a4}}, Q2={{a1,a3},{a2,a4}}, Ballot 0..2, Value 0..2. There is also a TLC random-simulation run with 4 acceptors (larger bounds) and an Apalache bounded run (`apalache.yml`).
- **Proof:** new in Aug–Sep 2026. `lean/FPaxos.lean` (190 lines) and `lean/Proof.lean` (598 lines) give a pure Lean 4 proof, by reachability induction, of the literal `SafeValue` and `Safety` for all reachable states. It assumes the quorum intersection and a nonempty Q1 family.
- **No multi-decree (MultiPaxos) FPaxos spec** exists from these authors.

## Implementation

`fpaxos/fpaxos-lib` (48★, **archived**, last push 2020-03-14, HEAD `dc4b331a93584364f0016bb0d7dd2b88570554cf`, 2018-06-27). It is LibPaxos3 (C, libevent, msgpack, optional LMDB storage) modified to take separate Q1/Q2 sizes and to send only to a quorum. cloc for `paxos/` + `evpaxos/`: 3,097 C + 762 header lines. Not built (cmake + libevent + msgpack; not attempted).

**Published numbers** (arXiv version §6):
- Setup: one Linux VM with **one core and 1 GB RAM**, mininet emulating a 10 Mbps network with 20 ms RTT, 64-byte requests, 10 outstanding.
- 8 replicas: FPaxos with |Q2|=4 gets **264 req/s at 37 ms**, versus LibPaxos3 at 198 req/s and 42 ms.
- The authors call it "a naïve FPaxos … not production ready".

Durability: LibPaxos3 supports LMDB, but the experiment configuration is not stated in the paper. Batching: none mentioned.

## Known issues and prior verification

- No known bugs in the spec.
- FPaxos is verified in Ivy (Padon et al., "Paxos Made EPR", OOPSLA'17), and it is a standard benchmark in invariant-inference work (mypyvy/Ivy family).
- Now also verified in Lean, as above.
- Paxi implements FPaxos quorums (`Q1`/`Q2` function hooks in `paxos/paxos.go`), and OmniPaxos exposes `flexible_quorum`.

## Feasibility for us

- The spec and proof are trivial: flexible quorums are one more parameter on a MultiPaxos spec.
- The authors' implementation and benchmark (single-core VM on mininet at 10 Mbps, ~200 req/s) are a toy. Beating them proves nothing.

## Verdict

**No, as a standalone case study.** Fold FPaxos-style quorum systems (Q1/Q2, grids) into whichever MultiPaxos-family spec we pick; the authors' Lean proof and TLA+ are good cross-checks for that generalisation. The authors' implementation and benchmark are too weak to make a "beat it" claim meaningful.

# Gryff (NSDI'20): consensus plus shared registers

Surveyed 2026-09-30. Clone: `scratchpad/cat4/repos/matthelb_gryff`. Paper text: `scratchpad/cat4/papers/gryff.txt`.

## 1. Paper
- M. Burke, A. Cheng, W. Lloyd. "Gryff: Unifying Consensus and Shared Registers." NSDI 2020.
- Reads and writes use multi-writer ABD with *carstamps*, so reads complete in 1 RTT in the common case. Read-modify-writes go through an EPaxos-derived consensus. Carstamps order the two kinds of operation consistently.
- Target setting: geo-replicated, with tail read latency as the main goal.

## 2. Spec
- **No formal spec of Gryff.** The repo's `tla+/EgalitarianPaxos.tla` (718 lines) is the EPaxos spec copied from the EPaxos project.
- The paper gives pseudocode (Algorithms 1–7) and a hand proof of linearizability in Appendix B.

## 3. Implementation
- Repo: https://github.com/matthelb/gryff, commit `faea8bf494c472d66f98c3701cd88b7c472c374f`, last push 2020-04-01, 8 stars, Go.
- About 20K lines of Go in `src/`. That includes Gryff, ABD, EPaxos, MultiPaxos, Mencius and Generalized Paxos, taken from the `efficient/epaxos` codebase.
- Benchmark: CloudLab nodes (dual-core 3 GHz, 2 GB RAM, 1 Gbps) with WAN RTTs emulated by `tc` (CA/VA/IR, plus OR/JP for 5 replicas). 16 closed-loop clients per replica.
- **Published numbers:**
  - p99 read latency is about 56% of EPaxos at moderate contention.
  - Saturation throughput is about 11,600 ops/s, within a small margin of MultiPaxos and above EPaxos.
- Durability: none (in-memory).

## 4. Known bugs and prior verification
- Only the hand proof.
- Gryff's RMW path inherits EPaxos-style dependency and recovery logic. EPaxos's recovery has published correctness problems (Sutra, "On the correctness of Egalitarian Paxos", IPL 2020); the other agent covers EPaxos.

## 5–6. Verdict: **No (Optional at best)**
There is no authors' formal spec, and the headline metric is WAN tail latency, which the network RTTs fix, so a faster implementation cannot really "beat" it. Its throughput baseline (11.6K ops/s on 2-core nodes) is trivially beatable, but that is not the paper's claim. The ABD half is attractive as a small spec. A standalone ABD or MW-ABD study would be cleaner, but it lacks an academic implementation with serious performance claims.

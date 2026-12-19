# Other leader-based relatives checked (short notes)

## Viewstamped Replication Revisited

**Paper:** Liskov & Cowling, "Viewstamped Replication Revisited", MIT-CSAIL-TR-2012-021.

**Spec:** precise prose and pseudocode only. **No formal spec by the authors.** Third-party TLA+ exists:
- `Vanlightly/vsr-tlaplus` (Jack Vanlightly; `vsr-revisited/paper/VSR.tla` plus analysis variants that find paper ambiguities in view change and state transfer)
- `gterzian/understand-vsr`
- kimberlitedb `specs/tla/VSR.tla`

**Implementation:** there is no authors' implementation with published numbers. The academic VR implementations are baselines in UW's `UWSysLab/specpaxos` (132★, C++, 2016) and `UWSysLab/NOPaxos` (138★, 2020). Their repos contain no `.tla` files. Skyros (below) also uses a VR baseline.

**Verdict: No.** There is neither an authors' spec nor an authors' benchmarked implementation.

## Vertical Paxos

**Paper:** Lamport, Malkhi, Zhou, "Vertical Paxos and Primary-Backup Replication", PODC 2009 (MSR TR).

**Spec:** the paper gives **PlusCal code** for Vertical Paxos I/II (FindSafe, and the master and acceptor processes). The paper does not claim any TLC run, and I found no official machine-readable file.
- Ivy proof: Padon et al., "Paxos Made EPR", OOPSLA'17.
- Grove (SOSP'23, Perennial/Coq) verifies a Go primary-backup system with a configuration service in the same spirit.
- The user's own `stonysystems/tla-rs` already has `VerticalPaxos.tla` in `transpiler/tla_test_workspace/`.

**Implementation:** none by the authors. Paxi has `vpaxos/` (389 Go LOC, by Ailijiang), and there are student Java projects.

**Verdict: No.** It is a theory paper, with no authors' artifact or benchmark.

## Skyros (VR-derivative, SOSP'21)

**Paper:** Ganesan, Alagappan, Arpaci-Dusseau, Arpaci-Dusseau, "Exploiting Nil-Externality for Fast Replicated Storage", SOSP 2021.

What it adds: it defers ordering of nil-externalizing updates. Writes complete in 1 RTT to a supermajority "durability log", and the leader orders them in the background.

**Spec:** the paper says request processing and view change "were modeled and model checked, exploring over 2M states". It does not name the language, and **the model is not in the artifact repo** (`dassl-uiuc/Skyros`, 7★, last push 2022-11-03; no `.tla` files).

**Implementation:** C++ on the specpaxos codebase, with a VR baseline. Batched Paxos gets ~3× the throughput of unbatched Paxos; at ~100 Kops/s Skyros has 3.1× lower latency than batched Paxos. It uses EC2 and **no synchronous disk writes** of log entries (view info only).

**Verdict: Optional/No.** The spec is unpublished, and nil-externality semantics would need a storage-interface-aware abstract spec.

## MultiPaxos Made Complete (2024)

**Paper:** Liang, Jabrayilov, Charapko, Aghayev, arXiv 2405.11183 (2024). I found no peer-reviewed venue.

What it adds: a complete, practical MultiPaxos design covering leader election, log recovery, log trimming without snapshots and partial-partition handling, as pseudocode.

**Spec:** pseudocode only. **No TLA+.**

**Implementation:** `psu-csl/replicated-store` (23★, last push 2025-05-24). The same design is implemented in C++, Go, Java and **Rust** (`rust-tcp`, `rust-grpc`).
- Evaluation: AWS m5.2xlarge, 3 and 5 nodes, YCSB-A. Their Go MultiPaxos reaches ~60 Kops/s, versus Paxi ~40 Kops/s and etcd/TiKV 10–25 Kops/s on RAM disk.

**Verdict: Optional as a baseline only.** It is a useful extra comparison point (including a Rust MultiPaxos), but it has no spec.

## Chand, Liu, Stoller: Multi-Paxos with TLAPS proof (FM 2016)

"Formal Verification of Multi-Paxos for Distributed Consensus" (FM'16; arXiv 1606.01387). It gives a TLA+ spec of Basic Multi-Paxos with preemption and a **TLAPS-checked safety proof**, and the spec follows the authors' earlier DistAlgo formulation of Multi-Paxos (from memory, not re-checked).

This is not a performance paper. Its value to us is a machine-checked inductive invariant for abstract MultiPaxos that we could port to our own spec. Summerset's `multipaxos_canonical` spec cites it.

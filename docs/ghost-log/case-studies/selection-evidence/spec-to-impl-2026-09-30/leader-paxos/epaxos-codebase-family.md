# Protocols on the EPaxos Go codebase: Mencius, Paxos Quorum Leases, SwiftPaxos, SDPaxos (and Copilot)

All of these are implemented on (or forked from) Moraru's `efficient/epaxos` Go codebase. It uses custom `fastrpc` marshalling, one goroutine per connection, a single-threaded replica event loop, and optional durability through `StableStore` plus `fsync`.

## Mencius

**Paper:** Mao, Junqueira, Marzullo, "Mencius: Building Efficient Replicated State Machines for WANs", OSDI 2008 (UCSD TR CS2008-0930).

What it adds: multi-leader MultiPaxos. Slots are pre-assigned round-robin to replicas. Each replica is the default leader for its own slots and *skips* (proposes no-op) slots it has nothing for. It is derived from "Coordinated Paxos" (simple consensus). It balances leader load and gives lower WAN latency for clients near any replica.

**Spec:** **no formal spec by the authors.** There is prose, pseudocode, and a derivation/correctness argument in the TR. I searched GitHub for Mencius TLA+ and found no authors' spec.

**Implementation:**
- The original authors' implementation, evaluated in the paper on a 3-site WAN emulated with DummyNet (50 ms one-way, 5–20 Mbps links), **does not appear to be public**.
- The widely used one is Moraru's `efficient/epaxos` `src/mencius/mencius.go`: 748 Go LOC. Repo: 635★, last push 2021-08-15, master HEAD `791b115669fca472d3136f6a2eda46c00b3f8251` (2014-01-20). It builds in GOPATH mode (`GO111MODULE=off go build server`: OK).
  - This Mencius proposes **one command per instance (no batching)**, calls `sync()` per command when `-durable`, and supports thrifty.
  - The EPaxos SOSP'13 paper used it as a baseline. I did not extract those numbers here.
- frankenpaxos has a compartmentalized Mencius (Scala, 2,488 LOC) and a vanilla Mencius (1,257 LOC).

**Prior verification:** none found.

**Verdict: Optional.**
- The abstract spec is a nice non-Raft MultiPaxos variant (per-slot Paxos plus a skip/no-op rule), and its safety proof is Paxos-per-slot plus simple-consensus reasoning.
- But there is no authors' spec, the authors' implementation is not public, and the available Go implementation is by a third party and unbatched, so "beating the authors" is not really available.

## Paxos Quorum Leases

**Paper:** Moraru, Andersen, Kaminsky, "Paxos Quorum Leases: Fast Reads Without Sacrificing Writes", SoCC 2014 (TR CMU-PDL-14-105).

What it adds: read leases granted to *quorums* of replicas per object, so any leaseholder serves local linearizable reads while writes stay one round trip.

**Spec:** **none.** The TR has no TLA+, no model checking and no proof, only a prose argument.

**Implementation:** `efficient/qlease`. 24★, 5 commits, all 2014-10-10, HEAD `f965b87`. It is Go on the EPaxos codebase: `src/paxos` 1,250 LOC with lease logic, `src/lpaxos` 444, `qleaseproto` 437. It builds in GOPATH mode. `MAX_BATCH=1` is in `src/paxos/paxos.go`, although the TR says the leader batches up to 5,000 updates in the LAN throughput experiment.
- Evaluation: 5 EC2 datacenters (WAN, read latency) plus an EC2 LAN throughput test.
- A modern Rust reimplementation exists in Summerset (`quorum_leases`, 3,100 LOC) and serves as the Bodega baseline.

**Verdict: No.** There is no spec, the implementation is 2014-era, and the benchmark is WAN read latency. Bodega/Summerset subsumes it with a real TLA+ spec.

## SwiftPaxos

**Paper:** Ryabinin, Gotsman, Sutra, "SwiftPaxos: Fast Geo-Replicated State Machines", **NSDI 2024**.

What it adds: a leader-based protocol with a fast path. Commands commit in 2 message delays when there is no conflict and in 3 otherwise. Non-leaders vote on dependencies (EPaxos/CURP-like), and there is a fast/slow path with leader-driven recovery.

**Spec:** **no TLA+.** The protocol is given as precise pseudocode, and the paper appendix (§A) has a **pen-and-paper proof** with named invariants (Invariants 1–14, Validity, Integrity, Ordering). The repo contains no `.tla` files.

**Implementation:** `imdea-software/swiftpaxos`. 25★, last push 2026-08-17, HEAD `35c69365f1c7737a08e237bfbaf828ee68897080`, 15 commits. Go modules; `go build .` OK.
- `swift/` is 4,993 Go LOC, with a batcher. It also includes baselines: Paxos (1,132 LOC), N²Paxos, CURP, Fast Paxos, and a *corrected* EPaxos.
- Evaluation: **13 AWS EC2 regions** (replicas plus clients in 10 regions). 16–29% lower average latency than Paxos; up to 2.9× throughput on mixed YCSB. Example from §5.4: without conflicts EPaxos reaches 7.8k versus Paxos 6.3k ops/s at ~260 ms average latency; at saturation (400 clients per site) the EPaxos system delivers 12k ops/s at 424 ms. Fast-path protocols (CURP+, SwiftPaxos) get at least ~30% more throughput than Paxos.

**Prior and known issues:** the same group (Sutra) found EPaxos bugs (Sutra 2019, "On the correctness of Egalitarian Paxos"). The repo ships a corrected EPaxos. Nothing has been reported for SwiftPaxos itself.

**Verdict: No.**
- The abstract spec is dependency-graph based (EPaxos-like), with a much harder safety proof: 14 invariants and an execution-order argument.
- The benchmark is a 13-region WAN, so it is latency-dominated.
- The authors give no formal spec.

## SDPaxos

**Paper:** Hanyu Zhao, Quanlu Zhang, Zhi Yang, et al. (Peking University), "SDPaxos: Building Efficient Semi-Decentralized Geo-replicated State Machines", SoCC 2018.

What it adds: a centralized sequencer for ordering, with decentralized command replication.

**Spec:** no TLA+. The extended paper in the repo (`sdpaxos.pdf`) has an appendix correctness proof.

**Implementation:** `zhypku/SDPaxos` (16★, last push 2018-11-30, HEAD `7795169`), Go on the EPaxos codebase. Paxi also implements SDPaxos.

**Verdict: No.**

## Copilot (for completeness; not strictly leader-based)

**Paper:** Ngo, Sen, Lloyd, "Tolerating Slowdowns in Replicated State Machines using Copilots", OSDI 2020. It uses two leaders ("pilots") with dependency-based ordering and fast takeover.

**Implementation:** `princeton-sns/copilot` (13★, Go, last push 2021-11-18, EPaxos codebase).

**Spec:** the repo has no TLA+. A third-party `copilot.tla` exists in `stonysystems/jetpack` (not by the authors).

**Verdict: No** for this slice. It is dependency-graph based, and there is no authors' formal spec.

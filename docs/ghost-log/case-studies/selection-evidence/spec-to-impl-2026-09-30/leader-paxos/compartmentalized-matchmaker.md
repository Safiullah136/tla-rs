# Compartmentalized MultiPaxos and Matchmaker Paxos (frankenpaxos)

## Papers

- **Compartmentalized MultiPaxos.** Whittaker, Ailijiang, Charapko, Demirbas, Giridharan, Hellerstein, Howard, Stoica, Szekeres, "Scaling Replicated State Machines with Compartmentalization", **PVLDB 14(11), VLDB 2021** (arXiv 2012.15762).
  - What it adds: it decouples MultiPaxos roles into independently scalable components, and it is a technique, not a new consensus rule. The components are batchers, proposers/leader, **proxy leaders** (which do the phase-2 fan-out and fan-in on the leader's behalf), **acceptor grids** (flexible read/write quorums), more replicas, unbatchers, and leaderless linearizable reads from a replica plus a row of acceptors.
  - The abstract safety argument is unchanged MultiPaxos with FPaxos-style grid quorums.
- **Matchmaker Paxos / Matchmaker MultiPaxos.** Whittaker, Giridharan, Szekeres, Hellerstein, Howard, Nawab, Stoica, "Matchmaker Paxos: A Reconfigurable Consensus Protocol", Journal of Systems Research (JSys) vol. 1, 2021 (venue from memory, not re-checked); technical report arXiv 2007.09468.
  - What it adds: reconfiguration via a separate set of "matchmakers" that store the configuration history per round, which gives vertical-Paxos-like reconfiguration without stopping.

## Spec

**No machine-readable spec by the authors for either protocol.**
- The frankenpaxos repo at HEAD `c2284098005a6a0987e9dd5b37077ff60cb08142` has **no `.tla`, `.cfg` or `.ivy` files**. I checked a depth-50 clone, and the tree at HEAD. The companion `mwhittaker/matchmakers` repo (1★) also has none.
- Compartmentalized MultiPaxos: the paper gives prose descriptions and an informal linearizability argument for reads ("we formalize the intuition"). Its correctness rests on MultiPaxos + flexible quorums.
- Matchmaker Paxos: the paper and TR give precise prose and pseudocode and **pen-and-paper safety proofs** (§3 "Proof of Safety", extended in the appendix for Matchmaker MultiPaxos, GC and thriftiness).
- Whittaker's *Bipartisan Paxos* repo (`mwhittaker/bipartisan_paxos`) does contain TLA+ (`SimpleBPaxos.tla`, `IncorrectBPaxos.tla`, `DeadlockBPaxos.tla`). BPaxos is leaderless, EPaxos-like, and out of this slice.

## Implementation

`mwhittaker/frankenpaxos`: 124★, last push 2022-12-08, HEAD `c2284098` (2021-05-11).

**Language and runtime:** Scala on the JVM (Netty TCP), protobuf messages, Prometheus metrics. It also runs in JS (Scala.js) for visualisation.

**Protocol LOC (cloc, Scala):**

| Package | LOC | Notes |
|---|---|---|
| `multipaxos/` | 3,674 | this *is* Compartmentalized MultiPaxos: Batcher, Leader, ProxyLeader, Acceptor, Replica, ProxyReplica, ReadBatcher |
| `matchmakermultipaxos/` | 4,063 | |
| `mencius/` | 2,488 | compartmentalized Mencius |
| `vanillamencius/` | 1,257 | |
| `fastmultipaxos/` | 1,799 | |
| `horizontal/` | 1,815 | |

Many others are present: EPaxos, BPaxos variants, CRAQ, Scalog, CASPaxos and more.

**Build:** sbt. Not attempted, because it is heavy (Scala 2.12-era toolchain). There has been no activity since 2022.

**Benchmark harness:** `benchmarks/` (Python). It deploys JVM processes over SSH, has per-paper directories (`vldb21_compartmentalized/`, `vldb20_matchmaker/`, `vldb21_evelyn/`, `eurosys`, `nsdi`), and plotting scripts.

**Published numbers (VLDB'21 §8):**
- Setup: AWS m5.xlarge (4 vCPU, 16 GiB), single AZ, f=1, thrifty on. "Everything is done in memory, and nothing is written to disk." Batch size tuned per client count.
- Without batching:
  - MultiPaxos: **~25k cmd/s**
  - Compartmentalized: **~150k cmd/s** (2 proposers, 10 proxy leaders, a 2×2 acceptor grid, 4 replicas)
  - Unreplicated: ~250k
- With batching:
  - MultiPaxos: **~200k**
  - Compartmentalized: **~800k** (2 batchers, 2 proposers, 3 proxy replicas, 3 acceptors, 2 replicas, 3 unbatchers)
  - Unreplicated: ~1M cmd/s
- Mixed read/write: up to 16× over MultiPaxos. Compartmentalized uses 6.66× the machines.

**Durability:** none (in-memory by design).

## Known issues and prior verification

- No known bugs reported.
- No prior mechanized verification of compartmentalization or matchmakers.
- The MultiPaxos core is covered by the usual prior work: IronRSL, Ivy EPR (Multi-Paxos, Flexible Paxos, Vertical Paxos), and TLAPS Multi-Paxos.

## Feasibility for us

- **Spec and proof:** our own abstract MultiPaxos with grid/flexible quorums is easy. Proxy leaders, batchers and unbatchers are exactly the "implementation-side decomposition" the ghost-log method targets. A proxy leader's aggregated Phase2b-quorum notification refines the set of abstract 2b votes, and batching refines per-command slots.
  - This does, however, introduce extra *node types* that are not in the abstract spec. Each needs its own handler refinement, and the proxies' state has to be ghost-mapped. That is more distributed-refinement plumbing than a single leader.
  - Matchmaker reconfiguration would need a new abstract spec with configuration per round, of medium difficulty, with a proof available on paper.
- **Headroom:**
  - Against unbatched JVM MultiPaxos at 25k it is huge.
  - Against Compartmentalized-with-batching at ~800k on ~15 m5.xlarge machines, it is ambitious but plausible for a batched, zero-copy Rust leader on 3–5 machines. The leader's per-batch work is small, and their own unreplicated JVM server tops out at ~1M.
  - "3 verified Rust machines ≈ or > 15 unverified JVM machines" would be a striking headline.
- **Convincingness:** high for the headline, but reviewers may say the comparison is JVM versus Rust rather than verified versus unverified. The paper also argues that compartmentalization is about *scaling* (more machines, more throughput), not raw per-node speed.
- **Risks:**
  - No authors' formal spec, which weakens the "(a) published abstract spec" requirement.
  - The heavy, unmaintained sbt/JVM harness must be revived to rerun their numbers on AWS.
  - The in-memory-only baseline means we must turn fsync off to compare.
  - Proxy node types complicate the refinement.

## Verdict

- **Compartmentalized MultiPaxos: Optional (strong).** It has the biggest measurable headroom and a compelling headline, but it has no authors' formal spec and the baseline is JVM.
- **Matchmaker Paxos: Optional.** Pseudocode and paper proofs are good, but reconfiguration benchmarks are niche and the implementation is the same JVM codebase.

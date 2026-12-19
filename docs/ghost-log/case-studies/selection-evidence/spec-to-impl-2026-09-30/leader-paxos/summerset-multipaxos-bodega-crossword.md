# Summerset (a.k.a. Vineyard): MultiPaxos(+leases), Bodega, Crossword, QuorumLeases

The repo is `josehu07/summerset`: 19★, last push 2026-09-08, HEAD `ccb59a55c299cb3b813ea15708c3dfade33bf4fa` (2026-09-07), 243 commits, MIT. Author: Guanzhou Hu, with Andrea and Remzi Arpaci-Dusseau, UW–Madison. It accompanies Hu's 2025 PhD thesis "Cloud Consensus Protocols With Optimistic Connectivity". The papers call the codebase "Vineyard"; it is the same code. The OSDI'26 artifact lives on branch `bodega-artifact` (`publish/bodega/ARTIFACT.md`).

## Papers

| Protocol | Paper | What it adds over MultiPaxos |
|---|---|---|
| Bodega | Hu, Arpaci-Dusseau, Arpaci-Dusseau, "Bodega: Serving Linearizable Reads Locally from Anywhere at Anytime via Roster Leases", **OSDI 2026** (arXiv 2509.07158) | *Roster leases*: all-to-all leases on a "roster" that lists the leader plus arbitrary per-key responder nodes. Responders serve linearizable local reads even under interfering writes, with optimistic holding and early accept notifications. It generalizes leader leases and Quorum Leases. Writes are classic MultiPaxos with a responder-covering quorum |
| Crossword | Hu, Chen, Arpaci-Dusseau, Arpaci-Dusseau, "Crossword: Adaptive Consensus for Dynamic Data-Heavy Workloads", arXiv 2509.07157 (2025) | Per-instance Reed-Solomon erasure coding with an adaptive shard-assignment/quorum-size tradeoff (generalizes RS-Paxos), plus follower gossip to reconstruct shards. I found **no peer-reviewed venue** (the README says "tba") |
| MultiPaxos (+ leader leases, quorum reads) | Baseline in both papers; the TLA+ is also upstreamed as tlaplus/Examples `specifications/MultiPaxos-SMR` (same author) | "Classic MultiPaxos w/ modern features" |
| QuorumLeases | Reimplementation of Moraru et al. (SoCC'14) as a baseline | — |

## Spec (by the authors, in `tla+/`)

All specs are PlusCal translated to TLA+, and all were model-checked with TLC. Logs are committed.

| Directory | Size (lines) | Invariants checked | Bounds / result |
|---|---|---|---|
| `paxos/` | PaxosPlusCal 179, PaxosByHand 131, ConsensusSingle 142 | refinement to ConsensusSingle | small |
| `multipaxos_canonical/` | MultiPaxos 244 + MC 112 + ConsensusMulti 108 | `TypeOK`, `NontrivialityInv`, `ConsistencyInv`; `ConsensusSpec` refinement property (`Spec => ConsensusMulti!Spec`) | 2 proposers, 3 acceptors, 1 learner, 2 values, 2 slots, ballots 0..1, symmetry |
| `multipaxos_practical/` | 270 + 81 + 108 | same style | — |
| `multipaxos_smr_style/` (= tlaplus/Examples MultiPaxos-SMR) | 646 + 75 | `TypeOK`, **`Linearizability`** (client-observed real-time order), deadlock-freedom as liveness proxy | 3 replicas, 2 writes, 1 read, node failures on |
| `multipaxos_leader_lease/` | 1224 + 118 | `TypeOK`, `LeaseExpirationSafety`, `AtMostGrantsOneLeader`, `AtMostOneStableLeader`, `Linearizability` | 3 replicas, 2 writes, 2 reads, abstract time; **11.2 B distinct states, depth 63, 20h33m on 96 cores, no error** (log dated 2026-05-15) |
| `multipaxos_refine_lease/` | MultiPaxos 903, LeaseProtocol 634 (+ refinement MC) | lease protocol refinement | LeaseProtocol: 1.38 B distinct states, no error |
| `bodega/` | Bodega 1449 + MC 120 | `TypeOK`, `LeaseExpirationSafety`, `AtMostGrantsOneRoster`, `AtMostOneStableRoster` (+ linearizability per paper App. B) | 3 nodes, 2 writes, 2 reads, 3 ballots; **4.27 B distinct states, depth 61, 1d19h, no error** (2026-05-18) |
| `bodega_refine_lease/` | Bodega 946, RosterLeases 682, BodegaRefine 89 | refinement to the roster-lease protocol | — |
| `crossword/` | 761 + 77 | — | 218 M distinct states, no error (**log dated 2025-06-06, i.e. before the 2026-09-07 bug fix**, see below) |

**Character:** these specs are implementation-shaped. They have per-node records, explicit lease timers in abstract ticks, and a message bag. The `multipaxos_canonical` spec is the closest to an abstract spec. Proofs: the Bodega paper §4 gives a paper proof and "formal comparison"; there are no mechanized proofs.

## Implementation

**Language and structure:** async Rust on tokio. It is channel- and event-based: each protocol is a set of handlers plus a `tokio::select!` loop. Transport, durable logger and state machine are separate tasks connected by channels, and there are "0 explicit Mutex". Everything is in one Rust workspace (`summerset_server`, `summerset_client`, `summerset_manager`).

**Protocol LOC (cloc):**

| Protocol | Rust LOC |
|---|---|
| multipaxos | 2,958 |
| bodega | 3,119 |
| crossword | 3,739 |
| quorum_leases | 3,100 |
| epaxos | 2,895 |
| raft | 2,020 |
| rspaxos | 2,308 |
| craft | 2,325 |
| **all of `src/`** | **34.8k** |

**Build:** `cargo build -r --workspace` succeeds on Linux with rustc 1.98.0 (edition 2024, rust-version 1.98) in 3m43s.

**Durability:** a WAL file per replica (`src/server/storage.rs`). `fdatasync`/`fsync` is controlled by `logger_sync`, which **defaults to `false`**. So the default is "written to the OS page cache, not fsynced". Snapshots are periodic.

**Batching:** `batch_interval_ms = 1` and `max_batch_size = 5000` by default. The papers use 1 ms batching at servers.

**Benchmark harness:** Python scripts driving CloudLab clusters (`scripts/bodega/bench_*.py`, `scripts/crossword/`, `distr_cluster.py`, `distr_clients.py`), with the client's bench mode. There are also etcd and ZooKeeper YCSB comparisons (`bench_ycsb_zk_etcd.py`).

**Published setup and numbers:**
- **Bodega:**
  - Clusters: a 5-site CloudLab WAN (WI c220g5, UT xl170, SC c6320, MA rs620, APT r320) and a 5-node c220g5 "GEO" cluster with netem-emulated Google Cloud RTTs, 1 Gbps NICs.
  - Headline: **5.6×–13.1× faster average reads** than previous approaches under moderate write interference, with comparable write performance.
  - It matches sequentially consistent etcd and ZooKeeper on YCSB. Stale etcd/ZK give ~0.3 ms reads, versus ~1.2 ms for Bodega and Quorum Leases because of the 1 ms batching.
  - Throughput is reported normalized to the Leader Leases baseline.
- **Crossword:**
  - CloudLab c220g2 (40 cores), 5 servers, 1 Gbps with 4 ms netem delay (regional), plus a multi-site setting (200 Mbps, 30 ms). 15 closed-loop clients, 50% Put with 8 B–128 KB values, 1 ms batching.
  - Results: up to **2.3× better than MultiPaxos/Raft** on dynamic payloads, **1.32× on TPC-C** with 200 warehouses. Absolute throughputs are in the hundreds to low thousands of reqs/s, because the workload is bandwidth- and latency-bound by design.

## Known bugs and prior verification

- **Crossword bug:** commit `8b98def` (2026-09-07) is "fix Crossword cross-ballot shard loss bug via value_id digest". It changes both the Rust code (449+/97−) and `Crossword.tla` (HandleAccept must union shards when re-accepting the same command across ballots). The committed TLC log predates the fix, so the model-checked bound did not expose the bug.
- No other issues found. The GitHub issue tracker was not reviewed in depth.
- No mechanized verification of Bodega, Crossword or the Summerset MultiPaxos exists. Leader-lease MultiPaxos and Raft leases have third-party TLA+ work (e.g. LeaseGuard, for Raft), but not for these protocols.

## Feasibility for us

- **Spec and proof:**
  - Plain MultiPaxos, or MultiPaxos with leader leases, is the easy case. It has a known inductive invariant, and the authors' TLA+ gives an independent model-checked cross-check (including a linearizability checker).
  - Bodega's roster leases add time. Lease safety needs a clock-drift assumption, such as bounded-rate abstract ticks in the spec. The inductive invariant for "at most one stable roster" plus local-read linearizability is new work, moderately hard.
  - Crossword adds erasure-coded shards, where the quorum/shard-coverage invariant is the heart. The spec just had a real bug, which makes a proof valuable but risky.
- **Headroom:** moderate.
  - This is already Rust and already batched. There is no GC, but it runs a tokio multi-task pipeline with channel hops for transport, logger and executor, plus serialization.
  - A single-threaded, zero-copy core with parallel persistence can plausibly beat it on LAN throughput and tail latency, and certainly with `logger_sync=true`.
  - On the papers' own WAN/netem benchmarks, results are RTT-dominated. The best available wins there are removing the fixed 1 ms batching delay (adaptive batching) and pipelining.
- **Convincingness:** high if we win, because it is Rust versus Rust, from the same authors as the spec, at a top venue (OSDI'26). This is the fairest "verified vs unverified" comparison in this slice.
- **Risks:**
  - CloudLab WAN clusters are needed to reproduce their figures.
  - Gains on a latency-bound WAN benchmark may be small.
  - Lease and time reasoning is needed for Bodega.
  - The spec is implementation-shaped, so we must write our own abstract one, as planned anyway.
  - Stars are low, but it is an active research artifact.

## Verdict

**Recommended**, as MultiPaxos(+leader leases) from Summerset, with Bodega as the stretch goal.

It is the only candidate in this slice where the authors publish both a model-checked TLA+ spec and a maintained implementation of the same protocols, with published benchmarks at a top venue. The comparison is Rust against Rust.

Start with MultiPaxos, then MultiPaxos with leader leases, benchmarked on LAN throughput and on their GEO/netem setup. Then add Bodega roster leases if the lease proof is tractable.

# Hermes, and relatives Kite, Odyssey, Zeus (Edinburgh EASE lab)

Surveyed 2026-09-30. Clones:
- `scratchpad/cat4/repos/ease-lab_Hermes`
- `ease-lab_Zeus`
- `vasigavr1_{Kite,Odyssey,Odyssey-lib,Od-Hermes,CRAQ,Derecho,Zookeeper}`

Paper text: `scratchpad/cat4/papers/hermes.txt` (arXiv 2001.09804).

## Hermes

### 1. Paper
- A. Katsarakis, V. Gavrielatos, M. R. S. Katebzadeh, A. Joshi, A. Dragojevic, B. Grot, V. Nagarajan. "Hermes: A Fast, Fault-Tolerant and Linearizable Replication Protocol." ASPLOS 2020. It got an IEEE Micro Top Picks honorable mention and the Available and Functional badges.
- Hermes is a broadcast, invalidation-based, per-key protocol.
  - **Writes:** any replica can coordinate a write. It bumps a Lamport timestamp `(version, cid)`, broadcasts INV carrying the value, collects ACKs from *all* live replicas, then broadcasts VAL. A write takes 1 RTT and never aborts.
  - **Reads:** local, if the key is Valid and the replica holds a membership lease.
  - **Fault tolerance:** a replica stuck in Invalid replays the write, because the INV carries the value.
  - **RMW:** an RMW aborts if it sees a concurrent higher timestamp.
- Membership comes from a Vertical-Paxos-style reliable membership service with leases, and assumes loosely synchronized clocks.

### 2. Spec
- **Authors' TLA+** in the repo, `tla/Hermes.tla` (265 lines) and `tla/HermesRMWs.tla` (251 lines), with PDFs. Also mirrored at `akatsarakis/Hermes-Protocol`.
- Scope:
  - **one key**;
  - a message set that grows only, so duplicates and reordering are modelled;
  - crash-stop via `nodeFailure`, which requires at least 3 alive nodes;
  - replays.
- Membership is a *global oracle*: `aliveNodes` and `epochID` are updated atomically. Leases and RM are not modelled.
- No values are modelled; only timestamps. The INV comment says "timestamp suffice".
- Invariants: `HTypeOK`, `HConsistent` (alive Valid replicas have equal timestamps) and `HRSemanticsRMW` (no two RMWs commit from the same base). **There is no linearizability or refinement property.**
- TLC checked. The artifact appendix gives 3 nodes with `H_MAX_VERSION` 2 in about 5 min, and 3 nodes with max version 3 in about 5 h 20 min. No `.cfg` is shipped, and the THEOREMs are stated but not proved (no TLAPS).

### 3. Implementation
- Repo: https://github.com/ease-lab/Hermes, commit `949229c238818509aed1435c46f9a76819ce2818`, last push 2024-03-28 (substantive work ended around 2020), 176 stars, C.
- Size: about 7.9K lines of C. That includes HermesKV (about 1.1K), the Wings RDMA RPC layer (about 1.8K), and MICA/HERD. The repo also contains the authors' rCRAQ.
- **Needs RDMA:** raw ibverbs UD sends, Mellanox OFED, hugepages and libmemcached for queue-pair exchange. There is an `is_roce` flag.
- Build on this machine: `cd exec; make` fails with gcc 13 because of `-fno-common` (multiple definitions). **It builds with `CFLAGS+=-fcommon`**, producing both `hermesKV` and `rCRAQ`. I did not run it.
  - Note: this host has a Mellanox ConnectX-4 Lx, dual 25 GbE ports in RoCE mode (`rocep65s0f0/f1`).
- Durability: none (in-memory KVS). Batching: Wings does opportunistic batching and credit-based flow control.
- **Published numbers:** 5 nodes, each with 2×10-core Xeon E5-2630v4 and a 56 Gb InfiniBand ConnectX-4, 1M keys, 8 B keys and 32 B values.
  - Read-only: 985 MReq/s.
  - 1% writes: 770 MReq/s, which is 12% over rCRAQ and 4.5x rZAB.
  - 20% writes: 40% over rCRAQ and 3.4x rZAB.
  - 100% writes: 72 MReq/s.
  - Skewed workload: 1,190 MReq/s at 1% writes.
  - Tail latency at 5% writes is 3.6x lower than rCRAQ and rZAB.

### 4. Known bugs and prior verification
- Only the authors' TLC model checking. I found no third-party proof or bug report.
- The published invariant is weaker than linearizability, and the membership and lease assumptions are outside the model.

### 5. Feasibility
- **Spec:** ideal in shape. It is per-key, small and clean, and a Hermes object refines an atomic register with RMW.
- Our abstract spec would add values, multiple keys (a product of per-key instances) and a membership epoch. Local reads need a lease or timing assumption, which becomes a trusted premise.
- **Performance:** we cannot credibly beat HermesKV on its benchmark.
  - It runs about 20 threads per node over RDMA UD and reaches hundreds of millions of requests per second, most of them local reads.
  - A kernel-socket, single-threaded verified core is off by two orders of magnitude.
  - Hermes is per-key, so many independent single-threaded shards are possible. Even so, we would need a verified-interface RDMA or DPDK data path to get close.
- The only credible comparison would be a weaker one: Hermes-over-UDP against our version, on the same hardware.

### 6. Verdict: **Optional (spec showcase only). No as a "beat the authors" case study.**
The spec side is the best fit in this slice: authors' TLA+, per-key, small, and naturally a refinement of an atomic register. But the authors' implementation is an RDMA, many-core system whose numbers a single-threaded verified core cannot approach on commodity Ethernet. Pick it only if the story is "verified Hermes", not "faster than Hermes".

## Kite (PPoPP'20)
- V. Gavrielatos, A. Katsarakis, V. Nagarajan, B. Grot, A. Joshi. "Kite: Efficient and Available Release Consistency for the Datacenter." PPoPP 2020.
- Kite is a release-consistent KVS that combines three protocols:
  - Eventual Store for relaxed accesses;
  - multi-writer ABD for releases and acquires;
  - per-key Classic or All-aboard Paxos for RMWs.
- **Spec:** only an informal proof sketch (paper §5). No formal spec was found: no `.tla`, `.ivy` or Coq files in https://github.com/vasigavr1/Kite (commit `f64b61b6`, 2021-07-19, 5 stars).
- Implementation: C over RDMA, using the Odyssey library. Numbers were measured on 5 nodes on 56 Gb InfiniBand.
- **Verdict: No.** There is no spec, it needs RDMA, and the consistency model is exotic.

## Odyssey (EuroSys'21)
- V. Gavrielatos, A. Katsarakis, V. Nagarajan. "Odyssey: The Impact of Modern Hardware on Strongly-Consistent Replication Protocols." EuroSys 2021.
- Odyssey is a framework for multi-threaded RDMA replication. It implements 10 protocols: ZAB, Multi-Paxos, CHT, multi-leader CHT, CRAQ, Derecho, Classic Paxos, All-aboard Paxos, ABD and Hermes.
- Repo: https://github.com/vasigavr1/Odyssey (commit `45520926`, 2022-03-15, 15 stars), with one submodule per protocol.
- **No formal specs in any submodule.** The build needs MLNX_OFED and InfiniBand.
- **Verdict: No** as a case study. Its apples-to-apples RDMA comparison is useful context if Hermes is chosen.

## Zeus (EuroSys'21)
- A. Katsarakis, Y. Ma, Z. Tan, A. Bainbridge, M. Balkwill, A. Dragojevic, B. Grot, B. Radunovic, Y. Zhang. "Zeus: Locality-Aware Distributed Transactions." EuroSys 2021.
- **Authors' TLA+:** https://github.com/ease-lab/Zeus (commit `1dc21c53`, 2022-06-12, 21 stars). Files:
  - `ZeusOwnership.tla` (297 lines);
  - `ZeusOwnershipMeta.tla` (455);
  - `ZeusOwnershipFaults.tla` (128);
  - `ZeusReliableCommit.tla` (301).

  Invariants include single owner, owner up to date, and valid replicas holding the latest committed value.
- **No public implementation.** The repo contains only the specs.
- **Verdict: No.** There is nothing to beat, and it is a transactional system anyway.

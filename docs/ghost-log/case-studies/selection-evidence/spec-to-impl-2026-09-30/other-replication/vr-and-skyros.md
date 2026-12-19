# Viewstamped Replication (UWSysLab implementation) and Skyros (SOSP'21)

Surveyed 2026-09-30. Clones:
- `scratchpad/cat4/repos/UWSysLab_tapir`
- `UWSysLab_specpaxos`
- `UWSysLab_NOPaxos`
- `dassl-uiuc_Skyros`

Paper text: `scratchpad/cat4/papers/skyros.txt`.

Overlap note: VR is leader-based and equivalent to Multi-Paxos. It is listed here because the brief asked for "VR Revisited academic implementations with specs". Deduplicate against the leader-based agent.

## VR Revisited, UWSysLab C++ implementation

### Paper and spec
- Protocol: B. Liskov, J. Cowling. "Viewstamped Replication Revisited." MIT TR, 2012.
- **Spec from the same lab as the implementation:** `proof/VR.tla` in https://github.com/UWSysLab/tapir.
  - 763 lines, written by A. Szekeres (a NOPaxos co-author), last modified 2015. Added to the repo at commit `c50d906a` (repo head 2026-03-11); the file itself dates from 2017.
  - Models normal operation, view change (StartViewChange/DoViewChange/StartView), replica failure and recovery (Recovery/RecoveryResponse), and state transfer.
  - Invariant `FaultTolerance`: every successful operation is in the log of some replica in every quorum whose members are all NORMAL or VIEW-CHANGING.
  - Bounded by `max_vc`, `max_req` and `max_c`. It `EXTENDS TLAPS`, but I found no proofs in the file.
- The same directory has `IR.tla`, `IR_consensus.tla` and `TAPIR.tla` for TAPIR, which are transactional and out of scope.

### Implementation
- The same VR code lives in three repos:
  - `UWSysLab/specpaxos` (commit `c73aaf64`, 2016, 132 stars);
  - `UWSysLab/NOPaxos` (`vr/`, 1,773 lines, commit `7d77d25a`, 2020);
  - `UWSysLab/tapir` (`replication/vr/`, about 1.3K lines, 428 stars, pushed 2026-03-11).
- C++ with libevent, UDP and protobuf; single-threaded. It has optional batching and **no disk** (VR's diskless recovery).
- Published numbers are baseline numbers only, from the NOPaxos paper, Fig. 5 (5 replicas, 10 GbE, null RPC; approximate):
  - Paxos (VR) about 50K ops/s at 240 µs;
  - with batching about 190K ops/s at 385–907 µs.

  The Skyros paper also uses this code as its "Paxos" baseline (AWS m5zn).

### Verdict: **Optional (fallback)**
There is a spec plus implementation pair from one lab, the code is single-threaded and transport-bound, and it is easy to beat. But VR is Paxos-family and has no paper of its own with performance claims; it only ever appears as a baseline. Better used as the stepping stone to NOPaxos or Skyros, which are built on this exact code.

## Skyros

### 1. Paper
- A. Ganesan, R. Alagappan, A. Arpaci-Dusseau, R. Arpaci-Dusseau. "Exploiting Nil-Externality for Fast Replicated Storage." SOSP 2021. Extended version in ACM TOS 2022.
- Nilext (nil-externalizing) updates, such as a blind put, are made durable at a supermajority in 1 RTT, recorded in a separate *durability log*. They are ordered and executed lazily by the VR leader, and only when a read externalizes the state.
- View change must reconstruct the order of pending updates from the durability logs. It uses a graph built from ⌈f/2⌉+1 agreement on the order.
- Variants: Skyros-Comm (adds commutativity) and Skyros-Adapt.

### 2. Spec
- The paper (§4.7) says: "We have modeled the request-processing and view-change protocols in Skyros, and model checked them. We explored over 2M states." It mentions deliberately injected threshold bugs that the checker catches.
- **The model is not published.** It is not in https://github.com/dassl-uiuc/Skyros, and I did not find it anywhere else.
- The paper does not name the modelling language in the text I extracted.

### 3. Implementation
- Repo: https://github.com/dassl-uiuc/Skyros, commit `f79256c138bf79649d8618fe0c33356f253d6e33`, last push 2022-11-03, 7 stars.
- C++, forked from UWSysLab NOPaxos's VR. About 8.1K lines of C++ plus 2.4K of headers, which covers both `src/skyros` and the `src/paxos` baseline.
- Depends on folly (pinned commit), libevent and protobuf.
- Benchmark: 5 replicas on AWS m5zn bare metal, f=2 and supermajority 4. Workloads are microbenchmarks, YCSB and RocksDB.
- Durability: like VR, log entries are not written synchronously to disk; only view information is on disk.
- **Published numbers:** Skyros and batched Paxos both reach about 3x the throughput of unbatched Paxos. At about 100 Kops/s, Skyros has 3.1x lower latency than Paxos. Other results: 2x throughput at low non-nilext fractions, and 2x throughput over Paxos and Curp-c for record appends. Exact peak values are only in the figures.

### 4. Prior verification
- Only the authors' unpublished model checking.

### 5–6. Verdict: **No, unless the authors release the model.**
Skyros's idea (a durability log that is later ordered) is a nice ghost-log target, and its baseline is the same transport-bound VR code. But no formal spec is published, so we would have to write it from pseudocode. That contradicts the "authors' published spec" criterion, and the durability-log reconstruction is the hardest part to get right.

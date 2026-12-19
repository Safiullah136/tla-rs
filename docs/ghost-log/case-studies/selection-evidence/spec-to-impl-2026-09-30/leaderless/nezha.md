# Nezha (VLDB'23): fast path via deadline-ordered multicast

Leader-based, so it is at the edge of this slice. It is included because it is a fast-path protocol with both an authors' TLA+ spec and a high-performance artifact. It may overlap with another slice.

## 1. Paper
"Nezha: Deployable and High-Performance Consensus Using Synchronized Clocks", PVLDB 16(4), 2023. J. Geng, A. Sivaraman, B. Prabhakar, M. Rosenblum. Tech report arXiv 2206.03285.
- DOM (deadline-ordered multicast): senders tag requests with deadlines in software-synchronized time, and receivers release them in deadline order.
- The fast path commits in 1 RTT through a proxy when a super-quorum's hashes match. The slow path goes through the leader.
- Recovery is **diskless**, VR-style (stable storage only distinguishes first launch from reboot).

## 2. Spec
- **By the authors**: `docs/Nezha.tla`, 1,499 lines, in New-Consensus-Concurrency-Control/Nezha (Appendix I of the tech report).
- Bounds: MaxTime=3, MaxReqNum=1, MaxViews=3.
- Invariants include Durability ("committed requests always survive failure"), Consistency (committed history stable across views) and Linearizability-related checks.
- Model-checked with TLC per the paper ("model-checked TLA+ specification"). No mechanized proof.
- The spec is fairly concrete: it models time, proxies-as-clients and view change.

## 3. Implementation
- C++ with Bazel 5.2. Repo `New-Consensus-Concurrency-Control/Nezha` (formerly Steamgjk/Nezha): HEAD `8db31f0` (2023-09-19), 144 stars.
- Core `replica/`, `proxy/`, `client/`, `lib/`, `proto/`: 4.7K code lines (cloc). Build not attempted (needs Bazel 5.2).
- No fsync on the normal path (diskless). The paper also evaluates a disk-based variant against Raft (§9.10).
- Published (Google Cloud; n1-standard-16 replicas, n1-standard-32 proxies):
  - throughput a **median of 5.4x better** than baselines (range 1.9–20.9x: Multi-Paxos, Fast Paxos, Raft, NOPaxos-optimized, Domino, TOQ-EPaxos);
  - latency a median of 2.3x better;
  - Nezha-Non-Proxy 187.8K req/s at 3 replicas, falling to 148.7K as replicas grow;
  - Raft-1 on GCP persistent disk only 4.5K req/s.

## 4. Known bugs / verification
None published that I found. No mechanized proof. A follow-up by the same first author is Tiga (SOSP'25, transactions; repo New-Consensus-Concurrency-Control/Tiga).

## 5. Feasibility
- The protocol is VR-like (a log!), which suits ghost-log refinement very well. The fast path adds per-request hash checks and deadline ordering; clocks affect performance only, so safety must not depend on them.
- The authors' spec is concrete, so we would abstract it (drop time, proxies and hashes into abstract "early-buffer order").
- Headroom is unclear: the C++ implementation is already optimized, multithreaded and uses proxies.
- The benchmark needs software clock sync (they use Huygens-class accuracy; chrony is weaker) and a multi-VM cloud setup.

## 6. Verdict: **Optional**
A strong artifact with an authors' TLA+ spec and log-shaped state. But it is leader-based, the benchmark depends on clock-sync infrastructure and proxy VMs, and it would be a hard target to beat because its implementation is already tuned. Worth considering if the leader-Paxos slice does not produce something better.

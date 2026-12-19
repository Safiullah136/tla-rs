# Nezha (Deadline-Ordered Multicast consensus)

Surveyed 2026-09-30. Clone: `scratchpad/cat4/repos/NCCC_Nezha`. Paper text: `scratchpad/cat4/papers/nezha.txt`.
Overlap note: Nezha is leader-based, VR/NOPaxos-derived, with a Fast-Paxos-style fast path. The leader-based Paxos agent may also list it.

## 1. Paper
- J. Geng, A. Sivaraman, B. Prabhakar, M. Rosenblum. "Nezha: Deployable and High-Performance Consensus Using Synchronized Clocks." PVLDB 16(4), 2023. Tech report: arXiv 2206.03285.
- The key idea is Deadline-Ordered Multicast (DOM).
  - Using software clock sync (Huygens), a proxy stamps each request with a deadline equal to its send time plus an estimated one-way delay.
  - Replicas release requests in deadline order.
  - Fast path: a super-quorum of matching fast-replies, compared through incremental log hashes.
  - Slow path: the leader's log order plus f follower acks.
  - Stateless proxies do the quorum checks.
  - Recovery is diskless, using crash vectors. The paper also evaluates a disk-based variant.
- Correctness does not depend on clock accuracy; only performance does.

## 2. Spec
- **Authors' TLA+:** `docs/Nezha.tla` in the repo, 1,499 lines, first added 2022-08-01. A PDF rendering and a recovery pseudocode note are alongside.
- The paper states "We modeled the whole protocol in TLA+ and checked the 3 properties in TLA+ Toolbox." The tech report, Appendix B, has a hand proof.
- Modelled: client/proxy, fast and slow replies, index sync, missed-entry fetch, view change (ViewChangeReq/ViewChange/StartView), sync (SyncPrepare/SyncRep/SyncCommit), crash-vector recovery, and state transfer.
- Invariants:
  - `Durability`: committed stays committed in higher views.
  - `Consistency`: same history, compared through leader reply hashes.
  - `Linearizability`: again only "no two requests committed in the same slot".
  - `SyncSafety` exists but is commented out.
- **Bounds are very small:** `MaxTime == 3`, `MaxReqNum == 1` (one request per client), `MaxViews == 3`. No `.cfg` is shipped.
- Its structure and message names clearly derive from `NOPaxos.tla`.
- Third-party: `Cjen1/consensus-tlaplus/msfp/Nezha.tla` (Chris Jensen, 2024) exists. I did not analyse it.

## 3. Implementation
- Repo: https://github.com/New-Consensus-Concurrency-Control/Nezha, commit `8db31f04af481738bb7782e8535373003555c421`, last push 2023-09-19, 144 stars, C++ built with Bazel 5.2.
- Size excluding docs and third-party: about 3.5K lines of C++ plus 1.2K lines of headers, across `replica/`, `proxy/` and `client/`.
- Multi-threaded, using libev, ConcurrentMap and ConcurrentQueue. The README says the refactored code is faster than the paper version and that new numbers "will be updated soon"; they never were.
- I did not attempt a build; it needs Bazel 5.2.
- Clock sync: expects Huygens / TTCS (`ttcs-agent.cfg`). That is a commercial product (Clockwork.io).
- Benchmark: GCP. Clients on n1-standard-4, replicas and the NOPaxos sequencer on n1-standard-16, proxies on n1-standard-32, one zone. Null application, 3 replicas, closed- and open-loop. Scripts: `scripts/launch.py` and `scripts/analysis.py`; they are GCP-only.
- **Published numbers:**
  - Fig. 6 (approximate): Nezha about 190–200K req/s closed-loop, with latency in the low hundreds of µs.
  - Baselines: Multi-Paxos, Fast Paxos and NOPaxos. The authors used the UWSysLab NOPaxos repo code, modified for the cloud.
  - Headline: median 5.4x throughput over the baselines (range 1.9–20.9x), and 2.55x throughput over NOPaxos-Optim in the WAN test.
  - Redis application: 1.9x Multi-Paxos, 1.3x NOPaxos, within 5.9% of unreplicated.
  - Disk-based Nezha is compared against Raft.
- Durability: diskless by default, with an optional disk-based variant.

## 4. Known issues and prior verification
- The authors' TLA+ is TLC-checked at tiny bounds.
- A. Jesse Jiryu Davis's review (emptysqua.re/blog/review-nezha) observes that the commutativity optimization gives only *per-key* linearizability, not whole-database linearizability. Nezha only claims per-key.
- I found no published safety bug.

## 5. Feasibility
- **Spec/proof:** heavy. The protocol has:
  - two commit paths;
  - hash-based log-equality checks, which need an abstraction of incremental hashing;
  - early-buffer and late-buffer handling;
  - crash-vector diskless recovery.

  We could drop commutativity and keep a single-key or whole-log order.
- **Headroom:** moderate to large. Their replicas are multi-threaded C++ on 16 vCPUs and reach about 200K req/s. A single-threaded Rust core with batched I/O can plausibly match or beat that, but not by a big margin unless we also shard.
- **Risks:**
  - The Huygens dependency: the fast-path ratio collapses with chrony-grade sync, and reproducing their setup needs a Huygens licence or a PTP-capable NIC.
  - Spec size.
  - The repo has been dormant since 2023.
  - The GCP-only scripts.

## 6. Verdict: **Optional (strong third choice)**
Nezha has a full-protocol TLA+ spec from the authors, runs on commodity cloud VMs, and is recent, with a reusable benchmark harness. But the spec is large, it was model-checked at trivially small bounds, and fast-path performance depends on a commercial clock-sync service. It is a better "stretch" case than a first case study. If NOPaxos is chosen, Nezha is its natural follow-up, because the specs share structure.

# CURP (NSDI'19)

## 1. Paper
"Exploiting Commutativity For Practical Fast Replication", NSDI 2019. Seo Jin Park, John Ousterhout. arXiv 1710.09921.
- Separates durability from ordering. Clients multicast updates to f **witnesses** in parallel with the master. The master executes speculatively and replies in 1 RTT if the witnesses accepted, meaning the update commutes with everything they currently hold.
- Backups sync asynchronously, in batches. Recovery replays witness contents.
- It is a front end to an existing primary-backup or consensus system, not a consensus protocol by itself.

## 2. Spec
- **No formal spec by the authors.** The paper has prose, an appendix discussion, and no TLA+ or proofs.
- Third-party: **xline-kv/Xline**, `crates/curp/tla+/curp.tla`, 263 lines, with a README and a PDF.
  - It specifies "the modified CURP… used in Xline", paired with Raft. Syncing and leader election are omitted.
  - The only property is `THEOREM Spec => []TypeOK /\ <>Stability`, checked with TLC.
  - Industrial (Xline, 716 stars), not by the CURP authors.

## 3. Implementation
- The paper implemented CURP in RAMCloud (C++, kernel-bypass/Infiniband-class networking) and in Redis.
- Results:
  - RAMCloud: write latency 13.8 µs → 7.3 µs (only 0.4 µs over unreplicated RAMCloud). Write throughput rose 4x per the abstract; the introduction says 3.8x.
  - Redis: durability and consistency at "similar performance as the current non-durable Redis".
- **I could not find the CURP code publicly.**
  - PlatformLab/RAMCloud master (`b1866af`, 2019-10-16, 504 stars) has no witness or CURP files. I listed the tree.
  - None of RAMCloud's ~30 branches is named for CURP.
  - The author's GitHub (seojinpark) has no RAMCloud or Redis CURP fork.
- Reimplementations:
  - `imdea-software/swiftpaxos/curp` (Go, 1,984 lines, "CURP implemented over N2Paxos");
  - Xline's Rust `curp` crate (industrial).

## 4. Known bugs / verification
None published that I found. Tollman et al. discuss CURP only as related work.

## 5. Feasibility
- The protocol is conceptually simple and log-shaped: master log plus witness sets. That suits ghost-log refinement well.
- But the authors' implementation is not available, and the headline numbers depend on RAMCloud's kernel-bypass microsecond RPC stack. Reproducing "their benchmark" would need that stack and matching NICs.
- With no spec, we would write one; that part is easy.

## 6. Verdict: **No**
There is no authors' spec and the implementation is not public (as far as I could find), and the benchmark is tied to RAMCloud's specialized networking. If a CURP-style fast path is wanted, SwiftPaxos (which has both CURP and SwiftPaxos implementations plus proofs) is the better entry point.

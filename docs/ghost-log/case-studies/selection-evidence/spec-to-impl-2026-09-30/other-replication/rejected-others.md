# Other candidates checked and rejected (short notes)

Surveyed 2026-09-30. Clones are under `scratchpad/cat4/repos/`.

## CRAQ and chain-replication variants
- **CRAQ:** J. Terrace, M. J. Freedman. "Object Storage on CRAQ." USENIX ATC 2009.
  - Authors' code: https://github.com/jterrace/craq, commit `c394900b`, last push 2012-02-09, 38 stars. It is C++ on tame/sfslite, and it vendors ZooKeeper 3.1.1, libconfig and more; with the vendored code it totals about 1.4M lines.
  - **No formal spec** from the authors; only pseudocode and prose.
  - Third-party TLA+ specs of chain replication exist. GitHub code search finds course projects such as `Aman-Hassan/COL862_Mini_Project` and `codenet/col862`, and one of our own test specs in `stonysystems/tla-rs`. I found none for CRAQ by its authors.
  - The authors of Hermes re-implemented CRAQ over RDMA (`rCRAQ` in ease-lab/Hermes and vasigavr1/CRAQ).
  - Verdict: **No.** There is no authors' spec, the original code is 2009-era and hard to build, and the only modern implementations are RDMA re-implementations by third parties. The spec would be easy to write (chain replication is simple), but the "beat the authors" half would be meaningless.
- **HyperDex value-dependent chaining:** https://github.com/rescrv/HyperDex (1,404 stars, last push 2024-05-21, C++). No formal spec found. It is a large system (HyperDex plus the Replicant coordinator). **No.**
- **ChainPaxos:** Fouto, Preguiça, Leitão. "High Throughput Replication with Integrated Membership Management." USENIX ATC 2022. Code: https://github.com/pfouto/chain (Java, 7 stars, last push 2023-03-13). No formal spec found in the repo or paper search. It is Paxos-family. **No** (or pass it to the Paxos agent).
- **NetChain (NSDI'18), Harmonia (VLDB'20), HyperLoop:** these need programmable switches or RDMA NICs. **No.**

## Viewstamped-style academic systems needing special networks
- **Speculative Paxos (NSDI'15):** https://github.com/UWSysLab/specpaxos (commit `c73aaf64`, 2016). It needs Mostly-Ordered Multicast, which relies on network configuration and a root serialization switch, and throughput collapses above 0.5% packet loss (NOPaxos paper, Fig. 7). I found no formal spec in the repo; I did not check the tech report. **No.**
- **HovercRaft (EuroSys'20):** Raft (excluded by the user) and uses a P4 switch or R2P2. **No.**
- **NOPaxos:** see `nopaxos.md`. It is kept because it ships an end-host software sequencer.

## Zab academic variants
- The only academic Zab implementation with published performance that I found is the RDMA "rZAB" from the Hermes and Odyssey authors (`vasigavr1/Zookeeper`, commit `d5054b6b`, 2025-04-01, which also holds Multi-Paxos). It has no formal spec.
- TLA+ models of Zab and ZooKeeper exist (for example the multi-grained ZooKeeper specs, arXiv 2409.14301), but they target Apache ZooKeeper, not an academic implementation. **No.**

## Derecho (TOCS 2019)
- S. Jha, J. Behrens, T. Gkountouvas, M. Milano, W. Song, E. Tremel, R. van Renesse, S. Zink, K. Birman. "Derecho: Fast State Machine Replication for Cloud Services." ACM TOCS 36(2), 2019.
- Spec and proofs:
  - The TOCS paper has hand proofs.
  - Birman's project page says the proofs were also checked in Ivy. **I could not find the Ivy files publicly.**
  - A DistAlgo executable specification with runtime checking exists: K. Shivam, V. Paladugu, Y. A. Liu (Stony Brook), arXiv 2305.12040, 2023. It found and fixed several issues in the published pseudocode.
- Implementation: https://github.com/Derecho-Project/derecho (commit `ddbb3226`, pushed 2026-07-23, 209 stars). About 45K lines of C++, built around the SST (RDMA one-sided writes); TCP is supported through LibFabric.
- **No.** It is enormous (virtual synchrony, SST predicates, view change and persistence) and RDMA-first. Its performance claims (multi-GB/s RDMA multicast) are not reachable by a single-threaded kernel-socket core.

## Shared logs
- **Scalog (NSDI'20):** https://github.com/scalog/scalog (commit `cdc29ba5`, 2020-10-11, 31 stars, Go, about 4.5K lines excluding vendor). The ordering layer uses etcd Raft (`order/raft.go`). No formal spec found. The headline of 52M records/s partly comes from emulation. **No.**
- **Corfu / CorfuDB:** industrial Java (VMware), 668 stars. I found no academic spec plus implementation pair. **No.**
- **Delos / virtual consensus (OSDI'20):** closed source (Meta). **No.**
- **LazyLog (SOSP'24 best paper):** https://github.com/dassl-uiuc/LazyLog-Artifact (48 stars, 2025-04-28, C++). It uses RDMA, and I found no formal spec in the repo or the paper text. **No.**
- **Embarcadero** (`jaewan/Embarcadero`, 3 stars): has TLA+ specs, but I found no paper or venue. It is noted only as noise.

## CURP (NSDI'19)
- Park and Ousterhout, implemented in RAMCloud and Redis. I found no formal spec. RAMCloud's fast transports assume InfiniBand or DPDK. **No.**

## BFT (crypto boundary)
- **HotStuff:** Yin, Malkhi, Reiter, Gueta, Abraham, PODC 2019.
  - Authors' libhotstuff: https://github.com/hot-stuff/libhotstuff (commit `34aa5079`, 2021-09-29, 293 stars). About 3.7K lines of C++ plus the salticidae network library and secp256k1.
  - No authors' formal spec. There are many third-party specs, for example `leandernikolaus/hotstuff-ivy` (Ivy plus TLA+), and HotStuff descendants such as LibraBFT/DiemBFT have been verified elsewhere.
  - Evaluated on AWS c5.4xlarge, reporting throughput comparable to BFT-SMaRt.
- **Narwhal/Tusk:** Danezis, Kokoris-Kogias, Sonnino, Spiegelman, EuroSys 2022.
  - https://github.com/asonnino/narwhal (commit `f5145b72`, 2024-10-12, 116 stars). About 4.9K lines of Rust on multi-threaded tokio, with ed25519-dalek and RocksDB storage.
  - No authors' formal spec, only paper proofs.
  - Evaluated on m5.8xlarge instances across 5 AWS regions: Narwhal-HotStuff above 130K tx/s at under 2 s latency, Tusk about 160K tx/s at about 3 s, and up to 600K tx/s with more workers.
- **Tendermint:** the TLA+ specs are by Informal Systems and the implementation is industrial CometBFT. **MinBFT:** needs a trusted USIG, meaning SGX.
- Verdict on BFT: **No** for a first study.
  - Signature verification dominates the cost and would sit in a trusted crypto boundary.
  - The benchmarks are WAN and multi-threaded.
  - The academic implementations have no authors' formal specs.

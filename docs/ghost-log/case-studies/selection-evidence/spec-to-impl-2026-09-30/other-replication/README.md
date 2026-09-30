# Other academic replication protocols: survey for a ghost-log refinement case study

Surveyed 2026-09-30. This slice covers non-Raft protocols outside the leader-based and leaderless Paxos families. Several entries (NOPaxos, Nezha, VR) are VR-derived and leader-based; they are flagged so the caller can deduplicate.
- Clones: `../../repos/`.
- Downloaded papers and extracted text: `../../papers/`.
- Star and push data come from `gh api repos/o/r` on 2026-09-30.

Files:
- `nopaxos.md`
- `rabia.md`
- `nezha.md`
- `hermes-family.md` (Hermes, Kite, Odyssey, Zeus)
- `vr-and-skyros.md`
- `gryff.md`
- `rejected-others.md` (CRAQ and chain variants, HyperDex, ChainPaxos, SpecPaxos, HovercRaft, Zab, Derecho, Scalog/Corfu/Delos/LazyLog, CURP, HotStuff, Narwhal/Tusk, Tendermint, MinBFT)

## Summary table

"approx" means the value was read off a figure. "MC" means model-checked with TLC. An impl size given as "C 7.9K" means about 7,900 lines of C.

| Protocol | Paper | Spec: source, form, status | Impl: lang, repo, activity | Published perf. | Durability | Hardware | Headroom for us | Prior verification | Verdict |
|---|---|---|---|---|---|---|---|---|---|
| **NOPaxos** | Li et al., OSDI'16 | Authors' TLA+ `UWSysLab/NOPaxosTLA` (648 lines, full protocol incl. view change and sync). MC only. The "Linearizability" invariant is really slot agreement | C++ about 5K lines. `UWSysLab/NOPaxos` @7d77d25a, 138 stars, last push 2020-11 | about 240K ops/s null RPC, 5 replicas, 10 GbE (approx, Fig. 5), 111 µs. The same with an end-host sequencer, +36% latency | None (in-memory, VR-style) | OUM sequencer. The Cavium/switch setup is optional; a software end-host sequencer ships in the repo | **High.** Single-threaded libevent/UDP/protobuf; equal to the unreplicated baseline, so transport-bound | Authors' TLA+. Third-party Ivy proof of the normal case and gap agreement only (Yuen 2022) | **Recommended (conditional)** |
| **Rabia** | Pan et al., SOSP'21 | Authors' Ivy (384 lines) + Coq (247 lines) proof of the Weak-MVC core. **Proved**, one instance only. SMR layer is pseudocode only | Go about 4.6K lines. `haochenpan/rabia` @bcc5545f, 47 stars, last push 2023-03. Builds locally | about 400–450K req/s batched, 3× e2-highmem-4 on GCP (approx, Fig. 4a). 2.5K req/s unbatched | None (fail-stop) | Commodity cloud VMs | **High.** Go, no pipelining | Authors' Ivy + Coq | **Recommended** |
| **Nezha** | Geng et al., PVLDB'23 | Authors' TLA+ `docs/Nezha.tla` (1,499 lines, full protocol). MC at tiny bounds (MaxReqNum=1, MaxViews=3) | C++ about 4.7K lines, Bazel. `New-Consensus-Concurrency-Control/Nezha` @8db31f04, 144 stars, last push 2023-09 | about 190–200K req/s, 3 replicas on GCP n1-standard-16 (approx, Fig. 6). 1.9–20.9x over the baselines | Diskless (a disk variant is also evaluated) | Commodity cloud, but **Huygens clock sync** (commercial) for fast-path performance | Medium. Their replicas are multi-threaded | Authors' TLA+. A review notes per-key linearizability only | **Optional** |
| **Hermes** | Katsarakis et al., ASPLOS'20 | Authors' TLA+ `tla/Hermes.tla` (265 lines) + `HermesRMWs.tla` (251 lines). Single key, membership oracle, no values. MC at 3 nodes, version ≤ 3. No linearizability invariant | C 7.9K lines. `ease-lab/Hermes` @949229c2, 176 stars, last push 2024-03. Builds with `-fcommon` | 985 / 770 / 72 MReq/s at 0 / 1 / 100% writes, 5 nodes × 20 cores | None | **RDMA** (56 Gb InfiniBand; RoCE flag) | **None realistic.** RDMA many-core baseline | Authors' TLA+ only | **Optional (spec showcase); No for "beat"** |
| VR (UWSysLab) | Liskov & Cowling, 2012 TR (protocol); implementation is a baseline in the NOPaxos and Skyros papers | Same-lab TLA+ `tapir/proof/VR.tla` (763 lines; normal case, view change, recovery). MC, bounded | C++ about 1.8K lines. specpaxos / NOPaxos / tapir (tapir: 428 stars, pushed 2026-03) | about 50K ops/s, and about 190K batched (NOPaxos paper, approx) | None | Commodity | High | Same-lab TLA+ | Optional (fallback; Paxos-family overlap) |
| Skyros | Ganesan et al., SOSP'21 | Model-checked (over 2M states), **model not published** | C++ about 10K lines (VR fork). `dassl-uiuc/Skyros` @f79256c1, 7 stars, 2022-11 | About 3.1x lower latency than batched Paxos at about 100 Kops/s (m5zn) | Durability log, but not synchronously on disk | Commodity (AWS) | High | Authors' unpublished MC | No (no published spec) |
| Gryff | Burke et al., NSDI'20 | **No formal spec.** Pseudocode + hand proof (the repo `.tla` is EPaxos's) | Go about 20K lines (EPaxos codebase). `matthelb/gryff` @faea8bf4, 8 stars, 2020-04 | p99 read about 56% of EPaxos. About 11.6K ops/s saturation on emulated WAN | None | Commodity | Low relevance (WAN-latency metric) | Hand proof | No |
| Kite / Odyssey | Gavrielatos et al., PPoPP'20 / EuroSys'21 | **No formal spec** (informal proof sketch) | C over RDMA, `vasigavr1/*`, 2021–22 | Tens to hundreds of MReq/s on InfiniBand | None | RDMA | None | None | No |
| Zeus | Katsarakis et al., EuroSys'21 | Authors' TLA+ (4 files, 1,181 lines). MC | **No public implementation** | n/a | n/a | RDMA | n/a | Authors' TLA+ | No |
| CRAQ | Terrace & Freedman, ATC'09 | **No authors' spec** (third-party course TLA+ only) | C++ (tame/sfslite). `jterrace/craq`, 2012 | Not extracted | Via ZooKeeper config | Commodity | n/a (ancient) | None | No |
| Derecho | Jha et al., TOCS'19 | Hand proofs. Ivy claimed by the authors, **not found publicly**. DistAlgo spec by Liu's group (arXiv 2305.12040) | C++ about 45K lines. `Derecho-Project/derecho`, 209 stars, active 2026-07 | RDMA multicast in GB/s | Optional persistence | RDMA-first (TCP via LibFabric) | None realistic | DistAlgo runtime checking | No |
| Scalog / Corfu / Delos / LazyLog | NSDI'20 / NSDI'12 / OSDI'20 / SOSP'24 | **No formal specs found** | Go (Scalog uses etcd Raft), Java industrial, closed, C++ RDMA | 52M rec/s (Scalog, emulated) | Disk | Varies | — | None | No |
| NOPaxos-like with special networks (SpecPaxos, HovercRaft) | NSDI'15 / EuroSys'20 | SpecPaxos: none found in repo. HovercRaft: Raft | C++ | — | — | MOM network / P4 | — | — | No |
| BFT (HotStuff, Narwhal/Tusk) | PODC'19 / EuroSys'22 | **No authors' formal specs** (many third-party HotStuff specs in Ivy/TLA+) | C++ libhotstuff (293 stars, 2021); Rust narwhal (116 stars, 2024) | Comparable to BFT-SMaRt on c5.4xlarge; 130–160K tx/s over 5-region WAN | RocksDB (Narwhal) | Commodity, but crypto-bound | Low (crypto dominates) | Third-party only | No |

## Ranked top 3

1. **NOPaxos.** Authors' full-protocol TLA+; a single-threaded C++ replica whose throughput equals the unreplicated baseline (transport-bound on 10 GbE); and a software end-host sequencer in the repo, so no switch hardware is required.
   - *Biggest risk:* the OUM primitive (sequencer plus ordered-multicast routing) is an unverified environment assumption. The OSDI headline numbers used a Cavium/OpenFlow sequencer, so the comparison must be framed against the end-host-sequencer configuration, with unicast fan-out if the lab lacks IP multicast. Reviewers may also discount a network-assisted protocol.
2. **Rabia.** Non-Paxos; the authors machine-proved the core (Ivy + Coq); a small Go implementation without pipelining on commodity GCP VMs, so the headroom is obvious.
   - *Biggest risk:* the baseline is already seen as weak (no pipelining, compared against unoptimized Paxos), so a win may be discounted. Only one Weak-MVC instance is proved, so the SMR-layer spec (especially if we add pipelining) is entirely ours. Performance is sensitive to network stability, through NULL slots.
3. **Nezha.** Recent, runs on commodity cloud, authors' TLA+ of the whole protocol, and it shares structure with NOPaxos, which makes it a natural follow-up.
   - *Biggest risk:* fast-path performance depends on Huygens-grade clock sync (commercial). The spec is large, with two commit paths, hash-based log comparison and crash-vector recovery, and it was checked only at tiny bounds. The baseline replicas are multi-threaded on 16 vCPUs.

Honourable mention: **Hermes** has the cleanest spec for this method (per-key, small, authors' TLA+, refines an atomic register). Its RDMA many-core implementation cannot be beaten on its own benchmark by a single-threaded core on commodity Ethernet. This host does have a ConnectX-4 Lx 25 GbE RoCE NIC, and HermesKV builds here with `-fcommon`, so Hermes remains possible as a "verified Hermes" story rather than a "faster than Hermes" story.

## What I could not determine
- **Skyros:** the language and location of the model; it is not in the repo and I found no public copy.
- **Derecho:** whether the Ivy proofs are public. Birman's page claims them, and I found no link.
- Exact peak numbers where the papers give them only in figures: Rabia Fig. 4a, NOPaxos Figs. 5/6, Nezha Fig. 6, Skyros Fig. 8. The values above were read off rendered plots and are approximate.
- CRAQ's published ATC'09 numbers (not extracted). Whether Speculative Paxos's tech report contains a TLA+ spec (not checked). Whether ChainPaxos has an unpublished formal model.
- Runtime behaviour. I built HermesKV (with `-fcommon`) and Rabia locally but ran neither. The NOPaxos build stopped on a missing `libunwind-dev`. I did not build Nezha (Bazel 5.2) or Skyros (pinned folly).
- Whether the authors' TLA+ specs (NOPaxos, Nezha, Hermes) still pass TLC today: none ships a `.cfg` (a third-party NOPaxos `.cfg` exists), and I did not run TLC.
- Whether the lab has several RoCE-capable hosts (only this one was inspected), which is what running HermesKV or Odyssey locally would need.

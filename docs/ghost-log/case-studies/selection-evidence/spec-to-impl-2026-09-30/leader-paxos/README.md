# Leader-based Multi-Paxos variants and relatives: survey (2026-09-30)

Scope: an academic protocol with (a) a published abstract spec by the authors and (b) an unverified implementation by the authors with published performance numbers. The target is a ghost-log case study in which a verified Rust implementation tries to beat the authors' implementation on their own benchmark. Raft and IronFleet RSL are excluded.

Clones are under `scratchpad/cat4/repos/lp/` and papers (PDF plus text) under `scratchpad/cat4/papers/`. TLC runs are in `scratchpad/cat4/tlc/`. GitHub data comes from `gh api repos/o/r` on 2026-09-30.

## Notes

- `summerset-multipaxos-bodega-crossword.md`: Summerset/Vineyard MultiPaxos (+leases), Bodega (OSDI'26), Crossword, QuorumLeases.
- `compartmentalized-matchmaker.md`: frankenpaxos (VLDB'21, JSys'21).
- `paxi-wpaxos-pigpaxos.md`: Paxi (SIGMOD'19), WPaxos (TPDS'19), PigPaxos (SIGMOD'21). **Includes a TLC counterexample to the published WPaxos TLA+ spec** (`wpaxos-counterexample/`).
- `flexible-paxos.md`: FPaxos (OPODIS'16), TLA+ plus the 2026 Lean proof.
- `omnipaxos.md`: Omni-Paxos (EuroSys'23).
- `epaxos-codebase-family.md`: Mencius (OSDI'08), Paxos Quorum Leases (SoCC'14), SwiftPaxos (NSDI'24), SDPaxos (SoCC'18), Copilot (OSDI'20).
- `others-vr-vertical-skyros-mpcomplete.md`: VR Revisited, Vertical Paxos, Skyros (SOSP'21), MultiPaxos Made Complete (2024), Chand–Liu–Stoller TLAPS Multi-Paxos.

## Summary table

| Protocol | Paper | Authors' spec (form; checked/proved) | Implementation (lang; repo; activity) | Published performance | Durability | Optimization headroom vs. authors' impl | Prior verification | Verdict |
|---|---|---|---|---|---|---|---|---|
| **Summerset MultiPaxos (+leader leases)** | Baseline in Bodega (OSDI'26) and Crossword (arXiv'25); same TLA+ upstreamed to tlaplus/Examples MultiPaxos-SMR | **Yes.** TLA+/PlusCal, several levels: canonical 244 lines (refinement to ConsensusMulti); SMR-style 646 (Linearizability); leader-lease 1224 (lease safety + Linearizability). **TLC**, 3 replicas; lease model 11.2 B states, no error | Rust async/tokio; josehu07/summerset @ccb59a5; 19★, push 2026-09-08; multipaxos 2,958 LOC | Normalized curves; WAN CloudLab 5 sites and netem GEO; 1 ms batching | WAL, `logger_sync` fsync **off by default** | **Moderate**: already Rust and batched; the gains would come from its tokio channel pipeline, the fixed 1 ms batch timer and fsync-on runs | None mechanized | **Recommended** |
| **Bodega** | Hu, Arpaci-Dusseau ×2, **OSDI 2026** | **Yes.** PlusCal/TLA+ 1449 lines (+ refinement version 946 + RosterLeases 682); TLC **4.27 B states**, 3 nodes, 3 ballots, no error; paper proof in §4 and App. B | Same repo; bodega 3,119 LOC | Reads 5.6–13.1× faster than prior approaches (WAN); on par with seq-consistent etcd/ZK on YCSB | Same as above | Moderate; the benchmark is WAN-latency-bound | None | **Recommended (stretch)**: needs a lease/time proof |
| **Crossword** | Hu et al., arXiv 2509.07157 (no venue found) | TLA+ 761 lines, TLC 218 M states. **Spec and code bug fixed 2026-09-07** (cross-ballot shard loss); the TLC log predates the fix | Same repo; 3,739 LOC | Up to 2.3× over MultiPaxos/Raft; 1.32× on TPC-C (CloudLab, 1 Gbps with 4 ms netem) | Same | Low to moderate (bandwidth-bound) | None | Optional |
| **Compartmentalized MultiPaxos** | Whittaker et al., **VLDB 2021** | **No formal spec** (prose; relies on MultiPaxos + grid quorums) | Scala/JVM Netty; mwhittaker/frankenpaxos @c228409; 124★, push 2022-12; multipaxos pkg 3,674 LOC | AWS m5.xlarge. Unbatched: MultiPaxos 25k, Compartmentalized 150k cmd/s. Batched: 200k vs **800k** (~15 machines); unreplicated 1M | **None** (in-memory) | **Large** (JVM, and the baseline MultiPaxos is weak); the 800k target on 3–5 Rust nodes is ambitious but plausible | None (MultiPaxos core: IronRSL, Ivy, TLAPS) | **Optional (strong)**: best headline, but no authors' spec |
| Matchmaker Paxos | Whittaker et al., JSys 2021 (TR arXiv 2007.09468) | Pseudocode + **pen-and-paper proof**; no TLA+ | Scala; frankenpaxos (4,063 LOC) | Reconfiguration latency/throughput (AWS) | None | Large | None | Optional |
| **WPaxos** | Ailijiang et al., **TPDS 2019** | **Yes, but unsafe.** PlusCal/TLA+ 388 lines (paxi/tla); paper says "verified by model checking". **I found a TLC counterexample to its own `Safety` under the authors' constants**: 1b carries no votes, so a second leader overwrites a committed slot | Go; ailidani/paxi @6823d0b; 559★, push 2023-12; wpaxos 238 + paxos 520 LOC | 5 AWS regions WAN; latency vs locality | None | Large (HTTP clients, gob, no batching), but the benchmark is WAN-bound | None | Optional |
| **PigPaxos** | Charapko, Ailijiang, Demirbas, **SIGMOD 2021** | **None** | Go (Paxi fork); pigpaxos/pigpaxos @5f68199; 9★, push 2020-12; 1,182 LOC; builds in GOPATH mode | 25 × m5a.large: Paxos ~2k, PigPaxos **>7k req/s**; 5–9 nodes: up to ~16k | None | **Very large** (no batching, gob, HTTP) | None | Optional: a clean ghost-log fit (relay aggregation refines plain MultiPaxos), but the baseline is weak |
| Paxi MultiPaxos / FPaxos | Ailijiang et al., SIGMOD 2019 | None | Go; paxi | ~40 Kops/s at 3–5 nodes (measured by MultiPaxos Made Complete) | None | Very large | None | No (strawman) |
| **Flexible Paxos** | Howard, Malkhi, Spiegelman, **OPODIS 2016** | **Yes.** TLA+ 127 lines, **single-decree only**; TLC with 2–4 acceptors in CI + Apalache; **Lean 4 proof** of SafeValue/Safety (598 lines, Aug–Sep 2026) | C (LibPaxos3 fork); fpaxos/fpaxos-lib, **archived**, last commit 2018 | Single-core VM on mininet (10 Mbps, 20 ms RTT): 8 replicas, 198 → 264 req/s | LMDB optional (unstated) | Toy baseline | Ivy (Paxos Made EPR), Lean | No as standalone; fold its quorum generality into our MultiPaxos spec |
| Omni-Paxos | Ng, Haridi, Carbone, **EuroSys 2023** | **Yes.** PlusCal 553 lines (omnipaxos-tla); TLC with N=3, 3 proposals, 3 ballots (~20 min) | Rust sans-IO lib; haraldng/omnipaxos @e48d757; 224★, push 2026-09-25; 3,871 LOC. Artifact on Kompact/Scala (2023) | Throughput "on par" with Raft/MultiPaxos; claims are about partial-connectivity recovery (GCP e2-standard-8) | RocksDB persistent storage option | Limited (Rust, sync core) | None beyond TLC | Optional: Raft-like log protocol, and the claims are not about speed |
| Mencius | Mao, Junqueira, Marzullo, **OSDI 2008** | **None** (prose, pseudocode, TR argument) | Authors' implementation not public; third-party Go in efficient/epaxos (748 LOC, 635★, code from 2014) | Paper: DummyNet 3-site WAN | Optional fsync per command | Large (unbatched) | None | Optional |
| Paxos Quorum Leases | Moraru, Andersen, Kaminsky, **SoCC 2014** | **None** | Go; efficient/qlease (24★, 2014, 5 commits) | 5-region EC2 WAN read latency; LAN throughput | Optional | Large | None | No (subsumed by Bodega/Summerset) |
| SwiftPaxos | Ryabinin, Gotsman, Sutra, **NSDI 2024** | Pseudocode + **appendix pen proof** (14 invariants); no TLA+ | Go; imdea-software/swiftpaxos @35c6936; 25★, push 2026-08; swift/ 4,993 LOC | 13 EC2 regions; 16–29% lower latency than Paxos; up to 2.9× throughput | Optional | Moderate | None | No (dependency-graph protocol; WAN) |
| SDPaxos | Zhao et al., SoCC 2018 | Appendix proof only | Go; zhypku/SDPaxos (16★, 2018) | WAN | Optional | Large | None | No |
| Vertical Paxos | Lamport, Malkhi, Zhou, PODC 2009 | PlusCal in the paper (no file, no TLC claim) | None by the authors (Paxi vpaxos) | None | n/a | n/a | Ivy (Paxos Made EPR) | No |
| VR Revisited | Liskov, Cowling, MIT TR 2012 | Prose/pseudocode only (third-party TLA+ by Vanlightly and others) | None by the authors (VR baselines in UW specpaxos/NOPaxos, C++) | None by the authors | — | — | None | No |
| Skyros (VR-derived) | Ganesan et al., SOSP 2021 | Model checked (>2M states) per paper, **model not published** | C++ (dassl-uiuc/Skyros, 7★, 2022) | EC2; ~100 Kops/s range | View info only on disk | Moderate | None | Optional/No |
| MultiPaxos Made Complete | Liang et al., arXiv 2024 | Pseudocode only | C++/Go/Java/**Rust**; psu-csl/replicated-store (23★, 2025) | Go ~60 Kops/s on m5.2xlarge | RAM disk in the evaluation | Moderate | None | Optional (extra baseline only) |

## Ranked top 3

1. **Summerset MultiPaxos (+ leader leases), stretching to Bodega (OSDI'26).**
   - Why first: this is the only candidate where the *same authors* publish (i) model-checked TLA+ for the exact protocols, at several abstraction levels with linearizability checking, (ii) a maintained implementation of those protocols, and (iii) top-venue benchmarks. The comparison is Rust against Rust, so a win means "verified is as fast as or faster than unverified", with no language excuse.
   - **Biggest risk:** the headroom is only moderate, and their published benchmarks are WAN/netem, RTT-dominated, with 1 ms batching. The main win must come from LAN throughput and fsync-on runs, plus removing the fixed batch timer. Bodega additionally needs a time/lease-safety proof, which is new work.
2. **Compartmentalized MultiPaxos (VLDB'21, frankenpaxos).**
   - Why second: the largest measurable gap. Their batched MultiPaxos does ~200k cmd/s and Compartmentalized ~800k on ~15 JVM machines, so a batched zero-copy verified Rust MultiPaxos on 3–5 nodes could match or exceed that. Proxy leaders and batchers are natural ghost-log refinement targets.
   - **Biggest risk:** there is **no authors' formal spec** (we would write our own MultiPaxos + grid-quorum spec; allowed, but criterion (a) is weak). Also, the win could be attributed to JVM versus Rust, and the unmaintained sbt/Python AWS harness must be revived. Their numbers are in-memory only.
3. **WPaxos / PigPaxos (Paxi family).**
   - Why third: there are authors' implementations with a benchmark harness that is easy to run. The WPaxos TLA+ spec exists but is **unsafe** (TLC counterexample in `wpaxos-counterexample/`), which gives a good narrative: "authors' model-checked spec violates safety; our abstract spec is proved". PigPaxos's relay aggregation is a clean ghost-log showcase over an unchanged MultiPaxos spec.
   - **Biggest risk:** Paxi is a slow strawman (HTTP clients, gob, no batching, no persistence), so beating it proves little. WPaxos's headline benchmark is 5-region WAN, and PigPaxos's is 25 VMs.

Honorable mention: **Omni-Paxos** has authors' TLA+, an authors' Rust library and a EuroSys benchmark. It is ranked lower because its log protocol is Raft-like and its claims are about partial-connectivity liveness, not speed.

## Could not determine

- Absolute throughput numbers in the Omni-Paxos EuroSys'23 paper (ACM PDF returned 403; the DiVA full text was not retrievable).
- Absolute Paxi numbers in the SIGMOD'19 paper (the PDF was not retrievable). I used the PigPaxos paper and third-party MultiPaxos Made Complete numbers instead.
- Exact absolute throughput in the Bodega paper; it reports normalized throughput. Whether Summerset's published runs had `logger_sync` on (the default is off; the scripts pass only `batch_interval_ms`).
- Whether frankenpaxos ever had TLA+ in older history (only a depth-50 clone and the HEAD tree were checked; there is none at HEAD).
- Whether the Mencius authors' original implementation was ever released (I found none).
- Whether the Skyros model is available anywhere (it is not in the artifact repo).
- The Matchmaker Paxos venue (JSys 2021) is from memory, not re-verified.
- Builds: Paxi (`go build ./...`), SwiftPaxos, EPaxos/Mencius and QLease (GOPATH) build with go1.22. PigPaxos builds in GOPATH layout except `./cmd`. Summerset `cargo build -r --workspace` succeeds with rustc 1.98.0 (3m43s). frankenpaxos (sbt) and fpaxos-lib (cmake) were not attempted.

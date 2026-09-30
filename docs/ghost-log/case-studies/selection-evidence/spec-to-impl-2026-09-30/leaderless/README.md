# Leaderless, generalized and fast-path consensus: survey for a verified-and-faster case study

Surveyed 2026-09-30.
- Notes: `epaxos.md`, `rabia.md`, `tempo-atlas-fantoch.md`, `bpaxos.md`, `swiftpaxos.md`, `nezha.md`, `caesar.md`, `accord.md`, `curp.md`, `tapir-ir.md`, `others.md` (Fast Paxos, Generalized Paxos, Mencius, Gryff, Janus, M2Paxos, Tiga, Domino).
- Clones are in `../../repos/`; papers and extracted text are in `../../papers/ll/`.
- Star and push data come from `gh api repos/o/r` on 2026-09-30.

## Summary table

| Protocol | Paper | Spec (source, form, checked/proved) | Implementation (lang, repo, activity) | Published performance | Durability | Headroom | Prior verification | Verdict |
|---|---|---|---|---|---|---|---|---|
| **EPaxos / EPaxos\*** | SOSP'13 (Moraru, Andersen, Kaminsky); fixes: Sutra IPL'20, EPaxos* OPODIS'25 (Ryabinin, Gotsman, Sutra); re-eval NSDI'21 (Tollman, Park, Ousterhout) | Authors: `efficient/epaxos/tla+/EgalitarianPaxos.tla`, 718 lines, commit protocol only, per-instance Consistency only; no cfg shipped; **buggy** (single ballot). EPaxos*: arXiv anc `EPaxosCommitWithRecovery.tla`, 616 lines, **TLC-checked** (3 procs, F=E=1, 3 cmds); Agreement and Visibility; hand proofs | Go: efficient/epaxos `791b115` (2014), 635★, pushed 2021; protocol about 1.6K lines; **builds** (Go 1.22, GOPATH). Corrected versions: otrack/epaxos `858e4a7` (2024), swiftpaxos/epaxos (2026, builds). Rust port in fantoch | LAN, 16 B, 3/5 replicas: tens of K req/s (Fig. 5 axis to 50K); batched up to ~500K (Fig. 9); **sync-to-SSD below 1.8K req/s** (Fig. 7); WAN latency in 3/5 regions | Optional `-durable`: inline fsync per handler, no group commit; the store is **truncated on start** (no recovery) | **Large**: fsync inline, Go GC, polling executor, fixed 5 ms batching; Tollman documents throughput anomalies | None mechanized. Bugs: ballot (Sutra; Whittaker), dep-compaction (Whittaker 2021), recovery deadlock (EPaxos*), livelock (Tollman), open issues #10 and #23 | **Recommended (#1)** |
| **Rabia** | SOSP'21 (Pan, Tuglu, …, Tassarotti, Tseng, Palmieri) | Authors: **Ivy (384 lines) plus Coq (247 lines) machine-checked proof** of the Weak-MVC core; the SMR layer is only pseudocode | Go: haochenpan/rabia `bcc5545` (2023), 47★; about 4.6K lines; **builds**; artifact badges available/evaluated/reproduced | GCP, same zone, 3 or 5 VMs with 4 vCPUs: up to 1.5x EPaxos; roughly 100K+ req/s scale | None (in-memory) | Good: **no pipelining** in the implementation, Go | Ivy+Coq (core only) | **Recommended (#2)** |
| **Tempo** (+ Atlas) | EuroSys'21 (Enes, Baquero, Gotsman, Sutra); Atlas EuroSys'20 | **No formal spec**: pseudocode plus hand proofs (extended arXiv); the stateright model-checking crate is disabled | Rust: vitorenesduarte/fantoch `aea6e324` (2022-05), 133★; tempo.rs 1.5K lines, framework about 10K; **builds** (`cargo check`); multi-worker, parallel executors | Emulated-WAN cluster, 5 sites: **Tempo 230K ops/s** (CPU-bound), Atlas 129K, FPaxos 53K; PSMR up to 784K | None | Moderate: already Rust and parallel; our single-threaded core must win on per-core efficiency | None | **Optional (#3)**; Atlas: No |
| BPaxos | arXiv 2020 plus Berkeley thesis 2021 (Whittaker et al.), **not peer-reviewed** | Authors: `SimpleBPaxos.tla`, 301 lines, TLC (4 invariants plus a consistency property); modular (Paxos per vertex plus dependency service) | Scala: mwhittaker/frankenpaxos (2021), 124★ | LAN: BPaxos 45–50K vs EPaxos (Scala) about 30K cmds/s; about 500K batched | None | High (JVM) | None | Optional (use as the proof architecture) |
| SwiftPaxos | NSDI'24 (Ryabinin, Gotsman, Sutra) | Pseudocode plus **full hand proofs** (appendix); no TLA+ | Go: imdea-software/swiftpaxos `35c6936` (2026-08), 25★; swift/ 5.6K lines; also EPaxos, CURP, Fast Paxos, Paxos; builds | WAN only (13 EC2 regions): e.g. EPaxos 7.8K vs Paxos 6.3K ops/s; up to 2.9x throughput in YCSB | fsync code present in paxos/epaxos | Low relevance (WAN-latency-bound) | None | Optional |
| Nezha (leader plus fast path) | PVLDB'23 (Geng, Sivaraman, Prabhakar, Rosenblum) | Authors: `docs/Nezha.tla`, 1,499 lines, TLC-checked (Durability, Consistency, …) | C++/Bazel: New-Consensus-Concurrency-Control/Nezha `8db31f0` (2023), 144★; 4.7K lines | GCP: median 5.4x throughput over baselines; Non-Proxy 187.8K req/s | Diskless recovery | Low to medium (already tuned C++) | None | Optional (likely overlaps another slice) |
| Caesar | DSN'17 (Arun, Peluso, Palmieri, Losa, Ravindran) | Authors (Losa): PlusCal/TLA+ `Caesar4` in the appendix plus nano-o/Caesar; **TLC-checked** (up to 292M states) | The authors' Java code was **not found publicly**; fantoch caesar.rs is a reimplementation | EC2 5 regions: latency only (e.g. 90 vs 108 ms EPaxos at 30% conflict) | ? | n/a | None; Whittaker's unfinished counterexample draft | No |
| Accord | CEP-15 whitepaper (Apple/Cassandra), **not academic** | IMDEA `AccordSpec.tla`, 1,017 lines (2026, TLC: Agreement, Ordering, Acyclicity) | Java: apache/cassandra-accord (2026), 96★, **77K lines** | No clean published benchmark | Cassandra journal | n/a | Maelstrom testing | No |
| CURP | NSDI'19 (Park, Ousterhout) | **None by the authors**; Xline's 263-line TLA+ of a modified CURP | RAMCloud/Redis code **not found publicly**; reimplementations in swiftpaxos (Go) and Xline (Rust) | RAMCloud 13.8→7.3 µs, 4x write throughput | Witnesses plus async backups | n/a (needs kernel-bypass RAMCloud) | None | No |
| TAPIR / IR | SOSP'15, TOCS'18 (Zhang et al.) | Authors: `proof/IR.tla` 526, IR_consensus 833, TAPIR 272 lines; the "TLAPS proof" is `PROOF OBVIOUS` (a stub); TAPIR's invariant omits serializability | C++: UWSysLab/tapir `c50d906` (2026-03), 428★ | Retwis/YCSB-T: 3x throughput, 50% latency vs conventional | In-memory records; fsync only for the view number | n/a | **MIT (Chang, Tassarotti, Kaashoek, Zeldovich) verified PCR system "matches or exceeds TAPIR" (Iris Workshop 2025)** | No (already done) |
| Fast Paxos / Gen. Paxos / Mencius / Gryff / Janus | see others.md | Lamport TLA+ (FP, GP); FP verified in Ivy (Paxos Made EPR) | No authors' implementations (FP) or straw-man Go (GP, Mencius in efficient/epaxos) | GP below 1/4 of EPaxos | — | — | FP: Ivy | No |

## Ranked top 3

**1. EPaxos, built as EPaxos* (simple variant, n=3 and n=5), benchmarked against efficient/epaxos on SOSP'13 §7.3–7.6 (LAN throughput, durable, batching).**
- Why:
  - The most famous leaderless protocol.
  - It has an authors' Go implementation with published LAN and durable numbers, and obvious headroom (inline fsync with no group commit, write-only log, Go GC, polling executor).
  - A modern corrected TLA+ spec (EPaxos*, TLC-checked) is available to start from.
  - A well-documented history of bugs slipping past TLA+ and hand proofs, which makes a compelling motivation.
  - As far as I found, no mechanized proof of any EPaxos-family protocol exists.
- Also beat the corrected swiftpaxos/epaxos to pre-empt the "you beat a 2013 prototype" objection.
- **Biggest risk: proof effort.** Fast-ballot recovery plus the cross-instance Visibility invariant plus the execution-order theorem (SCC and seq order agrees across replicas) is likely 2–3x a Multi-Paxos proof. Mitigations:
  - restrict to the simple variant, where the fast quorum is n−1 (equal to the optimized size at n=3);
  - reuse BPaxos's modular decomposition;
  - leave dependency compaction out of the spec, since it is exactly where Whittaker's bug lives.

**2. Rabia, benchmarked against haochenpan/rabia on its SOSP'21 same-zone setup.**
- Why: log-shaped (slots), which fits ghost-log refinement best; the authors already machine-checked the core (Ivy+Coq); the implementation lacks pipelining; the benchmark runs on a few VMs in one zone with no WAN emulation.
- **Biggest risk: the story.** It is randomized and not Paxos-family, it is less known, and its performance relies on one-datacenter conditions. Our fastest optimization, pipelining, needs the spec to allow multiple outstanding slots and priority queues (the paper only sketches this). The SMR layer above Weak-MVC has no formal spec.

**3. Tempo, benchmarked against fantoch on the Tempo §6 cluster setup.**
- Why: a timestamp-based execution rule avoids EPaxos's graph and SCC proof; the authors' implementation is Rust, so beating it is the most convincing "verified and faster" claim; the harness is public.
- **Biggest risk: the performance target.** 230K ops/s is CPU-bound across a multi-worker, multi-executor Rust runtime, on a WAN-emulated multi-machine cluster with thousands of clients per site. A single-threaded verified core may not win on per-core efficiency alone, and there is no durability on their side to exploit. There is also no formal spec, so the stability invariant is new proof work.

Honorable mentions:
- **BPaxos**: the best spec architecture, but arXiv-only, with a disaggregated benchmark.
- **Nezha**: log-shaped, with an authors' TLA+ and strong numbers, but leader-based and dependent on clock sync; probably the leader or fast-path slice's call.

## What I could not determine
- **Exact EPaxos SOSP'13 throughput values.** They exist only as bar charts; I report the axis ranges (unbatched ≤50K, batched ≤500K, durable ≤1.8K req/s). Reading them needs the figure or a rerun.
- **Whether the original EPaxos TLA+ was ever model-checked by its authors.** No `.cfg` is shipped, and issue #6 asking for model parameters has been unanswered since 2015. tlaplus/Examples claims TLC-checked properties.
- **Public code** for the Caesar authors' Java implementation, Atlas's original Erlang/Java implementation, and CURP's RAMCloud and Redis implementations. I searched GitHub (the authors' accounts, RAMCloud branches); none was found.
- **The Dec 2025 efficient/epaxos issues #26–#29** (safety and liveness claims): unconfirmed, with no maintainer response. Issue #10 (fast-quorum check `> N/2`) is also unconfirmed.
- **The MIT PCR system** (verified, "matches or exceeds TAPIR"): I only found the Iris Workshop 2025 talk abstract, not the paper, venue or code.
- **Accord recovery linearizability bugs**: mentioned in a search snippet, not verified.
- **Builds not attempted**: Nezha (Bazel 5.2), TAPIR (make, C++), frankenpaxos (sbt), Xline. Verified builds: efficient/epaxos (Go 1.22, GOPATH), swiftpaxos (`go build ./...`), Rabia (`go build .`), fantoch (`cargo check -p fantoch_ps`).
- **Rabia absolute throughput per configuration**: it is in the figures; I extracted only "up to 1.5x EPaxos" and the ~101K req/s floor of the crash experiment.
- **Formal specs for Tiga, Domino and M2Paxos**: not examined beyond their existence (M2Paxos has a Losa TLA+).

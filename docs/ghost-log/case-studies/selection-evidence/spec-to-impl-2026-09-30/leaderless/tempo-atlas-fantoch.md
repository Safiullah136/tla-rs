# Tempo (EuroSys'21), Atlas (EuroSys'20), and the fantoch framework

## 1. Papers
- **Atlas**: "State-Machine Replication for Planet-Scale Systems", EuroSys 2020. V. Enes, C. Baquero, T. F. Rezende, A. Gotsman, M. Perrin, P. Sutra. Extended version arXiv 2003.11789.
  - EPaxos-like dependency-based leaderless SMR, parameterized by f. Fast quorums are ⌊n/2⌋+f.
  - Can take the fast path even when replies disagree: it unions deps, and the fast path holds if every dep was reported by ≥ f replicas.
  - Much simpler recovery than EPaxos.
- **Tempo**: "Efficient Replication via Timestamp Stability", EuroSys 2021. V. Enes, C. Baquero, A. Gotsman, P. Sutra. Extended version arXiv 2104.01142.
  - Leaderless and **timestamp-based**, not graph-based: each command gets a scalar timestamp (max of the proposals from a fast quorum).
  - A command executes once its timestamp is *stable*, meaning all commands with lower timestamps are known. Replicas detect stability through decentralized "promises".
  - Consensus on the timestamp runs per command, with Paxos-style recovery ballots.
  - Supports partial replication (PSMR, similar to Janus/one-shot transactions).
  - Targets predictable tail latency and high throughput.

## 2. Spec
- **No TLA+/Ivy/Coq spec by the authors** for either protocol. I searched the papers, the fantoch repo, GitHub and the web.
- What exists:
  - Precise pseudocode (Tempo Algorithms 1–4 plus the partial-replication and recovery appendices; Atlas Algorithm 1 plus recovery).
  - Rigorous **pen-and-paper proofs** in the extended versions: Tempo §C ("we have rigorously proved that Tempo satisfies the PSMR specification… we defer the proof to §C"), and Atlas' invariants with their proofs.
- `fantoch_mc` is a model-checking crate built on the `stateright` 0.20 model checker. It is **commented out of the workspace** (`Cargo.toml`), and the README says model checking is "coming soon".
- Known spec or protocol bugs: none found for Tempo or Atlas. EPaxos* (OPODIS'25) notes that Atlas-like and Caesar-like follow-ups do not reach the optimal (e, f) resilience; that is a limitation, not a bug.
- Prior mechanized verification: none found.

## 3. Implementation: vitorenesduarte/fantoch
- Rust. Pinned `aea6e324` (2022-05-24, the last commit; 2,273 commits in total). Last push 2024-03-01 (dependabot). 133 stars. MIT/Apache-2.0.
- Protocols in `fantoch_ps/src/protocol/`: tempo.rs 1548, atlas.rs 1143, caesar.rs 1748, epaxos.rs 969, fpaxos.rs 694 lines. The framework (`fantoch/`) is about 9.8K code lines; the whole workspace is about 24.7K (cloc). The Tempo paper says the framework is "33K lines of Rust".
- **Builds**: `cargo check -p fantoch_ps` succeeds with cargo 1.98 (27 s, warnings only).
- Architecture:
  - A protocol-agnostic "runner" with P parallel protocol **workers** and E parallel **executors**. Tempo's key clocks can be shared across workers (`fn parallel() -> KC::parallel()`).
  - A simulator for latency prediction.
  - `fantoch_exp` drives AWS/baremetal runs; the local cluster injects WAN delays.
- **Durability: none.** There is no `fsync`/`sync_all` anywhere in the repo.
- Batching is implemented; the paper says it helps Tempo only 1.3–1.6x.
- Atlas's original EuroSys'20 code was an Erlang server (3.7K SLOC) plus a Java client (3.1K SLOC). I could **not locate it publicly**. The EuroSys'21 numbers use the fantoch port.

**Published numbers** (Tempo paper §6):
- Testbeds: EC2 c5.2xlarge in 5 regions, and a local cluster (6 physical cores, 32 GB) with emulated WAN delays.
- Full replication, 5 sites, 2% and 10% conflicts, 4 KB payload, up to 16K clients per site (Fig. 7):

  | Protocol | Max throughput |
  |---|---|
  | FPaxos | 53K (f=1) / 45K (f=2) ops/s |
  | Atlas, 2% conflicts | 129K (f=1) / 127K (f=2) ops/s |
  | Atlas, 10% conflicts | 83K (f=1) / 67K (f=2) ops/s |
  | Caesar (idealized: executes on commit) | 104K / 32K ops/s |
  | **Tempo** | **230K ops/s**, independent of conflict rate and f, 4.3–5.1x FPaxos, CPU-bound at 95% |

- Partial replication vs Janus*: 385K / 606K / 784K ops/s with 2 / 4 / 6 shards.
- The Atlas paper (GCP, 13 regions) reports low-thousands of ops/s per WAN deployment (for example, 3.2K ops/s at 7 sites in an update-heavy workload).

## 4. Known bugs / prior verification
None found for either protocol. There are 313 fantoch issues, almost all dependabot; #311 is a "how to run?" question.

## 5. Feasibility for us
**Tempo spec.**
- We would write it ourselves from the pseudocode.
- Timestamps avoid EPaxos's dependency graph and SCC execution: commands execute in (timestamp, id) order once stable. That makes the execution-side proof far easier than EPaxos.
- The commit side still needs:
  - (i) per-command consensus on the timestamp, with a fast path (fast quorum ⌊n/2⌋+f; the fast path needs the max proposal to be reported by ≥ f replicas) and recovery;
  - (ii) the **stability** argument: once a timestamp is stable at a process, no command with a lower timestamp can commit later. It depends on promises and on how recovery picks timestamps, and it is a cross-command invariant of the same nature as EPaxos's Visibility.
- Model-checkable at 3–5 processes and 2–3 commands (my judgement; nobody has done it).
- Proof effort: somewhat below EPaxos* (no graph theorem), still well above Multi-Paxos.
- Fix full replication and drop PSMR for scope.

**Headroom.**
- Moderate, and structurally tricky for us. fantoch is already Rust, async/tokio, multi-worker, with parallel executors; the 230K ops/s is CPU-bound across all cores of a 6-core box.
- Our single-threaded protocol core would have to beat a parallel Rust implementation on per-core efficiency alone. That is plausible, since fantoch is a generic research framework with a lot of message cloning and channel hops, but not assured.
- fantoch has no durability, so our persistence advantages do not apply unless we add durability on both sides.

**Convincing?** Beating a Rust implementation by the authors, on their own harness, with a verified implementation would be very convincing, more so than beating 2013 Go. But the target is harder.

**Risks.**
- The benchmark is a WAN-emulated cluster with thousands of closed-loop clients per site, so we need to re-create their `fantoch_exp` setup (tc/netem-style delays, 5+ machines).
- The stability proof is novel work.
- The repo has been dormant since 2022.
- Atlas has no available original code.

## 6. Verdict
- **Tempo: Optional (rank 3 in this slice).** It has the best "their code is Rust too" story, execution is simpler than EPaxos, and a public harness exists. But there is no formal spec (only pseudocode and hand proofs), the benchmark needs a multi-machine WAN-emulation cluster, and their multi-core implementation is a hard target for a single-threaded verified core.
- **Atlas: No.** EPaxos-style graph execution with no original code available, and Tempo supersedes it in the same framework.

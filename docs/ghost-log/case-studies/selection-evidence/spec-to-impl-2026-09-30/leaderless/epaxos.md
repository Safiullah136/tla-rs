# EPaxos family: EPaxos (SOSP'13), Sutra's bug (IPL'20), EPaxos Revisited (NSDI'21), EPaxos* (OPODIS'25)

Surveyed 2026-09-30. Clones are under `scratchpad/cat4/repos/`; paper text is in `scratchpad/cat4/papers/ll/`.

## 1. Papers and what each adds

| Paper | Venue | Authors | What it adds |
|---|---|---|---|
| There Is More Consensus in Egalitarian Parliaments | SOSP 2013 | I. Moraru, D. G. Andersen, M. Kaminsky | Leaderless SMR. Each command gets its own instance owned by the replica that received it. Replicas agree on the command's dependency set (plus a `seq` number). The fast path takes 1 RTT to a fast quorum (f+⌊(f+1)/2⌋); the slow path adds an Accept round. Execution runs Tarjan SCC over the committed dependency graph, ordering by `seq` within an SCC. |
| A Proof of Correctness for Egalitarian Paxos | CMU-PDL-13-111, Aug 2013 (tech report) | same | Hand proofs and the appendix TLA+ spec. |
| On the correctness of Egalitarian Paxos | Information Processing Letters 156 (2020); arXiv 1906.10917 | P. Sutra | Shows that the TLA+ spec and the Go code use a single ballot variable (`bal`) where Paxos needs two (`bal`, `vbal`). Gives a 24-step, 3-replica run through consecutive partial recoveries in which p1 and p2 commit different `dep(c2)` ({c1} vs {}), which breaks linearizability. |
| EPaxos Revisited | NSDI 2021 | S. Tollman, S. J. Park, J. Ousterhout | Re-evaluation in the WAN (GCP, 5 regions). Median commit latency is optimal as claimed, but tail latency is more than 4x worse than Multi-Paxos under conflicts, and dependency chains can grow without bound (tail above 5 s, or livelock). Adds a bound on dependency chains and TOQ (Timestamp-Ordered Queuing: intentional delays keyed to synchronized clocks), which cuts conflicts by ≥50% and mean latency by up to 7.5%. **No formal spec.** |
| Making Democracy Work: Fixing and Simplifying Egalitarian Paxos (EPaxos*) | OPODIS 2025 (LIPIcs vol. 22); arXiv 2511.02743 | F. Ryabinin, A. Gotsman, P. Sutra | EPaxos* is a corrected and simplified EPaxos. It has a new recovery procedure (Recover → Validate → Waiting phases), covers the full (e, f) spectrum with n ≥ max{2e+f−1, 2f+1}, and comes with rigorous pen-and-paper proofs. It also reports a **new liveness bug**: EPaxos recovery can deadlock even with finitely many commands (paper §6, §E). **No implementation.** |

## 2. Specs

### 2a. Original EPaxos TLA+ spec (authors)
- Location: `efficient/epaxos` at `tla+/EgalitarianPaxos.tla`, 718 lines, added in commit `ab4dbea` (2013-10-24). The same file is in the appendix of CMU-PDL-13-111 and in Moraru's thesis (pp. 109–123). The copy in `matthelb/gryff/tla+/` is byte-identical.
- Content: the commit protocol only. It has Propose, Phase1Fast/Slow, Phase2, Commit, Prepare and TryPreAccept recovery. The `executed` variable is declared but never used, so execution is not modeled.
- Properties: `Nontriviality`, `Stability`, and `Consistency == ∀ i: Cardinality(committed[i]) ≤ 1`, which only says that each instance agrees with itself. The key interference invariant (Sutra's E2: of two conflicting committed commands, one is in the other's deps) **is not stated**.
- Checked or proved? The README says "model-checkable", and tlaplus/Examples lists nontriviality/stability/consistency as "checked with TLC". No `.cfg` file is shipped, and issue #6 (2015, "What are valid values for instantiating the TLA+ model?") is still open with no answer. The TLA+ has no proof; the tech report has only hand proofs.
- **Known bug**: the single-ballot bug (Sutra). Sutra says the counterexample lies in a state space too large for TLC, so he replays it with a history counter. His repro is `otrack/on-epaxos-correctness/tla+/CounterExample.{tla,cfg}` (commit `c3cc183`, 2019).

### 2b. EPaxos* TLA+ spec (Ryabinin/Gotsman/Sutra, written by Alexandre Siret)
- Location: arXiv 2511.02743 ancillary files, `anc/EPaxosCommitWithRecovery.tla` (616 lines), `.cfg` (30 lines) and `ExtraConfiguration.tla` (the conflict relation).
- Variables: `bal`, `abal` (the fix: the last ballot at which the process accepted), `phase`, `cmd`, `dep`, `initDep`, and the recovery bookkeeping (`Qvar`, `Ivar`, `recoveryPhase`, …).
- Invariants: `Agreement` (committed cmd and dep are equal at all processes), `Visibility` (for conflicting committed commands, one is in the other's deps), and `TypeInv`.
- Model-checked with TLC: Proc={1,2,3}, F=1, E=1, 3 commands (conflicts 1–3 and 2–3), `NumberOfRecoveryAttempts = 1`. The state space is bounded by limiting recovery attempts. Not proved in TLA+; the paper's appendix has hand proofs.
- This is the best available starting point for an abstract spec: Agreement and Visibility are exactly what an SMR execution layer needs.

### 2c. Other formal artifacts
- `alexis51151/epaxos-fix` (2021): `EgalitarianPaxosFix.tla` adds `vbal`. There is a partial TLAPS proof (1,099 lines) whose top-level `THEOREM Spec => ... Consistency` is not discharged. It was a student project with Sutra.
- `nano-o/Caesar` has `EPaxosLight.tla` (513 lines, Losa); see caesar.md.
- **I found no mechanized proof** (TLAPS/Ivy/Isabelle/Coq/Dafny/Verus) of EPaxos or EPaxos*, and no verified implementation. The Aug 2026 SoK on consensus verification (arXiv 2608.21935) does not mention any leaderless protocol.

## 3. Implementations

| Repo | Lang | Pinned commit | Last push | Stars | Protocol LOC | Notes |
|---|---|---|---|---|---|---|
| efficient/epaxos (authors) | Go (GOPATH-era) | master `791b115` (2014-01-20); branch `morethan5` `b8715a9` (2014-03-28) | 2021-08-15 | 635 | epaxos.go 1738 + epaxos-exec.go 156 + proto (cloc 1,610); whole repo 9.1K Go | Also contains Multi-Paxos, Mencius and Generalized Paxos. **Builds** with Go 1.22.2 in GOPATH mode (`GO111MODULE=off go build server master client`, rc 0). |
| otrack/epaxos (Sutra's fix) | Go | `858e4a7` (2024-08-28) | 2024-08-28 | 19 | cloc 1,459 | Header lists its changes: "add vbal variable (TLA spec. is wrong)", "fix N=3 case", "remove checkpoints", "must run with thriftiness on (recovery is incorrect otherwise)". Also fixes TryPreAcceptReply counting (the same bug as efficient/epaxos issue #23). Also has Flexible Paxos. |
| imdea-software/swiftpaxos | Go modules | `35c6936` (2026-08-17) | 2026-08-17 | 25 | epaxos/ cloc 2,551 | "A corrected version of EPaxos", based on otrack/epaxos. **Builds** (`go build ./...`). |
| PlatformLab/epaxos (Tollman) | Go | `eefc36d` (2021-06-07) | 2021-06-08 | 18 | fork of efficient/epaxos | Adds TOQ, a dependency-chain bound and GCP scripts (`scripts/`). |
| vitorenesduarte/fantoch | Rust | `aea6e324` (2022-05-24) | 2024-03-01 | 133 | epaxos.rs 969 lines | A reimplementation for the Tempo paper; see tempo-atlas-fantoch.md. |
| nvb/epaxos | Go | — | 2020-10-30 | 64 | — | A pluggable library (not by the authors); not evaluated in a paper. |

**Durability in efficient/epaxos** (`src/epaxos/epaxos.go`):
- The `-durable` flag is off by default. When on, each handler (startPhase1, handlePreAccept, handleAccept, the reply handlers, commit) calls `recordInstanceMetadata`, then `recordCommands`, then `r.sync()`, which does `os.File.Sync()`. This runs inline on the single event-loop goroutine, with **no group commit**. Several calls carry the comment "is this necessary here?".
- `genericsmr.go:98` opens the store with `os.Create`, which truncates. **There is no replay on restart**, so the "durable" log is write-only and crash recovery from disk is not implemented.
- Batching: the proposer drains up to `MAX_BATCH = 1000` from `ProposeChan`. Replica-to-replica messages are not batched. There is a 5 ms batching clock.
- Threads: one protocol goroutine, a listener goroutine per connection, and one executor goroutine that polls unexecuted instances.

**Published numbers** (SOSP'13 §7; the text gives axes, the values are in bar charts):
- Fig. 5, cluster throughput with 16 B commands. 3 and 5 replicas, EC2 2013, open-loop batched client, reply after execution, interference 0/2/25/100%. The x-axis tops out at 50K req/s. EPaxos 0% beats Multi-Paxos, whose leader is CPU-bound.
- Fig. 6: the same with 1 KB commands (axis to 25K).
- Fig. 7: **synchronous logging to SSD, 3 replicas: the y-axis tops out at 1,800 req/s**. All protocols are I/O-bound.
- Fig. 9: batching every 5 ms. Throughput rises 9x for EPaxos and 5x for Multi-Paxos; the x-axis reaches ~500K req/s.
- WAN latency (Fig. 4): 3 and 5 EC2 regions.
- Tollman §5.4/§6 (GCP n1-standard-8, VA/CA/OR/JP/EU) lists throughput confounders in this code base: "seemingly innocuous changes could have a large impact on throughput… increasing the number of available cores caused throughput to drop", Go scheduler descheduling the protocol thread, and the executor cycling through unexecuted instances. They "concluded that measuring the best possible throughput… would have required effectively rewriting the code".
- Rabia (SOSP'21 §3) names the "local computation time, i.e., dependency check" as EPaxos's in-datacenter bottleneck.
- SwiftPaxos (NSDI'24, WAN, 5 replicas) measures the corrected EPaxos at 7.8K ops/s vs Paxos 6.3K at ~260 ms. That figure is WAN-bound.

## 4. Known bugs
1. **Single-ballot recovery bug** (Sutra, IPL 2020): in both the spec and the Go code. Fixed in otrack/epaxos (vbal).
   M. Whittaker (BPaxos author) found it independently: `mwhittaker/bipartisan_paxos/epaxos_bugs/epaxos_ballot_bug.tex`.
2. **Recovery deadlock (liveness)**: new, reported in EPaxos* §E (OPODIS'25).
3. **Dependency-set compaction bug** (Whittaker, `epaxos_bugs/epaxos_dependency_bug.pdf`, 2021-09-12): the SOSP §4.5 optimization, as implemented in the Go code, keeps only the highest conflicting instance per replica and merges by element-wise max. Recovering the middle command of x←y←z as a noop erases z's transitive dependence on x, and 5-replica runs execute x and z in opposite orders. The TLA+ spec does not model compaction.
4. **Unbounded dependency chains / livelock under skew** (Tollman NSDI'21; efficient/epaxos issues #14 and #19, "livelock", open).
5. efficient/epaxos issue **#10** (2017, open): the fast-path check in code is `> N/2`, not the paper's fast-quorum size. **#23** (2023, open): TryPreAcceptReply counts the wrong acceptor (fixed in otrack `858e4a7`). **#21**: Mencius message-processing error. **#7**: GenPaxos not replying to clients.
6. Four **unconfirmed** reports, issues #26–#29, filed Dec 2025 by one user, 0–3 comments, no maintainer response:
   - #26: exec busy-wait deadlock;
   - #27: fast-path execute-before-commit-broadcast;
   - #28: PreAccept replies not durable (when `-durable` is off the replica "forgets");
   - #29: lost dependency under asymmetric PreAccept loss.
   Treat these as leads, not facts.
7. otrack/epaxos header: "must run with thriftiness on (recovery is incorrect otherwise)", "remove short commits (with N>7 propagating committed dependencies is necessary)".
8. EPaxos* §1: "the open-source implementation is not aligned with the available protocol descriptions" and "the TLA+ specification… does not cover recovery in full". Janus, Gryff and Tollman's TOQ use EPaxos as a black box and "inherit its bugs".

## 5. Feasibility for us

**Abstract spec.**
- Start from EPaxos*: per-command-id consensus on (cmd, deps) with ballots `bal`/`abal`, a fast path at ballot 0, and Paxos-style recovery. Target invariants are Agreement and Visibility, and SMR linearizability follows from them plus a deterministic execution rule.
- Model-checkable at 3 processes, 3 ids and bounded recovery, as EPaxos* already shows.
- Two ways to cut risk:
  - (a) Use the **simple variant** (fast quorum n−1). EPaxos* says the ballot bug "can be easily fixed" there and recovery is Paxos-like. At **n=3 the fast quorum is 2 in both variants**, so the SOSP 3-replica benchmark loses nothing.
  - (b) Keep execution abstract: a replica may execute c once the dependency closure of c is committed, in an order that respects deps and breaks cycles deterministically.

**Safety proof, honest estimate.** It is materially harder than Multi-Paxos. There are three parts:
- (i) Per-instance agreement with a fast ballot 0. This is Fast-Paxos-like quorum intersection, and the recovery case analysis is heavy even in the simple variant.
- (ii) Visibility. This is a cross-instance invariant: the quorum intersection of two PreAccept rounds, preserved through recovery.
- (iii) Deterministic execution (SCC and `seq` order) gives the same order of conflicting commands at all replicas. This is a graph theorem that no Paxos proof has to deal with. Tarjan in Verus is its own sub-project, though it is sequential code and fits the single-threaded core well.
- Guess: 2–3x the Multi-Paxos/Raft safety effort for the simple variant at n=3/5, and more for the full EPaxos* recovery (Validate/Waiting).

**Ghost-log fit.** Per-node state is a map from instance to record, not a sequence. `Set(Field, Value)` over map entries still works, but "log" is a misnomer here. The transpiled basic version would be a per-instance state machine, which transpiles naturally.

**Optimization headroom in the authors' code: large.**
- No group commit (inline fsync per message).
- Go GC pressure, which the authors themselves blame.
- The executor polls.
- Fixed 5 ms batching; replica-to-replica messages are not batched.
- Per-key conflict maps rebuilt in handlers.
- Fig. 7 (durable) tops out below 1.8K req/s. A verified Rust implementation with batched, parallel persistence should beat that by one or more orders of magnitude on the same SSD class. The unbatched 16 B LAN numbers (tens of K req/s in 2013) are also a CPU/GC-bound target.

**How convincing is the comparison?**
- "Verified and faster than the authors' implementation, which is also unsafe" makes a strong story. EPaxos is famous, and the "bugs survive model checking" history is well documented.
- The weak points: beating a 2013 Go prototype is a low bar, and reviewers will ask for the fixed version and a modern Rust baseline. Plan to also beat swiftpaxos/epaxos (corrected, maintained 2026) and fantoch's Rust epaxos.rs.
- We would be the first mechanized leaderless SMR, as far as I found.

**Risks.**
- Recovery proof size.
- Verifying the execution algorithm.
- The SOSP benchmark uses an interference-% workload with an open-loop client that counts executed replies. It needs no WAN emulation, which is good.
- The WAN latency experiments (SOSP Fig. 4, Tollman) need 5 regions or netem; skip them or treat them as secondary.
- The durable mode in their code cannot recover, so a fair durable comparison should say so.
- Liveness bugs (deadlock, livelock) are outside a safety proof, but they can bite benchmarks under 100% interference.

## 6. Verdict: **Recommended (top choice in this slice)**
EPaxos is the best-known academic leaderless protocol. It has an authors' TLA+ spec (flawed and incomplete), a corrected, TLC-checked TLA+ spec with hand proofs (EPaxos*, 2025), and an authors' Go implementation with published LAN, WAN and durable numbers and obvious headroom. No mechanized proof exists. Scope it as **EPaxos* simple variant, n=3 (and 5), commit plus execution**. Benchmark against efficient/epaxos on SOSP §7.3/7.4/7.6, and also against the corrected swiftpaxos/epaxos. The main risk is proof effort: recovery plus the execution-order theorem.

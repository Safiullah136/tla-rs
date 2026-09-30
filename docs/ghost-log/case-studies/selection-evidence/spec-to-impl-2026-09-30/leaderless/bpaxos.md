# Bipartisan Paxos (BPaxos; arXiv 2020 and Berkeley thesis 2021)

## 1. Paper
"Bipartisan Paxos: A Modular State Machine Replication Protocol". M. Whittaker, N. Giridharan, A. Szekeres, J. M. Hellerstein, I. Stoica. arXiv 2003.00331 (Feb 2020); also a chapter of Whittaker's PhD thesis "Compartmentalizing State Machine Replication" (UC Berkeley EECS-2021-172).
- **Not published at a peer-reviewed venue.** The repo holds NSDI'20 and JSys'21 submission drafts (`nsdi_20/`, `jsys_21/`).
- A leaderless, EPaxos-like generalized protocol split into modules:
  - a **dependency service** (a quorum computes each vertex's deps);
  - **per-vertex consensus** (plain Paxos: proposers and acceptors);
  - replicas that execute the dependency graph.
- Because the modules are separate, each bottleneck role can be scaled out ("compartmentalization").

## 2. Spec
- **By the authors**: `mwhittaker/bipartisan_paxos/tla/` (HEAD `cbd99cc`, 2021-09-15, 7 stars).

| File | Lines | Contents |
|---|---|---|
| `SimpleBPaxos.tla` | 301 | Model `.cfg` with SYMMETRY; invariants `TypeOk`, `DepServiceConflicts`, `Nontriviality`, `ChosenConflicts`; property `AlwaysConsensusConsistency`; two THEOREMs stated, unproved |
| `UnanimousBPaxos.tla` | 12 | — |
| `IncorrectBPaxos.tla` | 443 | A deliberately wrong variant that TLC refutes |
| `DeadlockBPaxos.tla` | 475 | A deliberately wrong variant that TLC refutes |

- The paper has an appendix with the TLA+ spec. Model-checked with TLC. No mechanized proof.
- **The same repo documents bugs in related protocols**:
  - `epaxos_bugs/epaxos_ballot_bug.tex`: the single-ballot bug, found independently of Sutra.
  - `epaxos_bugs/epaxos_dependency_bug.{tex,pdf}` (2021-09-12): the **dependency-set compaction bug**. The Go implementation (and SOSP §4.5) compacts deps to per-replica max instance numbers. After x←y←z with z's edge to x elided, recovering y as a noop erases z's transitive dependence on x, so 5-replica runs execute x and z in different orders.
  - `epaxos_bug_v2.tex`: marked "This is not a bug. I was wrong."
  - `caesar_bugs/caesar_core_bug.tex`: an **unfinished** draft counterexample for Caesar (f=2, 5 replicas). The text stops mid-execution, so treat it as unconfirmed.

## 3. Implementation
- **mwhittaker/frankenpaxos**: Scala, runs on the JVM and on JS. HEAD `c228409` (2021-05-11), pushed 2022-12-08, 124 stars.
- Contains many protocols: simplebpaxos, simplegcbpaxos, unanimousbpaxos, epaxos (a Scala reimplementation), multipaxos, mencius, fastpaxos, fastmultipaxos, craq, scalog, matchmaker, and others.
- simplebpaxos plus epaxos is about 3.8K Scala lines.
- No fsync found (in-memory). Netty TCP transport.
- Published (arXiv §7, LAN):
  - MultiPaxos 25–30K cmds/s, EPaxos (their Scala port) about 30K, **BPaxos 45–50K**, and "roughly double the peak throughput of EPaxos" with scaling;
  - with batching, BPaxos reaches about 500K cmds/s.
- Tollman et al. note that BPaxos's evaluation shares EPaxos's methodological limits (fixed conflict percentage, LAN only).

## 4. Feasibility
- Simple BPaxos is **the most modular and abstract leaderless spec** I found. Per-vertex consensus is plain Paxos, and the dependency service is a single-round quorum step, so the safety proof decomposes cleanly: Paxos per vertex, plus a dependency-service conflict invariant, plus the execution-graph theorem shared with EPaxos.
- It would make an excellent **abstract spec** even for an EPaxos-shaped implementation.
- Beating a Scala/JVM research implementation is quite feasible.
- The weak points:
  - the paper is not peer-reviewed;
  - its benchmark deploys many disaggregated roles on many machines, while our single-threaded core would co-locate roles;
  - their EPaxos is a Scala port, not the original.

## 5. Verdict: **Optional**
It has the best spec shape (modular, TLC-checked, 301 lines) and an easy-to-beat JVM implementation. But it is arXiv-only, and the headline "scale out roles" benchmark does not match a single-node verified core. Use Simple BPaxos's decomposition as the proof architecture for the EPaxos* case study, and cite Whittaker's EPaxos dependency-compaction bug as extra motivation.

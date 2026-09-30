# Caesar (DSN'17)

## 1. Paper
"Speeding up Consensus by Chasing Fast Decisions", DSN 2017. B. Arun, S. Peluso, R. Palmieri, G. Losa, B. Ravindran. Extended version arXiv 1704.03319.
- Leaderless generalized consensus. Each command gets a timestamp plus a predecessor set.
- A command can commit on the fast path **even if fast-quorum replies disagree on dependencies**, as long as its timestamp is accepted. The fast quorum is ⌈3n/4⌉.
- Replicas may **wait** (the blocking mechanism) before replying to older conflicting commands.

## 2. Spec
- **Formal spec exists by the authors.** Appendix B of the extended version has a PlusCal/TLA+ spec (`module Caesar4`) written by Giuliano Losa. Model-checking results reported there:
  - 3 acceptors, 2 ballots, MaxTime=1: 292M states, 6 h;
  - 5 acceptors, 3 ballots with constraints: 41M states, 21 h;
  - and others.
- Properties are `GraphInvariant` (conflicting decided commands see each other) and `Agreement`. The paper's Appendix A has hand proofs.
- Repo: **nano-o/Caesar** (1 star, last commit 2023-01-25 for the license; spec work Apr–May 2016). Files and line counts: `Caesar.tla` 238, `Caesar2.tla` 794, `Caesar3.tla` 683, `Caesar4.tla` 869, `CaesarPlusCal.tla` 465, `AbstractLeaderlessPaxos.tla` 602, and `EPaxosLight.tla` 513.
- The history shows the spec finding bugs during design: "Found some bugs (see trace.txt…)", "A bug with the white list", and `RecoveryCounterExample.txt`. These were design-time fixes, not published bugs.
- **`AbstractLeaderlessPaxos.tla`** (Losa; "A family of leaderless generalized-consensus algorithms", PODC'16 brief announcement) is an abstract leaderless-Paxos spec with `GraphInvariant` and `Agreement`. It is useful as a top-level abstract spec for any EPaxos, Caesar or Atlas case study.
- tlaplus/Examples lists Caesar (GraphInvariant and agreement checked with TLC).

## 3. Implementation
- The paper says "We implemented Caesar in Java". Evaluation: EC2 m4.2xlarge, 5 regions (Virginia, Ohio, Frankfurt, Ireland, Mumbai), 15 B commands, 10 closed-loop clients per node, with and without batching. Baselines were EPaxos, Multi-Paxos and Mencius (the EPaxos authors' Go code) and M2Paxos (Go).
- Results: at 30% conflicts in Virginia, latency is 90 ms for Caesar, 108 ms for EPaxos and 127 ms for M2Paxos.
- **I could not find the authors' Java code publicly.** I searched GitHub for caesar+paxos, the authors' accounts, and SSRG pages. `vitorenesduarte/caesar` is an empty-description fork (2017). `madalv/conalg` is a WIP Go reimplementation (1 star).
- The only runnable implementation is **fantoch's caesar.rs** (Rust, 1748 lines). The Tempo paper measures it capped at 104K ops/s (2% conflicts) and 32K ops/s (10%) even when idealized.

## 4. Known bugs / verification
- No published bugs beyond the design-time counterexamples in the spec repo.
- M. Whittaker's `mwhittaker/bipartisan_paxos/caesar_bugs/caesar_core_bug.tex` starts a counterexample in which replicas execute conflicting commands in opposite orders (f=2, 5 replicas). **The draft is unfinished** (it stops mid-execution) and was never published. Unconfirmed.
- Tempo §3.3 criticizes the blocking mechanism for performance (tail latency).
- No mechanized proof.

## 5. Feasibility
- The spec is good: model-checked, by a verification-savvy author, and it has an abstract parent spec.
- The protocol has timestamps plus predecessor sets plus waiting, so the safety proof is at least EPaxos-hard.
- There is **no authors' implementation to beat**, so the core goal of the case study ("beat the authors' unverified implementation on their benchmark") cannot be met. Beating fantoch's Caesar would mean beating Tempo's authors' port, not Caesar's authors.

## 6. Verdict: **No** (as a primary target)
The spec is valuable: take `AbstractLeaderlessPaxos.tla` and the Caesar spec as references for an EPaxos-family abstract spec. But the authors' Java implementation is not available, the protocol is complex, and its performance is dominated by Tempo.

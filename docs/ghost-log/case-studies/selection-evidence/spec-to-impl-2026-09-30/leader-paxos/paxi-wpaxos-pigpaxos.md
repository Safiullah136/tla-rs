# Paxi family: Paxi MultiPaxos / FPaxos, WPaxos, PigPaxos

Surveyed 2026-09-30. Clones under `scratchpad/cat4/repos/lp/`.

## Papers

| Protocol | Paper | What it adds to classic MultiPaxos |
|---|---|---|
| Paxi (framework) | Ailijiang, Charapko, Demirbas, "Dissecting the Performance of Strongly-Consistent Replication Protocols", SIGMOD 2019 | Not a protocol. A Go framework plus benchmark harness, with MultiPaxos, FPaxos, WPaxos, EPaxos, SDPaxos, KPaxos, VPaxos, WanKeeper, ABD and chain replication, all over one networking layer and one KV state machine |
| WPaxos | Ailijiang, Charapko, Demirbas, Kosar, "WPaxos: Wide Area Network Flexible Consensus", IEEE TPDS 31(1), 2019 (arXiv 1703.08905) | Multi-leader, per-object MultiPaxos. Leaders "steal" objects by running phase 1 for them. Uses grid flexible quorums: Q2 is f+1 nodes in the leader's zone, Q1 is f+1 nodes in each of Z−F zones. Adds a locality-driven object migration policy |
| PigPaxos | Charapko, Ailijiang, Demirbas, "PigPaxos: Devouring the Communication Bottlenecks in Distributed Consensus", SIGMOD 2021 (arXiv 2003.07760) | The leader fans phase-2 (and phase-1) messages out through randomly chosen relay nodes, one per relay group. Relays aggregate the replies. This changes only the communication pattern; the Paxos core is unchanged ("almost no changes to the core Paxos code", ~1200 LOC) |

## Spec

- **Paxi MultiPaxos / FPaxos:** no formal spec in the repo.
- **WPaxos:** a PlusCal/TLA+ spec by the authors exists at `ailidani/paxi/tla/wpaxos.tla`. It has 388 lines, with `wpaxos.cfg` of 8 lines, and was last touched in commit `7127c00` (2020-09-18). A byte-identical copy is in `acharapko/paxi`. An older 193-line draft is in `wpaxos/tla` (2017, 0★).
  - It states `Safety`: no two type-"3" (commit) messages for the same (object, slot) carry different values. It also states `TypeOK`.
  - The config is `Z=2, F=0, f=1, Objects={"a","b"}, MaxSlot=2`.
  - The paper, §4.4, says "We verified this consistency property by model checking a TLA+ specification of WPaxos algorithm".
- **PigPaxos:** no formal spec. The paper has no TLA+ and no model-checking claim.

### Finding: the published WPaxos TLA+ spec violates its own `Safety` invariant

In the spec, the phase-1b message carries only `s |-> slots[self][o]` (the acceptor's slot counter). It carries none of the acceptor's accepted ballots or values. `p2a` then proposes a fresh value `<<slot, self>>` without ever recovering previously accepted values. So a second leader can commit a different value in a slot that the first leader already committed.

I confirmed this with TLC on the **unmodified** `wpaxos.tla`, using a directed 18-step scenario wrapper (`wpaxos-counterexample/WPaxosTrace.tla`) under both `Objects={"a"},MaxSlot=1` and the authors' own constants (`Objects={"a","b"}, MaxSlot=2`). The scenario:

1. L1=⟨1,1⟩ and L2=⟨2,1⟩ both run p1a.
2. Nodes ⟨1,1⟩,⟨1,2⟩,⟨2,2⟩,⟨2,3⟩ send p1b for L1.
3. L1 runs p2a; ⟨1,1⟩ and ⟨1,2⟩ run p2b; L1 runs p3 and commits `v=<<1,<<1,1>>>>`.
4. The same four nodes send p1b for L2's higher ballot.
5. L2 runs p2a; ⟨2,2⟩ and ⟨2,3⟩ run p2b; L2 runs p3 and commits `v=<<1,<<2,1>>>>` for the same object and slot 1.

TLC reports `Invariant Inv is violated` (1092 states in the directed run). The full trace is in `wpaxos-counterexample/tlc-authorcfg.out`.

Plain BFS with the authors' cfg does not reach this within minutes, because the violation is 36 PlusCal steps deep. That probably explains why the authors never saw it.

There is a second oddity. The p1a guard `~\E m \in msgs : m.type="1a" /\ m.o=o /\ m.b=ballots[o]` means a leader that has already adopted anyone's ballot can never start phase 1 again. Leader changes in the model are therefore severely restricted.

The Go implementation is fine on this point: `paxos.P1b` carries `Log map[int]CommandBallot`. The bug is in the spec, not the code. The takeaway is that the authors' spec cannot be reused. We would write our own per-object MultiPaxos-with-grid-quorums spec, which we would do anyway.

## Implementation

| | Paxi (`ailidani/paxi`) | PigPaxos (`pigpaxos/pigpaxos`) |
|---|---|---|
| Language | Go | Go (Paxi fork, anonymised for SIGMOD'21) |
| Pinned commit | `6823d0b0fb1690a906391bcd5b4e0b01486ea2bd` (2023-12-28) | `5f681999c5f8f3f0a523c3a5b5f15496ac6caa78` (2020-12-02, only 2 commits) |
| Stars / last push | 559★ / 2023-12-29 | 9★ / 2020-12-02 |
| Protocol LOC (cloc) | paxos/ 520, wpaxos/ 238, vpaxos/ 389; whole repo ~7.6k Go | pigpaxos/ 1182 |
| Builds on Linux (go1.22) | `go build ./...` OK | No go.mod. Builds in a GOPATH layout (`server`, `client`, `paxos`, `pigpaxos` OK); `./cmd` fails because the `chain` package is missing |

**Architecture and optimization state (Paxi):**
- Clients talk to replicas over **HTTP/REST** (`http.go`).
- Replica-to-replica traffic uses the Go `gob` (or JSON) codec over TCP/UDP, through goroutines and channels (`transport.go`, `socket.go`).
- A goroutine is spawned per HTTP request (`node.go:85`).
- There is **no batching**; GitHub issue #6 "Network/Transport level batching" has been open since 2019.
- `thrifty` exists but is false by default.
- There is **no persistence**: no fsync or disk log anywhere in the repo, and the state machine is an in-memory KV.

**Benchmark harness:** a built-in closed-loop client (`client`, `benchmark.go`) driven by `config.json`. It covers write ratio, key distribution (uniform/zipf/locality), concurrency and throttle, and includes a linearizability checker.

**Published numbers:**
- PigPaxos paper: AWS EC2 m5a.large (2 vCPU) replicas, m5a.xlarge clients, up to 120 closed-loop clients, 1000-key in-memory KV. On 25 nodes, Paxos saturates around **2,000 req/s**, EPaxos around 3,000 req/s, and PigPaxos goes **>7,000 req/s**. Figure 11 (5 nodes) has axes up to ~16k req/s; Figure 12 (9 nodes) up to ~9k req/s.
- WPaxos paper: 5 AWS regions (WAN), latency-centric locality workloads.
- Third-party: *MultiPaxos Made Complete* (Liang et al., arXiv 2405.11183, 2024) measured Paxi MultiPaxos on m5.2xlarge, 3–5 nodes, YCSB-A, at roughly **40 Kops/s** max. Their own Go MultiPaxos reached ~60 Kops/s, about 1.5× Paxi.

## Known bugs and prior verification

- The WPaxos spec bug above is my finding; I am not aware of it being reported before.
- Paxi issue #11 (2022) asks "Is the epaxos implementation correct?" and is unanswered.
- There is no prior formal verification of WPaxos or PigPaxos.
- The underlying MultiPaxos / flexible quorums have been verified many times: IronFleet IronRSL (Dafny, SOSP'15); Paxos Made EPR (Ivy, OOPSLA'17: Multi-Paxos, Flexible Paxos, Vertical Paxos); Chand–Liu–Stoller TLAPS Multi-Paxos proof (FM'16).

## Feasibility for us

- **Spec and proof:** easy. An abstract per-object MultiPaxos with grid quorums (WPaxos) is Paxos per slot plus a quorum-intersection lemma, and the inductive invariant is standard. PigPaxos needs **no new abstract spec**: relays and aggregation are exactly the kind of message-pattern optimization the ghost-log method is meant to prove against an unchanged MultiPaxos spec. An aggregated relay reply refines a set of abstract 2b messages.
- **Headroom:** very large. There is no batching, the codec is gob, clients use HTTP, and there are goroutines per request. A batched, zero-copy Rust leader should beat 2k–7k req/s (25 nodes) or ~40k ops/s (3–5 nodes) by an order of magnitude.
- **Convincingness:** low to moderate. Paxi is a well-known "fair playground", not a tuned system, and reviewers will call it a strawman. The WPaxos benchmark is WAN and latency-bound, so implementation speed barely matters there.
- **Risks:**
  - PigPaxos's claim is about 25-node clusters on small VMs, so we would need to rent 25+ VMs to reproduce it.
  - WPaxos needs a 5-region WAN deployment.
  - The authors' spec is unusable (buggy).
  - The code has no persistence, so a fair comparison has to disable fsync on our side, or report both.

## Verdict

- **WPaxos: Optional.** The spec-bug finding is a nice story ("the authors' model-checked spec is unsafe; ours is proved"). But the benchmark is WAN-latency-bound, so "beating" it is mostly protocol-level.
- **PigPaxos: Optional.** It is a clean ghost-log showcase (relay aggregation refining plain MultiPaxos) with trivial performance headroom, but it has no spec and the baseline is weak.
- **Paxi MultiPaxos/FPaxos alone: No.** It would only be a strawman baseline.

# NOPaxos (Network-Ordered Paxos)

Surveyed 2026-09-30. Clones: `scratchpad/cat4/repos/UWSysLab_NOPaxos`, `UWSysLab_NOPaxosTLA`, `markyuen_tlaplus-to-ivy`.
Note on overlap: NOPaxos is VR-derived and leader-based. If the leader-based Paxos agent also covers it, merge the two notes.

## 1. Paper
- J. Li, E. Michael, N. K. Sharma, A. Szekeres, D. R. K. Ports. "Just Say NO to Paxos Overhead: Replacing Consensus with Network Ordering." OSDI 2016.
- The network provides Ordered Unreliable Multicast (OUM): a sequencer stamps every client request with a (session, sequence number) pair and multicasts it to all replicas. Replicas execute in stamp order with no coordination in the normal case. Replicas coordinate only when a packet is dropped (the leader runs gap agreement and commits a NO-OP or fetches the missing request), when a sequencer fails (new session → view change), and for periodic synchronization. A client needs f+1 matching replies, one of them from the leader. The protocol is otherwise VR: views, a leader per view, DoViewChange/StartView.

## 2. Spec
- **Authors' TLA+ spec:** https://github.com/UWSysLab/NOPaxosTLA, file `NOPaxos.tla`, 648 lines, commit `9f4549a8ce402bc32fc63b5562e83b31571e1e1f` (2017-09-27), 3 stars. Section 5 of the paper cites it through tech report [39].
- It covers the whole protocol: client, sequencers (a finite `NumSequencers` for model checking), marked client requests, slot lookup, gap commit, view change (ViewChangeReq/ViewChange/StartView), sync (SyncPrepare/SyncRep/SyncCommit) and leader change.
- Invariants: `Linearizability` and `SyncSafety`. Despite its name, `Linearizability` only states that no two different values are committed in the same log slot. The spec's own comment says: "We only provide the ordering layer here... We don't currently model execution." `SyncSafety` states that every entry below a replica's sync point is committed.
- The authors' repo ships no `.cfg`. A third-party config is at `markyuen/tlaplus-to-ivy/tlaplus/NOPaxos.cfg`.
- Checked, not proved: TLC only, no TLAPS proof. The paper and tech report also give a hand proof sketch.
- **Third-party Ivy proof, partial:** Mark Yuen's Yale-NUS capstone (https://github.com/markyuen/tlaplus-to-ivy, `ivy/nopaxos.ivy`, 339 lines, commit `845b4e5d`, 2022) translated the authors' TLA+ into Ivy. It found an inductive invariant: the consistency property plus 16 auxiliary invariants, which were also checked back in TLA+. It covers only the normal case and gap agreement with a **single sequencer and single leader**. View change and sync were left out because the Ivy log encoding could not express sending log segments (report §4.3).

## 3. Implementation
- Repo: https://github.com/UWSysLab/NOPaxos, commit `7d77d25a870061d98a40e90b27841527263dcbb1`, last push 2020-11-17, 138 stars, C++.
- The same repo holds NOPaxos, Speculative Paxos, VR/Multi-Paxos (with optional batching), Fast Paxos, an unreplicated baseline, and an **end-host (software) sequencer**.
- Size (cloc): `nopaxos/` 2,653; `vr/` 1,773; `sequencer/` 255; shared `lib/` (UDP transport, libevent, protobuf) 3,732. The paper says "approximately 5,000 lines of C++".
- Threading: replicas are single-threaded libevent event loops. This matches our single-threaded-core restriction, so the comparison would be apples to apples.
- Durability: none. The log is in memory and recovery is VR-style. NOPaxos does no batching.
- Build on this machine (Ubuntu 24.04, gcc 13): failed only because `libunwind-dev` is not installed (`lib/message.cc: libunwind.h`). It needs protobuf, libevent, libssl and gtest otherwise. I did not retry with the package installed (no sudo).
- Benchmark harness: `bench/` (closed-loop null-RPC client, latency/throughput). Paper setup: 5 replicas on Xeon E5-2680 servers, 10 GbE, 3-level fat tree with Arista switches; the sequencer runs on a Cavium Octeon II network processor with OpenFlow routing.
- **Published numbers** (null RPC, 5 replicas; the per-protocol values are read from Fig. 5, so they are approximate):

  | System | Max throughput | Latency |
  |---|---|---|
  | Unreplicated | about 245K ops/s | |
  | NOPaxos | about 240K ops/s (+370% over Paxos, +24% over SpecPaxos) | 111 µs |
  | Paxos | about 50K ops/s | 240 µs |
  | Paxos + batching | about 190K ops/s | 385–907 µs |

  With the end-host sequencer (Fig. 6), NOPaxos keeps the same peak throughput and has about 36% higher latency.
- The Nezha paper (VLDB'23, §8.2) re-ran NOPaxos on GCP with a multi-threaded software sequencer and unicast in place of multicast. NOPaxos did poorly in open-loop tests because gap handling and normal processing share one thread. The Nezha authors wrote a "NOPaxos-Optim" that splits them.

## 4. Known bugs and prior verification
- I found no published safety bug in NOPaxos.
- Prior verification: the authors' TLA+ (TLC) and the partial third-party Ivy proof above.
- Known performance weakness: the single-thread gap-handling stall reported by Nezha.

## 5. Feasibility for ghost-log refinement
- **Spec:** we would rewrite an abstract spec on top of an OUM environment (sequencer + drops + session changes). The authors' spec is a good starting point.
- The safety proof needs:
  - VR's view-change invariants;
  - gap-agreement invariants (the Ivy work shows these are EPR-friendly);
  - sync.

  That is moderate, roughly the size of VR plus the gap and session machinery.
- **Trust boundary:** the sequencer and OUM delivery become environment assumptions. OUM ordering per session is assumed, not verified. We could also write the sequencer ourselves; it is trivial (255 lines).
- **Headroom:** large. The baseline's throughput equals the unreplicated system, so the bottleneck is the transport: kernel UDP, per-packet libevent callbacks, protobuf, per-message allocation. A zero-copy, batched-syscall (recvmmsg/sendmmsg or io_uring/AF_XDP) Rust replica should clearly beat 240K ops/s on one core.
- **Their benchmark on commodity Linux:** use the end-host sequencer configuration (Fig. 6). We need either IP multicast in the lab switch, or the Nezha-style change of sequencer-to-replica multicast into unicasts. There is no need for Cavium, programmable switches or OpenFlow if clients address the sequencer host directly.
- **Risks:**
  - Reviewers may discount a "network-assisted" protocol whose key ordering component sits outside the verified code.
  - The headline OSDI numbers used a hardware sequencer.
  - The spec's "Linearizability" is really only slot agreement. We must add execution and client-reply linearizability ourselves.

## 6. Verdict: **Recommended (conditional)**
NOPaxos has the authors' full-protocol TLA+ spec (648 lines, with view change and sync). Its C++ implementation is single-threaded and its published numbers are transport-bound on 10 GbE, which leaves an order of headroom for a zero-copy verified replica. The "special network" objection is weaker than it looks: the repo ships an end-host sequencer, and the paper reports the same throughput with it. Two conditions: the team must be comfortable with OUM being an assumed environment primitive, and the comparison must be framed against the end-host-sequencer configuration.

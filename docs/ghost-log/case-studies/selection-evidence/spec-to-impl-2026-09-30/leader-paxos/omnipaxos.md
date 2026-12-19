# Omni-Paxos

## Paper

Harald Ng, Seif Haridi, Paris Carbone (KTH/RISE), "Omni-Paxos: Breaking the Barriers of Partial Connectivity", **EuroSys 2023** (DOI 10.1145/3552326.3587441).

What it adds: leader election (Ballot Leader Election, BLE) is decoupled from log replication ("Sequence Paxos"). BLE elects only *quorum-connected* servers, so the system makes progress under partial network partitions (quorum-loss, constrained and chained scenarios) where Raft, VR and MultiPaxos deadlock or livelock. It also supports reconfiguration via stop-sign.

**Caveat:** Sequence Paxos replicates a log *prefix* from a leader that is synced in the Prepare phase, which makes it structurally close to Raft, even though it is Paxos-derived. The user wants to avoid more Raft-like case studies.

## Spec

`haraldng/omnipaxos-tla` (4★, 2 commits, last push 2023-03-14, HEAD `0cea08abd2a490a1c505fb9004c2834c638ebb7d`).

- `omnipaxos.tla`: 553 lines of PlusCal plus translation. It follows the paper's pseudocode, and models BLE and the clients as an external `ble_client` process.
- Invariants: `Validity`, `UniformAgreement` (decided prefixes agree). `Integrity` is checked through PlusCal `assert`.
- Model-checked, per the README, with NSERVERS=3, NPROPOSALS=3, MAXB=3 in ~20 min. `MC.cfg` is TLA+ Toolbox output and leaves deadlock checking off.
- BLE's connectivity and liveness properties are not in the TLA+. They are argued in the paper.

## Implementation

`haraldng/omnipaxos`: 224★, last push 2026-09-25, HEAD `e48d757fea99fdc21879680eea850deee358e1a4`, 152 commits, crates.io releases.

- **Language and design:** a Rust library in sans-IO style. The user drives `tick()`, `handle_incoming()` and `outgoing_messages()`, so the core is synchronous and single-threaded, which is close to our own design.
- **LOC:** `omnipaxos/src` is 3,871 Rust LOC, of which `sequence_paxos/` is 1,056.
- **Storage:** `omnipaxos_storage` provides a `MemoryStorage` and a `PersistentStorage` (RocksDB-based; version bumped Sep 2026).
- **Batching:** `batch_size` (default 1, meaning no batching).
- **Other features:** `flexible_quorum` (read/write quorum sizes), snapshots, reconfiguration.

**Benchmark artifact:** `haraldng/omnipaxos-artifacts` (2★, last push 2023-03-15). It is a Kompact actor-framework RSM in Rust, driven by a Scala/Ammonite runner with protobuf. The authors implemented Raft, Raft PV+QC, VR and MultiPaxos themselves in the same framework, on 9 × GCP e2-standard-8 (8 vCPU, 32 GB) in LAN and WAN.

**Claims:**
- C1: only Omni-Paxos recovers in all partial-connectivity scenarios.
- C2: steady-state throughput is "on par" with Raft and MultiPaxos, with overlapping confidence intervals.
- C3: lower reconfiguration overhead than Raft (≤20% drop for ≤15 s versus 90% for 55 s).

**I could not access the paper PDF** (ACM returned 403, and DiVA returned HTML only), so absolute throughput numbers were not extracted.

## Known issues and prior verification

- No known safety bugs.
- No mechanized proof beyond the bounded TLC check.

## Feasibility for us

- **Spec:** the Sequence Paxos safety spec is moderate. An abstract version is a prefix-agreement log protocol with an inductive invariant similar to Raft's log matching. BLE is a liveness mechanism, so it stays outside the safety spec.
- **Headroom:** real but limited. OmniPaxos is already Rust with a synchronous core, so a win would come from batching/pipelining defaults and persistence parallelism. The EuroSys artifact benchmark depends on Kompact, Scala and an old nightly Rust (1.53-nightly, 2021) and is heavy to revive.
- **Convincingness:** Rust versus Rust from the same authors as the spec is good. But the paper's claims are about *availability under partial connectivity*, not throughput, so "beating" them is not the natural comparison.

## Verdict

**Optional.** It has all three ingredients: authors' TLA+, an authors' Rust implementation, and a EuroSys benchmark. But the log protocol is Raft-like, the headline claims are about partial-connectivity liveness rather than performance, and the benchmark stack is stale.

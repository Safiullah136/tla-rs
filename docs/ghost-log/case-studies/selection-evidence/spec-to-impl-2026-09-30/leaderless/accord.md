# Accord (Apache Cassandra, CEP-15)

## 1. Source
- "CEP-15: Fast General Purpose Transactions" whitepaper (B. Elliott Smith, T. Zhang, B. Eggleston, S. Andreas; Apple/Cassandra, 2021, revised 2023), on the Apache Cassandra wiki.
- **Industrial, not a peer-reviewed venue paper.**
- Protocol: leaderless, timestamp-based and dependency-based (inspired by Tempo, Caesar and EPaxos). It gives strict-serializable multi-shard transactions with 1 WAN RTT in the common case, and uses a "reorder buffer" with loosely synchronized clocks.

## 2. Spec
- The whitepaper has pseudocode and hand proofs.
- **imdea-software/accord-specification**: TLA+ by Alexandre Siret (IMDEA, Gotsman/Sutra group).
  - `AccordSpec.tla` is 1,017 lines; there is also a `.cfg` and `ExtraConfiguration.tla`.
  - Invariants: `Agreement`, `Ordering`, `Acyclicity`. Property: `Liveness` (`<>AllCommandsStable`).
  - Config: Proc={1,2,3}, Shards={1,2}, F=E=1, 3 ids, recovery attempts capped at 1.
  - 0 stars. Commits run from 2026-07-31 to `a852914` (2026-09-14, "Correct the aborting equation"), so it is active and very new.
- The EPaxos* paper acknowledges Elliott Smith's Accord work as its inspiration.
- A search snippet (decentralizedthoughts "smart casual verification" and related) mentions non-trivial linearizability bugs found in Accord recovery. I did not verify the details.

## 3. Implementation
- **apache/cassandra-accord**: Java, `56b7710` (2026-09-15), 96 stars, first commit 2021-09-05. `accord-core/src/main` is 76.8K Java code lines (cloc). There is also `accord-maelstrom` for Jepsen-Maelstrom testing. Integrated into Apache Cassandra 5.x trunk.
- Durability goes through Cassandra's journal and commit log.
- There are no academic-style published benchmark numbers from the authors that I found. The whitepaper's latency claims are analytic or simulated.

## 4. Feasibility
- The protocol is transactional and multi-shard, with a Java implementation of 77K+ lines embedded in Cassandra.
- "Beat their benchmark" would mean beating Cassandra-with-Accord, a huge system whose cost is dominated by storage-engine concerns. That is not a consensus comparison.
- The spec is young and model-checked only at tiny bounds.

## 5. Verdict: **No**
It is not academic, the implementation is huge and industrial, there is no clean authors' benchmark, and the protocol is transactional. The IMDEA TLA+ is still worth reading as a modern, model-checked leaderless timestamp-plus-deps spec (Agreement, Ordering, Acyclicity) if we do EPaxos* or Tempo.

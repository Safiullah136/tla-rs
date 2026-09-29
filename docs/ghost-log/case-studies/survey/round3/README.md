# Round 3: non-consensus Rust protocol candidates (2026-09-29)

The user split future case studies into three categories. This round covers the first: a protocol
implementation that is not consensus (or at least not Raft), written in Rust, with some real influence.
Three surveys ran in parallel, one per protocol family, and wrote one note per serious candidate:

- `txn-replication/`: transactions, replication and storage coordination;
- `transport/`: transport, session, messaging and network-infrastructure protocols;
- `chain-crdt/`: blockchain-adjacent protocols, CRDTs and local-first sync, peer-to-peer protocols.

The rubric is the one of rounds 1 and 2 (`../RUBRIC.md`, `../RUBRIC2.md`). Star counts and push dates are
from `gh api` on 2026-09-29, downloads from the crates.io API, line counts are `cloc` code lines without test
modules. `<scratchpad>` in the notes is the session's temporary directory; clones and raw counts were not
kept. Non-consensus systems from earlier rounds keep their verdicts and are listed here for comparison.

## Shortlist

| Candidate | Family | Influence | Core (code lines) | Shape | Safety property | Spec source | Bug signal |
|---|---|---|---|---|---|---|---|
| **tikv/tikv, transaction layer** | Percolator 2PC, snapshot isolation | 16,889★, runs under every TiDB | ≈2.0K actions; ≈4.6K with commands and the write buffer | synchronous functions over a snapshot reader and a write buffer; key latches make each command atomic | a transaction's primary is decided once (never both committed and rolled back); snapshot isolation | authors' TLA+ (`pingcap/tla-plus` `DistributedTransaction.tla`, 891 lines, TLC) | 65 `type/bug` + `sig/transaction` issues, about 23 safety-typed by title (e.g. #16620 atomicity, 2024, critical) |
| **bytebeamio/rumqtt, `rumqttc` state** | MQTT client, QoS 1/2 | 2,171★, 8.6M downloads, 207 dependent crates | 361 (3.1.1) + 521 (v5) | sans-IO, 0 async/unsafe/atomic | a packet id is not reused while its exchange is open; a QoS 2 message reaches the application once | OASIS MQTT normative rules; several bounded academic models | two violations found in the survey, confirmed by reading `state.rs` (below); open issues in 2026 |
| **cosmos/ibc-rs, ICS-02/03/04 handlers** | IBC client, connection and channel handshakes, packets | 223★, 343K downloads, Namada mainnet | 3.2K handlers (+ part of 10.2K types) | `validate`/`execute` pairs over a store trait, 0 async/unsafe/atomic | packets delivered at most once (in order on ordered channels), never both acked and timed out; the two ends of a channel agree | ICS specs (normative); Informal's TLA+ in the Hermes repo checks only weak invariants | 95 `A: bug` issues; project stalled (last commit 2025-01-29) |
| **algesten/sctp-proto** | SCTP association (used by str0m) | 11★ but 3.1M downloads | 4.8K | sans-IO, unsafe forbidden | per-stream in-order, at-most-once delivery; the cumulative ack point never moves back | RFC 9260; a SPIN model (USENIX Security 2024) | stream of correctness fixes in 2026 in its lineage |
| **a16z/helios, `consensus-core`** | Ethereum light client (sync committee) | 2,186★, used by zk light-client bridges | 1.8K (≈550 logic) | pure functions | only canonical finalized headers and sync committees are stored, assuming 2/3 honest committees | Ethereum consensus-specs (executable Python) | PR #366 (2024): Merkle checks skipped when the branch was missing; 78 lines of tests |
| smoltcp `socket/tcp.rs` (round 2) | TCP | 1.58M recent downloads | 2.9K | sans-IO | RFC 9293 state machine; in-order byte stream | RFC 9293 | #815 confirmed at HEAD |
| omicron trust-quorum (round 2) | secret sharing + epoch reconfiguration | ships in Oxide racks | 3.7K | `Node::handle(msg)` | reconstruction only within a committed epoch | authors' TLA+ (bounded) | tracker issue "probably wrong" |
| tendermint-rs light client (round 1) | light-client verification | low vitality | 2.4K | synchronous | accepts only headers the trust model allows | authors' TLA+ | two advisories outside their model |

Optional (reasons in the notes): Materialize persist (BSL licence, frontier/lattice generics), delta-rs
(soundness rests on DataFusion pruning), boringtun / gotatun (thin provable part: replay window, key
lifetimes; boringtun #64 open since 2019), quinn-proto streams (the cut through `Connection` is 7–8K lines),
rust-crdt (a data-type library; dormant), negentropy (clean but thin), spdm-rs and slatedb (earlier rounds).
Out: neon safekeeper (public repo frozen; the proposer is C), fluvio (no leader epoch; dormant), automerge,
yrs, loro (size, unsafe, locks), CRDT and gossip engines generally, h2 / yamux (state shared across tasks
under locks), ntpd-rs and statime (the logic is numerical or the property is convergence).

## The two rumqttc violations (checked by reading `rumqttc/src/state.rs` at e886a788)

- **Packet id reused mid-exchange.** `outgoing_publish` looks only at `outgoing_pub[pkid]`, which
  `handle_incoming_pubrec` has already emptied while the QoS 2 exchange on that id still waits for PUBCOMP
  (the id sits in `outgoing_rel`). `next_pkid` cycles through `1..max_inflight`, so a new publish can take the
  id. MQTT 3.1.1 requires a currently unused packet identifier [MQTT-2.3.1-2].
- **QoS 2 duplicate delivery.** `handle_incoming_packet` pushes `Event::Incoming(packet)` for every packet
  before dispatching, and `handle_incoming_publish` inserts the id into `incoming_pub` without checking it,
  so a retransmitted QoS 2 PUBLISH that arrives before PUBREL reaches the application twice. The receiver
  must not deliver duplicates in that window [MQTT-4.3.3-2].

Both were shown with unit tests at the state-machine API during the survey, not end to end against a
broker, and no matching upstream issue was found. Per the project's rules they are leads, not findings,
until the verifier flags them.

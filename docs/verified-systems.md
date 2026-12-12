# Verified systems and bugs found

This page lists every system verified with ReFlex in this repository and every bug the verification
found. To add a system you verified, see [Add your system](#add-your-system).

## Verified systems

All of these systems are on `main` and verify together as one crate. The line counts come from
[`scripts/locality/paper_table.py`](../scripts/locality/paper_table.py).

| System | Component | Spec and properties | Top theorem | Verified code / proof (lines) | Docs |
|---|---|---|---|---:|---|
| [raft-rs](https://github.com/tikv/raft-rs) | Raft core: elections, replication, membership, snapshots, restart | Raft; safety and read output | [`theorem_exec_raftrs`](../src/ports/raftrs/exec_bridge.rs), [`theorem_crash_run_safety`](../src/ports/raftrs/crash_induct.rs) | 6,563 / 21,792 | [roadmap](ghost-log/raftrs/roadmap.md), [summary](ghost-log/raftrs/verification-summary.md), [findings](ghost-log/raftrs/findings.md) |
| [OpenRaft](https://github.com/databendlabs/openraft) | Engine and `RaftCore` | Raft (OpenRaft variant); safety and read output | [`theorem_exec_openraft`](../src/ports/openraft/exec_bridge.rs) | 10,449 / 25,002 | [roadmap](ghost-log/openraft/roadmap.md), [summary](ghost-log/openraft/verification-summary.md), [findings](ghost-log/openraft/findings.md) |
| [TiKV](https://github.com/tikv/tikv) | Transaction layer: MVCC, commands, latches, scheduler | Percolator; atomicity and snapshot isolation | [`theorem_exec_tikv`](../src/ports/tikv/surface/run_model.rs) | 8,196 / 48,973 | [roadmap](ghost-log/tikv/roadmap.md), [summary](ghost-log/tikv/verification-summary.md), [findings](ghost-log/tikv/findings.md) |
| [smoltcp](https://github.com/smoltcp-rs/smoltcp) | TCP socket | RFC 9293 endpoint; robustness to any peer, byte-stream safety | [`theorem_exec_smoltcp`](../src/ports/smoltcp/exec_bridge.rs) | 3,342 / 5,318 | [roadmap](ghost-log/smoltcp/roadmap.md), [summary](ghost-log/smoltcp/verification-summary.md), [findings](ghost-log/smoltcp/findings.md) |
| [rust-libp2p](https://github.com/libp2p/rust-libp2p) | Kademlia: routing, lookups, records, providers | Kademlia; lookup and record properties | [`theorem_exec_kad`](../src/ports/kad/exec_bridge.rs) | 4,746 / 13,903 | [roadmap](ghost-log/libp2p/roadmap.md), [summary](ghost-log/libp2p/verification-summary.md), [findings](ghost-log/libp2p/findings.md) |
| [Timely Dataflow](https://github.com/TimelyDataflow/timely-dataflow) | Progress tracking | Combined progress model; frontier safety | [`theorem_exec_timely`](../src/protocol/Timely/exec.rs) | 2,692 / 10,271 | [roadmap](ghost-log/timely/roadmap.md), [summary](ghost-log/timely/verification-summary.md), [findings](ghost-log/timely/findings.md) |
| [quinn](https://github.com/quinn-rs/quinn) | `quinn-proto` stream layer and flow control | RFC 9000 streams | [`theorem_exec_quinn`](../src/ports/quinn/connection/streams/exec_bridge.rs) | 2,406 / 7,549 | [roadmap](ghost-log/quinn/roadmap.md), [findings](ghost-log/quinn/findings.md) |
| [delta-rs](https://github.com/delta-io/delta-rs) | Commit loop and conflict checker | Delta Lake commit protocol | [`theorem_exec_delta`](../src/ports/deltars/coupling/dist_bridge.rs) | 1,541 / 4,234 | [roadmap](ghost-log/delta-rs/roadmap.md), [findings](ghost-log/delta-rs/findings.md) |
| [Qdrant](https://github.com/qdrant/qdrant) | `ConsensusStateMachine` (cluster metadata) | Metadata operations and the crash rule | [`theorem_exec_qdrant`](../src/ports/qdrant/host/dist_bridge.rs) | 3,112 / 11,339 | [roadmap](ghost-log/qdrant/roadmap.md), [findings](ghost-log/qdrant/findings.md) |

Each result is for the listed component at a pinned upstream revision
([`third_party/*.lock`](../third_party/)). The scope and the assumptions about the host are in each
case's documents, and the [case-study index](ghost-log/README.md#4-case-studies) lists what each
case trusts and excludes.

## Bugs found

The tables list the 48 bugs reported in the paper, which were found in raft-rs, OpenRaft, TiKV,
rust-libp2p, smoltcp and Timely Dataflow. Each system's findings document (linked in the table
above) has the details, the witness and the fix. The findings for quinn, delta-rs and Qdrant are in
their findings documents.

### Bugs in the verified components

| System | ID | Bug |
|---|---|---|
| raft-rs | R-01 | After a leader loses leadership, delayed heartbeat responses for a reused read context can falsely confirm a pending read, causing the old leader to return stale data ([Issue #600](https://github.com/tikv/raft-rs/issues/600)). |
| raft-rs | R-02 | After a crash, the persisted commit index can lag behind the applied index. Although raft-rs accepts this state on restart, the first `advance` panics, leaving the node in a crash loop ([PR #492](https://github.com/tikv/raft-rs/pull/492)). |
| raft-rs | R-03 | The leader accesses the first entry of a ReadIndex request without checking whether it exists. A request with an empty entry list therefore crashes the leader ([Issue #595](https://github.com/tikv/raft-rs/issues/595)). |
| raft-rs | R-04 | A new node at term zero can panic when rejecting a pre-vote: it constructs a reply with term zero, which the message-sending code rejects ([Issue #511](https://github.com/tikv/raft-rs/issues/511)). |
| raft-rs | R-05 | After being removed from the cluster, a leader fails to step down. When it later persists or commits an entry, it may access its deleted progress record and panic ([PR #584](https://github.com/tikv/raft-rs/pull/584)). |
| raft-rs | R-07 | A removed node can still be asked to start an election. If it wins, it accesses its deleted progress record and panics. |
| raft-rs | R-08 | After persisting a snapshot but before applying it, a node can start an election and scan log entries already removed by the snapshot, causing a panic. |
| OpenRaft | OR-01 | A stale replication stream can combine old entries with a newer term's commit, causing a follower to commit and apply an entry that other replicas have overwritten ([Issue #2245](https://github.com/databendlabs/openraft/issues/2245)). |
| OpenRaft | OR-02 | A restored leader can reuse the ID of a lost entry, so replicas may apply different values; the restart obligation fails ([Issue #2167](https://github.com/databendlabs/openraft/issues/2167)). |
| OpenRaft | OR-03 | A leader can change membership before committing an entry in its term. Different leaders may then commit conflicting configurations, allowing replicas to commit different entries at the same position ([PR #2194](https://github.com/databendlabs/openraft/pull/2194)). |
| OpenRaft | OR-04 | Installing a snapshot beyond the local log can trigger an incorrect log-ID assertion and crash the node. |
| TiKV | TX-01 | A delayed pessimistic lock request can acquire a lock after its transaction has committed. A subsequent rollback of that lock causes TiKV to panic ([Issue #43540](https://github.com/pingcap/tidb/issues/43540)). |
| TiKV | TX-02 | A pessimistic async or one-phase commit can use a timestamp below a version the transaction observed after acquiring its lock, causing its update to be hidden by that version. |
| TiKV | TX-03 | A pessimistic one-phase commit can overwrite another transaction's rollback record, allowing subsequent requests to commit the rolled-back transaction. |
| Kademlia | KAD-01 | Kademlia does not check whether a peer's response matches the request, so a GET can return a record for another key and a PUT can succeed on an incorrect acknowledgement. |
| Kademlia | KAD-02 | During bootstrap, a delayed reply from an earlier phase can be counted as a successful response to a later phase's request. |
| Kademlia | KAD-03 | When a PUT specifies the same destination more than once, Kademlia counts the duplicates toward the quorum but contacts the peer only once, causing the PUT to fail even if every distinct destination acknowledges it. |
| Kademlia | KAD-04 | A background job can act on an outdated record, deleting its fresh replacement or republishing the old value. |
| Kademlia | KAD-05 | A record with less than one second of remaining lifetime is sent with a zero TTL, which the receiver interprets as no expiration. |
| Kademlia | KAD-06 | When the local TTL limit is disabled, Kademlia discards the expiration time supplied by the sender and stores the received record without expiration ([PR #6728](https://github.com/libp2p/rust-libp2p/pull/6728)). |
| Kademlia | KAD-07 | When the provider list is full, `start_providing` can return success without retaining the local provider record, preventing its later republication. |
| Kademlia | KAD-08 | When finding the closest peers, Kademlia can visit the same bucket twice and return a peer more than once. |
| Kademlia | KAD-09 | After a query path finishes, a peer's reply may leave its shared status as waiting. Later paths then wait for a reply that has already arrived, stalling the lookup until timeout. |
| Kademlia | KAD-10 | Setting a background job's interval to zero or an excessively large value can crash the node instead of being rejected as invalid configuration. |
| Kademlia | KAD-11 | An excessively large pending timeout is accepted by configuration but can overflow and crash the node when a peer connects to a full routing bucket. |
| Kademlia | KAD-12 | If the local record TTL is configured to an excessively large value, an ordinary request from a peer can overflow the expiration-time calculation and crash the node. |
| Kademlia | KAD-13 | After `stop_providing` removes a local provider record, an ongoing publication query can still announce the node as a provider. |
| Kademlia | KAD-14 | A failed connection can mark a peer as failed while a request to it is still in flight. Its later reply is reported to the application even though the query counts the peer as failed. |
| smoltcp | TCP-01 | A large RTT sample can overflow the estimator, crashing debug builds or causing release builds to use an excessive retransmission timeout. |
| smoltcp | TCP-02 | An excessively large keep-alive interval overflows the deadline calculation, crashing debug builds and producing an incorrect deadline in release builds ([Issue #1235](https://github.com/smoltcp-rs/smoltcp/issues/1235)). |
| smoltcp | TCP-03 | A transmit buffer larger than 2 GiB can hold more data than the sequence-number calculation supports, causing the node to panic when an acknowledgement arrives. |
| smoltcp | TCP-04 | Applying window scaling to the SYN window lets a peer send data beyond the receive buffer, causing the node to panic ([Issue #1227](https://github.com/smoltcp-rs/smoltcp/issues/1227)). |
| smoltcp | TCP-05 | During simultaneous open, receiving the peer's SYN before the first outgoing packet can make the receive-window calculation underflow and crash the node ([PR #1223](https://github.com/smoltcp-rs/smoltcp/pull/1223)). |
| smoltcp | TCP-06 | If a segment's payload extends beyond the receive window, smoltcp can discard the excess data but still accept its FIN, causing the application to see EOF before receiving all data ([Issue #1228](https://github.com/smoltcp-rs/smoltcp/issues/1228)). |
| smoltcp | TCP-07 | Closing a socket before its handshake completes can prevent the handshake from completing or leave the peer unaware that the connection was closed ([Issue #1233](https://github.com/smoltcp-rs/smoltcp/issues/1233)). |
| smoltcp | TCP-08 | Fast retransmission can send previously unsent data beyond the peer's receive window because it does not limit the retransmitted segment to data already in flight ([Issue #1234](https://github.com/smoltcp-rs/smoltcp/issues/1234)). |
| smoltcp | TCP-09 | After a failed fast retransmission, a keep-alive can send a zero byte at the sequence number of unacknowledged data, causing the peer to receive corrupted data ([PR #1216](https://github.com/smoltcp-rs/smoltcp/pull/1216)). |
| smoltcp | TCP-10 | An ACK for data that has not yet been sent is accepted, causing the data to be removed from the send buffer and never delivered ([Issue #1231](https://github.com/smoltcp-rs/smoltcp/issues/1231)). |
| smoltcp | TCP-11 | After receiving a peer's FIN, smoltcp still accepts and delivers subsequent data to the application, allowing it to read past the end of the stream ([Issue #1232](https://github.com/smoltcp-rs/smoltcp/issues/1232)). |
| smoltcp | TCP-12 | With a 1 GiB receive buffer, smoltcp advertises an invalid window scale, causing the peer to interpret its receive window as half its intended size and limiting throughput. |
| smoltcp | TCP-13 | A socket created with a nonempty receive buffer can return its contents as received data while still closed, even though no peer sent them. |
| Timely | TM-01 | Records sent with an empty capability set can remain buffered in an exchange and never be delivered because their flush is not forwarded. |

### Bugs in the code around them

These bugs are in external code that breaks a contract the verified component relies on.

| System | ID | Bug |
|---|---|---|
| raft-rs | R-09 | An uninitialized peer can grant a vote without persisting it. After a restart, it may vote again in the same term, allowing two leaders ([Issue #3572](https://github.com/tikv/tikv/issues/3572); [Issue #9579](https://github.com/tikv/tikv/issues/9579)). |
| TiKV | TX-04 | If a TiDB instance loses its GC lease while a transaction is active, GC can remove a conflicting delete record. The transaction can then commit and resurrect the deleted row ([Issue #69833](https://github.com/pingcap/tidb/issues/69833)). |
| TiKV | TX-05 | If a one-phase commit response is lost and a retry falls back to two-phase commit, the client can report an ordinary failure even though the transaction has committed. An application retry can then execute the transaction twice ([Issue #2062](https://github.com/tikv/client-go/issues/2062)). |
| OpenRaft | OR-05 | A reply to an earlier replication request can be mistaken for an acknowledgement of a later request, allowing a read to complete before a quorum confirms the leader and return stale data ([Issue #2246](https://github.com/databendlabs/openraft/issues/2246)). |
| Kademlia | KAD-15 | A client-mode peer can be mistaken for a server and added to the routing table, causing later lookups to contact a peer that cannot answer their requests. |
| smoltcp | TCP-14 | smoltcp's `Instant::now()` uses wall-clock time despite the socket's monotonic-clock requirement. A backward clock adjustment delays retransmissions and other TCP timers. |

## Add your system

If you have verified a system with ReFlex, please send a pull request that adds it to this page:

1. Add a row to the [Verified systems](#verified-systems) table with the system, the component, the
   spec and properties, the top theorem, and the line counts.
2. Add the bugs you found to the tables in [Bugs found](#bugs-found), with a link to the upstream
   issue or fix if there is one.
3. Check that the case is complete. [CONTRIBUTING.md](../CONTRIBUTING.md#add-a-system-you-verified)
   says what a complete case needs.

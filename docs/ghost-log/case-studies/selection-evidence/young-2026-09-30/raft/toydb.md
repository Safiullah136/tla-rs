# erikgrinaker/toydb (src/raft)

## Identity and maturity

| Item | Value |
|---|---|
| Pinned commit | `0f42c9fc3b5cfc4327b7da95417459ef8a21a006` (2026-07-28) |
| GitHub | 7,285 stars, 623 forks, 10 contributors, 929 commits, 53 issues, 23 PRs. Created 2019; last push 2026-07-27. |
| crates.io `toydb` | 1.0.1, 2,357 downloads, 0 reverse deps |
| Nature | Educational distributed SQL database by a former CockroachDB engineer; a teaching reference with many readers. It is not a production dependency. |
| Testing | 58 goldenscript scenario files (4.2K lines) under `src/raft/testscripts/node`, with deterministic message delivery, partitions and restarts. No model checking or Jepsen. |

## Code shape

The core is 1,008 cloc code lines, measured over `src/raft/{mod,node,log,message,state}.rs` after
stripping `#[cfg(test)]` items with `disc/strip_tests.py`. The inline test harness is another 1,211
lines.

| Count | Value |
|---|---|
| `async fn`, `.await`, `tokio`, `unsafe`, atomics, `Mutex`/`RwLock`, `Arc<` | 0 |
| `unwrap()` | 1 |
| `expect(` | 3 |
| `panic!` / `unreachable!` | 11 |
| `assert*!` | 43 |

The node is driven synchronously. `Node::step(self, Envelope) -> Result<Node>` and `tick()` consume and
return the node, using typestate roles `RawNode<Follower|Candidate|Leader>`. Outbound messages go into a
crossbeam `Sender` from inside the step. The log is a `storage::Engine`: `set_term_vote` always fsyncs,
and `append` and `splice` fsync by default. The state machine is a `Box<dyn State>` applied inside the
step. For a port, treat the channel, the engine and `State` as a trusted boundary.

## Features against our spec

| Feature | Present? |
|---|---|
| Pre-vote, check-quorum, leases, leader transfer | no |
| Membership change, learners | no (static peers; node.rs:163-166) |
| Snapshots / compaction | no |
| Reads | read-sequence quorum confirmation, gated on the commit term = current term and applied = commit (node.rs:1036-1066), i.e. ReadIndex semantics |
| Persistence | fsync on term/vote, append and splice (log.rs `set_term_vote`, `append`, `splice`); the commit index is not fsynced (documented) |

## Bug-hunting checklist

| # | Item | Evidence | Verdict |
|---|---|---|---|
| 1 | Higher term → follower, all roles, all messages | node.rs:349-351 (follower), 594-596 (candidate), 804-806 (leader) | OK |
| 1b | Stale term dropped | node.rs:343-346, 588-591, 799-802 | OK |
| 2 | Vote persisted before reply | `set_term_vote` flushes (log.rs) before `send` (node.rs:447-448) | OK |
| 2b | One vote per term | node.rs:428-433; `set_term_vote` asserts it | OK |
| 2c | Election restriction (term, then index) | node.rs:439-443 | OK |
| 3 | prev check | node.rs:399 | OK |
| 3b | Stale all-matching AE does not truncate | `splice` skips matching entries and returns early when all exist (log.rs `splice`); the tail is deleted only after a real conflict | OK |
| 3c | Commit = min(leaderCommit, last new entry) | The follower commits only on a heartbeat whose `last_index` matches (node.rs:373-383); `Append` never commits | OK |
| 4 | matchIndex monotone; stale rejects ignored | `Progress::advance` (node.rs:703-710); stale reject check (node.rs:880) | OK |
| 5 | Figure 8 | node.rs:999-1005 | OK |
| 6 | Membership | n/a | n/a |
| 7 | Snapshots | n/a | n/a |
| 8 | Reads | Waits for a current-term commit and full apply, then a quorum `read_seq` (node.rs:1044-1064) | OK |
| 9 | Persistence | fsync before replies (append/splice) | OK |
| 10 | Panics from network input | Many `assert!`/`panic!` on "impossible" messages. Two are reachable with crash-restart plus in-flight messages: T1 and T2. | **BUG** (panic) |

## Leads

**T1. A restarted leader panics on an in-flight response of its old term. BUG, confirmed by a test.**

The trigger:
- A leader restarts as a leaderless follower in the same term (term and vote are durable).
- An `AppendResponse`, `HeartbeatResponse` or `ReadResponse` for an Append or Heartbeat it sent before crashing then arrives.
- The follower's `step` has `panic!("follower received unexpected message {msg:?}")` (node.rs:480-484).

The goldenscript `repro/toydb/zz_restart_leader_stale_response` (3 nodes: put, restart n1, n2 handles the in-flight Append, deliver to n1) fails with:

```
panicked at src/raft/node.rs:483:17: follower received unexpected message Envelope { from: 2, term: 1, to: 1, message: AppendResponse { match_index: 2, reject_index: 0 } }
```

The real transport makes this likely. `raft_send_peer` (server.rs:148-166) keeps messages in a bounded
per-peer channel and reconnects forever, so a response produced while n1 was down is delivered when
n1 comes back. It only needs n1 to restart within the election timeout.

**T2. A restarted follower panics on a ClientResponse for a request it forwarded before crashing. BUG, confirmed by a test.**

`assert_eq!(Some(msg.from), self.role.leader, "client response from non-leader")` (node.rs:469) fires
when the restarted follower has `leader == None` and the old leader's `ClientResponse` arrives before
any heartbeat. The goldenscript is `repro/toydb/zz_restart_follower_stale_client_response`:
`panicked at src/raft/node.rs:469:17: assertion left == right failed: client response from non-leader`.

**How to run.** Copy the scripts into `src/raft/testscripts/node/`, `touch src/raft/node.rs` (the test list
is generated at compile time), then run `cargo test --lib raft::node::tests::scripts::zz_`. The scripts
were removed from the scratch clone afterwards.

The protocol logic looked clean on every safety item checked. Its style makes this sort of bug likely:
every "impossible" message is a `panic!`/`assert!`. A refinement proof has to discharge each one, and T1
and T2 are exactly the obligations that fail once crash-restart (our `LStepAside` plus the persistence
boundary) is in the model.

## Scores

| Criterion | Score / notes |
|---|---|
| (1) Code shape | Excellent: synchronous, typestate, no async, unsafe, atomics or locks in the core. The channel send and the storage engine are the trusted boundary. |
| (2) Own logic | Yes |
| (3) Immature with users | Mature for a teaching project: clean, heavily scenario-tested, many readers, no production users. Recent activity is a 2024 rewrite. Not "young". |
| (4) Size | 1.0K code lines, the smallest serious candidate |
| Bug likelihood | **2/5**. Safety looks right. Two confirmed crash-restart panics (T1, T2). |
| Spec reuse | Very high. Plain Raft with ReadIndex-like reads. The spec needs nothing new except the `read_seq` confirmation mapping (A8-style) and the heartbeat-driven follower commit (`LFollowerHeartbeat`). |
| Effort | Port about 1 week (typestate enum by value → Verus needs a small reshaping). Instrumentation 1–2 weeks. The assertion discharge is most of the proof work. |
| Verdict | **Good showcase, low bug yield.** Panic-freedom findings (T1/T2) are real and easy to explain. Safety bugs are unlikely. |

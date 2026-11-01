# read_only: a reused read context lets a late heartbeat echo confirm reads at a deposed leader (stale read)

`ReadOnly` matches heartbeat echoes to reads by context alone. Once a context has been answered, the same leader
accepts it again, and a late echo from the first round is credited to the new request. `advance` then confirms
that request and every request queued before it, including reads queued after the leader was deposed. They are
answered at the deposed leader's commit index, below an index the new leader had already committed: a stale
read.

etcd/raft had the same code and bug (etcd-io/raft#392). It fixed it in etcd-io/raft#397, which makes heartbeat
contexts per-leader sequence numbers, and documented the restriction in etcd-io/raft#398. raft-rs still has the
old design.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying raft-rs
against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). To prove that a read is
answered at no less than the commit index at request time, every echo credited to a request must have been sent
after the request was queued. Matching by context ensures this only if a context names at most one request per
leader term. raft-rs records nothing that guarantees it, so the proof failed on the read path. The test below
reproduces the stale read on master.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verifier.

**Where.** `src/read_only.rs` on master ad13f3d:

```rust
pub fn add_request(&mut self, index: u64, req: Message, self_id: u64) {
    let ctx = {
        let key: &[u8] = req.entries[0].data.as_ref();
        if self.pending_read_index.contains_key(key) {
            return;
        }
        key.to_vec()
    };
    // ...
    self.pending_read_index.insert(ctx.clone(), status);
    self.read_index_queue.push_back(ctx);
}

pub fn recv_ack(&mut self, id: u64, ctx: &[u8]) -> Option<&HashSet<u64>> {
    self.pending_read_index.get_mut(ctx).map(|rs| {
        rs.acks.insert(id);
        &rs.acks
    })
}
```

`advance(ctx)` pops every request up to and including `ctx`; `handle_heartbeat_response` (`src/raft.rs`) calls it
once `recv_ack` reports a quorum. An answered context is no longer in `pending_read_index`, so `add_request`
accepts it again, and echoes of the two rounds look the same. The comment at the leader's `MsgReadIndex`
handling already suggests the fix: "use an internally defined context instead of the user given context".

The `ReadState` docs ask for a unique `request_ctx`, but retrying with the same context is natural, and TiKV does
it (below). Also, the stale answer goes to a *different* read, queued before the reused one, so a caller that
follows the rule can be hit because another caller did not.

**Reproduction.** Three voters; node 1 leads at term 1 with commit index 1.
1. Read X at node 1. Node 2's echo is delivered, node 3's is held. X is answered.
2. Node 1 is partitioned. Node 2 wins term 2 and commits an entry: the cluster commit index is 3.
3. Read Y reaches node 1, which still believes it leads, and is queued at index 1.
4. X is retried at node 1 with the same context and queued after Y.
5. Node 3's held echo for X arrives.

```
read states after the late echo: [ReadState { index: 1, request_ctx: [89] }, ReadState { index: 1, request_ctx: [88] }]; cluster commit = 3
```

Node 1 answers Y (`[89]` is `b"Y"`) at index 1, though index 3 was committed before Y was requested. The control
`fresh_read_context_leaves_the_deposed_leader_silent` retries with a fresh context; the late echo matches nothing
and no read is answered:

```
control: read states after the late echo: []; cluster commit = 3
```

To run: save the module as `tests/read_index_ctx_reuse.rs` and run
`cargo test --test read_index_ctx_reuse -- --nocapture`.

<details><summary>Test module</summary>

```rust
//! A read context reused at the same leader lets a late heartbeat echo of an earlier round
//! confirm the whole pending read queue, so a read requested at a deposed leader is answered
//! with that leader's stale commit index. The same mechanism was reported against etcd/raft as
//! etcd-io/raft#392 and fixed by etcd-io/raft#397.
use raft::eraftpb::{ConfState, Message, MessageType};
use raft::storage::MemStorage;
use raft::{Config, RawNode, ReadState};
use std::collections::HashMap;

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

struct Out {
    msgs: Vec<Message>,
    reads: Vec<ReadState>,
}

/// Persist what the ready carries, collect its messages and read states, advance.
fn drain(node: &mut RawNode<MemStorage>) -> Out {
    let mut out = Out { msgs: Vec::new(), reads: Vec::new() };
    while node.has_ready() {
        let mut rd = node.ready();
        if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
        if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
        out.reads.extend(rd.take_read_states());
        out.msgs.extend(rd.take_messages());
        out.msgs.extend(rd.take_persisted_messages()); // the entries/hs above are persisted
        let mut light = node.advance(rd);
        out.msgs.extend(light.take_messages());
        node.advance_apply();
    }
    out
}

/// Deliver `msgs` to their destinations among `nodes`, except those `keep` holds back.
fn deliver(
    nodes: &mut HashMap<u64, RawNode<MemStorage>>,
    msgs: Vec<Message>,
    hold: &mut Vec<Message>,
    keep: impl Fn(&Message) -> bool,
) {
    for m in msgs {
        if keep(&m) {
            hold.push(m);
            continue;
        }
        if let Some(n) = nodes.get_mut(&m.to) {
            n.step(m).unwrap();
        }
    }
}

/// Run message exchange to quiescence among `live` nodes (others are partitioned away).
fn settle(nodes: &mut HashMap<u64, RawNode<MemStorage>>, live: &[u64]) -> Vec<ReadState> {
    let mut reads = Vec::new();
    loop {
        let mut pending = Vec::new();
        for id in live {
            let mut out = drain(nodes.get_mut(id).unwrap());
            reads.append(&mut out.reads);
            pending.extend(out.msgs.into_iter().filter(|m| live.contains(&m.to)));
        }
        if pending.is_empty() {
            return reads;
        }
        let mut none = Vec::new();
        deliver(nodes, pending, &mut none, |_| false);
    }
}

fn new_node(id: u64) -> RawNode<MemStorage> {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let mut cfg = Config::new(id);
    cfg.election_tick = 10;
    cfg.heartbeat_tick = 1;
    cfg.validate().unwrap();
    RawNode::new(&cfg, storage, &logger()).unwrap()
}

/// Builds the scenario up to the point where the deposed node 1 holds pending reads Y and
/// `retry` (a second read, with the given context) while node 3's round-1 echo for X is
/// still in flight; returns the nodes, the held echo, and the cluster's commit index.
fn deposed_leader_with_pending_reads(retry: &[u8]) -> (HashMap<u64, RawNode<MemStorage>>, Message, u64) {
    let mut nodes: HashMap<u64, RawNode<MemStorage>> = (1..=3).map(|i| (i, new_node(i))).collect();
    let ctx_x: Vec<u8> = b"X".to_vec();
    let ctx_y: Vec<u8> = b"Y".to_vec();

    // Node 1 becomes leader at term 1 and commits its no-op (commit index 1).
    nodes.get_mut(&1).unwrap().campaign().unwrap();
    settle(&mut nodes, &[1, 2, 3]);
    let c1 = nodes[&1].raft.raft_log.committed;
    assert_eq!(nodes[&1].raft.state, raft::StateRole::Leader);
    assert_eq!(c1, 1);

    // Round 1: read X at node 1. Deliver node 2's heartbeat echo, HOLD node 3's.
    nodes.get_mut(&1).unwrap().read_index(ctx_x.clone());
    let out = drain(nodes.get_mut(&1).unwrap());
    let mut held = Vec::new();
    deliver(&mut nodes, out.msgs, &mut held, |_| false);
    let mut echoes = Vec::new();
    for id in [2u64, 3] {
        echoes.extend(drain(nodes.get_mut(&id).unwrap()).msgs);
    }
    deliver(&mut nodes, echoes, &mut held, |m| m.from == 3 && m.msg_type == MessageType::MsgHeartbeatResponse);
    assert_eq!(held.len(), 1, "node 3's echo for X is held back");
    let reads = drain(nodes.get_mut(&1).unwrap()).reads;
    assert_eq!(reads.len(), 1);
    assert_eq!(reads[0].request_ctx, ctx_x);
    assert_eq!(reads[0].index, c1);

    // Node 1 is partitioned away. Nodes 2 and 3 elect node 2 at term 2 and commit a new entry.
    nodes.get_mut(&2).unwrap().campaign().unwrap();
    settle(&mut nodes, &[2, 3]);
    assert_eq!(nodes[&2].raft.state, raft::StateRole::Leader);
    nodes.get_mut(&2).unwrap().propose(vec![], b"v".to_vec()).unwrap();
    settle(&mut nodes, &[2, 3]);
    let c2 = nodes[&2].raft.raft_log.committed;
    assert!(c2 > c1, "the cluster committed past node 1's commit index: {c2} > {c1}");
    assert_eq!(nodes[&1].raft.state, raft::StateRole::Leader, "node 1 still believes it leads");

    // A new read Y reaches the deposed node 1: it must never be answered (no quorum echoes it).
    nodes.get_mut(&1).unwrap().read_index(ctx_y.clone());
    let out = drain(nodes.get_mut(&1).unwrap());
    assert!(out.reads.is_empty());
    // Then a second read arrives with context `retry`.
    nodes.get_mut(&1).unwrap().read_index(retry.to_vec());
    let out = drain(nodes.get_mut(&1).unwrap());
    assert!(out.reads.is_empty());

    let late = held.pop().unwrap();
    assert_eq!(late.context, ctx_x);
    (nodes, late, c2)
}

/// Control: with a fresh context for the second read, the late echo for X matches nothing
/// and the deposed leader answers no read.
#[test]
fn fresh_read_context_leaves_the_deposed_leader_silent() {
    let (mut nodes, late, c2) = deposed_leader_with_pending_reads(b"Z");
    nodes.get_mut(&1).unwrap().step(late).unwrap();
    let reads = drain(nodes.get_mut(&1).unwrap()).reads;
    eprintln!("control: read states after the late echo: {reads:?}; cluster commit = {c2}");
    assert!(reads.is_empty(), "no read may be answered at a deposed leader");
}

#[test]
fn reused_read_context_answers_a_read_at_a_deposed_leader_with_a_stale_index() {
    let (mut nodes, late, c2) = deposed_leader_with_pending_reads(b"X");
    nodes.get_mut(&1).unwrap().step(late).unwrap();
    let reads = drain(nodes.get_mut(&1).unwrap()).reads;
    eprintln!("read states after the late echo: {reads:?}; cluster commit = {c2}");
    let y = reads.iter().find(|r| r.request_ctx == b"Y".to_vec()).expect("Y was answered by the stale echo");
    assert!(y.index < c2, "stale read: Y answered at index {} while the cluster committed {}", y.index, c2);
}
```

</details>

**Impact.** A read-index read, meant to be linearizable, returns state older than a write acknowledged before
the read was sent. The trigger is a context reused at one leader and an echo delayed past the retry: the fault
pattern behind etcd's report, an Antithesis stale-read finding (etcd-io/etcd#20418) with partial partitions,
stalled connections and paused processes.

TiKV's follower read retries reuse the context (`Peer::retry_pending_reads`, filed separately in tikv/tikv). In
a controlled run in TiKV's integration tests (scripted delays, forced election), the deposed leader answered a
read-index `Get` with the value from before a write the new leader had acknowledged, in 12 of 12 runs. It then
renewed its lease from that read, so a following lease read was stale too. We have not reproduced this with
natural election timing and do not expect it to be common in production.

**Fix.** Port etcd-io/raft#397: tag each pending request with a per-leader sequence number, send it as the
heartbeat context, track the highest number each follower echoed, and confirm a request once a quorum echoed a
number at least as large. A late echo then cannot confirm a request queued after it was sent, and duplicate
contexts are harmless. Followers echo the context unchanged, so only the leader changes.

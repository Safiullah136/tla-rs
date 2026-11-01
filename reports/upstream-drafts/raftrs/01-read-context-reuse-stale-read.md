# read_only: a reused read context lets a late heartbeat echo confirm reads at a deposed leader (stale read)

`ReadOnly` matches heartbeat echoes to read requests by their context alone. A context can be used again at
the same leader once its first round has been answered. A late echo from that first round is then credited to
the new request. `advance` confirms that request together with every request queued before it, and some of
those may have been queued after this leader was deposed. They are answered with the deposed leader's commit
index, although the new leader had already committed and acknowledged a later index before they were
requested. The result is a stale read.

etcd/raft had the same code and the same bug. It was reported as etcd-io/raft#392 and fixed by
etcd-io/raft#397, which makes heartbeat contexts per-leader sequence numbers. etcd-io/raft#398 documents that a
read must not be retried with the same context. raft-rs's `read_only.rs` still uses the old design.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying raft-rs
against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). The specification's
read property says that a read is answered with an index no smaller than the commit index at the time the read
was requested. The proof needs every echo credited to a request to have been sent after that request was
queued. Matching by context guarantees this only if a context names at most one request per leader term.
raft-rs keeps no record that would establish that, so the verifier could not prove the property for the read
path. The test below reproduces the stale read on master.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verifier.

**Where.** `src/read_only.rs`, on master ad13f3d:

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

`advance(ctx)` pops every request queued up to and including `ctx`. `handle_heartbeat_response`
(`src/raft.rs`) calls `recv_ack(m.from, &m.context)` and, once that request has a quorum, `advance(&m.context)`.
Once a context has been answered it is no longer in `pending_read_index`, so `add_request` accepts it again.
After that, an echo of the first round and an echo of the second look the same. The comment at the leader's
`MsgReadIndex` handling already points at the fix: "use an internally defined context instead of the user
given context".

The `ReadState` documentation asks callers to use a unique id as `request_ctx`. Retrying a read with the same
context is still a natural thing for a client to do, and TiKV does it (below). The stale answer also goes to a
*different* read, one queued before the reused context, so a caller that follows the rule can get the stale
answer because another caller did not.

**Reproduction.** The scenario:
- There are three voters. Node 1 leads at term 1 with commit index 1.
- A read X arrives at node 1. Node 2's echo is delivered, and node 3's echo is held in the network. X is
  answered.
- Node 1 is partitioned away. Nodes 2 and 3 elect node 2 at term 2, and node 2 commits a new entry. The
  cluster's commit index is now 3.
- A read Y reaches node 1, which still believes it leads. Y is queued at index 1. Its heartbeats reach no one.
- X is retried at node 1 with the same context and is queued after Y.
- Node 3's held echo for X arrives.

```
read states after the late echo: [ReadState { index: 1, request_ctx: [89] }, ReadState { index: 1, request_ctx: [88] }]; cluster commit = 3
```

Node 1 answers Y (`[89]` is `b"Y"`) at index 1, although index 3 was committed before Y was requested. The
control test `fresh_read_context_leaves_the_deposed_leader_silent` runs the same scenario with a fresh context
for the retry. There the late echo matches nothing, and node 1 answers no read:

```
control: read states after the late echo: []; cluster commit = 3
```

To run it, save the module as `tests/read_index_ctx_reuse.rs` and run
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

**Impact.** A read-index read, which is meant to be linearizable, returns state older than a write that was
acknowledged before the read was sent. It needs a context used twice at one leader and a heartbeat echo delayed
past the retry. That is the pattern etcd's report came from: a stale-read finding by Antithesis
(etcd-io/etcd#20418), with partial partitions, stalled connections that later deliver their backlog, and paused
processes.

We also reproduced the mechanism inside TiKV, whose follower read retries reuse the context
(`Peer::retry_pending_reads`; reported separately in tikv/tikv). This was a controlled scenario in TiKV's
integration test framework, with scripted message delays and a forced election. The deposed leader answered a
read-index `Get` with the value from before a write that the new leader had acknowledged, in 12 of 12 runs.
TiKV then renewed the deposed leader's lease from that read, so a lease read right after also returned the old
value. A natural trigger needs an idle region, a lost read-index response and message delays of several
seconds. We have not reproduced it with natural election timing, and we do not expect it to be common in
production.

**Fix.** Port etcd-io/raft#397. It gives each pending request a per-leader sequence number and sends that
number as the heartbeat context. For each follower it records the highest number echoed, and it confirms a
request once a quorum has echoed a number at least as large. A late echo then cannot confirm a request queued
after the echo was sent, and duplicate client contexts are harmless. Followers echo the context unchanged, so
only the leader's code changes, as in etcd.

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

    // node 3's echo of the first round (it carries whatever context X's heartbeats carried)
    let late = held.pop().unwrap();
    assert_eq!(late.msg_type, MessageType::MsgHeartbeatResponse);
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

TiKV's follower read retries reuse the context (`Peer::retry_pending_reads`; we will file this in tikv/tikv and link
it here). In a controlled run in TiKV's integration tests (scripted delays, forced election), the deposed leader
answered a read-index `Get` with the value from before a write the new leader had acknowledged, in 12 of 12 runs. It
then renewed its lease from that read, so a following lease read was stale too. We have not reproduced this with
natural election timing and do not expect it to be common in production.

**Fix.** Queue a read under an id the leader assigns, not under the requester's context. Heartbeats carry the id,
and an echo confirms the request it names and every request queued before it, as now. A late echo of an earlier
round names an id that is no longer pending, so it confirms nothing, even when the requester reuses its context. The
`ReadState` still returns the requester's context, a request whose context is already pending is still merged into
it (through an index of the pending contexts, so queueing stays a hash lookup), and only the leader changes
(followers echo the context unchanged). One signature changes: `ReadOnly::add_request` returns the id; `ReadOnly`
gains two private fields. etcd-io/raft#397 fixed the same bug with a larger change (per-follower acknowledged
indices, confirmed by quorum index); porting it is the other option.

**Formally verified fix.** We made this change in our Verus port. Before, the proof needed a precondition that a
read context is never reused within a leader term. With the fix, Verus proves without it that the port refines our
specification, whose reads are proved linearizable: a read is answered at an index no smaller than the commit index
when it was requested. The proof assumes that the per-term request counter does not overflow.

On master ad13f3d with the patch, raft-rs's own tests pass (`cargo test --all`, 271 tests; the patch updates one
test that read the request context off the heartbeat). The reproduction above asserts the stale read, so with the
patch it fails, as it should. The regression tests below assert the fixed behaviour, and all four pass with the
patch:

```
running 4 tests
test a_context_pending_twice_is_answered_once ... ok
test a_reused_context_is_answered_again_at_a_live_leader ... ok
test fresh_read_context_answers_no_read_at_the_deposed_leader ... control: read states after the late echo: []; cluster commit = 3
ok
test reused_read_context_answers_no_read_at_the_deposed_leader ... read states after the late echo: []; cluster commit = 3
ok

test result: ok. 4 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.02s
```

On master, `reused_read_context_answers_no_read_at_the_deposed_leader` fails: the late echo answers Y and X, as in
the reproduction. The other three also pass on master, because they check behaviour the fix keeps: the control,
a reused context answered again at a live leader, and a context pending twice answered once. To run: save the
module as `tests/read_index_ctx_reuse_fixed.rs` and run
`cargo test --test read_index_ctx_reuse_fixed -- --nocapture`.

<details><summary>Regression tests</summary>

```rust
//! Regression test for the fix of `ReadOnly` (a read is queued under an id the leader assigns): a
//! late heartbeat echo of an earlier round confirms no read at a deposed leader, whether the
//! retry reuses the context or not; at a live leader a reused context is answered again, and a
//! context that is pending twice is answered once.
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

    // node 3's echo of the first round (it carries whatever context X's heartbeats carried)
    let late = held.pop().unwrap();
    assert_eq!(late.msg_type, MessageType::MsgHeartbeatResponse);
    (nodes, late, c2)
}

#[test]
fn reused_read_context_answers_no_read_at_the_deposed_leader() {
    let (mut nodes, late, c2) = deposed_leader_with_pending_reads(b"X");
    nodes.get_mut(&1).unwrap().step(late).unwrap();
    let reads = drain(nodes.get_mut(&1).unwrap()).reads;
    eprintln!("read states after the late echo: {reads:?}; cluster commit = {c2}");
    assert!(reads.is_empty(), "no read may be answered at a deposed leader");
}

#[test]
fn fresh_read_context_answers_no_read_at_the_deposed_leader() {
    let (mut nodes, late, c2) = deposed_leader_with_pending_reads(b"Z");
    nodes.get_mut(&1).unwrap().step(late).unwrap();
    let reads = drain(nodes.get_mut(&1).unwrap()).reads;
    eprintln!("control: read states after the late echo: {reads:?}; cluster commit = {c2}");
    assert!(reads.is_empty(), "no read may be answered at a deposed leader");
}

#[test]
fn a_reused_context_is_answered_again_at_a_live_leader() {
    let mut nodes: HashMap<u64, RawNode<MemStorage>> = (1..=3).map(|i| (i, new_node(i))).collect();
    nodes.get_mut(&1).unwrap().campaign().unwrap();
    settle(&mut nodes, &[1, 2, 3]);
    for round in 0..2 {
        nodes.get_mut(&1).unwrap().read_index(b"X".to_vec());
        let reads = settle(&mut nodes, &[1, 2, 3]);
        assert_eq!(reads.len(), 1, "round {round}: X is answered once");
        assert_eq!(reads[0].request_ctx, b"X".to_vec());
        assert_eq!(reads[0].index, nodes[&1].raft.raft_log.committed);
    }
}

#[test]
fn a_context_pending_twice_is_answered_once() {
    let mut nodes: HashMap<u64, RawNode<MemStorage>> = (1..=3).map(|i| (i, new_node(i))).collect();
    nodes.get_mut(&1).unwrap().campaign().unwrap();
    settle(&mut nodes, &[1, 2, 3]);
    nodes.get_mut(&1).unwrap().read_index(b"X".to_vec());
    nodes.get_mut(&1).unwrap().read_index(b"X".to_vec());
    let reads = settle(&mut nodes, &[1, 2, 3]);
    assert_eq!(reads.len(), 1, "the second request was merged into the pending one");
    assert_eq!(reads[0].request_ctx, b"X".to_vec());
}
```

</details>

<details><summary>Patch against master ad13f3d</summary>

```diff
--- a/src/read_only.rs
+++ b/src/read_only.rs
@@ -62,6 +62,10 @@
     pub option: ReadOnlyOption,
     pub pending_read_index: HashMap<Vec<u8>, ReadIndexStatus>,
     pub read_index_queue: VecDeque<Vec<u8>>,
+    /// The ids of the pending requests, by request context.
+    pending_ids: HashMap<Vec<u8>, Vec<u8>>,
+    /// The id the next read request is queued under.
+    next_id: u64,
 }
 
 impl ReadOnly {
@@ -70,28 +74,38 @@
             option,
             pending_read_index: HashMap::default(),
             read_index_queue: VecDeque::new(),
+            pending_ids: HashMap::default(),
+            next_id: 0,
         }
     }
 
-    /// Adds a read only request into readonly struct.
+    /// Adds a read only request into readonly struct and returns the context
+    /// that the heartbeats confirming it carry.
+    ///
+    /// A request is queued under an id unique within this `ReadOnly` (one
+    /// leader term), not under its request context: a heartbeat response to an
+    /// earlier round must not confirm a later request, even one that reuses the
+    /// context. A request whose context is already pending is not queued again;
+    /// the pending request's id is returned.
     ///
     /// `index` is the commit index of the raft state machine when it received
     /// the read only request.
     ///
     /// `m` is the original read only request message from the local or remote node.
-    pub fn add_request(&mut self, index: u64, req: Message, self_id: u64) {
-        let ctx = {
-            let key: &[u8] = req.entries[0].data.as_ref();
-            if self.pending_read_index.contains_key(key) {
-                return;
-            }
-            key.to_vec()
-        };
+    pub fn add_request(&mut self, index: u64, req: Message, self_id: u64) -> Vec<u8> {
+        let request_ctx: &[u8] = req.entries[0].data.as_ref();
+        if let Some(id) = self.pending_ids.get(request_ctx) {
+            return id.clone();
+        }
+        let id = self.next_id.to_le_bytes().to_vec();
+        self.next_id += 1;
+        self.pending_ids.insert(request_ctx.to_vec(), id.clone());
         let mut acks = HashSet::<u64>::default();
         acks.insert(self_id);
         let status = ReadIndexStatus { req, index, acks };
-        self.pending_read_index.insert(ctx.clone(), status);
-        self.read_index_queue.push_back(ctx);
+        self.pending_read_index.insert(id.clone(), status);
+        self.read_index_queue.push_back(id.clone());
+        id
     }
 
     /// Notifies the ReadOnly struct that the raft state machine received
@@ -118,6 +132,7 @@
             for _ in 0..=i {
                 let rs = self.read_index_queue.pop_front().unwrap();
                 let status = self.pending_read_index.remove(&rs).unwrap();
+                self.pending_ids.remove(status.req.entries[0].data.as_ref());
                 rss.push(status);
             }
         }
--- a/src/raft.rs
+++ b/src/raft.rs
@@ -2161,16 +2161,15 @@
                     return Ok(());
                 }
 
-                // thinking: use an internally defined context instead of the user given context.
-                // We can express this in terms of the term and index instead of
-                // a user-supplied value.
-                // This would allow multiple reads to piggyback on the same message.
+                // The heartbeats carry an id the leader assigns to the request, not
+                // the user given context, which may repeat (see `add_request`).
                 match self.read_only.option {
                     ReadOnlyOption::Safe => {
-                        let ctx = m.entries[0].data.to_vec();
-                        self.r
-                            .read_only
-                            .add_request(self.r.raft_log.committed, m, self.r.id);
+                        let ctx = self.r.read_only.add_request(
+                            self.r.raft_log.committed,
+                            m,
+                            self.r.id,
+                        );
                         self.bcast_heartbeat_with_ctx(Some(ctx));
                     }
                     ReadOnlyOption::LeaseBased => {
--- a/harness/tests/integration_cases/test_raft.rs
+++ b/harness/tests/integration_cases/test_raft.rs
@@ -1448,7 +1448,6 @@
     sm.raft_log.commit_to(last_index);
 
     let ctx = "ctx";
-    let vec_ctx = ctx.as_bytes().to_vec();
 
     // leader starts linearizable read request.
     // more info: raft dissertation 6.4, step 2.
@@ -1462,7 +1461,8 @@
     let msgs = sm.read_messages();
     assert_eq!(msgs.len(), 1);
     assert_eq!(msgs[0].get_msg_type(), MessageType::MsgHeartbeat);
-    assert_eq!(msgs[0].context, &vec_ctx[..]);
+    // the heartbeat carries the id the request is queued under
+    let vec_ctx = msgs[0].context.to_vec();
     assert_eq!(sm.read_only.read_index_queue.len(), 1);
     assert_eq!(sm.read_only.pending_read_index.len(), 1);
     assert!(sm.read_only.pending_read_index.contains_key(&vec_ctx));
```

</details>

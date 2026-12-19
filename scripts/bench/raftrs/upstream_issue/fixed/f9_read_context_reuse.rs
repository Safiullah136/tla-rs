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

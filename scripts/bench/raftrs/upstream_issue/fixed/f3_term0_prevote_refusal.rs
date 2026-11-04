//! Regression test for the fix of the vote arm of `step` (a node at term 0 does not send the
//! refusal of a pre-vote, tikv/raft-rs#511): in a fresh cluster with pre-vote and distinct
//! priorities, the higher-priority nodes refuse a lower-priority node's pre-vote without
//! panicking and without replying, and the highest-priority node is then elected.
use raft::eraftpb::{ConfState, Message, MessageType};
use raft::storage::MemStorage;
use raft::{Config, RawNode, StateRole};
use std::collections::HashMap;

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

/// Persist what the ready carries, advance; return the messages to send.
fn drain(node: &mut RawNode<MemStorage>) -> Vec<Message> {
    let mut msgs = Vec::new();
    while node.has_ready() {
        let mut rd = node.ready();
        if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
        if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
        msgs.extend(rd.take_messages());
        msgs.extend(rd.take_persisted_messages());
        let mut light = node.advance(rd);
        msgs.extend(light.take_messages());
        node.advance_apply();
    }
    msgs
}

/// Deliver messages among the three nodes until none is left; return every message delivered.
fn settle(nodes: &mut HashMap<u64, RawNode<MemStorage>>) -> Vec<Message> {
    let mut delivered = Vec::new();
    loop {
        let mut pending = Vec::new();
        for id in 1..=3u64 {
            pending.extend(drain(nodes.get_mut(&id).unwrap()));
        }
        if pending.is_empty() {
            return delivered;
        }
        for m in pending {
            delivered.push(m.clone());
            nodes.get_mut(&m.to).unwrap().step(m).unwrap();
        }
    }
}

#[test]
fn term0_nodes_refuse_a_lower_priority_prevote_without_replying() {
    // node 1 has the highest priority, node 3 the lowest; every node starts at term 0
    let mut nodes: HashMap<u64, RawNode<MemStorage>> = (1..=3u64)
        .map(|id| {
            let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
            let mut cfg = Config::new(id);
            cfg.pre_vote = true;
            cfg.priority = 4 - id as i64;
            cfg.validate().unwrap();
            (id, RawNode::new(&cfg, storage, &logger()).unwrap())
        })
        .collect();
    assert!(nodes.values().all(|n| n.raft.term == 0));

    // node 3 pre-campaigns; nodes 1 and 2 refuse (lower priority at an equal log) at term 0
    nodes.get_mut(&3).unwrap().campaign().unwrap();
    let delivered = settle(&mut nodes);
    assert!(
        delivered.iter().all(|m| m.get_msg_type() != MessageType::MsgRequestPreVoteResponse),
        "a node at term 0 does not reply to a pre-vote it refuses"
    );
    assert_eq!(nodes[&3].raft.state, StateRole::PreCandidate);
    assert!(nodes.values().all(|n| n.raft.term == 0), "no term moved");

    // node 1 pre-campaigns and is elected
    nodes.get_mut(&1).unwrap().campaign().unwrap();
    settle(&mut nodes);
    assert_eq!(nodes[&1].raft.state, StateRole::Leader);
    assert_eq!(nodes[&1].raft.term, 1);
    assert_eq!(nodes[&3].raft.state, StateRole::Follower);
}

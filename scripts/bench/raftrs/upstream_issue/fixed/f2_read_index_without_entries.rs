//! Regression test for the fix of the leader's `MsgReadIndex` arm (a request without entries is
//! dropped): neither a single-node nor a three-node leader panics, nothing is answered, and a
//! well-formed read is still served afterwards.
use raft::eraftpb::{ConfState, Message, MessageType};
use raft::storage::MemStorage;
use raft::{Config, RawNode, ReadState, StateRole};
use std::collections::HashMap;

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

/// Persist what the ready carries, advance; return the messages to send and the read states.
fn drain(node: &mut RawNode<MemStorage>) -> (Vec<Message>, Vec<ReadState>) {
    let (mut msgs, mut reads) = (Vec::new(), Vec::new());
    while node.has_ready() {
        let mut rd = node.ready();
        if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
        if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
        reads.extend(rd.take_read_states());
        msgs.extend(rd.take_messages());
        msgs.extend(rd.take_persisted_messages());
        let mut light = node.advance(rd);
        msgs.extend(light.take_messages());
        node.advance_apply();
    }
    (msgs, reads)
}

/// Deliver messages among the nodes until none is left; return the read states produced.
fn settle(nodes: &mut HashMap<u64, RawNode<MemStorage>>) -> Vec<ReadState> {
    let mut reads = Vec::new();
    loop {
        let mut pending = Vec::new();
        let mut ids: Vec<u64> = nodes.keys().copied().collect();
        ids.sort();
        for id in ids {
            let (msgs, rs) = drain(nodes.get_mut(&id).unwrap());
            pending.extend(msgs);
            reads.extend(rs);
        }
        if pending.is_empty() {
            return reads;
        }
        for m in pending {
            nodes.get_mut(&m.to).unwrap().step(m).unwrap();
        }
    }
}

fn cluster(n: u64) -> HashMap<u64, RawNode<MemStorage>> {
    let voters: Vec<u64> = (1..=n).collect();
    let mut nodes: HashMap<u64, RawNode<MemStorage>> = voters
        .iter()
        .map(|&id| {
            let storage = MemStorage::new_with_conf_state(ConfState { voters: voters.clone(), ..Default::default() });
            (id, RawNode::new(&Config::new(id), storage, &logger()).unwrap())
        })
        .collect();
    nodes.get_mut(&1).unwrap().campaign().unwrap();
    settle(&mut nodes);
    assert_eq!(nodes[&1].raft.state, StateRole::Leader);
    nodes
}

/// A read-index request with no entries, as a peer (`from`) would forward it.
fn read_index_without_entries(from: u64) -> Message {
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgReadIndex);
    m.from = from;
    m
}

#[test]
fn single_node_leader_drops_read_index_without_entries() {
    let mut nodes = cluster(1);
    nodes.get_mut(&1).unwrap().step(read_index_without_entries(1)).unwrap();
    assert!(settle(&mut nodes).is_empty(), "nothing is answered");

    nodes.get_mut(&1).unwrap().read_index(b"ctx".to_vec());
    let reads = settle(&mut nodes);
    assert_eq!(reads.len(), 1, "a well-formed read is still answered");
    assert_eq!(reads[0].request_ctx, b"ctx".to_vec());
}

#[test]
fn leader_drops_forwarded_read_index_without_entries() {
    let mut nodes = cluster(3);
    nodes.get_mut(&1).unwrap().step(read_index_without_entries(2)).unwrap();
    assert!(settle(&mut nodes).is_empty(), "nothing is answered");

    nodes.get_mut(&1).unwrap().read_index(b"ctx".to_vec());
    let reads = settle(&mut nodes);
    assert_eq!(reads.len(), 1, "a well-formed read is still answered");
    assert_eq!(reads[0].request_ctx, b"ctx".to_vec());
}

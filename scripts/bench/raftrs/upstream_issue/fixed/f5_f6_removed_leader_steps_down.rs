//! Regression test for the fix of `post_conf_change` (a removed or demoted leader steps down): the
//! two paths that used to panic -- the next commit and persisting an entry accepted before the
//! removal was applied -- run through on the follower it has become.
use raft::eraftpb::{ConfChangeSingle, ConfChangeType, ConfChangeV2, ConfState, Message, MessageType};
use raft::storage::MemStorage;
use raft::{Config, RawNode};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

/// Persist what the ready carries and hand it back; return the committed entries.
fn drain(node: &mut RawNode<MemStorage>) -> Vec<raft::eraftpb::Entry> {
    let mut committed = Vec::new();
    while node.has_ready() {
        let mut rd = node.ready();
        if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
        if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
        committed.extend(rd.take_committed_entries());
        let mut light = node.advance(rd);
        committed.extend(light.take_committed_entries());
        node.advance_apply();
    }
    committed
}

fn vote_response(from: u64, term: u64) -> Message {
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgRequestVoteResponse);
    m.from = from;
    m.to = 1;
    m.term = term;
    m.reject = false;
    m
}

fn append_response(from: u64, term: u64, index: u64) -> Message {
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgAppendResponse);
    m.from = from;
    m.to = 1;
    m.term = term;
    m.index = index;
    m
}

fn remove_self() -> ConfChangeV2 {
    let mut cs = ConfChangeSingle::default();
    cs.set_change_type(ConfChangeType::RemoveNode);
    cs.node_id = 1;
    let mut cc = ConfChangeV2::default();
    cc.changes = vec![cs].into();
    cc
}

/// The leader commits its removal (index 2) with a command (index 3) still in flight and applies the
/// removal: it steps down, and the acknowledgements for index 3 arrive at the follower it is now.
#[test]
fn removed_leader_steps_down_and_takes_the_next_quorum() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
    node.campaign().unwrap();
    drain(&mut node);
    let term = node.raft.term;
    node.step(vote_response(2, term)).unwrap();
    assert_eq!(node.raft.state, raft::StateRole::Leader);
    drain(&mut node);
    node.step(append_response(2, term, 1)).unwrap();
    drain(&mut node);

    node.propose_conf_change(vec![], remove_self()).unwrap();
    node.propose(vec![], b"after".to_vec()).unwrap();
    drain(&mut node);
    node.step(append_response(2, term, 2)).unwrap();
    let committed = drain(&mut node);
    assert!(committed.iter().any(|e| e.index == 2));
    let cs = node.apply_conf_change(&remove_self()).unwrap();
    assert_eq!(cs.voters, vec![2, 3]);
    assert_eq!(node.raft.state, raft::StateRole::Follower, "the removed leader steps down");
    drain(&mut node);

    // the acknowledgements that used to abort the leader in `maybe_commit`
    let _ = node.step(append_response(2, term, 3));
    let _ = node.step(append_response(3, term, 3));
    drain(&mut node);
    assert_eq!(node.raft.state, raft::StateRole::Follower);
}

/// The leader commits its removal (index 2) and accepts a command (index 3); the next Ready carries
/// entry 3 to persist and the removal to apply. The host applies it, the leader steps down, and the
/// `advance` that used to abort in `on_persist_entries` goes through.
#[test]
fn removed_leader_steps_down_and_persists_the_entry() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
    node.campaign().unwrap();
    drain(&mut node);
    let term = node.raft.term;
    node.step(vote_response(2, term)).unwrap();
    drain(&mut node);
    node.step(append_response(2, term, 1)).unwrap();
    drain(&mut node);

    node.propose_conf_change(vec![], remove_self()).unwrap();
    drain(&mut node);
    node.step(append_response(2, term, 2)).unwrap();
    node.propose(vec![], b"after".to_vec()).unwrap();

    let mut rd = node.ready();
    assert_eq!(rd.entries().last().map(|e| e.index), Some(3));
    node.mut_store().wl().append(rd.entries()).unwrap();
    if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    let committed = rd.take_committed_entries();
    assert!(committed.iter().any(|e| e.index == 2));
    node.apply_conf_change(&remove_self()).unwrap();
    assert_eq!(node.raft.state, raft::StateRole::Follower, "the removed leader steps down");

    let _light = node.advance(rd);
    drain(&mut node);
    assert_eq!(node.raft.state, raft::StateRole::Follower);
    assert_eq!(node.raft.raft_log.persisted, 3, "entry 3 is reported persisted");
}

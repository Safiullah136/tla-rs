//! A9 witnesses: each test reproduces, on UPSTREAM raft-rs, an abort at a site the
//! verifier flagged in the port once the gate admitted a node's own removal. Reporting
//! artifacts, not discovery: the verifier produced the obligation, these confirm the
//! violating input is reachable through the public API.
use raft::eraftpb::{ConfChangeSingle, ConfChangeType, ConfChangeV2, ConfState, Message, MessageType};
use raft::storage::MemStorage;
use raft::{Config, RawNode};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<String>() { return s.clone(); }
    if let Some(s) = e.downcast_ref::<&str>() { return s.to_string(); }
    "<non-string panic payload>".to_string()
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

/// Flagged by A9 once `apply_pre` no longer forbids a node's own removal: `maybe_commit`
/// unwraps the leader's own progress after advancing the commit index. A leader that applied
/// its removal (raft-rs `post_conf_change` keeps it leader, without a progress of its own) and
/// then learns that a later entry is replicated on a quorum of the new configuration aborts
/// there, before any persist reaches `on_persist_entries` (Finding 5's site).
#[test]
fn removed_leader_aborts_in_maybe_commit_on_next_quorum() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
    node.campaign().unwrap();
    drain(&mut node);
    let term = node.raft.term;
    node.step(vote_response(2, term)).unwrap();
    assert_eq!(node.raft.state, raft::StateRole::Leader);
    drain(&mut node); // the term's empty entry (index 1) is persisted
    node.step(append_response(2, term, 1)).unwrap();
    drain(&mut node);
    assert_eq!(node.raft.raft_log.committed, 1);

    // the leader proposes its own removal (index 2) and then a command (index 3)
    node.propose_conf_change(vec![], remove_self()).unwrap();
    node.propose(vec![], b"after".to_vec()).unwrap();
    drain(&mut node); // both persisted; the leader's own match is 3
    node.step(append_response(2, term, 2)).unwrap(); // node 2 has the removal: committed
    let committed = drain(&mut node);
    let cc_entry = committed.iter().find(|e| e.index == 2).expect("the removal entry is committed");
    assert_eq!(cc_entry.get_entry_type(), raft::eraftpb::EntryType::EntryConfChangeV2);
    // the application applies the committed change, as it must (in log order)
    let cs = node.apply_conf_change(&remove_self()).unwrap();
    assert_eq!(cs.voters, vec![2, 3]);
    assert_eq!(node.raft.state, raft::StateRole::Leader, "raft-rs keeps the removed node leader");
    assert!(!node.raft.promotable());
    drain(&mut node);

    // the command at index 3 reaches a quorum of the new configuration {2, 3}
    node.step(append_response(2, term, 3)).unwrap();
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.step(append_response(3, term, 3)); }));
    let msg = panic_text(r.expect_err("the removed leader did not abort in maybe_commit"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("unwrap()"), "unexpected panic text: {msg}");
}

/// Flagged by A2 (`hup` carries a port-added `requires promotable`) and reachable once a
/// follower's own removal is inside the gate: upstream `hup` does not check `promotable`
/// (etcd's does: "is unpromotable and can not campaign"), so `RawNode::campaign()` on a node
/// that applied its own removal starts an election, the remaining voters may grant it, and
/// `become_leader` unwraps the winner's own progress, which the removal deleted.
#[test]
fn removed_follower_campaign_aborts_on_winning() {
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
    assert_eq!(node.raft.raft_log.committed, 1);

    // the leader proposes its own removal, commits it, and steps down before applying it
    // (TiKV's approach; also what the certificate's host contract asks of a leader)
    node.propose_conf_change(vec![], remove_self()).unwrap();
    drain(&mut node);
    node.step(append_response(2, term, 2)).unwrap();
    let committed = drain(&mut node);
    assert!(committed.iter().any(|e| e.index == 2));
    let mut higher = Message::default();
    higher.set_msg_type(MessageType::MsgHeartbeat);
    higher.from = 2;
    higher.to = 1;
    higher.term = term + 1;
    node.step(higher).unwrap();
    assert_eq!(node.raft.state, raft::StateRole::Follower);
    let cs = node.apply_conf_change(&remove_self()).unwrap();
    assert_eq!(cs.voters, vec![2, 3]);
    assert!(!node.raft.promotable());
    drain(&mut node);

    // the removed follower is asked to campaign; upstream `hup` does not refuse it
    node.campaign().unwrap();
    assert_eq!(node.raft.state, raft::StateRole::Candidate, "hup campaigned at a non-voter");
    drain(&mut node);
    let term2 = node.raft.term;
    node.step(vote_response(2, term2)).unwrap();
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.step(vote_response(3, term2)); }));
    let msg = panic_text(r.expect_err("the removed candidate did not abort on winning"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("unwrap()"), "unexpected panic text: {msg}");
}

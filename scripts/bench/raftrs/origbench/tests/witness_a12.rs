//! A12 witnesses on UPSTREAM raft-rs, for `max_apply_unpersisted_log_limit` (apply-unpersisted).
//!
//! 1. `set_max_apply_unpersisted_log_limit` has no role check. Set at a follower with a pending
//!    (unpersisted) snapshot, the next append past the snapshot makes `ready()` abort on its own
//!    assertion "has snapshot but also has committed entries". raft-rs scopes the feature to a
//!    leader (the reset in `become_follower` and its comment); the verifier produced the
//!    obligation (gate row B48: the setter is a leader's) and this test confirms the input is
//!    reachable through the public API.
//! 2. Finding 1 reached through the feature: a leader that applied committed entries it had not
//!    persisted itself, then crashed, restarts (per `Config::applied`'s documentation) with an
//!    applied index ahead of its stored commit index and aborts on its first `advance()`.
use raft::eraftpb::{ConfState, Entry, Message, MessageType, Snapshot};
use raft::storage::MemStorage;
use raft::{Config, RawNode, StateRole};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<String>() { return s.clone(); }
    if let Some(s) = e.downcast_ref::<&str>() { return s.to_string(); }
    "<non-string panic payload>".to_string()
}

fn node(id: u64, voters: Vec<u64>) -> RawNode<MemStorage> {
    let storage = MemStorage::new_with_conf_state(ConfState { voters, ..Default::default() });
    RawNode::new(&Config::new(id), storage, &logger()).unwrap()
}

/// The ordinary loop: persist the Ready, advance, collect the messages.
fn drive(n: &mut RawNode<MemStorage>) -> Vec<Message> {
    let mut out = Vec::new();
    while n.has_ready() {
        let mut rd = n.ready();
        if let Some(hs) = rd.hs() { n.mut_store().wl().set_hardstate(hs.clone()); }
        if !rd.snapshot().is_empty() { n.mut_store().wl().apply_snapshot(rd.snapshot().clone()).unwrap(); }
        if !rd.entries().is_empty() { n.mut_store().wl().append(rd.entries()).unwrap(); }
        out.extend(rd.take_messages());
        out.extend(rd.take_persisted_messages());
        let _ = rd.take_committed_entries();
        let mut light = n.advance(rd);
        out.extend(light.take_messages());
        let _ = light.take_committed_entries();
        n.advance_apply();
    }
    out
}

/// The split loop at a leader whose host never reports persistence: the Ready is written to
/// the store (raft-rs reads the log back from it) but not reported, a leader's messages go out
/// at once, and the committed entries handed out are applied.
fn drive_unreported(n: &mut RawNode<MemStorage>) -> Vec<Message> {
    let mut out = Vec::new();
    while n.has_ready() {
        let mut rd = n.ready();
        if let Some(hs) = rd.hs() { n.mut_store().wl().set_hardstate(hs.clone()); }
        if !rd.entries().is_empty() { n.mut_store().wl().append(rd.entries()).unwrap(); }
        out.extend(rd.take_messages());
        assert!(rd.persisted_messages().is_empty(), "a leader's messages do not wait for persistence");
        let _ = rd.take_committed_entries();
        n.advance_append_async(rd);
        n.advance_apply();
    }
    out
}

#[test]
fn limit_at_a_follower_with_a_pending_snapshot_aborts_ready() {
    let mut n1 = node(1, vec![1, 2]);

    // a snapshot at index 5, term 1, from the leader 2; the host has not persisted it yet
    let mut snap = Snapshot::default();
    snap.mut_metadata().index = 5;
    snap.mut_metadata().term = 1;
    snap.mut_metadata().mut_conf_state().voters = vec![1, 2];
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgSnapshot);
    m.from = 2;
    m.to = 1;
    m.term = 1;
    m.set_snapshot(snap);
    n1.step(m).unwrap();
    assert_eq!(n1.raft.state, StateRole::Follower);
    assert_eq!(n1.raft.raft_log.committed, 5);

    // the host sets the limit at this follower (the setter takes it)
    n1.raft.set_max_apply_unpersisted_log_limit(8);

    // the leader's next append, past the snapshot: entries 6 and 7 at term 1, commit 7
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgAppend);
    m.from = 2;
    m.to = 1;
    m.term = 1;
    m.index = 5;
    m.log_term = 1;
    m.commit = 7;
    for i in 6..=7 {
        let mut e = Entry::default();
        e.index = i;
        e.term = 1;
        m.entries.push(e);
    }
    n1.step(m).unwrap();
    assert_eq!(n1.raft.raft_log.committed, 7);

    // the Ready that carries the snapshot would also hand out entries 6 and 7 (committed and
    // inside the limit, though the snapshot below them is not persisted): raft-rs aborts
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = n1.ready(); }));
    let msg = panic_text(r.expect_err("ready() with the limit set at a follower with a pending snapshot did not abort"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("has snapshot but also has committed entries"), "unexpected panic text: {msg}");
}

#[test]
fn restart_after_applying_unpersisted_entries_aborts_first_advance() {
    let mut n1 = node(1, vec![1, 2, 3]);
    let mut n2 = node(2, vec![1, 2, 3]);
    let mut n3 = node(3, vec![1, 2, 3]);

    // node 1 campaigns and wins (its vote requests go out once its Ready is persisted)
    n1.campaign().unwrap();
    let votes = drive(&mut n1);
    assert_eq!(votes.len(), 2);
    let mut replies = Vec::new();
    for m in votes {
        let to = m.to;
        if to == 2 { n2.step(m).unwrap(); replies.extend(drive(&mut n2)); } else { n3.step(m).unwrap(); replies.extend(drive(&mut n3)); }
    }
    for m in replies { n1.step(m).unwrap(); }
    assert_eq!(n1.raft.state, StateRole::Leader);

    // the host lets the leader apply entries up to 8 past what it persisted, proposes one
    // entry, and runs the leader without ever reporting its Readies persisted
    n1.raft.set_max_apply_unpersisted_log_limit(8);
    n1.propose(vec![], b"x".to_vec()).unwrap();
    let mut appends = drive_unreported(&mut n1);
    while !appends.is_empty() {
        let mut replies = Vec::new();
        for m in appends.drain(..) {
            let to = m.to;
            if to == 2 { n2.step(m).unwrap(); replies.extend(drive(&mut n2)); } else { n3.step(m).unwrap(); replies.extend(drive(&mut n3)); }
        }
        for m in replies { n1.step(m).unwrap(); }
        appends = drive_unreported(&mut n1);
    }
    let applied = n1.raft.raft_log.applied;
    assert!(applied >= 2, "the leader's empty entry and the proposal were committed by the two followers and applied at the leader");
    assert_eq!(n1.raft.raft_log.persisted, 0, "the leader itself persisted nothing");

    // the leader crashes: its store holds nothing (no Ready was reported persisted); the host
    // restarts it with the applied index its state machine reached, as `Config::applied` says
    let store = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let mut cfg = Config::new(1);
    cfg.applied = applied;
    let mut restarted = RawNode::new(&cfg, store, &logger()).unwrap();
    assert_eq!(restarted.raft.raft_log.applied, applied);
    assert_eq!(restarted.raft.raft_log.committed, 0);
    let rd = restarted.ready();
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = restarted.advance(rd); }));
    let msg = panic_text(r.expect_err("the first advance() after the restart did not abort"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("is out of range"), "unexpected panic text: {msg}");
}

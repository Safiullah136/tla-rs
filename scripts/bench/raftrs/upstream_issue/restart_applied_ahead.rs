//! `Raft::new` accepts `Config::applied` above the stored commit index ("at initialize, it is
//! possible that applied_index > committed_index"), but the first `advance()` passes that index to
//! the checked `applied_to`, which panics. Both tests restart a voter of three with such an index,
//! let its election timer produce the first Ready, and handle it in the documented loop. The second
//! test reaches the state with `max_apply_unpersisted_log_limit`: a leader that applied entries it
//! had not persisted crashes and restarts with its applied index, as `Config::applied` documents.
use raft::eraftpb::{ConfState, Entry, HardState, Message};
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

/// The documented loop on a restarted node that hears from no one: wait for `has_ready()` (the
/// election timer fires and the node campaigns), persist the Ready, `advance()`. Returns the panic.
fn first_ready_after_restart(node: &mut RawNode<MemStorage>) -> String {
    assert!(!node.has_ready(), "nothing to handle right after the restart");
    let mut ticks = 0;
    while !node.has_ready() {
        node.tick();
        ticks += 1;
        assert!(ticks < 100, "the election timer did not fire");
    }
    let rd = node.ready();
    assert!(rd.hs().is_some(), "the campaign changed the hard state");
    if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
    if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.advance(rd); }));
    panic_text(r.expect_err("the first advance() after the restart did not panic"))
}

#[test]
fn first_advance_aborts_when_config_applied_exceeds_stored_commit() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    // three entries at term 1 in the store, hard state commits 2 of them; the application reports
    // having applied 3 (its apply state outran raft's persisted commit index).
    let ents: Vec<Entry> = (1..=3).map(|i| { let mut e = Entry::default(); e.index = i; e.term = 1; e }).collect();
    storage.wl().append(&ents).unwrap();
    let hs = HardState { term: 1, vote: 0, commit: 2, ..Default::default() };
    storage.wl().set_hardstate(hs);
    let mut cfg = Config::new(1);
    cfg.applied = 3;
    cfg.validate().unwrap();
    let mut node = RawNode::new(&cfg, storage, &logger()).expect("RawNode::new accepts applied > commit");
    let msg = first_ready_after_restart(&mut node);
    eprintln!("panic: {msg}");
    assert!(msg.contains("out of range"), "unexpected panic text: {msg}");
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
fn restart_after_applying_unpersisted_entries_aborts_first_advance() {
    let mut n1 = node(1, vec![1, 2, 3]);
    let mut n2 = node(2, vec![1, 2, 3]);
    let mut n3 = node(3, vec![1, 2, 3]);

    // node 1 campaigns and wins (its vote requests go out once its Ready is persisted)
    n1.campaign().unwrap();
    let votes = drive(&mut n1);
    assert_eq!(votes.len(), 2);
    // the last hard state reported persisted (term and vote); nothing later is reported
    let reported_hs = n1.raft.hard_state();
    assert_eq!((reported_hs.term, reported_hs.vote, reported_hs.commit), (1, 1, 0));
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

    // the leader crashes: its store keeps what was reported persisted, the hard state of its
    // campaign (term and vote) and no entries; the host restarts it with the applied index its
    // state machine reached, as `Config::applied` says
    let store = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    store.wl().set_hardstate(reported_hs);
    let mut cfg = Config::new(1);
    cfg.applied = applied;
    let mut restarted = RawNode::new(&cfg, store, &logger()).unwrap();
    assert_eq!(restarted.raft.raft_log.applied, applied);
    assert_eq!(restarted.raft.raft_log.committed, 0);
    let msg = first_ready_after_restart(&mut restarted);
    eprintln!("panic: {msg}");
    assert!(msg.contains("is out of range"), "unexpected panic text: {msg}");
}

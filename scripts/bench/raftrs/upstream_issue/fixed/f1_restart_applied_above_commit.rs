//! Regression test for the fix of a restart with `Config::applied` above the stored commit index
//! (`applied_to` treats the applied index as a no-op; `restore` declines a snapshot below the
//! applied index): the first `advance()` hands out nothing and does not panic, both after a plain
//! restart and after a leader that applied unpersisted entries restarts; a snapshot below the
//! applied index is declined, and one at or above it is restored.
use raft::eraftpb::{ConfState, Entry, HardState, Message, MessageType, Snapshot};
use raft::storage::MemStorage;
use raft::{Config, RawNode, StateRole};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

/// The documented loop on a restarted node that hears from no one: wait for `has_ready()` (the
/// election timer fires and the node campaigns), persist the Ready, `advance()`.
fn first_ready_after_restart(node: &mut RawNode<MemStorage>) {
    let applied = node.raft.raft_log.applied;
    let mut ticks = 0;
    while !node.has_ready() {
        node.tick();
        ticks += 1;
        assert!(ticks < 100, "the election timer did not fire");
    }
    let mut rd = node.ready();
    assert!(rd.take_committed_entries().is_empty(), "nothing at or below the applied index is handed out again");
    if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
    if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    let mut light = node.advance(rd);
    assert!(light.take_committed_entries().is_empty());
    node.advance_apply();
    assert_eq!(node.raft.raft_log.applied, applied, "the applied index stays");
}

#[test]
fn first_advance_after_a_restart_with_applied_above_commit() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let ents: Vec<Entry> = (1..=3).map(|i| { let mut e = Entry::default(); e.index = i; e.term = 1; e }).collect();
    storage.wl().append(&ents).unwrap();
    storage.wl().set_hardstate(HardState { term: 1, vote: 0, commit: 2, ..Default::default() });
    let mut cfg = Config::new(1);
    cfg.applied = 3;
    cfg.validate().unwrap();
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
    first_ready_after_restart(&mut node);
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
        let _ = rd.take_committed_entries();
        n.advance_append_async(rd);
        n.advance_apply();
    }
    out
}

#[test]
fn first_advance_after_a_leader_that_applied_unpersisted_entries_restarts() {
    let mut n1 = node(1, vec![1, 2, 3]);
    let mut n2 = node(2, vec![1, 2, 3]);
    let mut n3 = node(3, vec![1, 2, 3]);
    n1.campaign().unwrap();
    let votes = drive(&mut n1);
    let reported_hs = n1.raft.hard_state();
    let mut replies = Vec::new();
    for m in votes {
        let to = m.to;
        if to == 2 { n2.step(m).unwrap(); replies.extend(drive(&mut n2)); } else { n3.step(m).unwrap(); replies.extend(drive(&mut n3)); }
    }
    for m in replies { n1.step(m).unwrap(); }
    assert_eq!(n1.raft.state, StateRole::Leader);

    // the leader applies entries it has not persisted (the followers committed them)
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
    assert!(applied >= 2);

    // it crashes and restarts from what was reported persisted, with its applied index
    let store = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    store.wl().set_hardstate(reported_hs);
    let mut cfg = Config::new(1);
    cfg.applied = applied;
    let mut restarted = RawNode::new(&cfg, store, &logger()).unwrap();
    first_ready_after_restart(&mut restarted);
}

/// Node 1 of {1, 2, 3} restarts with entries 1 and 2 stored, commit 2, and applied 5 (it applied
/// entries 3 to 5 before persisting them); leader 2 of term 2 sends a snapshot at `index`.
fn restarted_receives_snapshot(index: u64) -> RawNode<MemStorage> {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let ents: Vec<Entry> = (1..=2).map(|i| { let mut e = Entry::default(); e.index = i; e.term = 1; e }).collect();
    storage.wl().append(&ents).unwrap();
    storage.wl().set_hardstate(HardState { term: 1, vote: 1, commit: 2, ..Default::default() });
    let mut cfg = Config::new(1);
    cfg.applied = 5;
    cfg.validate().unwrap();
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();

    let mut snap = Snapshot::default();
    snap.mut_metadata().index = index;
    snap.mut_metadata().term = 1;
    snap.mut_metadata().mut_conf_state().voters = vec![1, 2, 3];
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgSnapshot);
    m.from = 2;
    m.to = 1;
    m.term = 2;
    m.set_snapshot(snap);
    node.step(m).unwrap();
    node
}

#[test]
fn snapshot_below_the_applied_index_is_declined() {
    let mut node = restarted_receives_snapshot(4);
    assert_eq!(node.raft.raft_log.committed, 2, "the snapshot was not restored");
    let msgs = drive(&mut node);
    let reply = msgs.iter().find(|m| m.to == 2).expect("a reply to the leader");
    assert_eq!(reply.get_msg_type(), MessageType::MsgAppendResponse);
    assert_eq!(reply.index, 2, "the reply names the commit index");
    assert_eq!(node.raft.raft_log.applied, 5);
}

#[test]
fn snapshot_at_or_above_the_applied_index_is_restored() {
    let mut node = restarted_receives_snapshot(6);
    assert_eq!(node.raft.raft_log.committed, 6, "the snapshot was restored");
    drive(&mut node);
    assert_eq!(node.raft.raft_log.applied, 6);
}

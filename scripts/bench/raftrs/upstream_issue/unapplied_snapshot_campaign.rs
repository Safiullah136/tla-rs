//! A follower that persisted a snapshot through `advance_append` (the split-apply API) but has
//! not applied it yet aborts when its election timer fires or when it is asked to campaign.
//! `hup` scans the log for unapplied configuration entries from `applied + 1`, which the
//! persisted snapshot has compacted away, and the scan treats the store's `Compacted` answer
//! as fatal.
use raft::eraftpb::{ConfState, Message, MessageType, Snapshot};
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

/// Node 1 of {1, 2} receives a snapshot at index 5 from the leader 2; the host persists the
/// Ready (snapshot, hard state) and reports it with `advance_append`, but applies later.
fn follower_with_persisted_unapplied_snapshot() -> RawNode<MemStorage> {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();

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
    node.step(m).unwrap();

    let rd = node.ready();
    assert!(!rd.snapshot().is_empty(), "the Ready carries the snapshot");
    node.mut_store().wl().apply_snapshot(rd.snapshot().clone()).unwrap();
    if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
    if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    let _light = node.advance_append(rd);
    assert_eq!(node.raft.raft_log.applied, 0, "not applied yet");
    assert_eq!(node.raft.raft_log.committed, 5);
    node
}

#[test]
fn election_timeout_after_persisted_unapplied_snapshot_aborts() {
    let mut node = follower_with_persisted_unapplied_snapshot();
    // the leader goes quiet and the election timer fires before `advance_apply`
    let r = catch_unwind(AssertUnwindSafe(|| {
        for _ in 0..100 {
            node.tick();
        }
    }));
    let msg = panic_text(r.expect_err("the election timeout after a persisted, unapplied snapshot did not abort"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("error scanning unapplied entries"), "unexpected panic text: {msg}");
}

#[test]
fn campaign_after_persisted_unapplied_snapshot_aborts() {
    let mut node = follower_with_persisted_unapplied_snapshot();
    // the scan starts at applied + 1 = 1, below the store's first index 6
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.campaign(); }));
    let msg = panic_text(r.expect_err("campaign() after a persisted, unapplied snapshot did not abort"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("error scanning unapplied entries"), "unexpected panic text: {msg}");
}

//! A node restarted with `Config::applied` above the stored commit index accepts a snapshot whose
//! index lies between the two (`restore` refuses only snapshots below the commit index), and the
//! next `ready()` panics: `RawNode` starts its apply cursor at the applied index and asserts that a
//! snapshot it hands out is not below the cursor. The state is the one `max_apply_unpersisted_log_limit`
//! leaves: leader 1 applied entries 3 to 5 before persisting them and crashed; the new leader, 2,
//! has compacted its log through index 4 and sends its snapshot at 4.
use raft::eraftpb::{ConfState, Entry, HardState, Message, MessageType, Snapshot};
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

#[test]
fn snapshot_below_the_applied_index_panics_ready_after_a_restart() {
    // node 1 of {1, 2, 3} restarts: its store holds entries 1 and 2 (term 1) and commits 2; its
    // application applied through 5, which it passes as `Config::applied`
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let ents: Vec<Entry> = (1..=2).map(|i| { let mut e = Entry::default(); e.index = i; e.term = 1; e }).collect();
    storage.wl().append(&ents).unwrap();
    storage.wl().set_hardstate(HardState { term: 1, vote: 1, commit: 2, ..Default::default() });
    let mut cfg = Config::new(1);
    cfg.applied = 5;
    cfg.validate().unwrap();
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();

    // leader 2 of term 2 sends its snapshot at index 4 (term 1)
    let mut snap = Snapshot::default();
    snap.mut_metadata().index = 4;
    snap.mut_metadata().term = 1;
    snap.mut_metadata().mut_conf_state().voters = vec![1, 2, 3];
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgSnapshot);
    m.from = 2;
    m.to = 1;
    m.term = 2;
    m.set_snapshot(snap);
    node.step(m).unwrap();
    assert_eq!(node.raft.raft_log.committed, 4, "the snapshot was restored");

    assert!(node.has_ready());
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.ready(); }));
    let msg = panic_text(r.expect_err("ready() did not panic"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("commit_since_index"), "unexpected panic text: {msg}");
}

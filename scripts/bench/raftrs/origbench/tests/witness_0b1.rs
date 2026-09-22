//! 0b-1 witnesses (audit §4.5): each test reproduces, on UPSTREAM raft-rs, a panic at a
//! site the verifier flagged in the port. They are reporting artifacts, not discovery:
//! the verifier produced the obligation, these confirm the violating input is reachable
//! through the public API.
use raft::eraftpb::{ConfState, Entry, HardState, Message, MessageType};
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

/// Flagged by 0b-0: `RawNode::wf` needs `commit_since_index <= committed`; the gated
/// constructor cannot establish it once `config.applied` is unconstrained. Upstream `Raft::new`
/// deliberately allows `applied > committed` at start (`commit_apply_internal(.., true)`); the
/// first `advance()` then runs `applied_to(applied)` which aborts on `idx > committed`.
#[test]
fn first_advance_aborts_when_config_applied_exceeds_stored_commit() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1], ..Default::default() });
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
    let rd = node.ready();
    let r = catch_unwind(AssertUnwindSafe(|| { node.advance(rd); }));
    let msg = panic_text(r.expect_err("advance() did not abort"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("out of range"), "unexpected panic text: {msg}");
}

/// Flagged at A2 (R2c): `step_pre` needs `MsgReadIndex ==> entries.len() > 0` because the
/// leader indexes `m.entries[0]`; upstream `step()` performs no such check.
#[test]
fn read_index_without_entries_aborts_leader() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
    node.campaign().unwrap();
    // drive the single node until its own empty entry is committed in its term
    for _ in 0..8 {
        if !node.has_ready() { break; }
        let rd = node.ready();
        if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
        if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
        let _light = node.advance(rd);
        node.advance_apply();
    }
    assert!(node.raft.state == raft::StateRole::Leader);
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgReadIndex);
    // no entries
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.step(m); }));
    let msg = panic_text(r.expect_err("step(MsgReadIndex without entries) did not abort"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("index out of bounds"), "unexpected panic text: {msg}");
}

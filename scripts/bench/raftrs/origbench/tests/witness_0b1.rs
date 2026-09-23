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

/// A7-5 (batching, BR3), recorded as a shape and NOT a defect: with `batch_append` on,
/// `try_batching` merges new entries into a queued `MsgAppend` to the same peer without
/// checking that they continue from that message's `index` when the queued message carries
/// no entries (`is_continuous_ents` is vacuously true for an empty message). A rejection that
/// moves `next_idx` below the queued message's prev then yields a message whose entries start
/// before `index + 1`. Upstream's follower handles it harmlessly (it re-checks every entry by
/// its own index: a follower that matches at prev already has those entries; one that does
/// not rejects), but the spec has no AppendEntries of that shape, so `batch_append` stays
/// outside the verified gate (port-audit.md §6.5).
#[test]
fn batch_append_merges_into_empty_append_at_a_different_prev() {
    use raft::Raft;
    let voters = ConfState { voters: vec![1, 2], ..Default::default() };
    let mut cfg = Config::new(1);
    cfg.batch_append = true;
    let mut l = Raft::new(&cfg, MemStorage::new_with_conf_state(voters.clone()), &logger()).unwrap();
    l.become_candidate();
    l.become_leader();
    // three proposals: the leader's log is [e1 (its empty entry), e2, e3, e4], all at term 1
    for k in 0..3u8 {
        let mut e = Entry::default();
        e.data = vec![k].into();
        let mut m = Message::default();
        m.set_msg_type(MessageType::MsgPropose);
        m.from = 1;
        m.set_entries(vec![e].into());
        l.step(m).unwrap();
    }
    assert_eq!(l.raft_log.last_index(), 4);
    l.msgs.clear();
    // the leader believes 2 is at the end of its log (a probe pending at prev 4)
    {
        let pr = l.mut_prs().get_mut(2).unwrap();
        pr.become_probe();
        pr.matched = 0;
        pr.next_idx = 5;
    }
    // an entry-less append (a commit carrier) to 2 is queued but not yet drained by `ready`
    l.send_append(2);
    assert_eq!(l.msgs.len(), 1);
    assert_eq!(l.msgs[0].index, 4);
    assert!(l.msgs[0].entries.is_empty());
    // 2's rejection of the probe at prev 4 arrives first: next_idx drops to 2 and the leader
    // re-sends from there, merging into the queued empty message
    let mut rej = Message::default();
    rej.set_msg_type(MessageType::MsgAppendResponse);
    rej.from = 2;
    rej.to = 1;
    rej.term = 1;
    rej.reject = true;
    rej.index = 4;
    rej.reject_hint = 1;
    l.step(rej).unwrap();
    assert_eq!(l.msgs.len(), 1, "the entries were merged into the queued message");
    let m = &l.msgs[0];
    assert_eq!(m.get_msg_type(), MessageType::MsgAppend);
    assert_eq!(m.index, 4);
    assert_eq!(m.entries.first().unwrap().index, 2, "entries start below index + 1");
    eprintln!("merged: index={} entries={:?}", m.index, m.entries.iter().map(|e| e.index).collect::<Vec<_>>());
    // the follower side: a peer that matches at prev 4 already holds those entries (no-op);
    // one that does not rejects at prev 4. Neither aborts.
    let ents: Vec<Entry> = (1..=4).map(|i| { let mut e = Entry::default(); e.index = i; e.term = 1; e }).collect();
    let st = MemStorage::new_with_conf_state(voters.clone());
    st.wl().append(&ents).unwrap();
    st.wl().set_hardstate(HardState { term: 1, vote: 1, commit: 4, ..Default::default() });
    let mut f = Raft::new(&Config::new(2), st, &logger()).unwrap();
    let mut to_f = m.clone();
    to_f.to = 2;
    f.step(to_f).unwrap();
    assert_eq!(f.raft_log.last_index(), 4);
    assert!(!f.msgs.last().unwrap().reject, "a matching follower answers success");
    let st2 = MemStorage::new_with_conf_state(voters);
    st2.wl().append(&ents[..1]).unwrap();
    st2.wl().set_hardstate(HardState { term: 1, vote: 1, commit: 1, ..Default::default() });
    let mut g = Raft::new(&Config::new(2), st2, &logger()).unwrap();
    let mut to_g = l.msgs[0].clone();
    to_g.to = 2;
    g.step(to_g).unwrap();
    assert!(g.msgs.last().unwrap().reject, "a lagging follower rejects at prev 4");
}

//! Regression tests for f10 (`patches/f10-leader-messages-wait-for-a-new-term.patch`): a Ready that changes the
//! term or the vote hands its messages out as persisted messages, even on a leader. The host is raft-rs's
//! documented asynchronous-write loop: `messages()` at once, writes into the storage's cache,
//! `advance_append_async`, and `persisted_messages()` only after `on_persist_ready` (the fsync).
use raft::eraftpb::{ConfState, Entry, Message};
use raft::storage::MemStorage;
use raft::{Config, GetEntriesContext, RawNode, StateRole, Storage};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

fn new_node(id: u64, storage: MemStorage) -> RawNode<MemStorage> {
    let mut cfg = Config::new(id);
    cfg.election_tick = 10;
    cfg.heartbeat_tick = 1;
    cfg.validate().unwrap();
    RawNode::new(&cfg, storage, &logger()).unwrap()
}

fn conf() -> ConfState {
    ConfState { voters: vec![1], learners: vec![2], ..Default::default() }
}

/// The synchronous documented loop, for the learner and for the restarted leader.
fn drive(n: &mut RawNode<MemStorage>, applied: &mut Vec<Entry>) -> Vec<Message> {
    let mut out = Vec::new();
    while n.has_ready() {
        let mut rd = n.ready();
        out.extend(rd.take_messages());
        if let Some(hs) = rd.hs() { n.mut_store().wl().set_hardstate(hs.clone()); }
        if !rd.snapshot().is_empty() { n.mut_store().wl().apply_snapshot(rd.snapshot().clone()).unwrap(); }
        if !rd.entries().is_empty() { n.mut_store().wl().append(rd.entries()).unwrap(); }
        applied.extend(rd.take_committed_entries());
        out.extend(rd.take_persisted_messages());
        let mut light = n.advance(rd);
        out.extend(light.take_messages());
        applied.extend(light.take_committed_entries());
        n.advance_apply();
    }
    out
}

fn deliver(to: &mut RawNode<MemStorage>, msgs: &[Message], applied: &mut Vec<Entry>) -> Vec<Message> {
    let id = to.raft.id;
    for m in msgs.iter().filter(|m| m.to == id) {
        to.step(m.clone()).unwrap();
    }
    drive(to, applied)
}

/// One asynchronous round on the leader: returns (messages sent at once, messages held for the fsync, number).
fn async_round(n: &mut RawNode<MemStorage>) -> (Vec<Message>, Vec<Message>, u64) {
    let mut rd = n.ready();
    let early = rd.take_messages();
    let held = rd.take_persisted_messages();
    let number = rd.number();
    if let Some(hs) = rd.hs() { n.mut_store().wl().set_hardstate(hs.clone()); }
    if !rd.entries().is_empty() { n.mut_store().wl().append(rd.entries()).unwrap(); }
    n.advance_append_async(rd);
    (early, held, number)
}

fn data_at(log: &[Entry], index: u64) -> Option<Vec<u8>> {
    log.iter().find(|e| e.index == index && !e.data.is_empty()).map(|e| e.data.to_vec())
}

/// Exchange messages until quiet, ticking the leader so heartbeats carry the commit.
fn settle(n1: &mut RawNode<MemStorage>, n2: &mut RawNode<MemStorage>, a1: &mut Vec<Entry>, a2: &mut Vec<Entry>) {
    let mut to2 = drive(n1, a1);
    for _ in 0..20 {
        let to1 = deliver(n2, &to2, a2);
        to2 = deliver(n1, &to1, a1);
        n1.tick();
        to2.extend(drive(n1, a1));
    }
}

#[test]
fn single_voter_leader_holds_messages_until_the_new_term_is_persisted() {
    let mut n1 = new_node(1, MemStorage::new_with_conf_state(conf()));
    let mut n2 = new_node(2, MemStorage::new_with_conf_state(conf()));
    let (mut a1, mut a2) = (Vec::new(), Vec::new());
    n1.campaign().unwrap();
    assert_eq!(n1.raft.state, StateRole::Leader);
    n1.propose(vec![], b"X".to_vec()).unwrap();
    let (early, held, _) = async_round(&mut n1);
    assert!(early.is_empty(), "the Ready that starts the term sends nothing before its fsync");
    assert!(held.iter().any(|m| m.to == 2 && !m.entries.is_empty()), "the append waits for the fsync");
    // Crash before the fsync: nothing was sent, nothing is durable. Restart, reuse the term, propose Y.
    drop(n1);
    let mut n1 = new_node(1, MemStorage::new_with_conf_state(conf()));
    n1.campaign().unwrap();
    n1.propose(vec![], b"Y".to_vec()).unwrap();
    settle(&mut n1, &mut n2, &mut a1, &mut a2);
    assert_eq!(data_at(&a1, 2), Some(b"Y".to_vec()));
    assert_eq!(data_at(&a2, 2), Some(b"Y".to_vec()), "the learner applies what the leader applies");
}

#[test]
fn term_persisted_then_early_append_lost_in_a_crash_is_overwritten() {
    let s1 = MemStorage::new_with_conf_state(conf());
    let mut n1 = new_node(1, s1.clone());
    let mut n2 = new_node(2, MemStorage::new_with_conf_state(conf()));
    let (mut a1, mut a2) = (Vec::new(), Vec::new());
    n1.campaign().unwrap();
    // Ready 1 (the new term and the no-op) is persisted, then its held messages go out.
    let (early, held, number) = async_round(&mut n1);
    let durable = (s1.initial_state().unwrap().hard_state, s1.entries(1, 2, None, GetEntriesContext::empty(false)).unwrap());
    n1.on_persist_ready(number);
    let to1 = deliver(&mut n2, &[early, held].concat(), &mut a2);
    for m in to1.iter().filter(|m| m.to == 1) { n1.step(m.clone()).unwrap(); }
    // X goes out early (no term change in its Ready) and the node crashes before X's fsync.
    n1.propose(vec![], b"X".to_vec()).unwrap();
    let (early, _held, _) = async_round(&mut n1);
    assert!(early.iter().any(|m| m.to == 2 && m.entries.iter().any(|e| e.data.as_ref() == b"X")), "X went out early");
    let _ = deliver(&mut n2, &early, &mut a2);
    drop(n1);
    let s1 = MemStorage::new_with_conf_state(conf());
    s1.wl().set_hardstate(durable.0.clone());
    s1.wl().append(&durable.1).unwrap();
    let mut n1 = new_node(1, s1);
    n1.campaign().unwrap();
    assert!(n1.raft.term > durable.0.term, "the restarted node starts a new term");
    n1.propose(vec![], b"Y".to_vec()).unwrap();
    settle(&mut n1, &mut n2, &mut a1, &mut a2);
    let y_index = n1.raft.raft_log.last_index();
    assert_eq!(data_at(&a1, y_index), Some(b"Y".to_vec()));
    assert_eq!(data_at(&a2, y_index), Some(b"Y".to_vec()), "the learner follows the new term's log");
    assert!(data_at(&a2, 2) != Some(b"X".to_vec()), "the lost X is never applied");
}

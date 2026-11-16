//! [B45, M0] A leader may send its Ready's messages before persisting the Ready (`Ready::messages()`;
//! `is_persisted_msg` is false for a leader). A single voter wins its election inside `campaign()`, so the
//! Ready that carries its first appends also carries the hard state of the new term (term, vote), not yet
//! persisted. If the leader sends those appends to a learner and crashes before persisting, it restarts at
//! the old term, campaigns again into the *same* term, and appends different entries at the same indices.
//! The learner already holds the first incarnation's entries under the same (index, term), so the
//! log-matching check keeps them, and both nodes commit and apply different entries at one index.
//!
//! The host here follows raft-rs's documented asynchronous-write loop (`advance_append_async`, then
//! `on_persist_ready` when the fsync completes), sending a leader's `messages()` at once, as raft-rs allows.
//! Only the crash is injected: the node stops before its writer's first fsync completes.
use raft::eraftpb::{ConfState, Entry, Message};
use raft::storage::MemStorage;
use raft::{Config, RawNode, StateRole};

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

/// The documented loop: persist the Ready, advance, collect the messages and the applied entries.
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

fn data_at(log: &[Entry], index: u64) -> Option<Vec<u8>> {
    log.iter().find(|e| e.index == index && !e.data.is_empty()).map(|e| e.data.to_vec())
}

/// The asynchronous-write loop raft-rs documents for `advance_append_async` (TiKV's async io): make the Ready's
/// updates readable through `Storage` (write them into the MemStorage), hand the fsync to a writer, call
/// `advance_append_async`, keep stepping messages. A leader's `messages()` may go out at once. Returns the
/// learner's responses to the early messages.
fn send_early_async(n1: &mut RawNode<MemStorage>, n2: &mut RawNode<MemStorage>, applied2: &mut Vec<Entry>) -> Vec<Message> {
    let mut rd = n1.ready();
    let early = rd.take_messages();
    for m in &early {
        eprintln!("early: to {} {:?} index {} log_term {} entries {:?} commit {}", m.to, m.get_msg_type(), m.index,
            m.log_term, m.entries.iter().map(|e| (e.index, e.term, String::from_utf8_lossy(&e.data).to_string())).collect::<Vec<_>>(), m.commit);
    }
    if let Some(hs) = rd.hs() { n1.mut_store().wl().set_hardstate(hs.clone()); }
    if !rd.entries().is_empty() { n1.mut_store().wl().append(rd.entries()).unwrap(); }
    n1.advance_append_async(rd);
    deliver(n2, &early, applied2)
}

#[test]
fn single_voter_leader_early_send_then_crash_diverges_a_learner() {
    let s2 = MemStorage::new_with_conf_state(conf());
    let mut n1 = new_node(1, MemStorage::new_with_conf_state(conf()));
    let mut n2 = new_node(2, s2.clone());
    let (mut applied1, mut applied2) = (Vec::new(), Vec::new());

    // Incarnation 1: campaign (a single voter wins at once), propose X.
    n1.campaign().unwrap();
    assert_eq!(n1.raft.state, StateRole::Leader);
    let term1 = n1.raft.term;
    n1.propose(vec![], b"X".to_vec()).unwrap();
    // Ready 1 carries the new term's hard state, the no-op and X; its early message is the probe append (no-op).
    assert!(n1.has_ready());
    let to1 = send_early_async(&mut n1, &mut n2, &mut applied2);
    // The learner acknowledges; the leader steps the ack (allowed while the write is in flight) and replicates X.
    for m in to1.iter().filter(|m| m.to == 1) { n1.step(m.clone()).unwrap(); }
    assert!(n1.has_ready(), "the ack makes the leader send X");
    let _ = send_early_async(&mut n1, &mut n2, &mut applied2);
    let x_index = n2.raft.raft_log.last_index();
    assert_eq!(data_at(&n2.raft.raft_log.all_entries(), x_index), Some(b"X".to_vec()), "the learner holds X");
    // Crash before the writer's fsync completed: nothing of incarnation 1 is durable.
    drop(n1);
    let s1 = MemStorage::new_with_conf_state(conf());

    // Incarnation 2: restart from the store, campaign again, propose Y.
    let mut n1 = new_node(1, s1.clone());
    assert!(n1.raft.term < term1, "the new term's hard state was lost");
    n1.campaign().unwrap();
    assert_eq!(n1.raft.state, StateRole::Leader);
    assert_eq!(n1.raft.term, term1, "the restarted leader reuses the lost term");
    n1.propose(vec![], b"Y".to_vec()).unwrap();
    // From here on the ordinary loop, with messages exchanged until quiet (heartbeats carry the commit).
    let mut to2 = drive(&mut n1, &mut applied1);
    for _ in 0..20 {
        let to1 = deliver(&mut n2, &to2, &mut applied2);
        to2 = deliver(&mut n1, &to1, &mut applied1);
        n1.tick();
        to2.extend(drive(&mut n1, &mut applied1));
    }

    let y_leader = data_at(&applied1, x_index);
    let x_learner = data_at(&applied2, x_index);
    eprintln!(
        "index {x_index}, term {term1}: leader applied {:?}, learner applied {:?}",
        y_leader.as_ref().map(|d| String::from_utf8_lossy(d).to_string()),
        x_learner.as_ref().map(|d| String::from_utf8_lossy(d).to_string())
    );
    assert_eq!(y_leader, Some(b"Y".to_vec()), "the leader applies Y at the index");
    assert_eq!(x_learner, Some(b"X".to_vec()), "the learner applies X at the same index: the logs diverge");
}

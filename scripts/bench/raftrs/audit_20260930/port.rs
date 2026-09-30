// Audit witnesses; compile with --no-verify, like the differential harness.
#![feature(allocator_api)]
#![allow(unused_imports, dead_code, unused_variables, unused_mut, non_snake_case)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use vstd::prelude::*;
#[path = "../ports/mod.rs"] mod ports;
#[path = "../protocol/mod.rs"] mod protocol;
use ports::raftrs::{Changer, ProgressTracker};
use ports::raftrs::eraftpb::{ConfChangeSingle, ConfChangeType};
fn cc(id: u64, ty: ConfChangeType) -> ConfChangeSingle {
    let mut c = ConfChangeSingle::default(); c.node_id = id; c.set_change_type(ty); c
}
fn joint_witness() {
    let mut tr = ProgressTracker::new(10);
    for c in [cc(1, ConfChangeType::AddNode), cc(2, ConfChangeType::AddNode), cc(2, ConfChangeType::AddLearnerNode)] {
        let (cfg, changes) = Changer::new(&tr).simple(&[c]).unwrap();
        tr.apply_conf(cfg, changes, 10);
    }
    tr.get_mut(2).unwrap().matched = 5;
    assert!(tr.get(2).is_some());
    let changes_in = [cc(2, ConfChangeType::RemoveNode), cc(2, ConfChangeType::AddNode)];
    let (cfg, changes) = Changer::new(&tr).enter_joint(false, &changes_in).unwrap();
    println!("old tracked id=2; joint change count={}", changes.len());
    assert_eq!(changes.len(), 2);
    assert!(changes.iter().all(|(id, _)| *id == 2));
    tr.apply_conf(cfg, changes, 10);
    assert_eq!(tr.get(2).unwrap().matched, 0);
    println!("CONFIRMED: existing learner is re-added with fresh progress; enter_joint_gated's !old_tr.contains(id) equivalence is false");
}

use ports::raftrs::{Config, RawNode};
use ports::raftrs::storage::MemStorage;
use ports::raftrs::eraftpb::{ConfState, Message, MessageType};
fn logger() -> ports::raftrs::shims::slog::Logger { ports::raftrs::shims::slog::Logger }

fn light_witness() {
    let mut cfg = Config::new(1);
    cfg.batch_append = false;
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1], learners: vec![2], ..Default::default() });
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
    node.campaign().unwrap();
    let rd = node.ready();
    let certificate_commit = rd.hs().unwrap().commit;
    node.mut_store().wl().append(rd.entries()).unwrap();
    node.mut_store().wl().set_hardstate(rd.hs().unwrap().clone());
    // No messages have been sent. The first persisted Ready has commit=0.
    let light = node.advance(rd);
    println!("Ready certificate commit={}; LightReady commit={:?}, messages={}", certificate_commit, light.commit_index(), light.messages().len());
    assert_eq!(certificate_commit, 0);
    assert_eq!(light.commit_index(), Some(1));
    let mut hs = node.raft.hard_state(); hs.commit = 1;
    node.mut_store().wl().set_hardstate(hs);
    node.advance_apply();
    // Deliver the learner's response after the first Ready was persisted.
    let mut ack = Message::default(); ack.set_msg_type(MessageType::MsgAppendResponse);
    ack.from = 2; ack.to = 1; ack.term = node.raft.term; ack.index = 1;
    node.step(ack).unwrap();
    node.propose(vec![], vec![42]).unwrap();
    let cert_commit = node.raft.raft_log.committed;
    let rd2 = node.ready();
    node.mut_store().wl().append(rd2.entries()).unwrap();
    if let Some(hs) = rd2.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    // Again, no messages from this Ready have been sent before advance.
    let light2 = node.advance(rd2);
    println!("Second Ready certificate commit={}; LightReady commit={:?}, messages={}", cert_commit, light2.commit_index(), light2.messages().len());
    assert_eq!(cert_commit, 1);
    assert_eq!(light2.commit_index(), Some(2));
    assert!(light2.messages().iter().any(|m| m.commit == 2));
}
fn unchecked_witness() {
    let mut cfg = Config::new(1); cfg.batch_append = true;
    let storage = MemStorage::new_with_conf_state((vec![1], Vec::<u64>::new()));
    let node = RawNode::new(&cfg, storage, &logger()).unwrap();
    assert!(node.raft.batch_append);
    println!("Unchecked RawNode::new accepts batch_append=true, incompatible with gate_base in its promised wf");
}
fn main() { joint_witness(); light_witness(); unchecked_witness(); }

//! Screening repro: a success reply to an OLD AppendEntries sets match_index
//! to `sent_upper` (the upper bound of the NEWEST AE sent), so the leader can
//! count a follower that never received the entry.

use std::collections::BTreeMap;
use trembita_core::{Config, Output, RaftNode};
use trembita_proto::{LogIndex, LogicalTick, NodeId, RaftRpc, RaftRpcReply};

fn cfg(seed: u64) -> Config {
    Config {
        election_timeout_min: LogicalTick(100),
        election_timeout_max: LogicalTick(100),
        heartbeat_interval: LogicalTick(1000),
        seed,
        ..Default::default()
    }
}

enum Msg {
    Req(NodeId, NodeId, RaftRpc),
    Rep(NodeId, NodeId, RaftRpcReply),
}

fn drain(nodes: &mut BTreeMap<u64, RaftNode>, id: u64, applied: &mut Vec<(u64, u64, Vec<u8>)>) -> Vec<Msg> {
    let n = nodes.get_mut(&id).unwrap();
    let _ = n.take_persist();
    let mut out = vec![];
    for o in n.take_outputs() {
        match o {
            Output::Send(to, rpc) => out.push(Msg::Req(NodeId(id), to, rpc)),
            Output::Reply(to, r) => out.push(Msg::Rep(NodeId(id), to, r)),
            Output::Apply(c) => applied.push((id, c.index.0, c.command)),
            _ => {}
        }
    }
    out
}

fn deliver(nodes: &mut BTreeMap<u64, RaftNode>, m: Msg, applied: &mut Vec<(u64, u64, Vec<u8>)>) -> Vec<Msg> {
    match m {
        Msg::Req(from, to, rpc) => {
            nodes.get_mut(&to.0).unwrap().receive(from, rpc);
            drain(nodes, to.0, applied)
        }
        Msg::Rep(from, to, r) => {
            nodes.get_mut(&to.0).unwrap().receive_reply(from, r);
            drain(nodes, to.0, applied)
        }
    }
}

/// Deliver everything until quiescent, dropping messages that touch `cut`.
fn run(nodes: &mut BTreeMap<u64, RaftNode>, mut q: Vec<Msg>, cut: Option<u64>, applied: &mut Vec<(u64, u64, Vec<u8>)>) {
    while let Some(m) = (!q.is_empty()).then(|| q.remove(0)) {
        let (f, t) = match &m {
            Msg::Req(f, t, _) | Msg::Rep(f, t, _) => (f.0, t.0),
        };
        if Some(f) == cut || Some(t) == cut {
            continue;
        }
        q.extend(deliver(nodes, m, applied));
    }
}

#[test]
fn stale_success_reply_commits_unreplicated_entry() {
    let members = [1u64, 2, 3];
    let mut nodes: BTreeMap<u64, RaftNode> = members
        .iter()
        .map(|&i| (i, RaftNode::new(NodeId(i), members.iter().copied().map(NodeId), cfg(i))))
        .collect();
    let mut applied = vec![];

    // Node 1 becomes leader of term 1 and replicates its no-op everywhere.
    nodes.get_mut(&1).unwrap().campaign();
    let q = drain(&mut nodes, 1, &mut applied);
    run(&mut nodes, q, None, &mut applied);
    assert!(nodes[&1].is_leader());
    let base = nodes[&1].last_log_index().0; // no-op index (1)
    assert_eq!(nodes[&1].commit_index().0, base);

    // Leader sends a heartbeat (read_index triggers broadcast_append).
    nodes.get_mut(&1).unwrap().read_index(trembita_core::ReadId(7)).unwrap();
    let hb = drain(&mut nodes, 1, &mut applied);
    // Node 2 processes the heartbeat and replies; the reply is still in flight.
    let mut hb_replies = vec![];
    for m in hb {
        if let Msg::Req(_, to, _) = &m {
            if to.0 == 2 {
                hb_replies.extend(deliver(&mut nodes, m, &mut applied));
            }
        }
    }
    // Client proposes X; the AppendEntries carrying X are all lost.
    let x_idx = nodes.get_mut(&1).unwrap().propose(b"X".to_vec()).unwrap();
    let _lost = drain(&mut nodes, 1, &mut applied);
    assert_eq!(nodes[&2].last_log_index().0, base, "node 2 never got X");
    // Now the heartbeat reply from node 2 arrives (FIFO, no reordering).
    for m in hb_replies {
        let _ = deliver(&mut nodes, m, &mut applied);
    }
    let leader_committed_x = nodes[&1].commit_index() >= x_idx;
    println!(
        "leader commit={} x_idx={} match[2]={} node2 last={}",
        nodes[&1].commit_index().0,
        x_idx.0,
        nodes[&1].peer_match_index(NodeId(2)).0,
        nodes[&2].last_log_index().0
    );

    // Leader is partitioned away; node 3 wins term 2 with node 2 and commits Y at X's index.
    nodes.get_mut(&3).unwrap().campaign();
    let q = drain(&mut nodes, 3, &mut applied);
    run(&mut nodes, q, Some(1), &mut applied);
    assert!(nodes[&3].is_leader());
    nodes.get_mut(&3).unwrap().propose(b"Y".to_vec()).unwrap();
    let q = drain(&mut nodes, 3, &mut applied);
    run(&mut nodes, q, Some(1), &mut applied);
    println!("applied: {applied:?}");
    let mut by_idx: BTreeMap<u64, Vec<u8>> = BTreeMap::new();
    let mut divergent = false;
    for (_, i, c) in &applied {
        if let Some(p) = by_idx.get(i) {
            if p != c {
                divergent = true;
            }
        } else {
            by_idx.insert(*i, c.clone());
        }
    }
    assert!(leader_committed_x, "leader committed X with a quorum that never stored it");
    let n3 = &nodes[&3];
    println!("node3 commit={} term_at(x_idx)={:?}; node1 term_at(x_idx)={:?}", n3.commit_index().0, n3.term_at(x_idx), nodes[&1].term_at(x_idx));
    assert!(divergent || (n3.commit_index() >= x_idx && n3.term_at(x_idx) != nodes[&1].term_at(x_idx)),
        "committed X at index {} lost", x_idx.0);
    let _ = LogIndex(0);
}

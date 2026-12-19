//! End-to-end: 5-node noraft cluster driven by hand. The durable storage of each node is
//! modelled exactly as `Action::AppendLogEntries` documents it ("treat prev_position as the
//! overwrite anchor and replace the persisted suffix after that position with these entries").
//! Node 1 (F) handles an AppendEntriesCall from the deposed term-1 leader and one from the
//! term-2 leader in the same action batch (as the README loop does). The merged
//! AppendLogEntries action is malformed (release build), F acknowledges (2,4) which it never
//! persists, the term-2 leader commits (2,4) with F's ack, and after F restarts a term-4
//! leader is elected whose log lacks the committed entry.
use noraft::*;
use std::collections::BTreeMap;

struct N { node: Node, dterm: Term, dvote: Option<NodeId>, dlog: Vec<LogEntry> }

fn nid(i: u64) -> NodeId { NodeId::new(i) }

/// Drain one node's action batch; apply storage actions to the durable model; return outbound messages.
fn drain(n: &mut N) -> Vec<(NodeId, Message)> {
    let peers: Vec<NodeId> = n.node.peers().collect();
    let mut out = vec![];
    let term = n.node.current_term(); let vote = n.node.voted_for(); let me = n.node.id().get();
    for a in n.node.actions_mut() {
        match a {
            Action::SaveCurrentTerm => n.dterm = term,
            Action::SaveVotedFor => n.dvote = vote,
            Action::AppendLogEntries(e) => {
                let anchor = e.prev_position().index.get() as usize;
                if e.last_position().index < e.prev_position().index {
                    println!("  [node {}] MALFORMED AppendLogEntries prev={:?} last={:?} len()={} (u64 wrap) entries={:?}",
                        me, e.prev_position(), e.last_position(), e.len(), e.iter().collect::<Vec<_>>());
                }
                n.dlog.truncate(anchor);
                n.dlog.extend(e.iter());
            }
            Action::BroadcastMessage(m) => for p in &peers { out.push((*p, m.clone())) },
            Action::SendMessage(to, m) => out.push((to, m)),
            _ => {}
        }
    }
    out
}

fn term_at(log: &[LogEntry], idx: usize) -> u64 {
    let mut t = 0;
    for e in &log[..idx] { if let LogEntry::Term(x) = e { t = x.get(); } }
    t
}

fn main() {
    let mut ns: BTreeMap<u64, N> = (0..5).map(|i| (i, N { node: Node::start(nid(i)), dterm: Term::ZERO, dvote: None, dlog: vec![] })).collect();
    let mut net: Vec<(NodeId, Message)> = vec![]; // (to, msg)

    // deliver every queued message matching `pred`, one batch per message (drain after each)
    fn step(ns: &mut BTreeMap<u64, N>, net: &mut Vec<(NodeId, Message)>, pred: &dyn Fn(&NodeId, &Message) -> bool) {
        loop {
            let Some(pos) = net.iter().position(|(to, m)| pred(to, m)) else { break };
            let (to, m) = net.remove(pos);
            let n = ns.get_mut(&to.get()).unwrap();
            n.node.handle_message(&m).unwrap();
            let out = drain(n);
            net.extend(out);
        }
    }

    // 1. n0 creates the cluster and becomes leader of term 1; commit index 3 on all.
    let c = ns.get_mut(&0).unwrap(); c.node.create_cluster(&[nid(0), nid(1), nid(2), nid(3), nid(4)]);
    let o = drain(c); net.extend(o);
    step(&mut ns, &mut net, &|_, _| true);
    let c = ns.get_mut(&0).unwrap(); c.node.propose_command(); let o = drain(c); net.extend(o);
    step(&mut ns, &mut net, &|_, _| true);
    // commit index propagates via the next heartbeat
    let c = ns.get_mut(&0).unwrap(); c.node.heartbeat(); let o = drain(c); net.extend(o);
    step(&mut ns, &mut net, &|_, _| true);
    println!("1. term-1 leader n0; all logs last = {:?}", ns.values().map(|n| n.node.log().last_position().index.get()).collect::<Vec<_>>());

    // 2. n0 appends 4,5 and only n1 (F) receives them.
    let c = ns.get_mut(&0).unwrap(); c.node.propose_command(); c.node.propose_command(); let o = drain(c); net.extend(o);
    step(&mut ns, &mut net, &|to, _| to.get() == 1);
    net.clear(); // everything else lost (partition)
    println!("2. F=n1 durable log last index {} (term {})", ns[&1].dlog.len(), term_at(&ns[&1].dlog, ns[&1].dlog.len()));

    // 3. n2 is elected in term 2 by n3, n4 (all have (1,3)).
    let c = ns.get_mut(&2).unwrap(); c.node.handle_election_timeout(); let o = drain(c); net.extend(o);
    step(&mut ns, &mut net, &|to, m| matches!(m, Message::RequestVoteCall{..}) && (to.get() == 3 || to.get() == 4));
    step(&mut ns, &mut net, &|to, m| matches!(m, Message::RequestVoteReply{..}) && to.get() == 2);
    println!("3. n2 role={:?} term={:?} last={:?}", ns[&2].node.role(), ns[&2].node.current_term(), ns[&2].node.log().last_position());
    // n2's AE carrying Term(2) at index 4 (prev (1,3)): keep the copies for n1 and n3, drop n4's.
    let b_for_f: Vec<_> = net.iter().filter(|(to, m)| to.get() == 1 && matches!(m, Message::AppendEntriesCall{..})).cloned().collect();
    net.retain(|(to, m)| to.get() == 3 && matches!(m, Message::AppendEntriesCall{..}));

    // 4. deposed n0 (still term-1 leader) proposes index 6; its AE to F is message A.
    let c = ns.get_mut(&0).unwrap(); c.node.propose_command(); let o = drain(c);
    let a_for_f: Vec<_> = o.into_iter().filter(|(to, _)| to.get() == 1).collect();

    // 5. F handles A then B in ONE batch (README loop), then drains.
    {
        let f = ns.get_mut(&1).unwrap();
        for (_, m) in a_for_f.iter().chain(b_for_f.iter()) { f.node.handle_message(m).unwrap(); }
        println!("5. F in-memory last={:?}", f.node.log().last_position());
        let o = drain(f);
        println!("   F durable log: last index {} term {}, durable term {:?}", f.dlog.len(), term_at(&f.dlog, f.dlog.len()), f.dterm);
        net.extend(o.into_iter().filter(|(to, _)| to.get() == 2));
    }
    // n3 appends (2,4) too; replies from n3 and F reach n2.
    step(&mut ns, &mut net, &|to, _| to.get() == 3);
    step(&mut ns, &mut net, &|to, m| to.get() == 2 && matches!(m, Message::AppendEntriesReply{..}));
    println!("6. n2 commit_index={} (entry term {}), acks from n3 and F", ns[&2].node.commit_index().get(),
        ns[&2].node.log().entries().get_term(LogIndex::new(ns[&2].node.commit_index().get())).unwrap().get());
    net.clear();

    // 7. n2 and n3 crash for good (2 of 5). F crashes and restarts from its durable state.
    let f = ns.remove(&1).unwrap();
    let log = Log::new(ClusterConfig::new(), LogEntries::from_iter(LogPosition::ZERO, f.dlog.clone()));
    let mut f2 = N { node: Node::restart(nid(1), f.dterm, f.dvote, log), dterm: f.dterm, dvote: f.dvote, dlog: f.dlog };
    let _ = drain(&mut f2);
    println!("7. F restarted: term={:?} last={:?}", f2.node.current_term(), f2.node.log().last_position());
    ns.insert(1, f2);
    ns.remove(&2); ns.remove(&3);

    // 8. F campaigns (term 3) — n0 steps down on the higher term; then n0 campaigns in term 4.
    let c = ns.get_mut(&1).unwrap(); c.node.handle_election_timeout(); let o = drain(c); net.extend(o);
    step(&mut ns, &mut net, &|to, _| ns_alive(to));
    net.clear();
    let c = ns.get_mut(&0).unwrap(); c.node.handle_election_timeout(); c.node.handle_election_timeout(); let o = drain(c); net.extend(o);
    step(&mut ns, &mut net, &|to, _| ns_alive(to));
    let n0 = &ns[&0].node;
    println!("8. n0 role={:?} term={:?} log term at index 4 = {:?}", n0.role(), n0.current_term(), n0.log().entries().get_term(LogIndex::new(4)));
    if n0.role().is_leader() && n0.log().entries().get_term(LogIndex::new(4)) != Some(Term::new(2)) {
        println!("SAFETY VIOLATION: (2,4) was committed in term 2, but the term-{} leader's log has term {:?} at index 4",
            n0.current_term().get(), n0.log().entries().get_term(LogIndex::new(4)).unwrap().get());
    }
}
fn ns_alive(to: &NodeId) -> bool { matches!(to.get(), 0 | 1 | 4) }

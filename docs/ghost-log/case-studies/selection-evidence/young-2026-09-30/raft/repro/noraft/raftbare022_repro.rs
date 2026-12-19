//! raftbare 0.2.2 (latest published; raftpico depends on it):
//! (a) N3: vote granted to a candidate whose last log term is older (index-only check);
//! (b) N1: merged AppendLogEntries after an old-leader AE and a newer-leader truncating AE in one batch.
use raftbare::*;
fn p(t: u64, i: u64) -> LogPosition { LogPosition { term: Term::new(t), index: LogIndex::new(i) } }
fn hdr(from: u64, term: u64) -> MessageHeader { MessageHeader { from: NodeId::new(from), term: Term::new(term), seqno: MessageSeqNo::new(1) } }
fn main() {
    let (n0, n1, n2) = (NodeId::new(0), NodeId::new(1), NodeId::new(2));
    let mut cfg = ClusterConfig::new(); cfg.voters.extend([n0, n1, n2]);
    // (a) follower log: 1 Config, 2 Term(1), 3 Term(2)  -> last (2,3)
    let log = Log::new(ClusterConfig::new(), LogEntries::from_iter(LogPosition::ZERO,
        [LogEntry::ClusterConfig(cfg.clone()), LogEntry::Term(Term::new(1)), LogEntry::Term(Term::new(2))]));
    let mut f = Node::restart(n1, Term::new(2), None, log);
    let _ = f.actions_mut().count();
    // candidate n2 in term 3 with last position (1,5): older last term, longer log
    f.handle_message(Message::RequestVoteCall { header: hdr(2, 3), last_position: p(1, 5) });
    let granted = f.actions_mut().any(|a| matches!(a, Action::SendMessage(_, Message::RequestVoteReply { vote_granted: true, .. })));
    println!("(a) follower last={:?}; candidate last=(1,5) term 3 -> vote granted = {granted}", f.log().last_position());
    // (b)
    let log = Log::new(ClusterConfig::new(), LogEntries::from_iter(LogPosition::ZERO,
        [LogEntry::ClusterConfig(cfg.clone()), LogEntry::Term(Term::new(1)), LogEntry::Command, LogEntry::Command, LogEntry::Command]));
    let mut g = Node::restart(n1, Term::new(1), Some(n0), log);
    let _ = g.actions_mut().count();
    g.handle_message(Message::AppendEntriesCall { header: hdr(0, 1), commit_index: LogIndex::new(0),
        entries: LogEntries::from_iter(p(1, 5), [LogEntry::Command]) });
    g.handle_message(Message::AppendEntriesCall { header: hdr(2, 2), commit_index: LogIndex::new(0),
        entries: LogEntries::from_iter(p(1, 3), [LogEntry::Term(Term::new(2)), LogEntry::Command]) });
    println!("(b) in-memory last={:?}", g.log().last_position());
    for a in g.actions_mut() {
        if let Action::AppendLogEntries(e) = a {
            println!("(b) AppendLogEntries prev={:?} last={:?} entries={:?}", e.prev_position(), e.last_position(), e.iter().collect::<Vec<_>>());
        }
    }
    println!("(b) expected: prev=(1,3) entries [Term(2), Command]");
}

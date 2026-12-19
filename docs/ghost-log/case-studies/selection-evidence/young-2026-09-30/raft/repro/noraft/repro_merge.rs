//! Repro: two AppendEntriesCall messages handled in one action batch (as the README loop
//! does) where the second, from a newer-term leader, truncates below the anchor of the
//! first one's still-pending AppendLogEntries. `Actions::set` merges the two with
//! `LogEntries::append`, whose precondition (`self.contains(entries.prev_position)`) is only
//! a debug_assert. In release builds the merged action has the wrong anchor and drops the
//! new entries, so the durable log keeps stale term-1 entries that the node acknowledges
//! to the new leader as its term-2 entries.
use noraft::*;

fn p(t: u64, i: u64) -> LogPosition { LogPosition::new(Term::new(t), LogIndex::new(i)) }

fn main() {
    let (n0, n1, n2) = (NodeId::new(0), NodeId::new(1), NodeId::new(2));
    let mut cfg = ClusterConfig::new();
    cfg.voters.extend([n0, n1, n2]);
    // F = node 1. Durable + in-memory log: 1 Config, 2 Term(1), 3..5 Command (term 1, from old leader n0).
    let entries = LogEntries::from_iter(
        LogPosition::ZERO,
        [LogEntry::ClusterConfig(cfg.clone()), LogEntry::Term(Term::new(1)),
         LogEntry::Command, LogEntry::Command, LogEntry::Command],
    );
    let mut f = Node::restart(n1, Term::new(1), Some(n0), Log::new(ClusterConfig::new(), entries));
    let _ = f.actions_mut().count(); // drain restart actions
    println!("F before: last={:?}", f.log().last_position());

    // Message A (old leader n0, term 1): append index 6.
    let a = Message::AppendEntriesCall { from: n0, term: Term::new(1), commit_index: LogIndex::new(0),
        entries: LogEntries::from_iter(p(1, 5), [LogEntry::Command]) };
    f.handle_message(&a).unwrap();
    println!("after A: pending append = {:?}", f.actions().append_log_entries.as_ref().map(|e| (e.prev_position(), e.last_position())));

    // Message B (new leader n2, term 2): its log is 1..3 (term 1), 4 Term(2), 5 Command.
    let b = Message::AppendEntriesCall { from: n2, term: Term::new(2), commit_index: LogIndex::new(0),
        entries: LogEntries::from_iter(p(1, 3), [LogEntry::Term(Term::new(2)), LogEntry::Command]) };
    f.handle_message(&b).unwrap();
    println!("after B: in-memory last={:?} entries={:?}", f.log().last_position(),
        f.log().entries().iter_with_positions().collect::<Vec<_>>());

    // Drain the batch the way an integration would.
    for action in f.actions_mut() {
        match action {
            Action::AppendLogEntries(e) => println!("ACTION AppendLogEntries prev={:?} last={:?} len={} entries={:?}",
                e.prev_position(), e.last_position(), e.len(), e.iter_with_positions().collect::<Vec<_>>()),
            Action::SendMessage(to, m) => println!("ACTION SendMessage to={:?} {:?}", to, m),
            other => println!("ACTION {:?}", other),
        }
    }
    println!("Expected AppendLogEntries: prev=(1,3) entries [(2,4) Term(2), (2,5) Command]");
}

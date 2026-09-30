//! screening repro
use trembita_core::{Config, RaftNode};
use trembita_proto::{AppendEntries, EntryPayload, LogEntry, LogId, LogIndex, NodeId, RaftRpc, Round, Term};

fn e(i: u64) -> LogEntry { LogEntry { term: Term(1), index: LogIndex(i), payload: EntryPayload::Command(vec![i as u8]) } }
fn ae(prev: u64, entries: Vec<LogEntry>, commit: u64) -> RaftRpc {
    RaftRpc::AppendEntries(AppendEntries { term: Term(1), leader_id: NodeId(1), prev_log: LogId::new(Term(if prev == 0 {0} else {1}), LogIndex(prev)), entries, leader_commit: LogIndex(commit), round: Round::ZERO })
}

#[test]
fn delayed_prev0_append_after_compaction() {
    let mut f = RaftNode::new(NodeId(2), [1, 2, 3].map(NodeId), Config::default());
    let dup = ae(0, vec![e(1), e(2), e(3)], 3);
    f.receive(NodeId(1), dup.clone());
    f.receive(NodeId(1), ae(3, vec![e(4), e(5), e(6)], 6));
    let _ = f.take_outputs();
    assert!(f.compact(LogIndex(3), vec![]));
    println!("after compaction: snap={} last={}", f.snapshot_index().0, f.last_log_index().0);
    f.receive(NodeId(1), dup);
    println!("after delayed dup: last={} term_at(7)={:?} entries={:?}", f.last_log_index().0, f.term_at(LogIndex(7)),
        f.log_entries_from(LogIndex(4)).iter().map(|x| x.index.0).collect::<Vec<_>>());
    assert_eq!(f.last_log_index().0, 6, "log corrupted");
}

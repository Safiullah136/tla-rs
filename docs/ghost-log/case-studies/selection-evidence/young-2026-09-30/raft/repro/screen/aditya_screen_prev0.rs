use raft::{
    core::node::RaftNode,
    entry::{EntryPayload, LogEntry},
    message::{AppendEntriesRequest, Envelope, Message},
    storage::mem::MemStorage,
    types::{NodeId, Snapshot},
};
type N = RaftNode<u64, u64, MemStorage<u64, u64>, MemStorage<u64, u64>>;

fn e(i: u64, t: u64) -> LogEntry<u64> { LogEntry { index: i, term: t, encoded_len: 8, payload: EntryPayload::Normal(i) } }
fn ae(prev: u64, prev_term: u64, entries: Vec<LogEntry<u64>>, commit: u64) -> Envelope<u64, u64> {
    Envelope { from: NodeId::must(1), to: NodeId::must(2), msg: Message::AppendEntries(AppendEntriesRequest {
        term: 1, leader_id: NodeId::must(1), generation: 0, prev_log_index: prev, prev_log_term: prev_term, entries, leader_commit: commit }) }
}
fn drain(n: &mut N) {
    while let Some(r) = n.ready() {
        let id = r.id;
        n.persist_ready_to_embedded_storage(&r).unwrap();
        n.advance_persisted(id).unwrap();
        if let Some(i) = r.apply_through() { n.advance_applied(i).unwrap(); }
    }
}

#[test]
fn delayed_prev0_append_after_compaction() {
    let mut f: N = RaftNode::new(2, vec![1, 3], MemStorage::new(), MemStorage::new(), 5, 2);
    let dup = ae(0, 0, vec![e(1, 1), e(2, 1), e(3, 1)], 3);
    f.step_checked(dup.clone()).unwrap();
    drain(&mut f);
    f.step_checked(ae(3, 1, vec![e(4, 1), e(5, 1), e(6, 1)], 6)).unwrap();
    drain(&mut f);
    println!("before: first={} last={} commit={} applied={}", f.first_log_index(), f.last_log_index(), f.commit_index(), f.last_applied());
    let conf = f.conf_state().clone();
    f.restore_snapshot(Snapshot::new(3, 1, conf, 0));
    drain(&mut f);
    println!("after compaction: first={} last={}", f.first_log_index(), f.last_log_index());
    // The old prev=0 AppendEntries is delivered again (delayed duplicate, same term).
    f.step_checked(dup).unwrap();
    drain(&mut f);
    println!("after delayed dup: first={} last={} last_term={}", f.first_log_index(), f.last_log_index(), f.last_log_term());
    assert_eq!(f.last_log_index(), 6, "log tail regressed/corrupted");
}

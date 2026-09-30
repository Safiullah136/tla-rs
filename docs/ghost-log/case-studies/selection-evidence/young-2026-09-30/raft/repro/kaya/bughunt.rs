//! Bug-hunt reproductions against the public kaya-raft API (commit 1584ffb9).
use kaya_raft::*;

fn node(id: u64, peers: &[u64]) -> RaftNode {
    RaftNode::new(RaftConfig {
        id: NodeId(id),
        peers: peers.iter().copied().map(NodeId).collect(),
        election_timeout_ticks: 5,
        heartbeat_interval_ticks: 100,
    })
}

fn tick_until_campaign(n: &mut RaftNode) -> Vec<Envelope> {
    for _ in 0..10 {
        let out = n.tick();
        if n.status().role != Role::Follower {
            return out;
        }
    }
    panic!("no campaign");
}

fn deliver(to: &mut RaftNode, envs: &[Envelope]) -> Vec<Envelope> {
    let mut out = vec![];
    let me = to.id();
    for e in envs.iter().filter(|e| e.to == me) {
        out.extend(to.handle(e.clone()));
    }
    out
}

fn vote(from: u64, to: u64, term: u64) -> Envelope {
    Envelope::new(
        NodeId(from),
        NodeId(to),
        Message::VoteResponse(VoteResponse { term: Term(term), vote_granted: true }),
    )
}

fn ae_resp(from: u64, to: u64, term: u64, ok: bool, mi: u64) -> Envelope {
    Envelope::new(
        NodeId(from),
        NodeId(to),
        Message::AppendResponse(AppendResponse { term: Term(term), success: ok, match_index: LogIndex(mi) }),
    )
}

// ---------------------------------------------------------------------------
// B1: quorum() = n.div_ceil(2) is not a majority for even n.
// 4 voters -> two leaders in the same term; and both commit different values
// at the same index.
#[test]
fn b1_even_cluster_two_leaders_same_term_and_divergent_commit() {
    let all = [1u64, 2, 3, 4];
    let peers = |me: u64| all.iter().copied().filter(|&x| x != me).collect::<Vec<_>>();
    let mut n: Vec<RaftNode> = all.iter().map(|&i| node(i, &peers(i))).collect();
    assert_eq!(n[0].quorum_size(), 2, "quorum for 4 voters");
    // n1 and n3 time out simultaneously in term 1.
    let rv1 = tick_until_campaign(&mut n[0]);
    let rv3 = tick_until_campaign(&mut n[2]);
    // n2 hears n1 first, n4 hears n3 first.
    let r2 = deliver(&mut n[1], &rv1);
    let r4 = deliver(&mut n[3], &rv3);
    let out1 = deliver(&mut n[0], &r2);
    let out3 = deliver(&mut n[2], &r4);
    assert!(n[0].is_leader() && n[2].is_leader());
    assert_eq!(n[0].status().current_term, n[2].status().current_term);
    // Each leader replicates its noop + a distinct value to its own partner only.
    n[0].propose(b"from-1".to_vec());
    n[2].propose(b"from-3".to_vec());
    let a1 = n[0].broadcast();
    let a3 = n[2].broadcast();
    let _ = (out1, out3);
    let resp2 = deliver(&mut n[1], &a1);
    let resp4 = deliver(&mut n[3], &a3);
    deliver(&mut n[0], &resp2);
    deliver(&mut n[2], &resp4);
    let c1 = n[0].status().commit_index;
    let c3 = n[2].status().commit_index;
    assert_eq!(c1, LogIndex(2));
    assert_eq!(c3, LogIndex(2));
    let e1 = n[0].drain_applied();
    let e3 = n[2].drain_applied();
    let v1 = &e1.iter().find(|e| e.0 == LogIndex(2)).unwrap().2;
    let v3 = &e3.iter().find(|e| e.0 == LogIndex(2)).unwrap().2;
    assert_ne!(v1, v3, "two different values committed+applied at index 2");
    eprintln!("B1: term {:?}: two leaders, index 2 = {:?} vs {:?}", n[0].status().current_term,
        String::from_utf8_lossy(v1), String::from_utf8_lossy(v3));
}

// 2-voter cluster: each node self-elects on its own vote.
#[test]
fn b1b_two_node_cluster_self_elects_without_peer() {
    let mut a = node(1, &[2]);
    let mut b = node(2, &[1]);
    tick_until_campaign(&mut a);
    tick_until_campaign(&mut b);
    assert!(a.is_leader() && b.is_leader());
    assert_eq!(a.status().current_term, b.status().current_term);
    // and each commits alone
    a.propose(b"x".to_vec());
    b.propose(b"y".to_vec());
    assert_eq!(a.status().commit_index, LogIndex(2));
    assert_eq!(b.status().commit_index, LogIndex(2));
}

// ---------------------------------------------------------------------------
// B2: InstallSnapshot keeps a stale, non-matching suffix; the follower then
// acks an empty AppendEntries with match_index = its last_index, and the leader
// counts it for an index it does not hold -> commit without a real majority,
// and the committed entry is lost after the leader dies.
#[test]
fn b2_snapshot_keeps_stale_suffix_leader_overcounts_commit() {
    // Old term-1 leader is node 3; F = node 2 holds 6 term-1 entries.
    let mut n1 = node(1, &[2, 3]);
    let mut f = node(2, &[1, 3]);
    let mut n3 = node(3, &[1, 2]);
    let ents = |k: u64| (1..=k).map(|i| LogEntry { term: Term(1), command: format!("t1-{i}").into_bytes() }).collect::<Vec<_>>();
    let ae_t1 = |to: u64, k: u64, commit: u64| Envelope::new(NodeId(3), NodeId(to), Message::AppendRequest(AppendRequest {
        term: Term(1), leader_id: NodeId(3), prev_log_index: LogIndex(0), prev_log_term: Term(0), entries: ents(k), leader_commit: LogIndex(commit) }));
    f.handle(ae_t1(2, 6, 1));
    n1.handle(ae_t1(1, 1, 1));
    n3.handle(ae_t1(3, 1, 1)); // n3's own log in reality; here n3 is only a 1-entry follower
    assert_eq!(f.log_last_index(), LogIndex(6));

    // n1 becomes leader of term 2 with n3's vote.
    let rv = tick_until_campaign(&mut n1);
    let r = deliver(&mut n3, &rv);
    let out = deliver(&mut n1, &r);
    assert!(n1.is_leader());
    // noop (index 2) reaches n3 only; commit it.
    let r3 = deliver(&mut n3, &out);
    deliver(&mut n1, &r3);
    assert_eq!(n1.status().commit_index, LogIndex(2));
    // Leader compacts at its last index (2).
    n1.compact(LogIndex(2), Term(2), b"snap@2".to_vec());
    // Heartbeat to F: next_index(F)=2 <= snapshot -> InstallSnapshot.
    let hb = n1.broadcast();
    assert!(hb.iter().any(|e| e.to == NodeId(2) && matches!(e.message, Message::InstallSnapshotRequest(_))));
    let rs = deliver(&mut f, &hb);
    // F kept entries 3..6 (term 1) after the snapshot at 2 (term 2).
    assert_eq!(f.log_last_index(), LogIndex(6));
    deliver(&mut n1, &rs);
    // Empty AppendEntries (prev=2) -> F acks match_index = 6.
    let hb2 = n1.broadcast();
    let rs2 = deliver(&mut f, &hb2);
    let m = rs2.iter().find_map(|e| match &e.message { Message::AppendResponse(r) if r.success => Some(r.match_index), _ => None }).unwrap();
    assert_eq!(m, LogIndex(6), "F acks indices the leader never sent");
    deliver(&mut n1, &rs2);
    // Leader proposes X at index 3: commits immediately, without any new ack.
    let ix = n1.propose(b"X".to_vec()).unwrap();
    assert_eq!(ix, LogIndex(3));
    assert_eq!(n1.status().commit_index, LogIndex(3), "X committed with only the leader holding it");
    let fv = f.persist_view();
    assert_eq!(fv.log.term_at(LogIndex(3)), Some(Term(1)), "F holds a stale term-1 entry at 3");

    // Leader dies. n3 (log [1:t1, 2:t2]) wins with F's vote, overwrites index 3.
    let rv3 = tick_until_campaign(&mut n3);
    let rf = deliver(&mut f, &rv3);
    let out3 = deliver(&mut n3, &rf);
    assert!(n3.is_leader(), "n3 elected without X");
    let v3 = n3.persist_view();
    assert_ne!(v3.log.get(LogIndex(3)).map(|e| e.command.clone()), Some(b"X".to_vec()));
    let _ = out3;
    eprintln!("B2: X committed at n1 index 3; new leader n3 has {:?} at 3", v3.log.get(LogIndex(3)));
}

// ---------------------------------------------------------------------------
// B3: a duplicated / delayed InstallSnapshot older than last_applied is handed
// to the state machine again (pending_snapshot set unconditionally).
#[test]
fn b3_stale_snapshot_redelivered_to_state_machine() {
    let mut f = node(2, &[1, 3]);
    let snap = Envelope::new(NodeId(1), NodeId(2), Message::InstallSnapshotRequest(InstallSnapshotRequest {
        term: Term(1), leader_id: NodeId(1), last_included_index: LogIndex(5), last_included_term: Term(1), data: b"S5".to_vec() }));
    f.handle(snap.clone());
    assert!(f.drain_installed_snapshot().is_some());
    // Leader then replicates 6..10 and commits them.
    let entries = (6..=10).map(|i| LogEntry { term: Term(1), command: format!("e{i}").into_bytes() }).collect();
    f.handle(Envelope::new(NodeId(1), NodeId(2), Message::AppendRequest(AppendRequest {
        term: Term(1), leader_id: NodeId(1), prev_log_index: LogIndex(5), prev_log_term: Term(1), entries, leader_commit: LogIndex(10) })));
    assert_eq!(f.status().last_applied, LogIndex(10));
    f.drain_applied();
    // Duplicate of the old snapshot message arrives.
    f.handle(snap);
    let again = f.drain_installed_snapshot();
    assert_eq!(f.status().last_applied, LogIndex(10));
    assert_eq!(again.as_ref().map(|s| s.0), Some(LogIndex(5)), "stale snapshot@5 re-emitted after applying 10");
}

// ---------------------------------------------------------------------------
// B4: ReadIndex on a fresh leader uses commit_index before the leader has
// committed an entry of its own term -> stale read of a committed write.
#[test]
fn b4_read_index_on_new_leader_is_stale() {
    let mut n1 = node(1, &[2, 3]);
    let mut n2 = node(2, &[1, 3]);
    let mut n3 = node(3, &[1, 2]);
    // n1 leader term 1 with n2.
    let rv = tick_until_campaign(&mut n1);
    let r = deliver(&mut n2, &rv);
    let out = deliver(&mut n1, &r);
    assert!(n1.is_leader());
    let r2 = deliver(&mut n2, &out);
    deliver(&mut n1, &r2);
    // write W at index 2, replicated to n2, committed by n1 (client acked)
    n1.propose(b"W".to_vec());
    let a = n1.broadcast();
    let r2 = deliver(&mut n2, &a);
    deliver(&mut n1, &r2);
    assert_eq!(n1.status().commit_index, LogIndex(2));
    assert!(n2.status().commit_index < LogIndex(2));
    // n1 is partitioned; n2 elected in term 2 with n3's vote.
    let rv2 = tick_until_campaign(&mut n2);
    let r3 = deliver(&mut n3, &rv2);
    let _noop_out = deliver(&mut n2, &r3); // noop AE dropped
    assert!(n2.is_leader());
    let ri = n2.propose_read(77).unwrap();
    // heartbeat round: n3 (empty log) rejects, but the reject counts as an ack
    let hb = n2.broadcast();
    let r3 = deliver(&mut n3, &hb);
    deliver(&mut n2, &r3);
    let ready = n2.drain_ready_reads();
    assert_eq!(ready, vec![77], "read served");
    assert!(n2.status().last_applied < LogIndex(2), "served before W (committed at n1) is applied");
    eprintln!("B4: read_index={ri:?}, leader last_applied={:?}, W committed at 2", n2.status().last_applied);
}

// B5: ReadIndex acks are accepted from learners (non-voters).
#[test]
fn b5_read_index_counts_learner_acks() {
    let mut n1 = node(1, &[2, 3]);
    tick_until_campaign(&mut n1);
    n1.handle(vote(2, 1, 1));
    assert!(n1.is_leader());
    n1.handle(ae_resp(2, 1, 1, true, 1));
    let members = vec![
        ClusterMember::voter(NodeId(1), "", ""),
        ClusterMember::voter(NodeId(2), "", ""),
        ClusterMember::voter(NodeId(3), "", ""),
        ClusterMember { id: NodeId(4), raft_addr: String::new(), client_addr: String::new(), is_learner: true },
        ClusterMember { id: NodeId(5), raft_addr: String::new(), client_addr: String::new(), is_learner: true },
    ];
    let j = n1.propose_membership_change(members).unwrap();
    n1.handle(ae_resp(2, 1, 1, true, j.0)); // joint committed + applied -> final appended
    n1.handle(ae_resp(2, 1, 1, true, j.0 + 1)); // final committed + applied
    assert!(matches!(n1.effective_config(), EffectiveConfig::Stable(_)));
    n1.propose_read(9).unwrap();
    let _ = n1.broadcast();
    // only the two learners answer
    n1.handle(ae_resp(4, 1, 1, false, 0));
    n1.handle(ae_resp(5, 1, 1, false, 0));
    assert_eq!(n1.drain_ready_reads(), vec![9], "read confirmed by learners only");
}

// ---------------------------------------------------------------------------
// B6: crash between save_hard_state (new snapshot boundary) and save_log
// (old frames) -> frames_to_memlog shifts every entry's index (release) or
// trips debug_assert (debug).
#[test]
fn b6_hardstate_log_crash_window_shifts_indices() {
    let mut log = MemLog::new();
    for i in 1..=10u64 {
        log.append(LogEntry { term: Term(1), command: vec![i as u8] });
    }
    let old_frames = memlog_to_frames(&log); // log file on disk (indices 1..10)
    let new_hs = HardState { current_term: Term(1), voted_for: None, last_included_index: LogIndex(5), last_included_term: Term(1) };
    let r = std::panic::catch_unwind(|| frames_to_memlog(&new_hs, old_frames.clone()));
    match r {
        Err(_) => eprintln!("B6: debug_assert fired (debug build)"),
        Ok(l) => {
            assert_eq!(l.get(LogIndex(6)).unwrap().command, vec![1u8], "entry 1 now sits at index 6");
            eprintln!("B6: release build: index shift, last_index={:?}", l.last_index());
        }
    }
}

// B7: after restart, the snapshot bytes are empty (DiskRaftStorage does not
// persist them) and the leader ships an empty InstallSnapshot.
#[test]
fn b7_recovered_leader_ships_empty_snapshot() {
    let mut log = MemLog::new();
    for _ in 1..=10u64 {
        log.append(LogEntry { term: Term(1), command: b"v".to_vec() });
    }
    log.install_snapshot(LogIndex(5), Term(1), b"REAL".to_vec());
    let hs = HardState { current_term: Term(1), voted_for: None, last_included_index: LogIndex(5), last_included_term: Term(1) };
    let frames = memlog_to_frames(&log);
    let enc = encode_log_file(&frames);
    let reloaded = frames_to_memlog(&hs, decode_log_file(&enc).unwrap());
    let mut n1 = RaftNode::recover(RaftConfig { id: NodeId(1), peers: vec![NodeId(2), NodeId(3)], election_timeout_ticks: 5, heartbeat_interval_ticks: 100 },
        PersistedRaftState { hard_state: hs, log: reloaded });
    n1.set_recovered_apply_floor(LogIndex(10));
    tick_until_campaign(&mut n1);
    n1.handle(vote(2, 1, 2));
    assert!(n1.is_leader());
    // lagging node 3 rejects repeatedly until the leader falls back to a snapshot
    let mut got = None;
    for _ in 0..20 {
        let out = n1.handle(ae_resp(3, 1, 2, false, 0));
        if let Some(d) = out.iter().find_map(|e| match &e.message { Message::InstallSnapshotRequest(s) => Some(s.data.clone()), _ => None }) {
            got = Some(d);
            break;
        }
    }
    assert_eq!(got, Some(vec![]), "InstallSnapshot carries empty data");
}

// ---------------------------------------------------------------------------
// B8: joint config election: quorum = max(|old|,|new|).div_ceil(2) over votes
// from anyone; candidate only asks incoming voters.
#[test]
fn b8_joint_election_quorum_not_joint_majority() {
    // Build a leader n3 in joint {1,2,3} -> {3,4,5}.
    let mut n3 = node(3, &[1, 2]);
    tick_until_campaign(&mut n3);
    n3.handle(vote(1, 3, 1));
    assert!(n3.is_leader());
    n3.handle(ae_resp(1, 3, 1, true, 1));
    let members = [3u64, 4, 5].iter().map(|&i| ClusterMember::voter(NodeId(i), "", "")).collect();
    let j = n3.propose_membership_change(members).unwrap();
    // Joint entry committed with old majority {3,1}; now applied -> joint; final appended (uncommitted).
    n3.handle(ae_resp(1, 3, 1, true, j.0));
    assert!(matches!(n3.effective_config(), EffectiveConfig::Joint { .. }));
    // n3 steps down (e.g. transfer), campaigns again in term 2.
    n3.transfer_leadership(NodeId(4)).unwrap();
    let rv = tick_until_campaign(&mut n3);
    let targets: Vec<u64> = rv.iter().map(|e| e.to.0).collect();
    eprintln!("B8: joint candidate asks {:?}", targets);
    // Only node 4 (incoming) grants. Old config {1,2,3} majority NOT reached (only 3).
    n3.handle(vote(4, 3, 2));
    assert!(n3.is_leader(), "leader with votes {{3,4}} only: no majority of old config");
}

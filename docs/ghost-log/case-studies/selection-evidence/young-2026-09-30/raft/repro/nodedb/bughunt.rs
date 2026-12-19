//! Bug-hunt reproductions for nodedb-raft @ e235fe55 (public API only).

use std::time::{Duration, Instant};

use nodedb_raft::{
    AppendEntriesRequest, AppendEntriesResponse, InstallSnapshotRequest, LogEntry, RaftNode,
    message::{PreVoteResponse, RequestVoteRequest, RequestVoteResponse},
    node::config::RaftConfig,
    state::NodeRole,
    storage::MemStorage,
};

fn config(node_id: u64, peers: Vec<u64>) -> RaftConfig {
    RaftConfig {
        node_id,
        group_id: 1,
        peers,
        learners: vec![],
        observers: vec![],
        starts_as_learner: false,
        starts_as_observer: false,
        election_timeout_min: Duration::from_millis(150),
        election_timeout_max: Duration::from_millis(300),
        heartbeat_interval: Duration::from_millis(50),
        log_compaction_threshold: None,
    }
}

/// Timeout + every peer grants the pre-vote -> real election at term+1.
fn force_election(node: &mut RaftNode<MemStorage>) {
    node.election_deadline_override(Instant::now() - Duration::from_millis(1));
    node.tick();
    let term = node.current_term();
    for peer in node.peers().to_vec() {
        node.handle_pre_vote_response(
            peer,
            &PreVoteResponse {
                term,
                vote_granted: true,
            },
        );
        if node.role() == NodeRole::Candidate {
            break;
        }
    }
    assert_eq!(node.role(), NodeRole::Candidate);
}

fn e(term: u64, index: u64, d: &[u8]) -> LogEntry {
    LogEntry {
        term,
        index,
        data: d.to_vec(),
    }
}

/// BUG 1: `handle_append_entries_response` has no `resp.term < current_term`
/// filter, and trusts `resp.last_log_index` as the new match index. A success
/// response delayed from an EARLIER term (when this node was leader before)
/// makes the leader of a LATER term count a replica that never saw its
/// entries, and commit them.
///
/// 5 voters {1..5}, quorum 3.
///   term 1: node 1 leads, log [1:t1(noop), 2:a, 3:b, 4:c]; only node 3 gets
///           2..4 and answers (t1, success, last=4) -- that answer is delayed.
///   term 2: node 2 leads with votes of 4,5 (logs [1:t1]), log [1:t1, 2:t2];
///           node 1 follows and its uncommitted 2..4 are truncated.
///   term 3: node 1 wins (votes of 4,5, equal logs), noop 3:t3, proposes w@4.
///           Node 4 genuinely acks up to 4. Only 2 of 5 hold w -> not committed.
///   The delayed term-1 answer of node 3 arrives -> commit_index jumps to 4
///   and w is handed to the state machine.
/// Node 3 actually holds [1:t1, 2:a, 3:b, 4:c]. If node 1 crashes, node 2
/// (last term 2) wins term 4 with votes of 3 (last term 1) and 5 (equal log),
/// never asking node 4, and overwrites index 3..4: an applied write is lost.
#[test]
fn bug1_stale_term_ae_response_commits_unreplicated_entries() {
    let mut n1 = RaftNode::new(config(1, vec![2, 3, 4, 5]), MemStorage::new());

    // term 1 leadership
    force_election(&mut n1);
    for p in [3, 4] {
        n1.handle_request_vote_response(
            p,
            &RequestVoteResponse {
                term: 1,
                vote_granted: true,
            },
        );
    }
    assert_eq!(n1.role(), NodeRole::Leader);
    n1.propose(b"a".to_vec()).unwrap();
    n1.propose(b"b".to_vec()).unwrap();
    n1.propose(b"c".to_vec()).unwrap();
    assert_eq!(n1.last_log_index(), 4);
    let _ = n1.take_ready();
    // node 3's answer in term 1, held back by the network:
    let delayed = AppendEntriesResponse {
        term: 1,
        success: true,
        last_log_index: 4,
    };
    // node 3's real state after term 1:
    let mut n3 = RaftNode::new(config(3, vec![1, 2, 4, 5]), MemStorage::new());
    assert!(n3
        .handle_append_entries(&AppendEntriesRequest {
            term: 1,
            leader_id: 1,
            prev_log_index: 0,
            prev_log_term: 0,
            entries: vec![e(1, 1, b""), e(1, 2, b"a"), e(1, 3, b"b"), e(1, 4, b"c")],
            leader_commit: 1,
            group_id: 1,
        })
        .success);

    // term 2: node 2 leads and overwrites node 1's uncommitted suffix
    let r = n1.handle_append_entries(&AppendEntriesRequest {
        term: 2,
        leader_id: 2,
        prev_log_index: 1,
        prev_log_term: 1,
        entries: vec![e(2, 2, b"")],
        leader_commit: 2,
        group_id: 1,
    });
    assert!(r.success);
    assert_eq!(n1.role(), NodeRole::Follower);
    assert_eq!(n1.last_log_index(), 2);
    let _ = n1.take_ready();

    // term 3: node 1 wins with votes of 4 and 5
    force_election(&mut n1);
    assert_eq!(n1.current_term(), 3);
    for p in [4, 5] {
        n1.handle_request_vote_response(
            p,
            &RequestVoteResponse {
                term: 3,
                vote_granted: true,
            },
        );
    }
    assert_eq!(n1.role(), NodeRole::Leader);
    let w = n1.propose(b"w".to_vec()).unwrap();
    assert_eq!(w, 4);
    let _ = n1.take_ready();
    // node 4 genuinely replicates 3..4
    n1.handle_append_entries_response(
        4,
        &AppendEntriesResponse {
            term: 3,
            success: true,
            last_log_index: 4,
        },
    );
    let commit_before = n1.commit_index();
    assert!(commit_before < 3, "2/5 holders: nothing of term 3 committed ({commit_before})");

    // the delayed TERM-1 response arrives
    n1.handle_append_entries_response(3, &delayed);
    eprintln!(
        "after stale term-1 ack: commit_index={} match_index(3)={:?}",
        n1.commit_index(),
        n1.match_index_for(3)
    );
    assert_eq!(
        n1.commit_index(),
        4,
        "BUG: w@4 committed counting a term-1 ack from a node that never received it"
    );
    let ready = n1.take_ready();
    assert!(ready.committed_entries.iter().any(|x| x.data == b"w"));

    // node 1 crashes. node 2 (log [1:t1, 2:t2]) campaigns for term 4.
    let rv = RequestVoteRequest {
        term: 4,
        candidate_id: 2,
        last_log_index: 2,
        last_log_term: 2,
        group_id: 1,
    };
    assert!(n3.handle_request_vote(&rv).vote_granted, "node 3 votes for node 2");
    let mut n5 = RaftNode::new(config(5, vec![1, 2, 3, 4]), MemStorage::new());
    assert!(n5
        .handle_append_entries(&AppendEntriesRequest {
            term: 2,
            leader_id: 2,
            prev_log_index: 0,
            prev_log_term: 0,
            entries: vec![e(1, 1, b""), e(2, 2, b"")],
            leader_commit: 2,
            group_id: 1,
        })
        .success);
    assert!(n5.handle_request_vote(&rv).vote_granted, "node 5 votes for node 2");
    // node 2 + 3 + 5 = quorum of 5 -> leader of term 4 without w.
}

/// Same root cause: a success ack claiming more than the leader holds is
/// believed verbatim; match_index exceeds the leader's own log and the next
/// replication attempt turns into a spurious snapshot request.
#[test]
fn bug1b_ack_beyond_leader_log_inflates_match_and_requests_snapshot() {
    let mut n1 = RaftNode::new(config(1, vec![2, 3]), MemStorage::new());
    force_election(&mut n1);
    n1.handle_request_vote_response(
        2,
        &RequestVoteResponse {
            term: 1,
            vote_granted: true,
        },
    );
    assert_eq!(n1.role(), NodeRole::Leader);
    let _ = n1.take_ready();
    // Leader holds only index 1. A (stale/ill-formed) ack claims 50.
    n1.handle_append_entries_response(
        3,
        &AppendEntriesResponse {
            term: 1,
            success: true,
            last_log_index: 50,
        },
    );
    assert_eq!(n1.match_index_for(3), Some(50));
    assert_eq!(n1.last_log_index(), 1);
    n1.propose(b"x".to_vec()).unwrap();
    let ready = n1.take_ready();
    eprintln!("snapshots_needed={:?}", ready.snapshots_needed);
    assert!(ready.snapshots_needed.contains(&3));
}

/// BUG 2: ReadIndex is confirmed by ANY AppendEntries response that arrives
/// after the probe, including the response to an AppendEntries sent BEFORE the
/// read started. With a delayed response, a deposed leader serves a stale read.
///
///   term 1: node 1 leads {1,2,3}, sends a heartbeat to node 2; node 2 answers
///           (t1) but the answer is delayed.
///   Meanwhile nodes 2 and 3 elect node 3 in term 2 and commit write w.
///   Client reads at node 1: start_read_index (read_index = old commit).
///   The delayed term-1 answer from node 2 arrives -> Confirmed.
#[test]
fn bug2_read_index_confirmed_by_pre_probe_response() {
    let mut n1 = RaftNode::new(config(1, vec![2, 3]), MemStorage::new());
    let mut n2 = RaftNode::new(config(2, vec![1, 3]), MemStorage::new());

    force_election(&mut n1);
    let ready = n1.take_ready();
    let rv = &ready.vote_requests.iter().find(|(p, _)| *p == 2).unwrap().1;
    let vr = n2.handle_request_vote(rv);
    n1.handle_request_vote_response(2, &vr);
    assert_eq!(n1.role(), NodeRole::Leader);
    // replicate noop to node 2 and ack so commit=1
    let ready = n1.take_ready();
    let ae = &ready.messages.iter().find(|(p, _)| *p == 2).unwrap().1;
    let resp = n2.handle_append_entries(ae);
    n1.handle_append_entries_response(2, &resp);
    assert_eq!(n1.commit_index(), 1);
    let _ = n1.take_ready();

    // heartbeat round BEFORE the read; node 2 answers, answer is delayed
    n1.election_deadline_override(Instant::now()); // irrelevant for leader
    let probe0 = n1.start_read_index().unwrap(); // just a way to emit a round
    let _ = probe0;
    let ready = n1.take_ready();
    let hb = &ready.messages.iter().find(|(p, _)| *p == 2).unwrap().1;
    let delayed = n2.handle_append_entries(hb);
    assert!(delayed.success);

    // (Elsewhere: nodes 2,3 elect node 3 in term 2 and commit w -- node 1
    //  does not learn about it.)

    // A client read arrives at node 1 AFTER that.
    let probe = n1.start_read_index().unwrap();
    assert!(!n1.read_index_confirmed(&probe));
    let _ = n1.take_ready(); // this round's heartbeats are lost

    // Delayed pre-probe response arrives.
    n1.handle_append_entries_response(2, &delayed);
    assert!(
        n1.read_index_confirmed(&probe),
        "BUG: read confirmed by a response to a heartbeat sent before the read"
    );

    // Stale-TERM responses count as well.
    let probe2 = n1.start_read_index().unwrap();
    let _ = n1.take_ready();
    n1.handle_append_entries_response(
        3,
        &AppendEntriesResponse {
            term: 0,
            success: false,
            last_log_index: 0,
        },
    );
    assert!(
        n1.read_index_confirmed(&probe2),
        "BUG: a response carrying an older term confirms leadership"
    );
}

/// BUG 3: InstallSnapshot keeps the follower's log suffix after
/// last_included_index even when the follower's entry AT last_included_index
/// has a different term (Raft Fig. 13 step 6 says discard the whole log).
/// The follower ends up with [snapshot@4:t2, 5:t1] -- last_term (1) is lower
/// than the snapshot term (2) -- and reports index 5 as matched on the next
/// heartbeat.
#[test]
fn bug3_install_snapshot_keeps_divergent_suffix() {
    let mut f = RaftNode::new(config(2, vec![1, 3]), MemStorage::new());
    // term 1 leader (node 1) replicated 1..5 to f; only index 1 ever commits
    let r = f.handle_append_entries(&AppendEntriesRequest {
        term: 1,
        leader_id: 1,
        prev_log_index: 0,
        prev_log_term: 0,
        entries: (1..=5).map(|i| e(1, i, b"old")).collect(),
        leader_commit: 1,
        group_id: 1,
    });
    assert!(r.success);
    // term 2 leader (node 3) committed a different history up to 4 and sends a
    // snapshot of it.
    f.handle_install_snapshot(&InstallSnapshotRequest {
        term: 2,
        leader_id: 3,
        last_included_index: 4,
        last_included_term: 2,
        offset: 0,
        data: vec![],
        done: true,
        group_id: 1,
        total_size: 0,
    })
    .unwrap();
    eprintln!(
        "after snapshot: snap=({}, {}) last_log_index={}",
        f.log_snapshot_index(),
        f.log_snapshot_term(),
        f.last_log_index()
    );
    assert_eq!(
        f.last_log_index(),
        5,
        "BUG: stale 5:t1 retained although entry 4 had term 1 != snapshot term 2"
    );

    // Consequence A: empty heartbeat at prev=4 is answered success with last=5,
    // i.e. the follower claims the stale 5:t1 as matching the leader.
    let hb = f.handle_append_entries(&AppendEntriesRequest {
        term: 2,
        leader_id: 3,
        prev_log_index: 4,
        prev_log_term: 2,
        entries: vec![],
        leader_commit: 4,
        group_id: 1,
    });
    assert!(hb.success);
    assert_eq!(hb.last_log_index, 5);

    // Consequence B: last_log_term regressed to 1, so f grants its vote to a
    // candidate whose log [1..5 all t1] lacks the committed term-2 history.
    let v = f.handle_request_vote(&RequestVoteRequest {
        term: 3,
        candidate_id: 1,
        last_log_index: 5,
        last_log_term: 1,
        group_id: 1,
    });
    assert!(
        v.vote_granted,
        "vote granted to a candidate missing entries covered by f's snapshot"
    );
}

/// LIVENESS: AppendEntries whose prev_log_index is below the follower's
/// snapshot index is always rejected (term_at returns None), and the leader's
/// back-off then moves next_index further DOWN, away from the follower.
#[test]
fn liveness_prev_below_follower_snapshot_is_rejected() {
    let mut f = RaftNode::new(config(2, vec![1, 3]), MemStorage::new());
    f.handle_install_snapshot(&InstallSnapshotRequest {
        term: 1,
        leader_id: 1,
        last_included_index: 10,
        last_included_term: 1,
        offset: 0,
        data: vec![],
        done: true,
        group_id: 1,
        total_size: 0,
    })
    .unwrap();
    let r = f.handle_append_entries(&AppendEntriesRequest {
        term: 1,
        leader_id: 1,
        prev_log_index: 5,
        prev_log_term: 1,
        entries: (6..=12).map(|i| e(1, i, b"")).collect(),
        leader_commit: 10,
        group_id: 1,
    });
    assert!(!r.success, "committed-prefix AE rejected");
    assert_eq!(r.last_log_index, 10);
}

/// LIVENESS: after a follower installs a snapshot, nothing in the crate moves
/// the leader's next_index for it (InstallSnapshotResponse has only `term`, and
/// the only next_index writer is the AE-response path, which never runs while
/// next_index <= snapshot_index). Every replication round re-requests a
/// snapshot for the same peer.
#[test]
fn liveness_snapshot_never_advances_next_index() {
    let mut n1 = RaftNode::new(config(1, vec![2, 3]), MemStorage::new());
    force_election(&mut n1);
    n1.handle_request_vote_response(
        2,
        &RequestVoteResponse {
            term: 1,
            vote_granted: true,
        },
    );
    assert_eq!(n1.role(), NodeRole::Leader);
    for i in 0..5u8 {
        n1.propose(vec![i]).unwrap();
    }
    let last = n1.last_log_index();
    n1.handle_append_entries_response(
        2,
        &AppendEntriesResponse {
            term: 1,
            success: true,
            last_log_index: last,
        },
    );
    assert_eq!(n1.commit_index(), last);
    // peer 3 rejects once (empty log) -> next_index(3) = 1
    n1.handle_append_entries_response(
        3,
        &AppendEntriesResponse {
            term: 1,
            success: false,
            last_log_index: 0,
        },
    );
    n1.advance_applied(last);
    n1.save_durable_applied_index(last).unwrap();
    assert!(n1.compact_log_up_to(last).unwrap());
    let _ = n1.take_ready();
    for round in 0..3 {
        let _p = n1.start_read_index().unwrap(); // triggers replicate_to_all
        let r = n1.take_ready();
        eprintln!("round {round}: snapshots_needed={:?}", r.snapshots_needed);
        assert!(r.snapshots_needed.contains(&3));
        // follower installs it; there is no leader-side API to report that.
    }
}

/// PANIC from a single malformed (non-contiguous) AppendEntries: entry indices
/// are never validated against prev_log_index+1.., the in-memory Vec offset
/// invariant breaks, and the commit path slices out of bounds.
#[test]
#[should_panic]
fn panic_non_contiguous_append_entries() {
    let mut f = RaftNode::new(config(2, vec![1, 3]), MemStorage::new());
    f.handle_append_entries(&AppendEntriesRequest {
        term: 1,
        leader_id: 1,
        prev_log_index: 0,
        prev_log_term: 0,
        entries: vec![e(1, 1, b""), e(1, 5, b"")],
        leader_commit: 5,
        group_id: 1,
    });
}

/// PANIC (debug builds) / wrap (release): u64::MAX in last_log_index of a
/// response overflows `+ 1`.
#[test]
#[should_panic]
fn panic_overflow_last_log_index() {
    let mut n1 = RaftNode::new(config(1, vec![2, 3]), MemStorage::new());
    force_election(&mut n1);
    n1.handle_request_vote_response(
        2,
        &RequestVoteResponse {
            term: 1,
            vote_granted: true,
        },
    );
    n1.handle_append_entries_response(
        3,
        &AppendEntriesResponse {
            term: 1,
            success: true,
            last_log_index: u64::MAX,
        },
    );
}

/// BUG 4: a freshly elected leader serves ReadIndex at its commit_index
/// without first committing an entry of its own term (Raft thesis 6.4 step 1).
/// Its commit_index can trail entries the previous leader already committed
/// and acknowledged, so the read misses acknowledged writes.
///
/// 3 voters. term 1: node 2 leads, replicates x@2 to node 1; node 1 acks, so x
/// is committed (nodes 2+1) and acked to the client, but node 1 only learned
/// leader_commit=1. Node 2 crashes; node 1 wins term 2 (vote of node 3).
/// A read at node 1 is confirmed at read_index 1 -- x is invisible.
#[test]
fn bug4_read_index_before_current_term_commit() {
    let mut n1 = RaftNode::new(config(1, vec![2, 3]), MemStorage::new());
    assert!(n1
        .handle_append_entries(&AppendEntriesRequest {
            term: 1,
            leader_id: 2,
            prev_log_index: 0,
            prev_log_term: 0,
            entries: vec![e(1, 1, b""), e(1, 2, b"x")],
            leader_commit: 1,
            group_id: 1,
        })
        .success);
    assert_eq!(n1.commit_index(), 1);
    let _ = n1.take_ready();
    // node 2 commits x with node 1's ack and replies to the client; then dies.
    force_election(&mut n1);
    n1.handle_request_vote_response(
        3,
        &RequestVoteResponse {
            term: 2,
            vote_granted: true,
        },
    );
    assert_eq!(n1.role(), NodeRole::Leader);
    let _ = n1.take_ready();

    let probe = n1.start_read_index().unwrap();
    let _ = n1.take_ready();
    // node 3 (log [1:t1]) rejects the AE on log mismatch -- still an "ack".
    n1.handle_append_entries_response(
        3,
        &AppendEntriesResponse {
            term: 2,
            success: false,
            last_log_index: 1,
        },
    );
    assert!(n1.read_index_confirmed(&probe));
    eprintln!("confirmed read_index={} (x is at index 2)", probe.read_index);
    assert_eq!(probe.read_index, 1, "BUG: confirmed read excludes committed x@2");
}

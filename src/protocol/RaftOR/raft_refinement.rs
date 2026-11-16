// The atomic Raft spec (LNextAtomic) and the composite-to-atomic oracle.
//
// LNextAtomic is the per-server transition relation that BOTH proof chains
// target:
//   - the ghost-log refinement (ghost_log.rs): every closed segment of an
//     instrumented implementation is one LNextAtomic step;
//   - the distributed safety proof (refinement_proof/): a cluster whose
//     servers take LNextAtomic steps refines the single-node committed-log
//     state machine (refinement.rs::lemma_refinement_correct).
// Guards that the effect predicates in raft.rs do not carry (they are
// transpiler inputs and must stay untouched) are attached here, at the
// disjunct level; refinement_proof::state_machine::RaftMessageAction and
// ghost_log::action_holds repeat them verbatim.
//
// The remainder of this file is the oracle: every step of the 5-branch
// composite LNext (the transpiler's spec) is a stutter, one LNextAtomic
// step, or two consecutive LNextAtomic steps. It no longer sits on the
// safety chain; it documents how the composite handlers decompose, which
// the ghost-log specimen (ghost_log_exp.rs) mirrors.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::raft_composite::*;
use crate::protocol::RaftOR::membership::*;
use vstd::prelude::*;

verus! {

/// The atomic LNext: the refinement-target actions of raft.rs, one
/// disjunct each. Guards that the effect predicates do not carry (the
/// transpiled ones must stay as the generated code ensures them) are
/// attached here, at the disjunct level; refinement_proof::state_machine::
/// RaftMessageAction and ghost_log::action_holds repeat them verbatim.
pub open spec fn LNextAtomic(s: LState, s_: LState, c: LConstants) -> bool {
    // [A9] a campaign needs the node to be a voter of its applied
    // configuration with no committed change waiting to be applied.
    ||| exists |new_term: int, sent_packets: Seq<LRaftMessage>|
            LTimeout(s, s_, c, new_term, sent_packets)
            && timeout_ok(s, c)
    ||| exists |new_term: int, sent_packets: Seq<LRaftMessage>|
            LStepDown(s, s_, c, new_term, sent_packets)
    // Hardened (stage-2 Phase 0): the vote is only granted to a candidate
    // whose log is at least as up-to-date (raft.tla 5.4.1).
    ||| exists |ct: int, cllt: int, clli: int, cid: int, sent_packets: Seq<LRaftMessage>|
            LGrantVote(s, s_, c, ct, cllt, clli, cid, sent_packets)
            && candidate_log_ok(s, cllt, clli)
    // Hardened (atomic-safety): a vote is counted only at the candidate's
    // current term (raft.tla HandleRequestVoteResponse: m.mterm = currentTerm).
    ||| exists |vt: int, vg: bool, v: int, sent_packets: Seq<LRaftMessage>|
            LReceiveVoteGranted(s, s_, c, vt, vg, v, sent_packets)
            && vt == s.current_term
    ||| exists |sent_packets: Seq<LRaftMessage>|
            LBecomeLeader(s, s_, c, sent_packets)
    ||| exists |value: int, sent_packets: Seq<LRaftMessage>|
            LClientRequest(s, s_, c, value, sent_packets)
    // Replication (round 3 / H7): the entry carries its own term, the
    // carried commit is bounded by the leader's (and, for a heartbeat, by the
    // follower's acknowledged match: heartbeat_commit_ok inside the action).
    ||| exists |f: int, et: int, ev: int, ec: LConfChange, pli: int, plt: int, he: bool, lc: int, rc: int,
               sent_packets: Seq<LRaftMessage>|
            LSendAppendEntries(s, s_, c, f, et, ev, ec, pli, plt, he, lc, rc, sent_packets)
    // The follower side: accept (duplicates kept, conflicting tail truncated
    // at or beyond the commit index), heartbeat, stale-prefix shortcut, reject.
    ||| exists |at: int, al: int, api: int, apt: int, aet: int, av: int, ac: LConfChange, ahe: bool, alc: int,
               sent_packets: Seq<LRaftMessage>|
            LFollowerAppendEntries(s, s_, c, at, al, api, apt, aet, av, ac, ahe, alc, sent_packets)
    ||| exists |at: int, alc: int, arc: int, sent_packets: Seq<LRaftMessage>|
            LFollowerHeartbeat(s, s_, c, at, alc, arc, sent_packets)
    ||| exists |at: int, api: int, sent_packets: Seq<LRaftMessage>|
            LFollowerStaleAppend(s, s_, c, at, api, sent_packets)
    ||| exists |at: int, api: int, apt: int, ahe: bool, arc: int, rc: int, sent_packets: Seq<LRaftMessage>|
            LRejectAppendEntries(s, s_, c, at, api, apt, ahe, arc, rc, sent_packets)
    // Hardened (atomic-safety): the bookkeeping parameters (u64) are bound
    // to the response's fields; a success response is only counted at the
    // leader's current term (H8: raft-rs drops lower-term messages, and with
    // truncation a follower may no longer hold what a stale response claimed).
    ||| exists |rt: int, rs: bool, rmi: int, rf: int, f: u64, nmi: u64,
               sent_packets: Seq<LRaftMessage>|
            LHandleAppendResponse(s, s_, c, rt, rs, rmi, rf, f, nmi, sent_packets)
            && f as int == rf && nmi as int == rmi && rt == s.current_term
    ||| exists |rt: int, rs: bool, rmi: int, rf: int, f: u64, nni: u64,
               sent_packets: Seq<LRaftMessage>|
            LHandleAppendReject(s, s_, c, rt, rs, rmi, rf, f, nni, sent_packets)
            && f as int == rf
    ||| exists |nci: int, sent_packets: Seq<LRaftMessage>|
            LAdvanceCommitIndex(s, s_, c, nci, sent_packets)
    // Elections, the refusal side (A0.5): refusals are sent, abdication at
    // the same term; commit-by-vote (round 3, H3).
    ||| exists |ct: int, cllt: int, clli: int, cid: int, sent_packets: Seq<LRaftMessage>|
            LRejectVote(s, s_, c, ct, cllt, clli, cid, sent_packets)
    ||| exists |sent_packets: Seq<LRaftMessage>|
            LStepAside(s, s_, c, sent_packets)
    // Commit positions shared and learned (replaces commit-by-vote and the
    // [A7] pre-vote actions: a pre-vote round is a share, nothing else).
    ||| exists |cm: int, ct: int, sent_packets: Seq<LRaftMessage>|
            LShareCommit(s, s_, c, cm, ct, sent_packets)
    ||| exists |it: int, cm: int, ct: int, sent_packets: Seq<LRaftMessage>|
            LLearnCommit(s, s_, c, it, cm, ct, sent_packets)
    // [A8] ReadIndex: a request is queued, the leader counts an echo (the
    // probe rides an append, the echo its answer) and answers the reads a
    // quorum confirmed.
    ||| exists |ctx: int, rt: int, ri: int, ho: bool, o: int, sent_packets: Seq<LRaftMessage>|
            LReadRequest(s, s_, c, ctx, rt, ri, ho, o, sent_packets)
    ||| exists |at: int, ctx: int, v: int, lo: int, sent_packets: Seq<LRaftMessage>|
            LReadRecvAck(s, s_, c, at, ctx, v, lo, sent_packets)
    ||| exists |ctx: int, sent_packets: Seq<LRaftMessage>|
            LReadAnswer(s, s_, c, ctx, sent_packets)
    // [S8, RaftOR] storage flushes the log
    ||| exists |new_len: int, sent_packets: Seq<LRaftMessage>|
            LFlush(s, s_, c, new_len, sent_packets)
    // [S8-2, RaftOR] a crash and a restart (a leader may resume its term)
    ||| exists |resume: bool, new_commit: int, new_applied: int, sent_packets: Seq<LRaftMessage>|
            LRestart(s, s_, c, resume, new_commit, new_applied, sent_packets)
    // [A13] the addressee of a read answer takes it (no state change)
    ||| exists |sent_packets: Seq<LRaftMessage>|
            LTakeReadAnswer(s, s_, c, sent_packets)
    // [A9] membership: load at construction, propose one change, apply the
    // next committed change.
    ||| exists |sent_packets: Seq<LRaftMessage>|
            LLoadConfig(s, s_, c, sent_packets)
    ||| exists |ch: LConfChange, sent_packets: Seq<LRaftMessage>|
            LProposeConfChange(s, s_, c, ch, sent_packets)
    ||| exists |i: int, sent_packets: Seq<LRaftMessage>|
            LApplyConfChange(s, s_, c, i, sent_packets)
    // [A10] snapshots: a leader sends a committed prefix, a non-leader installs
    // it (or only learns its position).
    ||| exists |f: int, si: int, sent_packets: Seq<LRaftMessage>|
            LSendSnapshot(s, s_, c, f, si, sent_packets)
    ||| exists |t: int, idx: int, st: int, pf: Seq<LLogEntry>, sent_packets: Seq<LRaftMessage>|
            LInstallSnapshot(s, s_, c, t, idx, st, pf, sent_packets)
}

/// The composite (transpiled) spec's domain relative to the atomic one; a
/// composite step outside it is a behavior the atomic spec deliberately
/// excludes (or one the single-term host never exhibits):
/// - a success AppendResponse is counted at any term by the composite, only
///   at the current term by the atomic spec (H8);
/// - the composite's reject backtrack decrements next_index by one; the
///   atomic LHandleAppendReject needs the target in [1, log.len() + 1];
/// - the composite accepts an entry-less AppendEntries at any prev with the
///   heartbeat commit formula; the atomic spec only at prev 0 (a heartbeat);
/// - the composite records an entry with the LEADER's term; the atomic spec
///   with the entry's own, so the two agree only when they coincide.
pub open spec fn oracle_domain(s: LState, msg: LRaftMessage) -> bool {
    match msg {
        LRaftMessage::AppendResponse { term, success, follower, .. } => {
            &&& (success ==> term >= s.current_term)
            &&& (!success && 0 <= follower <= u64::MAX as int ==>
                    reject_backtrack_in_domain(s, follower as u64))
        },
        LRaftMessage::AppendEntries { term, entry_term, has_entry, prev_index, leader_commit, .. } => {
            &&& (!has_entry ==> prev_index == 0)
            &&& (has_entry ==> entry_term == term)
            &&& (!has_entry ==> heartbeat_in_domain(s, term, leader_commit))   // [S6, RaftOR]
        },
        _ => true,
    }
}

/// [S6, RaftOR] The composite's heartbeat commit formula (raft-rs's
/// `min(leader commit, log end)`) lies in the atomic range when the carried
/// commit is already committed here or reaches no further than the accepted
/// prefix: what the sender's bound (heartbeat_commit_ok: the carried commit
/// is one this follower acknowledged at the sender's term, which the
/// composite's accepted prefix records) guarantees in a raft-rs execution.
pub open spec fn heartbeat_in_domain(s: LState, term: int, leader_commit: int) -> bool {
    ||| leader_commit <= s.commit_index
    ||| (if leader_commit <= s.log.len() { leader_commit } else { s.log.len() as int }) <= accepted_after_step_down(s, term)
}

/// The strict decrement-by-one backtrack lands in the atomic reject's range
/// (or is a no-op) for this follower.
pub open spec fn reject_backtrack_in_domain(s: LState, f: u64) -> bool {
    s.next_index.contains_key(f) && s.next_index[f] > 0 ==>
        s.next_index[f] >= 2 && s.next_index[f] as int <= s.log.len() + 2
}

/// The composite strict send lies in the atomic domain when it is an entry
/// send, an entry-less probe at prev > 0, or a heartbeat bounded by the
/// follower's acknowledged match.
pub open spec fn oracle_send_domain(s: LState, s_: LState, c: LConstants) -> bool {
    forall |f: int, ev: int, ec: LConfChange, pli: int, plt: int, he: bool, sp: Seq<LRaftMessage>|
        #[trigger] LSendAppendEntriesStrict(s, s_, c, f, ev, ec, pli, plt, he, sp)
        ==> (he || pli > 0 || heartbeat_commit_ok(s, f, s.commit_index))
}

/// Refinement relation: every composite step maps to stutter, one atomic step,
/// or two consecutive atomic steps.
pub open spec fn refines_atomic(s: LState, s_: LState, c: LConstants) -> bool {
    ||| s_ == s  // stutter
    ||| LNextAtomic(s, s_, c)  // single step
    ||| (exists |s_mid: LState|  // two steps
            LNextAtomic(s, s_mid, c) && LNextAtomic(s_mid, s_, c))
}

// ---------------------------------------------------------------
// Per-handler refinement lemmas
// ---------------------------------------------------------------

/// LHandleRequestVoteMsg refines to stutter, LStepDown, LGrantVote,
/// or LStepDown followed by LGrantVote.
proof fn lemma_handle_request_vote_refines(
    s: LState, s_: LState, c: LConstants,
    term: int, candidate_id: int, last_log_index: int, last_log_term: int,
    sent_packets: Seq<LRaftMessage>,
)
requires
    LHandleRequestVoteMsg(s, s_, c, term, candidate_id, last_log_index,
                          last_log_term, sent_packets),
ensures
    refines_atomic(s, s_, c),
{
    let s_mid = step_down_if_needed(s, term);

    let empty = Seq::<LRaftMessage>::empty();
    if term > s.current_term {
        // Step-down occurred: s_mid != s
        if term < s_mid.current_term {
            // Impossible: s_mid.current_term == term
            assert(false);
        } else if s_mid.has_voted && s_mid.voted_for != candidate_id {
            // Guard failure: s_ == s_mid = step_down result
            assert(LStepDown(s, s_, c, term, empty));
            assert(LNextAtomic(s, s_, c));
        } else if !candidate_log_ok(s_mid, last_log_term, last_log_index) {
            // Guard failure: s_ == s_mid = step_down result
            assert(LStepDown(s, s_, c, term, empty));
            assert(LNextAtomic(s, s_, c));
        } else {
            // Step-down + grant-vote: two-step refinement
            // Witness: s_mid is the intermediate state
            assert(LStepDown(s, s_mid, c, term, empty));
            assert(LNextAtomic(s, s_mid, c));
            assert(LGrantVote(s_mid, s_, c, term, last_log_term, last_log_index,
                              candidate_id, sent_packets));
            assert(LNextAtomic(s_mid, s_, c));
            assert(LNextAtomic(s, s_mid, c) && LNextAtomic(s_mid, s_, c));
        }
    } else {
        // No step-down: s_mid == s
        if term < s.current_term {
            // s_ == s: stutter
            assert(s_ == s);
        } else if s.has_voted && s.voted_for != candidate_id {
            // s_ == s: stutter
            assert(s_ == s);
        } else if !candidate_log_ok(s, last_log_term, last_log_index) {
            // s_ == s: stutter
            assert(s_ == s);
        } else {
            // Direct grant-vote
            assert(LGrantVote(s, s_, c, term, last_log_term, last_log_index,
                              candidate_id, sent_packets));
            assert(LNextAtomic(s, s_, c));
        }
    }
}

/// LHandleAppendEntriesMsg refines to stutter, LStepDown, LFollowerAppendEntries
/// or LFollowerHeartbeat (both fold the step-down in). `ae_entry_term` is the
/// message field the composite ignores; within `oracle_domain` it equals the
/// leader's term, which is what the strict accept records.
proof fn lemma_handle_append_entries_refines(
    s: LState, s_: LState, c: LConstants,
    ae_term: int, ae_leader: int, ae_prev_index: int, ae_prev_term: int,
    ae_entry_term: int, ae_value: int, ae_change: LConfChange, ae_has_entry: bool, ae_leader_commit: int,
    sent_packets: Seq<LRaftMessage>,
)
requires
    LHandleAppendEntriesMsg(s, s_, c, ae_term, ae_leader, ae_prev_index,
                            ae_prev_term, ae_value, ae_change, ae_has_entry,
                            ae_leader_commit, sent_packets),
    !ae_has_entry ==> ae_prev_index == 0,
    ae_has_entry ==> ae_entry_term == ae_term,
    !ae_has_entry ==> heartbeat_in_domain(s, ae_term, ae_leader_commit),   // [S6, RaftOR]
    0 <= s.commit_index <= s.log.len(),
ensures
    refines_atomic(s, s_, c),
{
    let s_mid = step_down_if_needed(s, ae_term);

    if ae_term < s_mid.current_term {
        // Rejection: stale term, s_ == s_mid
        if ae_term > s.current_term {
            // Step-down occurred but term is still stale (impossible:
            // s_mid.current_term == ae_term, so ae_term < ae_term is false)
            assert(false);
        } else {
            // No step-down, s_mid == s, s_ == s: stutter
            assert(s_ == s);
        }
    } else if ae_prev_index > 0 && (
        ae_prev_index > s_mid.log.len()
        || s_mid.log[ae_prev_index - 1].term != ae_prev_term
    ) {
        // Rejection: prev_log consistency check failed, s_ == s_mid
        let empty = Seq::<LRaftMessage>::empty();
        if ae_term > s.current_term {
            // Step-down occurred: s_ == s_mid = step_down_if_needed(s, ae_term)
            // LStepDown's sent_packets is existentially quantified in LNextAtomic,
            // so we witness with empty (the actual rejection packet is irrelevant).
            assert(LStepDown(s, s_, c, ae_term, empty));
            assert(LNextAtomic(s, s_, c));
        } else {
            // No step-down, s_mid == s, s_ == s: stutter
            assert(s_ == s);
        }
    } else if ae_has_entry && ae_prev_index != s_mid.log.len() {
        // Rejection: log index mismatch, s_ == s_mid
        let empty = Seq::<LRaftMessage>::empty();
        if ae_term > s.current_term {
            assert(LStepDown(s, s_, c, ae_term, empty));
            assert(LNextAtomic(s, s_, c));
        } else {
            assert(s_ == s);
        }
    } else {
        // Accepted: LFollowerAppendEntriesStrict(s_mid, s_, ...). The atomic
        // actions fold the step-down in, so they hold from s directly.
        assert(s_mid.log == s.log && s_mid.commit_index == s.commit_index);
        assert(step_down_if_needed(s_mid, ae_term) == s_mid);
        if ae_has_entry {
            // An append at the end: ae_log_after is the push, ae_commit_after the
            // strict formula (commit_index <= log.len() makes them agree),
            // and no truncation happens.
            assert(ae_prev_index == s.log.len());
            assert(prev_log_ok(s, ae_prev_index, ae_prev_term));
            assert(truncate_ok(s, ae_prev_index, ae_entry_term, ae_has_entry));
            assert(ae_log_after(s, ae_prev_index, ae_entry_term, ae_value, ae_change, ae_has_entry)
                == s.log.push(LLogEntry { term: ae_term, value: ae_value, change: ae_change }));
            assert(ae_commit_after(s, ae_leader_commit, ae_prev_index + 1) == s_.commit_index);
            // [S6] the strict formula is the range's lower end; the accepted prefix reaches the entry
            assert(ae_accepted_after(s, ae_term, ae_prev_index + 1) >= ae_prev_index + 1);
            assert(follower_commit_ok(s, s_.commit_index, ae_leader_commit, ae_prev_index + 1, ae_accepted_after(s, ae_term, ae_prev_index + 1)));
            // [S6'] a smaller reach is a weaker lower end
            assert(follower_commit_ok(s, s_.commit_index, ae_leader_commit, commit_reach(c.conf_eager, ae_has_entry, ae_change, ae_prev_index + 1), ae_accepted_after(s, ae_term, ae_prev_index + 1)));
            assert(LFollowerAppendEntries(s, s_, c, ae_term, ae_leader, ae_prev_index, ae_prev_term, ae_entry_term, ae_value, ae_change, ae_has_entry, ae_leader_commit, sent_packets));
        } else {
            assert(heartbeat_commit_after(s, ae_leader_commit) == s_.commit_index);
            // [S6] in the domain (heartbeat_in_domain), the strict formula lies in the range
            assert(follower_commit_ok(s, s_.commit_index, ae_leader_commit, 0int, accepted_after_step_down(s, ae_term)));
            assert(LFollowerHeartbeat(s, s_, c, ae_term, ae_leader_commit, 0int, sent_packets));
        }
        assert(LNextAtomic(s, s_, c));
    }
}

/// LHandleVoteResponseMsg refines to stutter, LStepDown,
/// LReceiveVoteGranted, or LReceiveVoteGranted + LBecomeLeader.
proof fn lemma_handle_vote_response_refines(
    s: LState, s_: LState, c: LConstants,
    term: int, granted: bool, voter: int,
    sent_packets: Seq<LRaftMessage>,
)
requires
    LHandleVoteResponseMsg(s, s_, c, term, granted, voter, sent_packets),
ensures
    refines_atomic(s, s_, c),
{
    let s_mid = step_down_if_needed(s, term);
    let empty = Seq::<LRaftMessage>::empty();

    if term > s.current_term {
        // Step-down occurred: s_mid.role is Follower, not Candidate
        // So the guard !(s_mid.role is Candidate) is true → s_ == s_mid
        assert(LStepDown(s, s_, c, term, empty));
        assert(LNextAtomic(s, s_, c));
    } else {
        // No step-down: s_mid == s
        if !(s_mid.role is Candidate) || term < s_mid.current_term
           || !granted || !c.servers.contains(voter) {
            // Guard failure (including stale term): s_ == s: stutter
            assert(s_ == s);
        } else {
            // Add vote
            let s_voted = LState {
                votes_granted: s_mid.votes_granted.insert(voter),
                ..s_mid
            };
            if election_quorum_after(s_mid, voter) {
                // Quorum reached: ReceiveVoteGranted + BecomeLeader (two steps)
                assert(LReceiveVoteGranted(s, s_voted, c, term, granted, voter, empty));
                assert(LNextAtomic(s, s_voted, c));
                assert(LBecomeLeader(s_voted, s_, c, empty));
                assert(LNextAtomic(s_voted, s_, c));
                assert(LNextAtomic(s, s_voted, c) && LNextAtomic(s_voted, s_, c));
            } else {
                // Below quorum: just ReceiveVoteGranted
                assert(LReceiveVoteGranted(s, s_, c, term, granted, voter, empty));
                assert(LNextAtomic(s, s_, c));
            }
        }
    }
}

/// LHandleAppendResponseMsg refines to stutter, LStepDown,
/// LHandleAppendResponse, or LHandleAppendReject (the strict decrement is a
/// stutter when the follower is untracked, else one atomic backtrack within
/// `reject_backtrack_in_domain`).
proof fn lemma_handle_append_response_refines(
    s: LState, s_: LState, c: LConstants,
    term: int, success: bool, match_index: int, follower_id: int,
    sent_packets: Seq<LRaftMessage>,
)
requires
    LHandleAppendResponseMsg(s, s_, c, term, success, match_index,
                              follower_id, sent_packets),
    success ==> term >= s.current_term,
    !success && 0 <= follower_id <= u64::MAX as int ==>
        reject_backtrack_in_domain(s, follower_id as u64),
ensures
    refines_atomic(s, s_, c),
{
    let s_mid = step_down_if_needed(s, term);

    let empty = Seq::<LRaftMessage>::empty();
    if term > s.current_term {
        // Step-down: s_mid.role is Follower, not Leader → s_ == s_mid
        assert(LStepDown(s, s_, c, term, empty));
        assert(LNextAtomic(s, s_, c));
    } else {
        // No step-down: s_mid == s
        if !(s_mid.role is Leader) || !c.servers.contains(follower_id)
            || follower_id < 0 || follower_id > u64::MAX as int {
            // Guard failure: stutter
            assert(s_ == s);
        } else if success {
            if match_index < 0 || match_index > u64::MAX as int {
                // The composite handler rejects the wire value before casting.
                assert(s_ == s);
            } else {
                let follower = follower_id as u64;
                let new_match_index = match_index as u64;
                if new_match_index as int > s_mid.log.len() {
                    // Out of bounds: stutter
                    assert(s_ == s);
                } else {
                    // Success: direct match
                    assert(LHandleAppendResponse(s, s_, c, term, success, match_index,
                                                  follower_id, follower, new_match_index,
                                                  sent_packets));
                    assert(LNextAtomic(s, s_, c));
                }
            }
        } else {
            // Reject: the strict decrement, if it moves, is one atomic
            // backtrack; otherwise nothing changed.
            let follower = follower_id as u64;
            assert(LHandleAppendRejectStrict(s, s_, c, term, success, match_index,
                                              follower_id, follower, sent_packets));
            if s.next_index.contains_key(follower) && s.next_index[follower] > 0 {
                let nni = u64_dec(s.next_index[follower]);
                assert(s_.next_index =~= s.next_index.insert(follower, nni));
                assert(s_ == (LState { next_index: s.next_index.insert(follower, nni), ..s }));
                assert(LHandleAppendReject(s, s_, c, term, success, match_index,
                                            follower_id, follower, nni, sent_packets));
                assert(LNextAtomic(s, s_, c));
            } else {
                assert(s_.next_index =~= s.next_index);
                assert(s_ == s);
            }
        }
    }
}

/// LTryAdvanceCommitIndex refines to stutter or LAdvanceCommitIndex.
proof fn lemma_try_advance_commit_index_refines(
    s: LState, s_: LState, c: LConstants,
    new_commit_index: int,
    sent_packets: Seq<LRaftMessage>,
)
requires
    LTryAdvanceCommitIndex(s, s_, c, new_commit_index, sent_packets),
ensures
    refines_atomic(s, s_, c),
{
    if !(s.role is Leader) || new_commit_index <= s.commit_index {
        // Guard failure: stutter (s_ == s)
        assert(s_ == s);
    } else {
        // Valid: direct match to LAdvanceCommitIndex
        assert(LAdvanceCommitIndex(s, s_, c, new_commit_index, sent_packets));
        assert(LNextAtomic(s, s_, c));
    }
}

// ---------------------------------------------------------------
// Main refinement theorem
// ---------------------------------------------------------------

/// Every step of the composite LNext refines to stutter or
/// one/two steps of the atomic LNextAtomic.
proof fn lemma_lnext_refines_atomic(s: LState, s_: LState, c: LConstants)
requires
    LNext(s, s_, c),
    forall |msg: LRaftMessage, sent_packets: Seq<LRaftMessage>|
        #[trigger] LHandleMessage(s, s_, c, msg, sent_packets) ==> oracle_domain(s, msg),
    oracle_send_domain(s, s_, c),
    // CommitIndexBounded, an invariant of the atomic spec: the strict accept's
    // commit formula and ae_commit_after agree under it.
    0 <= s.commit_index <= s.log.len(),
ensures
    refines_atomic(s, s_, c),
{
    // LNext is a disjunction; Verus splits on which branch holds.
    // Branches 1-2 (LTimeout, LClientRequest) are LNextAtomic branches.
    // Branch 3 (the strict send) is one general LSendAppendEntries: the
    // entry has the leader's term and the carried commit is the leader's.
    // Branch 4 (LHandleMessage) dispatches to per-handler lemmas.
    // Branch 5 (LTryAdvanceCommitIndex) delegates to its lemma.

    if exists |new_term: int, sent_packets: Seq<LRaftMessage>| LTimeout(s, s_, c, new_term, sent_packets) {
        // Direct match to LNextAtomic
    } else if exists |value: int, sent_packets: Seq<LRaftMessage>|
                  LClientRequest(s, s_, c, value, sent_packets) {
        // Direct match to LNextAtomic
    } else if exists |follower: int, entry_value: int, entry_change: LConfChange, prev_log_index: int,
                      prev_log_term: int, has_entry: bool,
                      sent_packets: Seq<LRaftMessage>|
                  LSendAppendEntriesStrict(s, s_, c, follower, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, sent_packets) {
        let (follower, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, sent_packets) =
            choose |follower: int, entry_value: int, entry_change: LConfChange, prev_log_index: int,
                    prev_log_term: int, has_entry: bool, sent_packets: Seq<LRaftMessage>|
                LSendAppendEntriesStrict(s, s_, c, follower, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, sent_packets);
        assert(LSendAppendEntriesStrict(s, s_, c, follower, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, sent_packets));
        assert(has_entry || prev_log_index > 0 || heartbeat_commit_ok(s, follower, s.commit_index));
        assert(ae_payload_ok(s, s.current_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry));
        assert(s_ == (LState { sent_len: sent_after(s, prev_log_index + ae_entry_count(has_entry)), ..s }));   // [S8]
        assert(LSendAppendEntries(s, s_, c, follower, s.current_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, s.commit_index, 0int, sent_packets));
        assert(LNextAtomic(s, s_, c));
    } else if exists |msg: LRaftMessage, sent_packets: Seq<LRaftMessage>|
                  LHandleMessage(s, s_, c, msg, sent_packets) {
        // LHandleMessage dispatches based on message type
        let pair = choose |msg: LRaftMessage, sent_packets: Seq<LRaftMessage>|
                       LHandleMessage(s, s_, c, msg, sent_packets);
        let msg = pair.0;
        let sent_packets = pair.1;
        match msg {
            LRaftMessage::RequestVote { term, candidate, last_log_index, last_log_term, .. } => {
                lemma_handle_request_vote_refines(
                    s, s_, c, term, candidate, last_log_index, last_log_term, sent_packets);
            }
            LRaftMessage::VoteResponse { term, granted, voter, .. } => {
                lemma_handle_vote_response_refines(
                    s, s_, c, term, granted, voter, sent_packets);
            }
            LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term,
                                          value, entry_change, has_entry, leader_commit, .. } => {
                lemma_handle_append_entries_refines(
                    s, s_, c, term, leader, prev_index, prev_term, entry_term,
                    value, entry_change, has_entry, leader_commit, sent_packets);
            }
            LRaftMessage::AppendResponse { term, success, match_index, follower, .. } => {
                lemma_handle_append_response_refines(
                    s, s_, c, term, success, match_index, follower, sent_packets);
            }
            // the composite layer ignores shared commit positions: a stutter
            LRaftMessage::CommitInfo { .. } => { assert(s_ == s); }
            // [A8] and the read answers
            LRaftMessage::ReadIndexResp { .. } => { assert(s_ == s); }
            // [A10] and snapshots (the composite layer takes none)
            LRaftMessage::Snapshot { .. } => { assert(s_ == s); }
        }
    } else {
        // LTryAdvanceCommitIndex
        let pair = choose |nci: int, sent_packets: Seq<LRaftMessage>|
                       LTryAdvanceCommitIndex(s, s_, c, nci, sent_packets);
        let new_commit_index = pair.0;
        let sent_packets = pair.1;
        lemma_try_advance_commit_index_refines(
            s, s_, c, new_commit_index, sent_packets);
    }
}

} // verus!

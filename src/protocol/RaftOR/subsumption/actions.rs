//! [O9] One lemma per raft-rs action: the lifted step is a RaftOR step with the lifted messages.
//!
//! Each lemma takes a raft-rs step `(s, s_, sent)` of an action and a RaftOR state `S` lifted from `s`, and shows the
//! RaftOR action from `S` to `lift_state(s_, a)` for the history variables `a` the action fixes, sending
//! `lift_msgs(sent)`. Where RaftOR asks for a durable log (`LTimeout`, a commit the leader vouches for in
//! `LAdvanceCommitIndex`), the step is preceded by `LFlush` to the whole log (`flush_post`): raft-rs's log is durable
//! with every change.
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::raft as RA;
use crate::protocol::RaftOR::types as O;
use crate::protocol::RaftOR::raft as OA;
use crate::protocol::RaftOR::subsumption::map::*;
use crate::protocol::RaftOR::subsumption::lifts::*;

verus! {

/// The durable prefix brought to the whole log (`LFlush`), or nothing to flush.
pub open spec fn flush_post(S: O::LState) -> O::LState {
    O::LState { durable_len: S.log.len() as int, ..S }
}

/// `flush_post(S)` is `S` or one `LFlush` step from it.
pub proof fn lemma_flush(S: O::LState, c: R::LConstants)
    requires 0 <= S.durable_len <= S.log.len(),
    ensures flush_post(S) == S || OA::LFlush(S, flush_post(S), lift_c(c), S.log.len() as int, Seq::<O::LRaftMessage>::empty()),
{
}

// ---------------------------------------------------------------
// Elections
// ---------------------------------------------------------------

pub open spec fn aux_timeout(S: O::LState) -> Aux {
    Aux { accepted: 0int, durable_len: S.log.len() as int, sent_len: 0int, conf_committed: S.conf_committed }
}

/// [S2] raft-rs's campaign at `current_term + 1` is RaftOR's at that higher term, after the flush.
pub proof fn lift_timeout(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LTimeout(s, s_, c, sent),
    ensures
        OA::LTimeout(flush_post(S), lift_state(s_, aux_timeout(S)), lift_c(c), s.current_term + 1, lift_msgs(sent)),
        lifted(lift_state(s_, aux_timeout(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_reads_empty();
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
}

pub open spec fn aux_grant_vote(S: O::LState, candidate_term: int) -> Aux {
    Aux { accepted: OA::accepted_after_step_down(S, candidate_term), durable_len: S.durable_len, sent_len: 0int, conf_committed: S.conf_committed }
}

pub proof fn lift_grant_vote(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, ct: int, cllt: int, clli: int, cid: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LGrantVote(s, s_, c, ct, cllt, clli, cid, sent),
    ensures
        OA::LGrantVote(S, lift_state(s_, aux_grant_vote(S, ct)), lift_c(c), ct, cllt, clli, cid, lift_msgs(sent)),
        lifted(lift_state(s_, aux_grant_vote(S, ct)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_reads_empty();
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
}

pub proof fn lift_reject_vote(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, ct: int, cllt: int, clli: int, cid: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LRejectVote(s, s_, c, ct, cllt, clli, cid, sent),
    ensures OA::LRejectVote(S, S, lift_c(c), ct, cllt, clli, cid, lift_msgs(sent)), lifted(S, s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
}

pub proof fn lift_receive_vote_granted(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, vt: int, vg: bool, v: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LReceiveVoteGranted(s, s_, c, vt, vg, v, sent),
    ensures
        OA::LReceiveVoteGranted(S, lift_state(s_, aux_of(S)), lift_c(c), vt, vg, v, lift_msgs(sent)),
        lifted(lift_state(s_, aux_of(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
}

pub open spec fn aux_become_leader(S: O::LState) -> Aux {
    Aux { accepted: S.log.len() as int, durable_len: S.durable_len, sent_len: 0int, conf_committed: S.conf_committed }
}

pub proof fn lift_become_leader(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LBecomeLeader(s, s_, c, sent),
    ensures
        OA::LBecomeLeader(S, lift_state(s_, aux_become_leader(S)), lift_c(c), lift_msgs(sent)),
        lifted(lift_state(s_, aux_become_leader(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_reads_empty();
    lemma_lift_msgs_empty();
    assert(OA::voters_of(S) == RA::voters_of(s));
}

pub open spec fn aux_step_aside(S: O::LState) -> Aux {
    Aux { accepted: 0int, durable_len: S.durable_len, sent_len: 0int, conf_committed: S.conf_committed }
}

/// [O9] A follower's step-aside keeps its accepted prefix (RaftOR widened for it: raft-rs's step is a no-op there).
pub open spec fn aux_step_aside_of(S: O::LState, s: R::LState) -> Aux {
    Aux { accepted: OA::accepted_after_step_aside(S), durable_len: S.durable_len, sent_len: 0int, conf_committed: S.conf_committed }
}

pub proof fn lift_step_aside(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LStepAside(s, s_, c, sent),
    ensures
        OA::LStepAside(S, lift_state(s_, aux_step_aside_of(S, s)), lift_c(c), lift_msgs(sent)),
        lifted(lift_state(s_, aux_step_aside_of(S, s)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_reads_empty();
    lemma_lift_msgs_empty();
}

pub proof fn lift_step_down(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, new_term: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LStepDown(s, s_, c, new_term, sent),
    ensures
        OA::LStepDown(S, lift_state(s_, aux_step_aside(S)), lift_c(c), new_term, lift_msgs(sent)),
        lifted(lift_state(s_, aux_step_aside(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_reads_empty();
    lemma_lift_msgs_empty();
}

pub proof fn lift_share_commit(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, cm: int, ct: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LShareCommit(s, s_, c, cm, ct, sent), s.commit_index <= s.log.len(),   // CommitIndexBounded
    ensures OA::LShareCommit(S, S, lift_c(c), cm, ct, lift_msgs(sent)), lifted(S, s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
    if cm > 0 { assert(S.log[cm - 1] == lift_entry(s.log[cm - 1])); }
}

// ---------------------------------------------------------------
// The leader's log
// ---------------------------------------------------------------

pub open spec fn aux_client_request(S: O::LState) -> Aux {
    Aux { accepted: S.log.len() as int + 1, durable_len: S.durable_len, sent_len: S.sent_len, conf_committed: S.conf_committed }
}

pub proof fn lift_client_request(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, value: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LClientRequest(s, s_, c, value, sent),
    ensures
        OA::LClientRequest(S, lift_state(s_, aux_client_request(S)), lift_c(c), value, lift_msgs(sent)),
        lifted(lift_state(s_, aux_client_request(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
    lemma_lift_log_push(s.log, R::LLogEntry { term: s.current_term, value: value, change: R::LConfChange::NoChange });
}

pub open spec fn aux_sent(S: O::LState, end: int) -> Aux {
    Aux { accepted: S.accepted, durable_len: S.durable_len, sent_len: OA::sent_after(S, end), conf_committed: S.conf_committed }
}

/// [S6', T1] A leader's send: RaftOR asks the leader's commit only of a configuration entry (raft-rs sends it with
/// every entry) and admits any committed position on a heartbeat; the one tightening (a leader never addresses
/// itself) is the hypothesis `follower != c.my_id`, which raft-rs's implementation meets.
pub proof fn lift_send_append_entries(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, follower: int, et: int, ev: int, ec: R::LConfChange, pli: int, plt: int, he: bool, lc: int, rc: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LSendAppendEntries(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, rc, sent), follower != c.my_id,
    ensures
        OA::LSendAppendEntries(S, lift_state(s_, aux_sent(S, pli + OA::ae_entry_count(he))), lift_c(c), follower, et, ev, lift_change(ec), pli, plt, he, lc, rc, lift_msgs(sent)),
        lifted(lift_state(s_, aux_sent(S, pli + OA::ae_entry_count(he))), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
    lemma_read_ctxs_lift(s.pending_reads);
    if pli > 0 { assert(S.log[pli - 1] == lift_entry(s.log[pli - 1])); }
    if he { assert(S.log[pli] == lift_entry(s.log[pli])); }
}

pub proof fn lift_handle_append_response(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, rt: int, rs: bool, rmi: int, rf: int, f: u64, nmi: u64, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LHandleAppendResponse(s, s_, c, rt, rs, rmi, rf, f, nmi, sent),
    ensures
        OA::LHandleAppendResponse(S, lift_state(s_, aux_of(S)), lift_c(c), rt, rs, rmi, rf, f, nmi, lift_msgs(sent)),
        lifted(lift_state(s_, aux_of(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
}

pub proof fn lift_handle_append_reject(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, rt: int, rs: bool, rmi: int, rf: int, f: u64, nni: u64, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LHandleAppendReject(s, s_, c, rt, rs, rmi, rf, f, nni, sent),
    ensures
        OA::LHandleAppendReject(S, lift_state(s_, aux_of(S)), lift_c(c), rt, rs, rmi, rf, f, nni, lift_msgs(sent)),
        lifted(lift_state(s_, aux_of(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
}

pub open spec fn aux_flushed(S: O::LState) -> Aux {
    Aux { accepted: S.accepted, durable_len: S.log.len() as int, sent_len: S.sent_len, conf_committed: S.conf_committed }
}

/// [S8] A commit the leader counts itself in: RaftOR counts the leader only up to its durable prefix, which the flush
/// brings to the whole log, raft-rs's rule.
pub proof fn lift_advance_commit_index(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, nci: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LAdvanceCommitIndex(s, s_, c, nci, sent), 0 <= s.commit_index,
    ensures
        OA::LAdvanceCommitIndex(flush_post(S), lift_state(s_, aux_flushed(S)), lift_c(c), nci, lift_msgs(sent)),
        lifted(lift_state(s_, aux_flushed(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
    let S1 = flush_post(S);
    assert(S.log[nci - 1] == lift_entry(s.log[nci - 1]));
    assert(OA::replicator_set(S1, lift_c(c), nci) =~= RA::replicator_set(s, c, nci));
}

/// [S10] A follower's learned commit: RaftOR lets a leader learn too, under extra guards; raft-rs's non-leader step
/// meets the action as it was.
pub proof fn lift_learn_commit(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, it: int, cm: int, ct: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LLearnCommit(s, s_, c, it, cm, ct, sent), 0 <= s.commit_index,
    ensures
        OA::LLearnCommit(S, lift_state(s_, aux_of(S)), lift_c(c), it, cm, ct, lift_msgs(sent)),
        lifted(lift_state(s_, aux_of(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
    assert(S.log[cm - 1] == lift_entry(s.log[cm - 1]));
}

pub proof fn lift_send_snapshot(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, follower: int, si: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LSendSnapshot(s, s_, c, follower, si, sent), s.commit_index <= s.log.len(),   // CommitIndexBounded
    ensures
        OA::LSendSnapshot(S, lift_state(s_, aux_sent(S, si)), lift_c(c), follower, si, lift_msgs(sent)),
        lifted(lift_state(s_, aux_sent(S, si)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
    lemma_lift_log_take(s.log, si);
    assert(S.log[si - 1] == lift_entry(s.log[si - 1]));
}

} // verus!

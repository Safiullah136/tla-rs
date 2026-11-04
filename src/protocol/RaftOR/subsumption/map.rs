//! [O9] The type lift from the raft-rs spec's types to RaftOR's, the state map and the aux fields.
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::RaftOR::types as O;

verus! {

pub open spec fn lift_role(r: R::LServerRole) -> O::LServerRole {
    match r {
        R::LServerRole::Follower => O::LServerRole::Follower,
        R::LServerRole::Candidate => O::LServerRole::Candidate,
        R::LServerRole::Leader => O::LServerRole::Leader,
    }
}

/// raft-rs's changes are RaftOR's but `SetConfig` (openraft's whole-configuration entry, which raft-rs never writes).
pub open spec fn lift_change(ch: R::LConfChange) -> O::LConfChange {
    match ch {
        R::LConfChange::NoChange => O::LConfChange::NoChange,
        R::LConfChange::AddVoter { node } => O::LConfChange::AddVoter { node },
        R::LConfChange::RemoveVoter { node } => O::LConfChange::RemoveVoter { node },
        R::LConfChange::EnterJoint { adds, removes } => O::LConfChange::EnterJoint { adds, removes },
        R::LConfChange::LeaveJoint => O::LConfChange::LeaveJoint,
    }
}

pub open spec fn lift_entry(e: R::LLogEntry) -> O::LLogEntry {
    O::LLogEntry { term: e.term, value: e.value, change: lift_change(e.change) }
}

pub open spec fn lift_log(l: Seq<R::LLogEntry>) -> Seq<O::LLogEntry> {
    l.map_values(|e: R::LLogEntry| lift_entry(e))
}

pub open spec fn lift_read(r: R::LReadReq) -> O::LReadReq {
    O::LReadReq { ctx: r.ctx, tag: r.tag, read_index: r.read_index, has_origin: r.has_origin, origin: r.origin, acks: r.acks }
}

pub open spec fn lift_reads(rs: Seq<R::LReadReq>) -> Seq<O::LReadReq> {
    rs.map_values(|r: R::LReadReq| lift_read(r))
}

pub open spec fn lift_msg(m: R::LRaftMessage) -> O::LRaftMessage {
    match m {
        R::LRaftMessage::RequestVote { term, candidate, last_log_index, last_log_term } =>
            O::LRaftMessage::RequestVote { term, candidate, last_log_index, last_log_term },
        R::LRaftMessage::VoteResponse { term, granted, voter } => O::LRaftMessage::VoteResponse { term, granted, voter },
        R::LRaftMessage::CommitInfo { term, commit, commit_term } => O::LRaftMessage::CommitInfo { term, commit, commit_term },
        R::LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, read_ctx } =>
            O::LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change: lift_change(entry_change), has_entry, leader_commit, read_ctx },
        R::LRaftMessage::AppendResponse { term, success, match_index, follower, read_ctx } =>
            O::LRaftMessage::AppendResponse { term, success, match_index, follower, read_ctx },
        R::LRaftMessage::ReadIndexResp { term, ctx, index, origin } => O::LRaftMessage::ReadIndexResp { term, ctx, index, origin },
        R::LRaftMessage::Snapshot { term, index, snap_term, prefix } => O::LRaftMessage::Snapshot { term, index, snap_term, prefix: lift_log(prefix) },
    }
}

pub open spec fn lift_msgs(ms: Seq<R::LRaftMessage>) -> Seq<O::LRaftMessage> {
    ms.map_values(|m: R::LRaftMessage| lift_msg(m))
}

pub open spec fn lift_pkt(p: R::LRaftPacket) -> O::LRaftPacket {
    O::LRaftPacket { src: p.src, dst: p.dst, msg: lift_msg(p.msg) }
}

/// The constants: the same cluster, raft-rs's at-commit discipline.
pub open spec fn lift_c(c: R::LConstants) -> O::LConstants {
    O::LConstants { servers: c.servers, init_config: c.init_config, conf_eager: false, my_id: c.my_id }
}

/// RaftOR's four history variables, chosen by the lift.
pub struct Aux {
    pub accepted: int,
    pub durable_len: int,
    pub sent_len: int,
    pub conf_committed: int,
}

pub open spec fn aux_of(S: O::LState) -> Aux {
    Aux { accepted: S.accepted, durable_len: S.durable_len, sent_len: S.sent_len, conf_committed: S.conf_committed }
}

/// The state map: every raft-rs field lifted, the history variables as given.
pub open spec fn lift_state(s: R::LState, a: Aux) -> O::LState {
    O::LState {
        current_term: s.current_term,
        role: lift_role(s.role),
        has_voted: s.has_voted,
        voted_for: s.voted_for,
        log: lift_log(s.log),
        commit_index: s.commit_index,
        votes_granted: s.votes_granted,
        match_index: s.match_index,
        next_index: s.next_index,
        config: s.config,
        outgoing: s.outgoing,
        conf_index: s.conf_index,
        conf_committed: a.conf_committed,
        accepted: a.accepted,
        durable_len: a.durable_len,
        sent_len: a.sent_len,
        pending_reads: lift_reads(s.pending_reads),
        served_ctxs: s.served_ctxs,
    }
}

/// `S` is the lift of `s` (with its own history variables).
pub open spec fn lifted(S: O::LState, s: R::LState) -> bool {
    S == lift_state(s, aux_of(S))
}

// ---------------------------------------------------------------
// Lemmas on the lifts
// ---------------------------------------------------------------

pub proof fn lemma_lift_log_push(l: Seq<R::LLogEntry>, e: R::LLogEntry)
    ensures lift_log(l.push(e)) == lift_log(l).push(lift_entry(e)),
{
    assert(lift_log(l.push(e)) =~= lift_log(l).push(lift_entry(e)));
}

pub proof fn lemma_lift_log_take(l: Seq<R::LLogEntry>, n: int)
    requires 0 <= n <= l.len(),
    ensures lift_log(l.take(n)) == lift_log(l).take(n),
{
    assert(lift_log(l.take(n)) =~= lift_log(l).take(n));
}

pub proof fn lemma_lift_msgs_one(m: R::LRaftMessage)
    ensures lift_msgs(seq![m]) == seq![lift_msg(m)],
{
    assert(lift_msgs(seq![m]) =~= seq![lift_msg(m)]);
}

pub proof fn lemma_lift_msgs_empty()
    ensures lift_msgs(Seq::<R::LRaftMessage>::empty()) == Seq::<O::LRaftMessage>::empty(),
{
    assert(lift_msgs(Seq::<R::LRaftMessage>::empty()) =~= Seq::<O::LRaftMessage>::empty());
}

pub proof fn lemma_lift_reads_push(rs: Seq<R::LReadReq>, r: R::LReadReq)
    ensures lift_reads(rs.push(r)) == lift_reads(rs).push(lift_read(r)),
{
    assert(lift_reads(rs.push(r)) =~= lift_reads(rs).push(lift_read(r)));
}

pub proof fn lemma_lift_reads_empty()
    ensures lift_reads(Seq::<R::LReadReq>::empty()) == Seq::<O::LReadReq>::empty(),
{
    assert(lift_reads(Seq::<R::LReadReq>::empty()) =~= Seq::<O::LReadReq>::empty());
}

pub proof fn lemma_lift_log_empty()
    ensures lift_log(Seq::<R::LLogEntry>::empty()) == Seq::<O::LLogEntry>::empty(),
{
    assert(lift_log(Seq::<R::LLogEntry>::empty()) =~= Seq::<O::LLogEntry>::empty());
}

/// A lifted state's fields read as the raft-rs state's.
pub proof fn lemma_lifted_fields(S: O::LState, s: R::LState)
    requires lifted(S, s),
    ensures
        S.current_term == s.current_term, S.role == lift_role(s.role), S.has_voted == s.has_voted, S.voted_for == s.voted_for,
        S.log == lift_log(s.log), S.log.len() == s.log.len(), S.commit_index == s.commit_index, S.votes_granted == s.votes_granted,
        S.match_index == s.match_index, S.next_index == s.next_index, S.config == s.config, S.outgoing == s.outgoing,
        S.conf_index == s.conf_index, S.pending_reads == lift_reads(s.pending_reads), S.served_ctxs == s.served_ctxs,
        forall|i: int| 0 <= i < s.log.len() ==> #[trigger] S.log[i] == lift_entry(s.log[i]),
        (S.role is Leader) == (s.role is Leader), (S.role is Candidate) == (s.role is Candidate), (S.role is Follower) == (s.role is Follower),
{
}

} // verus!

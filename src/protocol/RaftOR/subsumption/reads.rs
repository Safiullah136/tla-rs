//! [O9] Reads: the request, the acknowledgement, the answer, its receipt.
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::read_index as RR;
use crate::protocol::RaftOR::types as O;
use crate::protocol::RaftOR::read_index as OR;
use crate::protocol::RaftOR::subsumption::map::*;
use crate::protocol::RaftOR::subsumption::lifts::*;

verus! {

/// The pending reads have distinct contexts (raft-rs's `ReadsWellFormed`).
pub open spec fn ctxs_distinct(rs: Seq<R::LReadReq>) -> bool {
    forall|j1: int, j2: int| #![trigger rs[j1], rs[j2]] 0 <= j1 < rs.len() && 0 <= j2 < rs.len() && j1 != j2 ==> rs[j1].ctx != rs[j2].ctx
}

/// [S7] raft-rs's read request takes the commit index, which RaftOR's `read_index_ok` admits (an entry of the
/// current term at or above the commit index).
pub proof fn lift_read_request(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, ctx: int, tag: int, ho: bool, o: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RR::LReadRequest(s, s_, c, ctx, tag, ho, o, sent), s.commit_index <= s.log.len(),   // CommitIndexBounded
    ensures
        OR::LReadRequest(S, lift_state(s_, aux_of(S)), lift_c(c), ctx, tag, s.commit_index, ho, o, lift_msgs(sent)),
        lifted(lift_state(s_, aux_of(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
    lemma_read_ctxs_lift(s.pending_reads);
    assert(S.log[s.commit_index - 1] == lift_entry(s.log[s.commit_index - 1]));
    let req = R::LReadReq { ctx: ctx, tag: tag, read_index: s.commit_index, has_origin: ho, origin: o, acks: Set::<int>::empty().insert(c.my_id) };
    lemma_lift_reads_push(s.pending_reads, req);
}

/// [S7] raft-rs's acknowledgement of one read is RaftOR's of the range `[k, k]`.
pub proof fn lift_read_recv_ack(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, at: int, ctx: int, v: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RR::LReadRecvAck(s, s_, c, at, ctx, v, sent), ctxs_distinct(s.pending_reads),
    ensures
        OR::LReadRecvAck(S, lift_state(s_, aux_of(S)), lift_c(c), at, ctx, v, RR::read_pos(s.pending_reads, ctx), lift_msgs(sent)),
        lifted(lift_state(s_, aux_of(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
    lemma_read_ctxs_lift(s.pending_reads);
    lemma_read_pos_lift(s.pending_reads, ctx);
    lemma_read_acked_lift(s.pending_reads, ctx, v);
}

pub proof fn lift_read_answer(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, ctx: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RR::LReadAnswer(s, s_, c, ctx, sent), ctxs_distinct(s.pending_reads),
    ensures
        OR::LReadAnswer(S, lift_state(s_, aux_of(S)), lift_c(c), ctx, lift_msgs(sent)),
        lifted(lift_state(s_, aux_of(S)), s_),
{
    lemma_lifted_fields(S, s);
    let rs = s.pending_reads;
    lemma_read_ctxs_lift(rs);
    lemma_read_pos_lift(rs, ctx);
    let k = RR::read_pos(rs, ctx);
    // the quorum: the same read, the same acknowledgers
    assert(OR::read_quorum_reached(lift_reads(rs), ctx, S.config, S.outgoing)) by {
        let j = choose|j: int| 0 <= j < rs.len() && (#[trigger] rs[j]).ctx == ctx && crate::protocol::Raft::raft::quorum_ok(rs[j].acks, s.config, s.outgoing);
        assert(lift_reads(rs)[j].ctx == ctx && crate::protocol::RaftOR::raft::quorum_ok(lift_reads(rs)[j].acks, S.config, S.outgoing));
    }
    // the answer: the queue after `k`, the contexts up to `k`, the responses of the reads up to `k`
    lemma_lift_reads_skip(rs, k + 1);
    lemma_lift_reads_take(rs, k + 1);
    lemma_read_ctxs_lift(rs.take(k + 1));
    lemma_read_responses_lift(s.current_term, rs.take(k + 1));
    assert forall|j: int| 0 <= j <= k && (#[trigger] lift_reads(rs)[j]).has_origin implies lift_c(c).servers.contains(lift_reads(rs)[j].origin) by {
        assert(rs[j].has_origin);
    }
}

pub proof fn lift_take_read_answer(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RR::LTakeReadAnswer(s, s_, c, sent),
    ensures OR::LTakeReadAnswer(S, S, lift_c(c), lift_msgs(sent)), lifted(S, s_),
{
    lemma_lift_msgs_empty();
}

} // verus!

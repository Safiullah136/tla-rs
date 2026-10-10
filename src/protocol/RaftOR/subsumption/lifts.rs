//! [O9] The spec's helper functions commute with the type lift (the recursive ones by induction).
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::raft as RA;
use crate::protocol::Raft::read_index as RR;
use crate::protocol::Raft::membership as RM;
use crate::protocol::RaftOR::types as O;
use crate::protocol::RaftOR::raft as OA;
use crate::protocol::RaftOR::read_index as OR;
use crate::protocol::RaftOR::membership as OM;
use crate::protocol::RaftOR::subsumption::map::*;

verus! {

pub proof fn lemma_lift_change_nochange(ch: R::LConfChange)
    ensures (lift_change(ch) is NoChange) == (ch is NoChange),
{
}

/// A lifted change is never openraft's `SetConfig`.
pub proof fn lemma_lift_change_not_set(ch: R::LConfChange)
    ensures !(lift_change(ch) is SetConfig),
{
}

pub proof fn lemma_change_legal_lift(config: Set<int>, outgoing: Set<int>, ch: R::LConfChange)
    ensures OA::change_legal(config, outgoing, lift_change(ch)) == RA::change_legal(config, outgoing, ch),
{
}

pub proof fn lemma_change_applies_lift(config: Set<int>, outgoing: Set<int>, ch: R::LConfChange)
    ensures OA::change_applies(config, outgoing, lift_change(ch)) == RA::change_applies(config, outgoing, ch),
{
    lemma_change_legal_lift(config, outgoing, ch);
}

pub proof fn lemma_config_after_lift(config: Set<int>, outgoing: Set<int>, ch: R::LConfChange)
    ensures
        OA::config_after(config, outgoing, lift_change(ch)) == RA::config_after(config, outgoing, ch),
        OA::outgoing_after(config, outgoing, lift_change(ch)) == RA::outgoing_after(config, outgoing, ch),
{
    lemma_change_applies_lift(config, outgoing, ch);
}

pub proof fn lemma_change_in_universe_lift(c: R::LConstants, ch: R::LConfChange)
    ensures OA::change_in_universe(lift_c(c), lift_change(ch)) == RA::change_in_universe(c, ch),
{
}

pub proof fn lemma_lift_log_drop_last(l: Seq<R::LLogEntry>)
    requires l.len() > 0,
    ensures lift_log(l.drop_last()) == lift_log(l).drop_last(), lift_log(l).last() == lift_entry(l.last()),
{
    assert(lift_log(l.drop_last()) =~= lift_log(l).drop_last());
}

pub proof fn lemma_last_conf_index_lift(l: Seq<R::LLogEntry>)
    ensures OA::last_conf_index(lift_log(l)) == RA::last_conf_index(l),
    decreases l.len(),
{
    if l.len() > 0 {
        lemma_lift_log_drop_last(l);
        lemma_lift_change_nochange(l.last().change);
        lemma_last_conf_index_lift(l.drop_last());
    }
}

pub proof fn lemma_prefix_config_lift(c: R::LConstants, l: Seq<R::LLogEntry>)
    ensures OA::prefix_config(lift_c(c), lift_log(l)) == RA::prefix_config(c, l),
    decreases l.len(),
{
    if l.len() > 0 {
        lemma_lift_log_drop_last(l);
        lemma_lift_change_nochange(l.last().change);
        lemma_prefix_config_lift(c, l.drop_last());
        let prev = RA::prefix_config(c, l.drop_last());
        lemma_config_after_lift(prev.0, prev.1, l.last().change);
    }
}

pub proof fn lemma_lift_reads_drop_last(rs: Seq<R::LReadReq>)
    requires rs.len() > 0,
    ensures lift_reads(rs.drop_last()) == lift_reads(rs).drop_last(), lift_reads(rs).last() == lift_read(rs.last()),
{
    assert(lift_reads(rs.drop_last()) =~= lift_reads(rs).drop_last());
}

pub proof fn lemma_read_ctxs_lift(rs: Seq<R::LReadReq>)
    ensures OR::read_ctxs(lift_reads(rs)) == RR::read_ctxs(rs),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_lift_reads_drop_last(rs);
        lemma_read_ctxs_lift(rs.drop_last());
    }
}

pub proof fn lemma_lift_reads_take(rs: Seq<R::LReadReq>, n: int)
    requires 0 <= n <= rs.len(),
    ensures lift_reads(rs.take(n)) == lift_reads(rs).take(n),
{
    assert(lift_reads(rs.take(n)) =~= lift_reads(rs).take(n));
}

pub proof fn lemma_lift_reads_skip(rs: Seq<R::LReadReq>, n: int)
    requires 0 <= n <= rs.len(),
    ensures lift_reads(rs.skip(n)) == lift_reads(rs).skip(n),
{
    assert(lift_reads(rs.skip(n)) =~= lift_reads(rs).skip(n));
}

pub proof fn lemma_lift_msgs_push(ms: Seq<R::LRaftMessage>, m: R::LRaftMessage)
    ensures lift_msgs(ms.push(m)) == lift_msgs(ms).push(lift_msg(m)),
{
    assert(lift_msgs(ms.push(m)) =~= lift_msgs(ms).push(lift_msg(m)));
}

pub proof fn lemma_read_responses_lift(term: int, rs: Seq<R::LReadReq>)
    ensures OR::read_responses(term, lift_reads(rs)) == lift_msgs(RR::read_responses(term, rs)),
    decreases rs.len(),
{
    if rs.len() == 0 {
        lemma_lift_msgs_empty();
        lemma_lift_reads_empty();
    } else {
        lemma_lift_reads_drop_last(rs);
        lemma_read_responses_lift(term, rs.drop_last());
        let last = rs.last();
        if last.has_origin {
            lemma_lift_msgs_push(RR::read_responses(term, rs.drop_last()), R::LRaftMessage::ReadIndexResp { term: term, ctx: last.ctx, index: last.read_index, origin: last.origin });
        }
    }
}

/// With distinct contexts, the position of a context is the same in the lifted queue (both `choose` the one position).
pub proof fn lemma_read_pos_lift(rs: Seq<R::LReadReq>, ctx: int)
    requires
        RR::read_ctxs(rs).contains(ctx),
        forall|j1: int, j2: int| #![trigger rs[j1], rs[j2]] 0 <= j1 < rs.len() && 0 <= j2 < rs.len() && j1 != j2 ==> rs[j1].ctx != rs[j2].ctx,
    ensures
        OR::read_pos(lift_reads(rs), ctx) == RR::read_pos(rs, ctx),
        0 <= RR::read_pos(rs, ctx) < rs.len(), rs[RR::read_pos(rs, ctx)].ctx == ctx,
        forall|j: int| #![trigger rs[j]] 0 <= j < rs.len() && j != RR::read_pos(rs, ctx) ==> rs[j].ctx != ctx,
{
    RR::lemma_read_pos(rs, ctx);
    let j = RR::read_pos(rs, ctx);
    lemma_read_ctxs_lift(rs);
    let lr = lift_reads(rs);
    assert(lr[j].ctx == ctx);
    assert forall|j2: int| #![trigger lr[j2]] 0 <= j2 < lr.len() && j2 != j implies lr[j2].ctx != ctx by {
        assert(rs[j2].ctx != rs[j].ctx);
    }
    OR::lemma_read_pos_unique(lr, ctx, j);
}

/// Acknowledging the one read with `ctx` is acknowledging the position range `[k, k]` of the lifted queue.
pub proof fn lemma_read_acked_lift(rs: Seq<R::LReadReq>, ctx: int, voter: int)
    requires
        RR::read_ctxs(rs).contains(ctx),
        forall|j1: int, j2: int| #![trigger rs[j1], rs[j2]] 0 <= j1 < rs.len() && 0 <= j2 < rs.len() && j1 != j2 ==> rs[j1].ctx != rs[j2].ctx,
    ensures lift_reads(RR::read_acked(rs, ctx, voter)) == OR::read_acked_range(lift_reads(rs), RR::read_pos(rs, ctx), RR::read_pos(rs, ctx), voter),
{
    lemma_read_pos_lift(rs, ctx);
    let k = RR::read_pos(rs, ctx);
    assert(lift_reads(RR::read_acked(rs, ctx, voter)) =~= OR::read_acked_range(lift_reads(rs), k, k, voter));
}

pub proof fn lemma_conf_entry_at_lift(S: O::LState, s: R::LState, i: int)
    requires lifted(S, s),
    ensures OA::conf_entry_at(S, i) == RA::conf_entry_at(s, i),
{
    lemma_lifted_fields(S, s);
    if 1 <= i <= s.log.len() { lemma_lift_change_nochange(s.log[i - 1].change); }
}

pub proof fn lemma_no_conf_entry_in_lift(S: O::LState, s: R::LState, lo: int, hi: int)
    requires lifted(S, s),
    ensures OM::no_conf_entry_in(S, lo, hi) == RM::no_conf_entry_in(s, lo, hi),
{
    lemma_lifted_fields(S, s);
    assert forall|i: int| #![trigger OA::conf_entry_at(S, i)] #![trigger RA::conf_entry_at(s, i)] true implies OA::conf_entry_at(S, i) == RA::conf_entry_at(s, i) by {
        lemma_conf_entry_at_lift(S, s, i);
    }
}

/// `step_down_if_needed` commutes with the lift (its aux fields aside).
pub proof fn lemma_step_down_lift(S: O::LState, s: R::LState, t: int)
    requires lifted(S, s),
    ensures
        OA::step_down_if_needed(S, t).has_voted == RA::step_down_if_needed(s, t).has_voted,
        OA::step_down_if_needed(S, t).voted_for == RA::step_down_if_needed(s, t).voted_for,
        OA::step_down_if_needed(S, t).votes_granted == RA::step_down_if_needed(s, t).votes_granted,
{
    lemma_lifted_fields(S, s);
}

} // verus!

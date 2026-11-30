//! [A13 F2] The read outputs a node hands its host (port-owned): every
//! `ReadState` is a read the spec completed, witnessed in the node's ghost log.
//! Kept out of `coupling.rs` because a broadcast lemma cannot live in the
//! module that broadcasts it.
//!
//! [A14 T1] An instance of the core's witnessed outputs (`protocol::ghost_log_outputs`):
//! a read's witness is a closed segment that answered it locally (a leader held the
//! read pending, with this read index and no origin, when the segment started, and its
//! context is served when it ends), or a segment whose trigger is the receipt of its
//! answer (`LTakeReadAnswer` or `LLearnCommit` keeps the `Recv` on record). The names
//! below are the port's since A13; each forwards to the core at that witness.
//! [A16] The definitions live in `surface/bindings.rs` (re-exported below); this file keeps
//! the lemmas about them.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, replay, seg_state, seg_trigger, group_trigger, log_grows, dangling_opener, fully_closed, is_opener};
use crate::protocol::ghost_log_outputs as core;
use crate::protocol::ghost_log_outputs::Witness;
use crate::ports::raftrs::read_only::ReadState;
// [A16] The definitions moved to the audit surface; the names stay reachable here.
pub use crate::ports::raftrs::surface::bindings::{ctx_view, read_answer_msg, read_witness, rs_witness, rs_witness_fn, local_read_seg, seg_upto, taken_read_seg, read_out_at, read_out_ok, read_outs_ok_of, openers_at_boundaries, is_read_answer};

verus! {

// ---------------------------------------------------------------
// Lemmas: one call into the core each
// ---------------------------------------------------------------

pub proof fn lemma_boundaries_increasing(l: Seq<GEntry>)
    ensures
        forall|k: int| 0 <= k < crate::protocol::Raft::ghost_log::boundaries(l).len() ==> 0 <= #[trigger] crate::protocol::Raft::ghost_log::boundaries(l)[k] <= l.len(),
        forall|k: int| 0 <= k < crate::protocol::Raft::ghost_log::boundaries(l).len() - 1 ==> #[trigger] crate::protocol::Raft::ghost_log::boundaries(l)[k] < crate::protocol::Raft::ghost_log::boundaries(l)[k + 1],
{ core::lemma_boundaries_increasing::<RaftP>(l); }

pub proof fn lemma_group_trigger_prefix(l: Seq<GEntry>, l2: Seq<GEntry>, upto: int)
    requires log_grows(l, l2), 0 <= upto <= l.len(),
    ensures group_trigger(l2, upto) == group_trigger(l, upto),
{ core::lemma_group_trigger_prefix::<RaftP>(l, l2, upto); }

pub proof fn lemma_boundaries_prefix(l: Seq<GEntry>, l2: Seq<GEntry>)
    requires log_grows(l, l2),
    ensures
        crate::protocol::Raft::ghost_log::boundaries(l2).len() >= crate::protocol::Raft::ghost_log::boundaries(l).len(),
        forall|k: int| 0 <= k < crate::protocol::Raft::ghost_log::boundaries(l).len() ==> #[trigger] crate::protocol::Raft::ghost_log::boundaries(l2)[k] == crate::protocol::Raft::ghost_log::boundaries(l)[k],
{ core::lemma_boundaries_prefix::<RaftP>(l, l2); }

pub proof fn lemma_local_read_seg_grow(l: Seq<GEntry>, l2: Seq<GEntry>, k0: int, ctx: int, index: int)
    requires local_read_seg(l, k0, ctx, index), log_grows(l, l2),
    ensures local_read_seg(l2, k0, ctx, index),
{ core::lemma_seg_states_grow::<RaftP>(l, l2, k0, read_witness(ctx, index)); }

pub proof fn lemma_taken_read_seg_push(l: Seq<GEntry>, e: GEntry, k0: int, ctx: int, index: int)
    requires taken_read_seg(l, k0, ctx, index), is_opener(e) ==> fully_closed(l),
    ensures taken_read_seg(l.push(e), k0, ctx, index),
{ core::lemma_seg_trigger_push::<RaftP>(l, e, k0, read_witness(ctx, index)); }

/// A push keeps every witness (the automatic form: every ghost helper). An opener
/// is pushed only onto a closed log (`open_tick` / `open_recv`; W1).
pub broadcast proof fn lemma_read_outs_push_auto(rs: Seq<ReadState>, l: Seq<GEntry>, e: GEntry)
    requires read_outs_ok_of(rs, l), is_opener(e) ==> fully_closed(l),
    ensures #[trigger] read_outs_ok_of(rs, l.push(e)),
{ core::lemma_outs_push_auto::<RaftP, ReadState>(rs, l, e, rs_witness_fn()); }

/// Growth of the log keeps every witness, when the grown log's openers sit at
/// boundaries (what `wf` gives: the rewrites that grow the log by several entries).
pub proof fn lemma_read_outs_grow(rs: Seq<ReadState>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires read_outs_ok_of(rs, l), log_grows(l, l2), openers_at_boundaries(l2),
    ensures read_outs_ok_of(rs, l2),
{ core::lemma_outs_grow::<RaftP, ReadState>(rs, l, l2, rs_witness_fn()); }

/// No outputs: nothing to witness.
pub proof fn lemma_read_outs_empty(l: Seq<GEntry>)
    ensures read_outs_ok_of(Seq::<ReadState>::empty(), l),
{ core::lemma_outs_empty::<RaftP, ReadState>(l, rs_witness_fn()); }

/// One more output, witnessed.
pub proof fn lemma_read_outs_push_out(rs: Seq<ReadState>, l: Seq<GEntry>, r: ReadState)
    requires read_outs_ok_of(rs, l), read_out_ok(l, r),
    ensures read_outs_ok_of(rs.push(r), l),
{ core::lemma_outs_push_out::<RaftP, ReadState>(rs, l, r, rs_witness_fn()); }

pub proof fn lemma_group_trigger_at(l: Seq<GEntry>, upto: int)
    requires 0 <= upto <= l.len(),
    ensures group_trigger(l, upto) is Some ==> exists|q: int| 0 <= q < upto && #[trigger] l[q] == group_trigger(l, upto).unwrap(),
{ core::lemma_group_trigger_at::<RaftP>(l, upto); }

pub proof fn lemma_group_trigger_back(l: Seq<GEntry>, upto: int, lo: int)
    requires 0 <= lo <= upto <= l.len(), forall|k: int| lo <= k < upto ==> !is_opener(#[trigger] l[k]),
    ensures group_trigger(l, upto) == group_trigger(l, lo),
{ core::lemma_group_trigger_back::<RaftP>(l, upto, lo); }

/// The segment just closed answered the local read: the log ends with a `Close`, the
/// segment's start state (the last boundary before it) is a leader holding the read,
/// and the log's replay serves the context.
pub proof fn lemma_local_out_closed(l: Seq<GEntry>, r: ReadState, j: int)
    requires
        l.len() > 0, crate::protocol::Raft::ghost_log::is_close(l.last()),
        ({
            let pre = seg_state(l.drop_last());
            &&& pre.role is Leader
            &&& 0 <= j < pre.pending_reads.len()
            &&& pre.pending_reads[j].tag == ctx_view(r.request_ctx@)   // [fix F9]
            &&& pre.pending_reads[j].read_index == r.index as int
            &&& !pre.pending_reads[j].has_origin
            &&& replay(l).served_ctxs.contains(pre.pending_reads[j].ctx)
        }),
    ensures read_out_ok(l, r),
{
    let w = rs_witness(r);
    let pre = seg_state(l.drop_last());
    assert((w.states)(pre, replay(l)));
    core::lemma_states_out_closed::<RaftP>(l, w);
}

/// A read answer that is the log's trigger witnesses its output: in the open
/// segment when there is one, else (the log closed) in the last closed segment.
pub proof fn lemma_taken_out(l: Seq<GEntry>, r: ReadState, src: int, term: int, origin: int)
    requires seg_trigger(l) == Some(GEntry::Recv(src, LRaftMessage::ReadIndexResp {
        term, ctx: ctx_view(r.request_ctx@), index: r.index as int, origin })),
    ensures read_out_ok(l, r),
{
    let w = rs_witness(r);
    assert((w.trigger)(seg_trigger(l).unwrap()));
    core::lemma_trigger_out_now::<RaftP>(l, w);
}

/// Dropping a trailing opener that is no read answer keeps every witness: a closed
/// segment's is a prefix fact, and the open segment's trigger would be that opener.
pub proof fn lemma_read_outs_drop_opener(rs: Seq<ReadState>, l0: Seq<GEntry>, l: Seq<GEntry>)
    requires read_outs_ok_of(rs, l), dangling_opener(l, l0), fully_closed(l0), !is_read_answer(l.last()),
    ensures read_outs_ok_of(rs, l0),
{
    let f = rs_witness_fn();
    assert forall|k: int| 0 <= k < rs.len() implies !(f(#[trigger] rs[k]).trigger)(l.last()) by {
        assert(f(rs[k]) == rs_witness(rs[k]));
    }
    core::lemma_outs_drop_opener::<RaftP, ReadState>(rs, l0, l, f);
}

/// Outputs appended to witnessed ones, each witnessed: all witnessed.
pub proof fn lemma_read_outs_extend(rs0: Seq<ReadState>, rs: Seq<ReadState>, l: Seq<GEntry>)
    requires
        read_outs_ok_of(rs0, l),
        rs.len() >= rs0.len(), rs.take(rs0.len() as int) == rs0,
        forall|t: int| rs0.len() <= t < rs.len() ==> read_out_ok(l, #[trigger] rs[t]),
    ensures read_outs_ok_of(rs, l),
{
    let f = rs_witness_fn();
    assert forall|t: int| rs0.len() <= t < rs.len() implies core::out_ok::<RaftP>(l, f(#[trigger] rs[t])) by {
        assert(read_out_ok(l, rs[t]));
    }
    core::lemma_outs_extend::<RaftP, ReadState>(rs0, rs, l, f);
}

// ---------------------------------------------------------------
// [A19] IOMatch's send half (`surface/bindings.rs`, `sent_ok`)
// ---------------------------------------------------------------

/// [A19] What the node has handed out stays recorded while its log grows (the automatic form: every step of
/// `RawNode` keeps `sent_ok` through the growth its contract states, with no word in its body).
pub broadcast proof fn lemma_sent_ok_grow_auto(sent: Seq<crate::ports::raftrs::eraftpb::Message>, voters: Set<u64>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires crate::ports::raftrs::surface::bindings::sent_ok(sent, voters, l), log_grows(l, l2),
    ensures #![trigger crate::ports::raftrs::surface::bindings::sent_ok(sent, voters, l), log_grows(l, l2)]
        crate::ports::raftrs::surface::bindings::sent_ok(sent, voters, l2),
{
    assert forall|j: int| 0 <= j < sent.len() && crate::ports::raftrs::surface::scope_gen::modeled_msg_type((#[trigger] sent[j]).msg_type) implies
        crate::ports::raftrs::surface::bindings::comps_recorded_in(l2, voters, sent[j], crate::ports::raftrs::surface::views::msg_view_count(sent[j])) by {
        crate::ports::raftrs::coupling::lemma_comps_recorded_prefix(l, l2, voters, sent[j], crate::ports::raftrs::surface::views::msg_view_count(sent[j]));
    }
}

// ---------------------------------------------------------------
// [A19] IOMatch's receive half (`surface/bindings.rs`: `recvs_of`, `no_recvs`, `recvd_ok`)
// ---------------------------------------------------------------

/// [A19] Calls handed no message compose.
pub broadcast proof fn lemma_no_recvs_trans(a: Seq<GEntry>, b: Seq<GEntry>, c: Seq<GEntry>)
    requires
        crate::ports::raftrs::surface::bindings::no_recvs(a, b), crate::ports::raftrs::surface::bindings::no_recvs(b, c),
        log_grows(a, b), log_grows(b, c),
    ensures #![trigger crate::ports::raftrs::surface::bindings::no_recvs(a, b), crate::ports::raftrs::surface::bindings::no_recvs(b, c)]
        crate::ports::raftrs::surface::bindings::no_recvs(a, c),
{
    reveal(crate::ports::raftrs::surface::bindings::recvs_of); reveal(crate::ports::raftrs::surface::bindings::no_recvs);
    assert forall|k: int| a.len() <= k < c.len() implies !((#[trigger] c[k]) is Recv) by {
        if k < b.len() { crate::protocol::Raft::ghost_log::lemma_log_grows_keeps(b, c, k); }
    }
}

/// [A19] Calls handed the same message compose; so do they with calls handed none, on either side.
pub broadcast proof fn lemma_recvs_of_trans(u: Set<u64>, a: Seq<GEntry>, b: Seq<GEntry>, c: Seq<GEntry>, m: crate::ports::raftrs::eraftpb::Message)
    requires
        crate::ports::raftrs::surface::bindings::recvs_of(u, a, b, m), crate::ports::raftrs::surface::bindings::recvs_of(u, b, c, m),
        log_grows(a, b), log_grows(b, c),
    ensures #![trigger crate::ports::raftrs::surface::bindings::recvs_of(u, a, b, m), crate::ports::raftrs::surface::bindings::recvs_of(u, b, c, m)]
        crate::ports::raftrs::surface::bindings::recvs_of(u, a, c, m),
{
    reveal(crate::ports::raftrs::surface::bindings::recvs_of); reveal(crate::ports::raftrs::surface::bindings::no_recvs);
    assert forall|k: int| a.len() <= k < c.len() && (#[trigger] c[k]) is Recv implies
        crate::ports::raftrs::surface::bindings::recv_modeled(m) && crate::ports::raftrs::surface::bindings::recv_reads(u, c[k], m) by {
        if k < b.len() { crate::protocol::Raft::ghost_log::lemma_log_grows_keeps(b, c, k); }
    }
}

pub broadcast proof fn lemma_recvs_of_after_none(u: Set<u64>, a: Seq<GEntry>, b: Seq<GEntry>, c: Seq<GEntry>, m: crate::ports::raftrs::eraftpb::Message)
    requires
        crate::ports::raftrs::surface::bindings::no_recvs(a, b), crate::ports::raftrs::surface::bindings::recvs_of(u, b, c, m),
        log_grows(a, b), log_grows(b, c),
    ensures #![trigger crate::ports::raftrs::surface::bindings::no_recvs(a, b), crate::ports::raftrs::surface::bindings::recvs_of(u, b, c, m)]
        crate::ports::raftrs::surface::bindings::recvs_of(u, a, c, m),
{
    reveal(crate::ports::raftrs::surface::bindings::recvs_of); reveal(crate::ports::raftrs::surface::bindings::no_recvs);
    assert forall|k: int| a.len() <= k < c.len() && (#[trigger] c[k]) is Recv implies
        crate::ports::raftrs::surface::bindings::recv_modeled(m) && crate::ports::raftrs::surface::bindings::recv_reads(u, c[k], m) by {
        if k < b.len() { crate::protocol::Raft::ghost_log::lemma_log_grows_keeps(b, c, k); }
    }
}

pub broadcast proof fn lemma_recvs_of_then_none(u: Set<u64>, a: Seq<GEntry>, b: Seq<GEntry>, c: Seq<GEntry>, m: crate::ports::raftrs::eraftpb::Message)
    requires
        crate::ports::raftrs::surface::bindings::recvs_of(u, a, b, m), crate::ports::raftrs::surface::bindings::no_recvs(b, c),
        log_grows(a, b), log_grows(b, c),
    ensures #![trigger crate::ports::raftrs::surface::bindings::recvs_of(u, a, b, m), crate::ports::raftrs::surface::bindings::no_recvs(b, c)]
        crate::ports::raftrs::surface::bindings::recvs_of(u, a, c, m),
{
    reveal(crate::ports::raftrs::surface::bindings::recvs_of); reveal(crate::ports::raftrs::surface::bindings::no_recvs);
    assert forall|k: int| a.len() <= k < c.len() && (#[trigger] c[k]) is Recv implies
        crate::ports::raftrs::surface::bindings::recv_modeled(m) && crate::ports::raftrs::surface::bindings::recv_reads(u, c[k], m) by {
        if k < b.len() { crate::protocol::Raft::ghost_log::lemma_log_grows_keeps(b, c, k); }
    }
}

/// [A19] A message the spec does not see as a wire message is recorded nowhere: a call handed a local message adds
/// no `Recv`.
pub broadcast proof fn lemma_recvs_of_local(u: Set<u64>, a: Seq<GEntry>, b: Seq<GEntry>, m: crate::ports::raftrs::eraftpb::Message)
    requires crate::ports::raftrs::surface::bindings::recvs_of(u, a, b, m), !crate::ports::raftrs::surface::bindings::recv_modeled(m),
    ensures #![trigger crate::ports::raftrs::surface::bindings::recvs_of(u, a, b, m)] crate::ports::raftrs::surface::bindings::no_recvs(a, b),
{
    reveal(crate::ports::raftrs::surface::bindings::recvs_of); reveal(crate::ports::raftrs::surface::bindings::no_recvs);
    assert forall|k: int| a.len() <= k < b.len() implies !((#[trigger] b[k]) is Recv) by {
        if b[k] is Recv { assert(crate::ports::raftrs::surface::bindings::recv_modeled(m)); }
    }
}

/// [A19] A call that changes nothing adds no receipt (the automatic forms).
pub broadcast proof fn lemma_no_recvs_refl(a: Seq<GEntry>)
    ensures #[trigger] crate::ports::raftrs::surface::bindings::no_recvs(a, a),
{
    reveal(crate::ports::raftrs::surface::bindings::no_recvs);
}

pub broadcast proof fn lemma_recvs_of_refl(u: Set<u64>, a: Seq<GEntry>, m: crate::ports::raftrs::eraftpb::Message)
    ensures #[trigger] crate::ports::raftrs::surface::bindings::recvs_of(u, a, a, m),
{
    reveal(crate::ports::raftrs::surface::bindings::recvs_of);
}

/// [A19] A call that adds no receipt reads any message it is handed (the automatic form, from the goal).
pub broadcast proof fn lemma_recvs_of_none(u: Set<u64>, a: Seq<GEntry>, b: Seq<GEntry>, m: crate::ports::raftrs::eraftpb::Message)
    requires crate::ports::raftrs::surface::bindings::no_recvs(a, b),
    ensures #[trigger] crate::ports::raftrs::surface::bindings::recvs_of(u, a, b, m),
{
    reveal(crate::ports::raftrs::surface::bindings::recvs_of); reveal(crate::ports::raftrs::surface::bindings::no_recvs);
}

/// [A19] Pushing a record that is not a receipt adds none (for the ghost operations that write the log, `coupling.rs`).
pub broadcast proof fn lemma_no_recvs_push(a: Seq<GEntry>, l: Seq<GEntry>, e: GEntry)
    requires crate::ports::raftrs::surface::bindings::no_recvs(a, l), log_grows(a, l), !(e is Recv),
    ensures #[trigger] crate::ports::raftrs::surface::bindings::no_recvs(a, l.push(e)),
{
    reveal(crate::ports::raftrs::surface::bindings::no_recvs);
    assert forall|k: int| a.len() <= k < l.push(e).len() implies !((#[trigger] l.push(e)[k]) is Recv) by {
        if k < l.len() { assert(l.push(e)[k] == l[k]); }
    }
}

pub broadcast group group_recvs_push {
    lemma_no_recvs_push,
}

/// [A19] The rules a step's receive clause is proved with.
pub broadcast group group_recvs {
    lemma_recvs_of_none,
    lemma_no_recvs_refl,
    lemma_recvs_of_refl,
    lemma_recvs_of_local,
    lemma_no_recvs_trans,
    lemma_recvs_of_trans,
    lemma_recvs_of_after_none,
    lemma_recvs_of_then_none,
}

/// [A19] A step handed no message keeps IOMatch's receive half (the automatic form).
pub broadcast proof fn lemma_recvd_ok_grow(recvd: Seq<crate::ports::raftrs::eraftpb::Message>, base: nat, u: Set<u64>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires
        crate::ports::raftrs::surface::bindings::recvd_ok(recvd, base, u, l),
        log_grows(l, l2), crate::ports::raftrs::surface::bindings::no_recvs(l, l2),
    ensures #![trigger crate::ports::raftrs::surface::bindings::recvd_ok(recvd, base, u, l), crate::ports::raftrs::surface::bindings::no_recvs(l, l2)]
        crate::ports::raftrs::surface::bindings::recvd_ok(recvd, base, u, l2),
{
    reveal(crate::ports::raftrs::surface::bindings::recvs_of); reveal(crate::ports::raftrs::surface::bindings::no_recvs);
    assert forall|k: int| base <= k < l2.len() && (#[trigger] l2[k]) is Recv implies
        exists|j: int| 0 <= j < recvd.len() && crate::ports::raftrs::surface::bindings::recv_modeled(recvd[j]) && #[trigger] crate::ports::raftrs::surface::bindings::recv_reads(u, l2[k], recvd[j]) by {
        if k < l.len() { crate::protocol::Raft::ghost_log::lemma_log_grows_keeps(l, l2, k); }
    }
}

/// [A19] `step(m)` keeps it with `m` added to the record (the automatic form).
pub broadcast proof fn lemma_recvd_ok_step(recvd: Seq<crate::ports::raftrs::eraftpb::Message>, base: nat, u: Set<u64>, l: Seq<GEntry>, l2: Seq<GEntry>, m: crate::ports::raftrs::eraftpb::Message)
    requires
        crate::ports::raftrs::surface::bindings::recvd_ok(recvd, base, u, l),
        log_grows(l, l2), crate::ports::raftrs::surface::bindings::recvs_of(u, l, l2, m),
    ensures #![trigger crate::ports::raftrs::surface::bindings::recvd_ok(recvd, base, u, l), crate::ports::raftrs::surface::bindings::recvs_of(u, l, l2, m)]
        crate::ports::raftrs::surface::bindings::recvd_ok(recvd.push(m), base, u, l2),
{
    reveal(crate::ports::raftrs::surface::bindings::recvs_of); reveal(crate::ports::raftrs::surface::bindings::no_recvs);
    let r2 = recvd.push(m);
    assert forall|k: int| base <= k < l2.len() && (#[trigger] l2[k]) is Recv implies
        exists|j: int| 0 <= j < r2.len() && crate::ports::raftrs::surface::bindings::recv_modeled(r2[j]) && #[trigger] crate::ports::raftrs::surface::bindings::recv_reads(u, l2[k], r2[j]) by {
        if k < l.len() {
            crate::protocol::Raft::ghost_log::lemma_log_grows_keeps(l, l2, k);
            let j = choose|j: int| 0 <= j < recvd.len() && crate::ports::raftrs::surface::bindings::recv_modeled(recvd[j]) && #[trigger] crate::ports::raftrs::surface::bindings::recv_reads(u, l[k], recvd[j]);
            assert(r2[j] == recvd[j]);
        } else {
            assert(r2[recvd.len() as int] == m);
        }
    }
}

/// [A19] A message handed to `step` and recorded nowhere (refused, or a local one) leaves the receive half true.
pub broadcast proof fn lemma_recvd_ok_more(recvd: Seq<crate::ports::raftrs::eraftpb::Message>, base: nat, u: Set<u64>, l: Seq<GEntry>, m: crate::ports::raftrs::eraftpb::Message)
    requires crate::ports::raftrs::surface::bindings::recvd_ok(recvd, base, u, l),
    ensures #[trigger] crate::ports::raftrs::surface::bindings::recvd_ok(recvd.push(m), base, u, l),
{
    let r2 = recvd.push(m);
    assert forall|k: int| base <= k < l.len() && (#[trigger] l[k]) is Recv implies
        exists|j: int| 0 <= j < r2.len() && crate::ports::raftrs::surface::bindings::recv_modeled(r2[j]) && #[trigger] crate::ports::raftrs::surface::bindings::recv_reads(u, l[k], r2[j]) by {
        let j = choose|j: int| 0 <= j < recvd.len() && crate::ports::raftrs::surface::bindings::recv_modeled(recvd[j]) && #[trigger] crate::ports::raftrs::surface::bindings::recv_reads(u, l[k], recvd[j]);
        assert(r2[j] == recvd[j]);
    }
}


// ---------------------------------------------------------------
// [A26-1] The application channel (`surface/bindings.rs`: `delivered_ok`)
// ---------------------------------------------------------------

/// [A26-1] The log's growth keeps a delivery's mark where it was, with the same replay before it.
pub proof fn lemma_delivery_recorded_grow(u: Set<u64>, x: crate::ports::raftrs::surface::bindings::Delivery, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires crate::ports::raftrs::surface::bindings::delivery_recorded(u, x, l), log_grows(l, l2),
    ensures crate::ports::raftrs::surface::bindings::delivery_recorded(u, x, l2),
{
    let p = choose|p: int| #[trigger] crate::ports::raftrs::surface::bindings::delivery_at(u, x, l, p);
    crate::protocol::Raft::ghost_log::lemma_log_grows_keeps(l, l2, p);
    assert(l2.take(p) =~= l.take(p));
    assert(crate::ports::raftrs::surface::bindings::delivery_at(u, x, l2, p));
}

pub broadcast proof fn lemma_delivered_ok_grow(d: Seq<crate::ports::raftrs::surface::bindings::Delivery>, base: int, cursor: int, u: Set<u64>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires crate::ports::raftrs::surface::bindings::delivered_ok(d, base, cursor, u, l), log_grows(l, l2),
    ensures #![trigger crate::ports::raftrs::surface::bindings::delivered_ok(d, base, cursor, u, l), log_grows(l, l2)]
        crate::ports::raftrs::surface::bindings::delivered_ok(d, base, cursor, u, l2),
{
    reveal(crate::ports::raftrs::surface::bindings::delivered_ok);
    assert forall|k: int| 0 <= k < d.len() implies crate::ports::raftrs::surface::bindings::delivery_recorded(u, #[trigger] d[k], l2) by {
        lemma_delivery_recorded_grow(u, d[k], l, l2);
    }
}

/// [A26-1] A fresh node has delivered nothing: its cursor is its base.
pub proof fn lemma_delivered_ok_fresh(base: int, u: Set<u64>, l: Seq<GEntry>)
    ensures crate::ports::raftrs::surface::bindings::delivered_ok(Seq::<crate::ports::raftrs::surface::bindings::Delivery>::empty(), base, base, u, l),
{
    reveal(crate::ports::raftrs::surface::bindings::delivered_ok);
}

/// [A26-1] What the invariant says of one delivery: it is recorded in the log, and a batch's entries follow one another.
pub proof fn lemma_delivered_member(d: Seq<crate::ports::raftrs::surface::bindings::Delivery>, base: int, cursor: int, u: Set<u64>, l: Seq<GEntry>, k: int)
    requires crate::ports::raftrs::surface::bindings::delivered_ok(d, base, cursor, u, l), 0 <= k < d.len(),
    ensures
        crate::ports::raftrs::surface::bindings::delivery_recorded(u, d[k], l),
        d[k] is Entries ==> forall|t: int| 0 <= t < d[k]->Entries_0.len() ==> #[trigger] d[k]->Entries_0[t].index as int == d[k]->Entries_0[0].index + t,
{
    reveal(crate::ports::raftrs::surface::bindings::delivered_ok);
    assert(crate::ports::raftrs::surface::bindings::delivery_follows(d[k], if k == 0 { base } else { crate::ports::raftrs::surface::bindings::delivery_to(d[k - 1]) }));
}

/// [A26-1] The cursor is where the deliveries left it.
pub proof fn lemma_delivered_cursor(d: Seq<crate::ports::raftrs::surface::bindings::Delivery>, base: int, cursor: int, u: Set<u64>, l: Seq<GEntry>)
    requires crate::ports::raftrs::surface::bindings::delivered_ok(d, base, cursor, u, l),
    ensures cursor == (if d.len() == 0 { base } else { crate::ports::raftrs::surface::bindings::delivery_to(d.last()) }),
{
    reveal(crate::ports::raftrs::surface::bindings::delivered_ok);
}

/// [A26-1] A delivery recorded with its mark just pushed: the record and the log grow together.
pub proof fn lemma_delivered_ok_push(d: Seq<crate::ports::raftrs::surface::bindings::Delivery>, base: int, prev: int, u: Set<u64>, l: Seq<GEntry>, x: crate::ports::raftrs::surface::bindings::Delivery)
    requires
        crate::ports::raftrs::surface::bindings::delivered_ok(d, base, prev, u, l),
        crate::ports::raftrs::surface::bindings::delivery_follows(x, prev),
        crate::ports::raftrs::surface::bindings::delivery_reads(u, x, replay(l)),
        fully_closed(l),
    ensures
        crate::ports::raftrs::surface::bindings::delivered_ok(d.push(x), base, crate::ports::raftrs::surface::bindings::delivery_to(x), u, l.push(crate::ports::raftrs::surface::bindings::deliver_mark_of(crate::ports::raftrs::surface::bindings::delivery_to(x) as u64))),
{
    reveal(crate::ports::raftrs::surface::bindings::delivered_ok);
    let e = crate::ports::raftrs::surface::bindings::deliver_mark_of(crate::ports::raftrs::surface::bindings::delivery_to(x) as u64);
    let l2 = l.push(e);
    let d2 = d.push(x);
    crate::protocol::Raft::ghost_log::lemma_log_grows_push(l, e);
    assert(l2.take(l.len() as int) =~= l);
    assert(crate::ports::raftrs::surface::bindings::delivery_at(u, x, l2, l.len() as int));
    assert forall|k: int| 0 <= k < d2.len() implies crate::ports::raftrs::surface::bindings::delivery_recorded(u, #[trigger] d2[k], l2) by {
        if k < d.len() { lemma_delivery_recorded_grow(u, d[k], l, l2); }
    }
    assert forall|k: int| 0 <= k < d2.len() implies crate::ports::raftrs::surface::bindings::delivery_follows(#[trigger] d2[k],
        if k == 0 { base } else { crate::ports::raftrs::surface::bindings::delivery_to(d2[k - 1]) }) by {
        if k < d.len() { assert(d2[k] == d[k]); if k > 0 { assert(d2[k - 1] == d[k - 1]); } }
        else if k > 0 { assert(d2[k - 1] == d.last()); }
    }
    assert(d2.last() == x);
}


// ---------------------------------------------------------------
// [A26-3] The persistence channel (`surface/bindings.rs`: `stored_ok`)
// ---------------------------------------------------------------

pub proof fn lemma_persist_recorded_grow(u: Set<u64>, x: crate::ports::raftrs::surface::bindings::Persist, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires crate::ports::raftrs::surface::bindings::persist_recorded(u, x, l), log_grows(l, l2),
    ensures crate::ports::raftrs::surface::bindings::persist_recorded(u, x, l2),
{
    let p = choose|p: int| #[trigger] crate::ports::raftrs::surface::bindings::persist_at(u, x, l, p);
    crate::protocol::Raft::ghost_log::lemma_log_grows_keeps(l, l2, p);
    assert(l2.take(p) =~= l.take(p));
    assert(crate::ports::raftrs::surface::bindings::persist_at(u, x, l2, p));
}

/// [A26-3] The log's growth keeps every `Ready` mark where it was, with the same replay before it.
pub broadcast proof fn lemma_stored_ok_grow(d: Seq<crate::ports::raftrs::surface::bindings::Persist>, u: Set<u64>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires crate::ports::raftrs::surface::bindings::stored_ok(d, u, l), log_grows(l, l2),
    ensures #![trigger crate::ports::raftrs::surface::bindings::stored_ok(d, u, l), log_grows(l, l2)] crate::ports::raftrs::surface::bindings::stored_ok(d, u, l2),
{
    reveal(crate::ports::raftrs::surface::bindings::stored_ok);
    assert forall|k: int| 0 <= k < d.len() implies crate::ports::raftrs::surface::bindings::persist_recorded(u, #[trigger] d[k], l2) by {
        lemma_persist_recorded_grow(u, d[k], l, l2);
    }
}

/// [A26-3] A fresh node has handed nothing out to persist.
pub proof fn lemma_stored_ok_fresh(u: Set<u64>, l: Seq<GEntry>)
    ensures crate::ports::raftrs::surface::bindings::stored_ok(Seq::<crate::ports::raftrs::surface::bindings::Persist>::empty(), u, l),
{
    reveal(crate::ports::raftrs::surface::bindings::stored_ok);
}

/// [A26-3] What crosses at a `Ready` mark joins the record.
pub proof fn lemma_stored_ok_cross(d: Seq<crate::ports::raftrs::surface::bindings::Persist>, u: Set<u64>, l: Seq<GEntry>, x: crate::ports::raftrs::surface::bindings::Persist, p: int)
    requires crate::ports::raftrs::surface::bindings::stored_ok(d, u, l), crate::ports::raftrs::surface::bindings::persist_at(u, x, l, p),
    ensures crate::ports::raftrs::surface::bindings::stored_ok(d.push(x), u, l),
{
    reveal(crate::ports::raftrs::surface::bindings::stored_ok);
    let d2 = d.push(x);
    assert forall|k: int| 0 <= k < d2.len() implies crate::ports::raftrs::surface::bindings::persist_recorded(u, #[trigger] d2[k], l) by {
        if k < d.len() { assert(d2[k] == d[k]); }
    }
}

/// [A26-3] What the invariant says of one element.
pub proof fn lemma_stored_member(d: Seq<crate::ports::raftrs::surface::bindings::Persist>, u: Set<u64>, l: Seq<GEntry>, k: int)
    requires crate::ports::raftrs::surface::bindings::stored_ok(d, u, l), 0 <= k < d.len(),
    ensures crate::ports::raftrs::surface::bindings::persist_recorded(u, d[k], l),
{
    reveal(crate::ports::raftrs::surface::bindings::stored_ok);
}

// ---------------------------------------------------------------
// [A26-3b] The host's reports (`surface/bindings.rs`: `reported_ok`)
// ---------------------------------------------------------------

/// [A26-3b] The log's growth keeps every `Persisted` mark where it was.
pub broadcast proof fn lemma_reported_ok_grow(d: Seq<u64>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires crate::ports::raftrs::surface::bindings::reported_ok(d, l), log_grows(l, l2),
    ensures #![trigger crate::ports::raftrs::surface::bindings::reported_ok(d, l), log_grows(l, l2)] crate::ports::raftrs::surface::bindings::reported_ok(d, l2),
{
    reveal(crate::ports::raftrs::surface::bindings::reported_ok);
    assert forall|k: int| #![trigger d[k]] 0 <= k < d.len() implies crate::ports::raftrs::surface::bindings::report_recorded(d[k], l2) by {
        let p = choose|p: int| #[trigger] crate::ports::raftrs::surface::bindings::report_at(d[k], l, p);
        crate::protocol::Raft::ghost_log::lemma_log_grows_keeps(l, l2, p);
        assert(crate::ports::raftrs::surface::bindings::report_at(d[k], l2, p));
    }
}

/// [A26-3b] A fresh node has been reported nothing.
pub proof fn lemma_reported_ok_fresh(l: Seq<GEntry>)
    ensures crate::ports::raftrs::surface::bindings::reported_ok(Seq::<u64>::empty(), l),
{
    reveal(crate::ports::raftrs::surface::bindings::reported_ok);
}

/// [A26-3b] A report crosses at its `Persisted` mark.
pub proof fn lemma_reported_ok_cross(d: Seq<u64>, l: Seq<GEntry>, n: u64, p: int)
    requires crate::ports::raftrs::surface::bindings::reported_ok(d, l), crate::ports::raftrs::surface::bindings::report_at(n, l, p),
    ensures crate::ports::raftrs::surface::bindings::reported_ok(d.push(n), l),
{
    reveal(crate::ports::raftrs::surface::bindings::reported_ok);
    let d2 = d.push(n);
    assert forall|k: int| #![trigger d2[k]] 0 <= k < d2.len() implies crate::ports::raftrs::surface::bindings::report_recorded(d2[k], l) by {
        if k < d.len() { assert(d2[k] == d[k]); }
    }
}

} // verus!

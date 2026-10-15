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

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, replay, seg_state, seg_trigger, group_trigger, log_grows, dangling_opener, fully_closed, is_opener};
use crate::protocol::ghost_log_outputs as core;
use crate::protocol::ghost_log_outputs::Witness;
use crate::ports::raftrs::read_only::ReadState;

verus! {

/// [A8] A read context (its bytes) as the spec's context: an injective
/// encoding (base 256 with every byte shifted by one, so that no two byte
/// strings, whatever their lengths, share a code).
pub open spec fn ctx_view(b: Seq<u8>) -> int
    decreases b.len(),
{
    if b.len() == 0 { 0int } else { ctx_view(b.drop_last()) * 256 + b.last() as int + 1 }
}

/// `m` is a read answer `(ctx, index)`.
pub open spec fn read_answer_msg(m: LRaftMessage, ctx: int, index: int) -> bool {
    match m {
        LRaftMessage::ReadIndexResp { ctx: c2, index: i2, .. } => c2 == ctx && i2 == index,
        _ => false,
    }
}

/// [A14 T1] The witness of the read output `(ctx, index)`: the segment's states say a
/// leader answered it locally, or its trigger is the answer's receipt.
pub open spec fn read_witness(ctx: int, index: int) -> Witness<RaftP> {
    Witness {
        states: |pre: LState, post: LState| {
            &&& pre.role is Leader
            &&& exists|j: int| 0 <= j < pre.pending_reads.len() && (#[trigger] pre.pending_reads[j]).ctx == ctx
                    && pre.pending_reads[j].read_index == index && !pre.pending_reads[j].has_origin
            &&& post.served_ctxs.contains(ctx)
        },
        trigger: |e: GEntry| match e {
            GEntry::Recv(_, m) => read_answer_msg(m, ctx, index),
            _ => false,
        },
    }
}

/// The witness of a `ReadState`.
pub open spec fn rs_witness(rs: ReadState) -> Witness<RaftP> {
    read_witness(ctx_view(rs.request_ctx@), rs.index as int)
}

pub open spec fn rs_witness_fn() -> spec_fn(ReadState) -> Witness<RaftP> {
    |r: ReadState| rs_witness(r)
}

/// [A13] Segment `k0` of `l` (closed) answered the local read `(ctx, index)`.
pub open spec fn local_read_seg(l: Seq<GEntry>, k0: int, ctx: int, index: int) -> bool {
    core::seg_states_at::<RaftP>(l, k0, read_witness(ctx, index))
}

/// The position a segment's trigger is looked up from.
pub open spec fn seg_upto(l: Seq<GEntry>, k0: int) -> int { core::seg_upto::<RaftP>(l, k0) }

/// [A13] Segment `k0` of `l` received the read answer `(ctx, index)`.
pub open spec fn taken_read_seg(l: Seq<GEntry>, k0: int, ctx: int, index: int) -> bool {
    core::seg_trigger_at::<RaftP>(l, k0, read_witness(ctx, index))
}

/// Segment `q` of `l` witnesses the read output `(ctx, index)`.
pub open spec fn read_out_at(l: Seq<GEntry>, q: int, ctx: int, index: int) -> bool {
    core::out_at::<RaftP>(l, q, read_witness(ctx, index))
}

pub open spec fn read_out_ok(l: Seq<GEntry>, rs: ReadState) -> bool {
    core::out_ok::<RaftP>(l, rs_witness(rs))
}

/// Every read output is witnessed in the log (opaque in the core).
pub open spec fn read_outs_ok_of(rs: Seq<ReadState>, l: Seq<GEntry>) -> bool {
    core::outs_ok::<RaftP, ReadState>(rs, l, rs_witness_fn())
}

/// Openers only at boundaries (W1 of the ghost log's `wf`).
pub open spec fn openers_at_boundaries(l: Seq<GEntry>) -> bool { core::openers_at_boundaries::<RaftP>(l) }

/// The receipt of a read answer (any).
pub open spec fn is_read_answer(e: GEntry) -> bool {
    e is Recv && e->Recv_1 is ReadIndexResp
}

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
            &&& pre.pending_reads[j].ctx == ctx_view(r.request_ctx@)
            &&& pre.pending_reads[j].read_index == r.index as int
            &&& !pre.pending_reads[j].has_origin
        }),
        replay(l).served_ctxs.contains(ctx_view(r.request_ctx@)),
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

} // verus!

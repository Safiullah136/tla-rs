//! [A13 F2] The read outputs a node hands its host (port-owned): every
//! `ReadState` is a read the spec completed, witnessed in the node's ghost log.
//! Kept out of `coupling.rs` because a broadcast lemma cannot live in the
//! module that broadcasts it.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, replay, seg_state, seg_trigger, group_trigger, log_grows, lemma_log_grows_push,
    dangling_opener, fully_closed, last_boundary, lemma_last_boundary_push_non_close, lemma_replay_push_passive, is_opener};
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

// ---------------------------------------------------------------
// [A13 F2] Read outputs: every `ReadState` a node hands its host is a read the
// spec completed. A local read is witnessed by the segment that answered it (the
// read was pending, with this read index and no origin, when the segment
// opened, and its context is served now); a follower's by the read answer it
// received (`LTakeReadAnswer` or `LLearnCommit` keeps the `Recv` on record).
// ---------------------------------------------------------------

/// The open segment of `l` answers the local read `(ctx, index)`.
pub open spec fn local_read_at(l: Seq<GEntry>, ctx: int, index: int) -> bool {
    let s = seg_state(l);
    &&& exists|j: int| 0 <= j < s.pending_reads.len() && (#[trigger] s.pending_reads[j]).ctx == ctx
            && s.pending_reads[j].read_index == index && !s.pending_reads[j].has_origin
    &&& replay(l).served_ctxs.contains(ctx)
}

/// `e` is the receipt of a read answer `(ctx, index)`.
pub open spec fn taken_read(e: GEntry, ctx: int, index: int) -> bool {
    match e {
        GEntry::Recv(_, LRaftMessage::ReadIndexResp { ctx: c2, index: i2, .. }) => c2 == ctx && i2 == index,
        _ => false,
    }
}

/// Position `q` of `l` witnesses the read output `(ctx, index)`.
pub open spec fn read_out_at(l: Seq<GEntry>, q: int, ctx: int, index: int) -> bool {
    ||| (0 <= q <= l.len() && local_read_at(l.take(q), ctx, index))
    ||| (0 <= q < l.len() && taken_read(l[q], ctx, index))
}

pub open spec fn read_out_ok(l: Seq<GEntry>, rs: ReadState) -> bool {
    exists|q: int| #[trigger] read_out_at(l, q, ctx_view(rs.request_ctx@), rs.index as int)
}

/// Every read output is witnessed in the log (opaque: it rides along every
/// ghost helper through the push lemma, as the certificates do).
#[verifier::opaque]
pub open spec fn read_outs_ok_of(rs: Seq<ReadState>, l: Seq<GEntry>) -> bool {
    forall|k: int| 0 <= k < rs.len() ==> read_out_ok(l, #[trigger] rs[k])
}

/// Growth of the log keeps every witness (a witness is a prefix or an entry).
pub proof fn lemma_read_outs_grow(rs: Seq<ReadState>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires read_outs_ok_of(rs, l), log_grows(l, l2),
    ensures read_outs_ok_of(rs, l2),
{
    reveal(read_outs_ok_of);
    assert forall|k: int| 0 <= k < rs.len() implies read_out_ok(l2, #[trigger] rs[k]) by {
        let ctx = ctx_view(rs[k].request_ctx@);
        let idx = rs[k].index as int;
        assert(read_out_ok(l, rs[k]));
        let q = choose|q: int| #[trigger] read_out_at(l, q, ctx, idx);
        if 0 <= q <= l.len() && local_read_at(l.take(q), ctx, idx) {
            assert(l2.take(q) =~= l.take(q)) by {
                assert forall|i: int| 0 <= i < q implies l2.take(q)[i] == l.take(q)[i] by {
                    assert(l2.take(l.len() as int)[i] == l[i]);
                }
            }
        } else {
            assert(l2.take(l.len() as int)[q] == l[q]);
            assert(l2[q] == l[q]);
        }
        assert(read_out_at(l2, q, ctx, idx));
    }
}

/// A push keeps every witness (the automatic form: every ghost helper).
pub broadcast proof fn lemma_read_outs_push_auto(rs: Seq<ReadState>, l: Seq<GEntry>, e: GEntry)
    requires read_outs_ok_of(rs, l),
    ensures #[trigger] read_outs_ok_of(rs, l.push(e)),
{
    lemma_log_grows_push(l, e);
    lemma_read_outs_grow(rs, l, l.push(e));
}

/// No outputs: nothing to witness.
pub proof fn lemma_read_outs_empty(l: Seq<GEntry>)
    ensures read_outs_ok_of(Seq::<ReadState>::empty(), l),
{
    reveal(read_outs_ok_of);
}

/// One more output, witnessed.
pub proof fn lemma_read_outs_push_out(rs: Seq<ReadState>, l: Seq<GEntry>, r: ReadState)
    requires read_outs_ok_of(rs, l), read_out_ok(l, r),
    ensures read_outs_ok_of(rs.push(r), l),
{
    reveal(read_outs_ok_of);
    assert forall|k: int| 0 <= k < rs.push(r).len() implies read_out_ok(l, #[trigger] rs.push(r)[k]) by {
        if k < rs.len() { assert(rs.push(r)[k] == rs[k]); }
    }
}

/// The group trigger is an entry of the log.
pub proof fn lemma_group_trigger_at(l: Seq<GEntry>, upto: int)
    requires 0 <= upto <= l.len(),
    ensures group_trigger(l, upto) is Some ==> exists|q: int| 0 <= q < upto && #[trigger] l[q] == group_trigger(l, upto).unwrap(),
    decreases upto,
{
    if upto > 0 { lemma_group_trigger_at(l, upto - 1); }
}

/// A local read answered in the open segment is witnessed at the log's end.
pub proof fn lemma_local_out(l: Seq<GEntry>, r: ReadState)
    requires local_read_at(l, ctx_view(r.request_ctx@), r.index as int),
    ensures read_out_ok(l, r),
{
    assert(l.take(l.len() as int) =~= l);
    assert(read_out_at(l, l.len() as int, ctx_view(r.request_ctx@), r.index as int));
}

/// A read answer that opened the current group witnesses its output.
pub proof fn lemma_taken_out(l: Seq<GEntry>, r: ReadState, src: int, term: int, origin: int)
    requires seg_trigger(l) == Some(GEntry::Recv(src, LRaftMessage::ReadIndexResp {
        term, ctx: ctx_view(r.request_ctx@), index: r.index as int, origin })),
    ensures read_out_ok(l, r),
{
    lemma_group_trigger_at(l, l.len() as int);
    let q = choose|q: int| 0 <= q < l.len() && #[trigger] l[q] == group_trigger(l, l.len() as int).unwrap();
    assert(taken_read(l[q], ctx_view(r.request_ctx@), r.index as int));
    assert(read_out_at(l, q, ctx_view(r.request_ctx@), r.index as int));
}

/// The receipt of a read answer (any).
pub open spec fn is_read_answer(e: GEntry) -> bool {
    e is Recv && e->Recv_1 is ReadIndexResp
}

/// Dropping a trailing opener that is no read answer keeps every witness: a
/// local read witnessed at the end is witnessed just before the opener (a
/// passive entry changes neither the replay nor the segment start).
pub proof fn lemma_read_outs_drop_opener(rs: Seq<ReadState>, l0: Seq<GEntry>, l: Seq<GEntry>)
    requires read_outs_ok_of(rs, l), dangling_opener(l, l0), fully_closed(l0), !is_read_answer(l.last()),
    ensures read_outs_ok_of(rs, l0),
{
    reveal(read_outs_ok_of);
    let e = l.last();
    assert(l == l0.push(e));
    assert(!(e is Set) && !(e is Close)) by { assert(is_opener(e)); }
    lemma_replay_push_passive(l0, e);
    lemma_last_boundary_push_non_close(l0, e);
    assert(l.take(l0.len() as int) =~= l0);
    assert(l0.take(l0.len() as int) =~= l0);
    assert(seg_state(l) == seg_state(l0));
    assert forall|k: int| 0 <= k < rs.len() implies read_out_ok(l0, #[trigger] rs[k]) by {
        let ctx = ctx_view(rs[k].request_ctx@);
        let idx = rs[k].index as int;
        assert(read_out_ok(l, rs[k]));
        let q = choose|q: int| #[trigger] read_out_at(l, q, ctx, idx);
        if 0 <= q <= l.len() && local_read_at(l.take(q), ctx, idx) {
            if q == l.len() {
                assert(l.take(q) =~= l);
                assert(local_read_at(l0.take(l0.len() as int), ctx, idx));
                assert(read_out_at(l0, l0.len() as int, ctx, idx));
            } else {
                assert(l.take(q) =~= l0.take(q));
                assert(read_out_at(l0, q, ctx, idx));
            }
        } else {
            assert(q < l0.len()) by { if q == l0.len() { assert(l[q] == e); } }
            assert(l[q] == l0[q]);
            assert(read_out_at(l0, q, ctx, idx));
        }
    }
}

} // verus!

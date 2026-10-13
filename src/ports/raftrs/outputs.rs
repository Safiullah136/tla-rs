//! [A13 F2] The read outputs a node hands its host (port-owned): every
//! `ReadState` is a read the spec completed, witnessed in the node's ghost log.
//! Kept out of `coupling.rs` because a broadcast lemma cannot live in the
//! module that broadcasts it.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, replay, seg_state, seg_trigger, group_trigger, log_grows, lemma_log_grows_push, lemma_boundaries_closes,
    dangling_opener, fully_closed, last_boundary, is_opener, is_close, is_boundary, boundaries, lemma_boundaries_basic, lemma_last_boundary_is_boundary};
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
// spec completed. A local read is witnessed by the closed segment that answered it
// (a leader held the read pending, with this read index and no origin, when the
// segment started, and its context is served when it ends); a follower's by the
// read answer it received (`LTakeReadAnswer` or `LLearnCommit` keeps the `Recv` on
// record). Both are facts about a prefix, so they survive any growth of the log;
// `answer_reads` establishes the segment form at its close (`compose_bridge.rs`
// takes both forms to the composition's `ready_reads`).
// ---------------------------------------------------------------

/// [A13] Segment `k0` of `l` (closed) answered the local read `(ctx, index)`: at its
/// start a leader held the read pending with this read index and no origin; at its
/// end the context is served. Stated with `boundaries` (segment `k0` runs from
/// `boundaries[k0]` to `boundaries[k0 + 1]`: the composition's `seg_pre` / `seg_post`).
pub open spec fn local_read_seg(l: Seq<GEntry>, k0: int, ctx: int, index: int) -> bool {
    let b = boundaries(l);
    &&& 0 <= k0 < b.len() - 1
    &&& ({
        let pre = replay(l.take(b[k0]));
        let post = replay(l.take(b[k0 + 1]));
        &&& pre.role is Leader
        &&& exists|j: int| 0 <= j < pre.pending_reads.len() && (#[trigger] pre.pending_reads[j]).ctx == ctx
                && pre.pending_reads[j].read_index == index && !pre.pending_reads[j].has_origin
        &&& post.served_ctxs.contains(ctx)
    })
}

/// The position a segment's trigger is looked up from: for a closed segment its
/// close (`seg_trig`: the nearest opener before it), for the open one the log's end.
pub open spec fn seg_upto(l: Seq<GEntry>, k0: int) -> int {
    let b = boundaries(l);
    if k0 + 1 < b.len() { b[k0 + 1] - 1 } else { l.len() as int }
}

/// `m` is a read answer `(ctx, index)`.
pub open spec fn read_answer_msg(m: LRaftMessage, ctx: int, index: int) -> bool {
    match m {
        LRaftMessage::ReadIndexResp { ctx: c2, index: i2, .. } => c2 == ctx && i2 == index,
        _ => false,
    }
}

/// [A13] Segment `k0` of `l` received the read answer `(ctx, index)`: its trigger is
/// the answer's receipt. For a closed segment this is a fact about a prefix; for the
/// open segment (the last one, with an entry: an opener) it is the log's trigger, and
/// it becomes the closed form at the close. An opener is pushed only onto a closed
/// log (W1), where no open witness exists, so a push never breaks a witness.
pub open spec fn taken_read_seg(l: Seq<GEntry>, k0: int, ctx: int, index: int) -> bool {
    let b = boundaries(l);
    &&& 0 <= k0 < b.len()
    &&& b[k0] < l.len()
    &&& (k0 + 1 < b.len() || !fully_closed(l)) // [A14 H2] the open one has an entry past the marks
    &&& match group_trigger(l, seg_upto(l, k0)) {
        Some(GEntry::Recv(_, m)) => read_answer_msg(m, ctx, index),
        _ => false,
    }
}

/// Segment `q` of `l` witnesses the read output `(ctx, index)`: it answered the read
/// locally, or it received its answer.
pub open spec fn read_out_at(l: Seq<GEntry>, q: int, ctx: int, index: int) -> bool {
    ||| local_read_seg(l, q, ctx, index)
    ||| taken_read_seg(l, q, ctx, index)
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

/// The boundaries are positions of the log, strictly increasing.
pub proof fn lemma_boundaries_increasing(l: Seq<GEntry>)
    ensures
        forall|k: int| 0 <= k < boundaries(l).len() ==> 0 <= #[trigger] boundaries(l)[k] <= l.len(),
        forall|k: int| 0 <= k < boundaries(l).len() - 1 ==> #[trigger] boundaries(l)[k] < boundaries(l)[k + 1],
    decreases l.len(),
{
    lemma_boundaries_basic(l);
    if l.len() > 0 {
        lemma_boundaries_increasing(l.drop_last());
        let b0 = boundaries(l.drop_last());
        if is_close(l.last()) {
            assert(boundaries(l) == b0.push(l.len() as int));
            assert forall|k: int| 0 <= k < boundaries(l).len() - 1 implies #[trigger] boundaries(l)[k] < boundaries(l)[k + 1] by {
                if k + 1 < b0.len() { assert(b0.push(l.len() as int)[k] == b0[k] && b0.push(l.len() as int)[k + 1] == b0[k + 1]); }
                else { assert(b0.push(l.len() as int)[k] == b0[k] && b0[k] <= l.len() - 1); }
            }
        }
    }
}

/// The trigger looked up from a position of the prefix is the prefix's.
pub proof fn lemma_group_trigger_prefix(l: Seq<GEntry>, l2: Seq<GEntry>, upto: int)
    requires log_grows(l, l2), 0 <= upto <= l.len(),
    ensures group_trigger(l2, upto) == group_trigger(l, upto),
    decreases upto,
{
    if upto > 0 {
        assert(l2.take(l.len() as int)[upto - 1] == l[upto - 1]);
        assert(l2[upto - 1] == l[upto - 1]);
        lemma_group_trigger_prefix(l, l2, upto - 1);
    }
}

/// The boundaries of a prefix are a prefix of the boundaries.
pub proof fn lemma_boundaries_prefix(l: Seq<GEntry>, l2: Seq<GEntry>)
    requires log_grows(l, l2),
    ensures
        boundaries(l2).len() >= boundaries(l).len(),
        forall|k: int| 0 <= k < boundaries(l).len() ==> #[trigger] boundaries(l2)[k] == boundaries(l)[k],
    decreases l2.len() - l.len(),
{
    if l2.len() == l.len() {
        assert(l2.take(l.len() as int) =~= l2);
        assert(l2 == l);
    } else {
        let l1 = l2.drop_last();
        assert(l1.take(l.len() as int) =~= l) by {
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] l1.take(l.len() as int)[i] == l[i] by {
                assert(l2.take(l.len() as int)[i] == l[i]);
            }
        }
        lemma_boundaries_prefix(l, l1);
        let b1 = boundaries(l1);
        if is_close(l2.last()) {
            assert(boundaries(l2) == b1.push(l2.len() as int));
            assert forall|k: int| 0 <= k < boundaries(l).len() implies #[trigger] boundaries(l2)[k] == boundaries(l)[k] by {
                assert(b1.push(l2.len() as int)[k] == b1[k]);
            }
        } else {
            assert(boundaries(l2) == b1);
        }
    }
}

/// A segment witness is a fact about a prefix: it survives any growth.
pub proof fn lemma_local_read_seg_grow(l: Seq<GEntry>, l2: Seq<GEntry>, k0: int, ctx: int, index: int)
    requires local_read_seg(l, k0, ctx, index), log_grows(l, l2),
    ensures local_read_seg(l2, k0, ctx, index),
{
    lemma_boundaries_prefix(l, l2);
    lemma_boundaries_basic(l);
    let b = boundaries(l);
    assert(boundaries(l2)[k0] == b[k0] && boundaries(l2)[k0 + 1] == b[k0 + 1]);
    assert(l2.take(b[k0]) =~= l.take(b[k0])) by {
        assert forall|i: int| 0 <= i < b[k0] implies #[trigger] l2.take(b[k0])[i] == l.take(b[k0])[i] by {
            assert(l2.take(l.len() as int)[i] == l[i]);
        }
    }
    assert(l2.take(b[k0 + 1]) =~= l.take(b[k0 + 1])) by {
        assert forall|i: int| 0 <= i < b[k0 + 1] implies #[trigger] l2.take(b[k0 + 1])[i] == l.take(b[k0 + 1])[i] by {
            assert(l2.take(l.len() as int)[i] == l[i]);
        }
    }
}

/// A push keeps a received-answer witness: a closed segment's is a prefix fact; the
/// open segment's becomes closed at a `Close`, stays at a passive entry, and cannot
/// exist when an opener is pushed (the log is closed then).
pub proof fn lemma_taken_read_seg_push(l: Seq<GEntry>, e: GEntry, k0: int, ctx: int, index: int)
    requires taken_read_seg(l, k0, ctx, index), is_opener(e) ==> fully_closed(l),
    ensures taken_read_seg(l.push(e), k0, ctx, index),
{
    let l2 = l.push(e);
    let b = boundaries(l);
    lemma_log_grows_push(l, e);
    lemma_boundaries_prefix(l, l2);
    lemma_boundaries_basic(l);
    lemma_boundaries_increasing(l);
    assert(l2.drop_last() =~= l);
    if k0 + 1 < b.len() {
        assert(boundaries(l2)[k0] == b[k0] && boundaries(l2)[k0 + 1] == b[k0 + 1]);
        assert(seg_upto(l2, k0) == b[k0 + 1] - 1);
        lemma_group_trigger_prefix(l, l2, b[k0 + 1] - 1);
    } else {
        assert(k0 == b.len() - 1 && !fully_closed(l));
        if is_opener(e) {
            assert(false);
        } else if is_close(e) {
            assert(boundaries(l2) == b.push(l2.len() as int));
            assert(boundaries(l2)[k0] == b[k0] && boundaries(l2)[k0 + 1] == l2.len());
            assert(seg_upto(l2, k0) == l.len());
            lemma_group_trigger_prefix(l, l2, l.len() as int);
        } else {
            assert(boundaries(l2) == b);
            crate::protocol::ghost_log_core::lemma_last_boundary_push::<crate::protocol::Raft::ghost_log::RaftP>(l, e);
            lemma_last_boundary_is_boundary(l);
            assert(!fully_closed(l2));
            assert(seg_upto(l2, k0) == l2.len());
            assert(group_trigger(l2, l2.len() as int) == group_trigger(l2, l.len() as int));
            lemma_group_trigger_prefix(l, l2, l.len() as int);
        }
    }
}

/// A push keeps every witness (the automatic form: every ghost helper). An opener
/// is pushed only onto a closed log (`open_tick` / `open_recv`; W1).
pub broadcast proof fn lemma_read_outs_push_auto(rs: Seq<ReadState>, l: Seq<GEntry>, e: GEntry)
    requires read_outs_ok_of(rs, l), is_opener(e) ==> fully_closed(l),
    ensures #[trigger] read_outs_ok_of(rs, l.push(e)),
{
    reveal(read_outs_ok_of);
    lemma_log_grows_push(l, e);
    assert forall|k: int| 0 <= k < rs.len() implies read_out_ok(l.push(e), #[trigger] rs[k]) by {
        let ctx = ctx_view(rs[k].request_ctx@);
        let idx = rs[k].index as int;
        assert(read_out_ok(l, rs[k]));
        let q = choose|q: int| #[trigger] read_out_at(l, q, ctx, idx);
        if local_read_seg(l, q, ctx, idx) {
            lemma_local_read_seg_grow(l, l.push(e), q, ctx, idx);
        } else {
            lemma_taken_read_seg_push(l, e, q, ctx, idx);
        }
        assert(read_out_at(l.push(e), q, ctx, idx));
    }
}

/// Openers only at boundaries (W1 of the ghost log's `wf`).
pub open spec fn openers_at_boundaries(l: Seq<GEntry>) -> bool {
    forall|k: int| 0 <= k < l.len() && is_opener(#[trigger] l[k]) ==> is_boundary(l, k)
}

/// Growth of the log keeps every witness, when the grown log's openers sit at
/// boundaries (what `wf` gives: the rewrites that grow the log by several entries).
pub proof fn lemma_read_outs_grow(rs: Seq<ReadState>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires read_outs_ok_of(rs, l), log_grows(l, l2), openers_at_boundaries(l2),
    ensures read_outs_ok_of(rs, l2),
    decreases l2.len() - l.len(),
{
    if l2.len() == l.len() {
        assert(l2.take(l.len() as int) =~= l2);
        assert(l2 == l);
    } else {
        let l1 = l2.drop_last();
        let e = l2.last();
        assert(l1.take(l.len() as int) =~= l) by {
            assert forall|i: int| 0 <= i < l.len() implies #[trigger] l1.take(l.len() as int)[i] == l[i] by {
                assert(l2.take(l.len() as int)[i] == l[i]);
            }
        }
        assert(openers_at_boundaries(l1)) by {
            assert forall|k: int| 0 <= k < l1.len() && is_opener(#[trigger] l1[k]) implies is_boundary(l1, k) by {
                assert(l2[k] == l1[k]);
                assert(is_boundary(l2, k));
                assert(l2 =~= l1.push(e));
                crate::protocol::ghost_log_core::lemma_is_boundary_push::<crate::protocol::Raft::ghost_log::RaftP>(l1, e, k);
            }
        }
        lemma_read_outs_grow(rs, l, l1);
        if is_opener(e) {
            assert(is_boundary(l2, l1.len() as int));
            assert(l2 =~= l1.push(e));
            crate::protocol::ghost_log_core::lemma_is_boundary_push::<crate::protocol::Raft::ghost_log::RaftP>(l1, e, l1.len() as int);
            crate::protocol::ghost_log_core::lemma_boundary_le_last_boundary::<crate::protocol::Raft::ghost_log::RaftP>(l1, l1.len() as int);
            lemma_last_boundary_is_boundary(l1);
            assert(fully_closed(l1));
        }
        lemma_read_outs_push_auto(rs, l1, e);
        assert(l2 == l1.push(e));
    }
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

/// [A14 H2] The trigger is found by walking back over non-openers (closes, marks, writes, sends).
pub proof fn lemma_group_trigger_back(l: Seq<GEntry>, upto: int, lo: int)
    requires 0 <= lo <= upto <= l.len(), forall|k: int| lo <= k < upto ==> !is_opener(#[trigger] l[k]),
    ensures group_trigger(l, upto) == group_trigger(l, lo),
    decreases upto - lo,
{
    if lo < upto { lemma_group_trigger_back(l, upto - 1, lo); }
}

/// The segment just closed answered the local read: the log ends with a `Close`, the
/// segment's start state (the last boundary before it) is a leader holding the read,
/// and the log's replay serves the context.
pub proof fn lemma_local_out_closed(l: Seq<GEntry>, r: ReadState, j: int)
    requires
        l.len() > 0, is_close(l.last()),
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
    let l0 = l.drop_last();
    let ctx = ctx_view(r.request_ctx@);
    let idx = r.index as int;
    lemma_boundaries_basic(l0);
    lemma_boundaries_basic(l);
    let b0 = boundaries(l0);
    let b = boundaries(l);
    assert(b == b0.push(l.len() as int));
    let k0 = b0.len() - 1;
    assert(b[k0] == b0[k0] && b0[k0] <= last_boundary(l0));
    lemma_last_boundary_is_boundary(l0);
    assert(b[k0 + 1] == l.len());
    assert(l.take(l.len() as int) =~= l);
    assert(l.take(b[k0]) =~= l0.take(b[k0])) by {
        assert forall|i: int| 0 <= i < b[k0] implies #[trigger] l.take(b[k0])[i] == l0.take(b[k0])[i] by {}
    }
    // [A14 H2] marks may follow the last Close of `l0`: passive
    crate::protocol::ghost_log_core::lemma_replay_over_marks::<crate::protocol::Raft::ghost_log::RaftP>(l0, b0[k0], last_boundary(l0));
    assert(replay(l.take(b[k0])) == seg_state(l0));
    assert(local_read_seg(l, k0, ctx, idx));
    assert(read_out_at(l, k0, ctx, idx));
}

/// A read answer that is the log's trigger witnesses its output: in the open
/// segment when there is one, else (the log closed) in the last closed segment.
pub proof fn lemma_taken_out(l: Seq<GEntry>, r: ReadState, src: int, term: int, origin: int)
    requires seg_trigger(l) == Some(GEntry::Recv(src, LRaftMessage::ReadIndexResp {
        term, ctx: ctx_view(r.request_ctx@), index: r.index as int, origin })),
    ensures read_out_ok(l, r),
{
    let ctx = ctx_view(r.request_ctx@);
    let idx = r.index as int;
    let b = boundaries(l);
    lemma_boundaries_basic(l);
    lemma_boundaries_increasing(l);
    lemma_last_boundary_is_boundary(l);
    assert(l.len() > 0);
    if !fully_closed(l) {
        let k0 = b.len() - 1;
        assert(seg_upto(l, k0) == l.len());
        assert(taken_read_seg(l, k0, ctx, idx));
        assert(read_out_at(l, k0, ctx, idx));
    } else {
        // the log is closed: past its last Close only marks follow [A14 H2], so the
        // trigger is the last closed segment's
        let bl = b.last();
        assert forall|k: int| bl <= k < l.len() implies !is_opener(#[trigger] l[k]) by {
            if k >= bl { assert(l[k] is Mark); }
        }
        if b.len() == 1 {
            assert(bl == 0);
            lemma_group_trigger_back(l, l.len() as int, 0);
            assert(false);
        }
        lemma_boundaries_closes(l);
        assert(is_close(l[bl - 1]));
        assert forall|k: int| bl - 1 <= k < l.len() implies !is_opener(#[trigger] l[k]) by {}
        lemma_group_trigger_back(l, l.len() as int, bl - 1);
        let k0 = b.len() - 2;
        assert(seg_upto(l, k0) == bl - 1);
        assert(b[k0] < b[k0 + 1]);
        assert(taken_read_seg(l, k0, ctx, idx));
        assert(read_out_at(l, k0, ctx, idx));
    }
}

/// The receipt of a read answer (any).
pub open spec fn is_read_answer(e: GEntry) -> bool {
    e is Recv && e->Recv_1 is ReadIndexResp
}

/// Dropping a trailing opener that is no read answer keeps every witness: a closed
/// segment's is a prefix fact, and the open segment's trigger would be that opener.
pub proof fn lemma_read_outs_drop_opener(rs: Seq<ReadState>, l0: Seq<GEntry>, l: Seq<GEntry>)
    requires read_outs_ok_of(rs, l), dangling_opener(l, l0), fully_closed(l0), !is_read_answer(l.last()),
    ensures read_outs_ok_of(rs, l0),
{
    reveal(read_outs_ok_of);
    let e = l.last();
    assert(l == l0.push(e));
    assert(!is_close(e)) by { assert(is_opener(e)); }
    assert(l.take(l0.len() as int) =~= l0);
    assert(log_grows(l0, l));
    lemma_boundaries_basic(l0);
    lemma_boundaries_increasing(l0);
    assert(boundaries(l) == boundaries(l0));
    let b = boundaries(l0);
    assert forall|k: int| 0 <= k < rs.len() implies read_out_ok(l0, #[trigger] rs[k]) by {
        let ctx = ctx_view(rs[k].request_ctx@);
        let idx = rs[k].index as int;
        assert(read_out_ok(l, rs[k]));
        let q = choose|q: int| #[trigger] read_out_at(l, q, ctx, idx);
        if local_read_seg(l, q, ctx, idx) {
            assert(l.take(b[q]) =~= l0.take(b[q])) by {
                assert forall|i: int| 0 <= i < b[q] implies #[trigger] l.take(b[q])[i] == l0.take(b[q])[i] by {}
            }
            assert(l.take(b[q + 1]) =~= l0.take(b[q + 1])) by {
                assert forall|i: int| 0 <= i < b[q + 1] implies #[trigger] l.take(b[q + 1])[i] == l0.take(b[q + 1])[i] by {}
            }
            assert(local_read_seg(l0, q, ctx, idx));
        } else {
            if q + 1 < b.len() {
                assert(seg_upto(l, q) == b[q + 1] - 1 && seg_upto(l0, q) == b[q + 1] - 1);
                lemma_group_trigger_prefix(l0, l, b[q + 1] - 1);
                assert(b[q] < b[q + 1]);
                assert(taken_read_seg(l0, q, ctx, idx));
            } else {
                // the open segment's trigger is the opener just pushed: no read answer
                assert(seg_upto(l, q) == l.len());
                assert(group_trigger(l, l.len() as int) == Some(e));
                assert(false);
            }
        }
        assert(read_out_at(l0, q, ctx, idx));
    }
}

/// Outputs appended to witnessed ones, each witnessed: all witnessed.
pub proof fn lemma_read_outs_extend(rs0: Seq<ReadState>, rs: Seq<ReadState>, l: Seq<GEntry>)
    requires
        read_outs_ok_of(rs0, l),
        rs.len() >= rs0.len(), rs.take(rs0.len() as int) == rs0,
        forall|t: int| rs0.len() <= t < rs.len() ==> read_out_ok(l, #[trigger] rs[t]),
    ensures read_outs_ok_of(rs, l),
{
    reveal(read_outs_ok_of);
    assert forall|k: int| 0 <= k < rs.len() implies read_out_ok(l, #[trigger] rs[k]) by {
        if k < rs0.len() { assert(rs.take(rs0.len() as int)[k] == rs[k]); assert(rs0[k] == rs[k]); }
    }
}

} // verus!

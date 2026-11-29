//! [A14 T1] Outputs witnessed by segments, for any protocol. An output a node hands
//! its host (raft-rs: a completed read) is justified by a segment of its log: either a
//! closed segment whose start and end states say the output happened (`states`), or a
//! segment whose trigger is the receipt that carries it (`trigger`). Both are facts
//! about a prefix of the log, so they survive every way the log grows; the open
//! segment's trigger witness becomes the closed form at the `Close`, stays at a passive
//! entry, and cannot exist when an opener is pushed (the log is closed then).
//!
//! `outs_ok(outs, l, f)` says every output in `outs` has a witness `f(out)` in `l`;
//! it is opaque and rides along every ghost helper through the push lemma, as the
//! certificates do. The bodies come from raft-rs's `outputs.rs` (A13 F2),
//! generalized; that module is now the Raft instance of this one.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay, group_trigger, boundaries, log_grows, lemma_log_grows_push,
    lemma_boundaries_closes, dangling_opener, fully_closed, last_boundary, is_opener, is_close, is_boundary, lemma_boundaries_basic,
    lemma_last_boundary_is_boundary, lemma_last_boundary_push, lemma_replay_over_marks, lemma_is_boundary_push, lemma_boundary_le_last_boundary};

verus! {

/// What justifies an output: a closed segment whose start and end states satisfy
/// `states`, or a segment whose trigger satisfies `trigger`.
#[verifier::reject_recursive_types(P)]
pub struct Witness<P: LogProtocol> {
    pub states: spec_fn(P::State, P::State) -> bool,
    pub trigger: spec_fn(Entry<P>) -> bool,
}

/// Segment `k0` of `l` (closed) has the states of `w`. Stated with `boundaries`
/// (segment `k0` runs from `boundaries[k0]` to `boundaries[k0 + 1]`).
pub open spec fn seg_states_at<P: LogProtocol>(l: Seq<Entry<P>>, k0: int, w: Witness<P>) -> bool {
    let b = boundaries::<P>(l);
    &&& 0 <= k0 < b.len() - 1
    &&& (w.states)(replay::<P>(l.take(b[k0])), replay::<P>(l.take(b[k0 + 1])))
}

/// The position a segment's trigger is looked up from: for a closed segment its
/// close (the nearest opener before it), for the open one the log's end.
pub open spec fn seg_upto<P: LogProtocol>(l: Seq<Entry<P>>, k0: int) -> int {
    let b = boundaries::<P>(l);
    if k0 + 1 < b.len() { b[k0 + 1] - 1 } else { l.len() as int }
}

/// Segment `k0` of `l` has the trigger of `w`. For a closed segment this is a fact
/// about a prefix; for the open segment (the last one, with an entry: an opener) it is
/// the log's trigger, and it becomes the closed form at the close.
pub open spec fn seg_trigger_at<P: LogProtocol>(l: Seq<Entry<P>>, k0: int, w: Witness<P>) -> bool {
    let b = boundaries::<P>(l);
    &&& 0 <= k0 < b.len()
    &&& b[k0] < l.len()
    &&& (k0 + 1 < b.len() || !fully_closed::<P>(l)) // the open one has an entry past the marks
    &&& match group_trigger::<P>(l, seg_upto::<P>(l, k0)) {
        Some(e) => (w.trigger)(e),
        None => false,
    }
}

/// Segment `q` of `l` witnesses the output.
pub open spec fn out_at<P: LogProtocol>(l: Seq<Entry<P>>, q: int, w: Witness<P>) -> bool {
    ||| seg_states_at::<P>(l, q, w)
    ||| seg_trigger_at::<P>(l, q, w)
}

pub open spec fn out_ok<P: LogProtocol>(l: Seq<Entry<P>>, w: Witness<P>) -> bool {
    exists|q: int| #[trigger] out_at::<P>(l, q, w)
}

/// Every output is witnessed in the log (opaque: it rides along every ghost helper
/// through the push lemma).
#[verifier::opaque]
pub open spec fn outs_ok<P: LogProtocol, O>(outs: Seq<O>, l: Seq<Entry<P>>, f: spec_fn(O) -> Witness<P>) -> bool {
    forall|k: int| 0 <= k < outs.len() ==> out_ok::<P>(l, f(#[trigger] outs[k]))
}

// ---------------------------------------------------------------
// Boundaries and triggers under growth
// ---------------------------------------------------------------

/// The boundaries are positions of the log, strictly increasing.
pub proof fn lemma_boundaries_increasing<P: LogProtocol>(l: Seq<Entry<P>>)
    ensures
        forall|k: int| 0 <= k < boundaries::<P>(l).len() ==> 0 <= #[trigger] boundaries::<P>(l)[k] <= l.len(),
        forall|k: int| 0 <= k < boundaries::<P>(l).len() - 1 ==> #[trigger] boundaries::<P>(l)[k] < boundaries::<P>(l)[k + 1],
    decreases l.len(),
{
    lemma_boundaries_basic::<P>(l);
    if l.len() > 0 {
        lemma_boundaries_increasing::<P>(l.drop_last());
        let b0 = boundaries::<P>(l.drop_last());
        if is_close::<P>(l.last()) {
            assert(boundaries::<P>(l) == b0.push(l.len() as int));
            assert forall|k: int| 0 <= k < boundaries::<P>(l).len() - 1 implies #[trigger] boundaries::<P>(l)[k] < boundaries::<P>(l)[k + 1] by {
                if k + 1 < b0.len() { assert(b0.push(l.len() as int)[k] == b0[k] && b0.push(l.len() as int)[k + 1] == b0[k + 1]); }
                else { assert(b0.push(l.len() as int)[k] == b0[k] && b0[k] <= l.len() - 1); }
            }
        }
    }
}

/// The trigger looked up from a position of the prefix is the prefix's.
pub proof fn lemma_group_trigger_prefix<P: LogProtocol>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>, upto: int)
    requires log_grows::<P>(l, l2), 0 <= upto <= l.len(),
    ensures group_trigger::<P>(l2, upto) == group_trigger::<P>(l, upto),
    decreases upto,
{
    if upto > 0 {
        assert(l2.take(l.len() as int)[upto - 1] == l[upto - 1]);
        assert(l2[upto - 1] == l[upto - 1]);
        lemma_group_trigger_prefix::<P>(l, l2, upto - 1);
    }
}

/// The boundaries of a prefix are a prefix of the boundaries.
pub proof fn lemma_boundaries_prefix<P: LogProtocol>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>)
    requires log_grows::<P>(l, l2),
    ensures
        boundaries::<P>(l2).len() >= boundaries::<P>(l).len(),
        forall|k: int| 0 <= k < boundaries::<P>(l).len() ==> #[trigger] boundaries::<P>(l2)[k] == boundaries::<P>(l)[k],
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
        lemma_boundaries_prefix::<P>(l, l1);
        let b1 = boundaries::<P>(l1);
        if is_close::<P>(l2.last()) {
            assert(boundaries::<P>(l2) == b1.push(l2.len() as int));
            assert forall|k: int| 0 <= k < boundaries::<P>(l).len() implies #[trigger] boundaries::<P>(l2)[k] == boundaries::<P>(l)[k] by {
                assert(b1.push(l2.len() as int)[k] == b1[k]);
            }
        } else {
            assert(boundaries::<P>(l2) == b1);
        }
    }
}

/// The group trigger is an entry of the log.
pub proof fn lemma_group_trigger_at<P: LogProtocol>(l: Seq<Entry<P>>, upto: int)
    requires 0 <= upto <= l.len(),
    ensures group_trigger::<P>(l, upto) is Some ==> exists|q: int| 0 <= q < upto && #[trigger] l[q] == group_trigger::<P>(l, upto).unwrap(),
    decreases upto,
{
    if upto > 0 { lemma_group_trigger_at::<P>(l, upto - 1); }
}

/// The trigger is found by walking back over non-openers (closes, marks, writes, sends).
pub proof fn lemma_group_trigger_back<P: LogProtocol>(l: Seq<Entry<P>>, upto: int, lo: int)
    requires 0 <= lo <= upto <= l.len(), forall|k: int| lo <= k < upto ==> !is_opener::<P>(#[trigger] l[k]),
    ensures group_trigger::<P>(l, upto) == group_trigger::<P>(l, lo),
    decreases upto - lo,
{
    if lo < upto { lemma_group_trigger_back::<P>(l, upto - 1, lo); }
}

/// Openers only at boundaries (W1 of a protocol's `wf`).
pub open spec fn openers_at_boundaries<P: LogProtocol>(l: Seq<Entry<P>>) -> bool {
    forall|k: int| 0 <= k < l.len() && is_opener::<P>(#[trigger] l[k]) ==> is_boundary::<P>(l, k)
}

// ---------------------------------------------------------------
// Witnesses under growth
// ---------------------------------------------------------------

/// A states witness is a fact about a prefix: it survives any growth.
pub proof fn lemma_seg_states_grow<P: LogProtocol>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>, k0: int, w: Witness<P>)
    requires seg_states_at::<P>(l, k0, w), log_grows::<P>(l, l2),
    ensures seg_states_at::<P>(l2, k0, w),
{
    lemma_boundaries_prefix::<P>(l, l2);
    lemma_boundaries_basic::<P>(l);
    let b = boundaries::<P>(l);
    assert(boundaries::<P>(l2)[k0] == b[k0] && boundaries::<P>(l2)[k0 + 1] == b[k0 + 1]);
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

/// A push keeps a trigger witness: a closed segment's is a prefix fact; the open
/// segment's becomes closed at a `Close`, stays at a passive entry, and cannot exist
/// when an opener is pushed (the log is closed then).
pub proof fn lemma_seg_trigger_push<P: LogProtocol>(l: Seq<Entry<P>>, e: Entry<P>, k0: int, w: Witness<P>)
    requires seg_trigger_at::<P>(l, k0, w), is_opener::<P>(e) ==> fully_closed::<P>(l),
    ensures seg_trigger_at::<P>(l.push(e), k0, w),
{
    let l2 = l.push(e);
    let b = boundaries::<P>(l);
    lemma_log_grows_push::<P>(l, e);
    lemma_boundaries_prefix::<P>(l, l2);
    lemma_boundaries_basic::<P>(l);
    lemma_boundaries_increasing::<P>(l);
    assert(l2.drop_last() =~= l);
    if k0 + 1 < b.len() {
        assert(boundaries::<P>(l2)[k0] == b[k0] && boundaries::<P>(l2)[k0 + 1] == b[k0 + 1]);
        assert(seg_upto::<P>(l2, k0) == b[k0 + 1] - 1);
        lemma_group_trigger_prefix::<P>(l, l2, b[k0 + 1] - 1);
    } else {
        assert(k0 == b.len() - 1 && !fully_closed::<P>(l));
        if is_opener::<P>(e) {
            assert(false);
        } else if is_close::<P>(e) {
            assert(boundaries::<P>(l2) == b.push(l2.len() as int));
            assert(boundaries::<P>(l2)[k0] == b[k0] && boundaries::<P>(l2)[k0 + 1] == l2.len());
            assert(seg_upto::<P>(l2, k0) == l.len());
            lemma_group_trigger_prefix::<P>(l, l2, l.len() as int);
        } else {
            assert(boundaries::<P>(l2) == b);
            lemma_last_boundary_push::<P>(l, e);
            lemma_last_boundary_is_boundary::<P>(l);
            assert(!fully_closed::<P>(l2));
            assert(seg_upto::<P>(l2, k0) == l2.len());
            assert(group_trigger::<P>(l2, l2.len() as int) == group_trigger::<P>(l2, l.len() as int));
            lemma_group_trigger_prefix::<P>(l, l2, l.len() as int);
        }
    }
}

/// A push keeps every witness (the automatic form: every ghost helper). An opener is
/// pushed only onto a closed log.
pub broadcast proof fn lemma_outs_push_auto<P: LogProtocol, O>(outs: Seq<O>, l: Seq<Entry<P>>, e: Entry<P>, f: spec_fn(O) -> Witness<P>)
    requires outs_ok::<P, O>(outs, l, f), is_opener::<P>(e) ==> fully_closed::<P>(l),
    ensures #[trigger] outs_ok::<P, O>(outs, l.push(e), f),
{
    reveal(outs_ok);
    lemma_log_grows_push::<P>(l, e);
    assert forall|k: int| 0 <= k < outs.len() implies out_ok::<P>(l.push(e), f(#[trigger] outs[k])) by {
        let w = f(outs[k]);
        assert(out_ok::<P>(l, w));
        let q = choose|q: int| #[trigger] out_at::<P>(l, q, w);
        if seg_states_at::<P>(l, q, w) {
            lemma_seg_states_grow::<P>(l, l.push(e), q, w);
        } else {
            lemma_seg_trigger_push::<P>(l, e, q, w);
        }
        assert(out_at::<P>(l.push(e), q, w));
    }
}

/// Growth of the log keeps every witness, when the grown log's openers sit at
/// boundaries (what a protocol's `wf` gives: the rewrites that grow the log by several entries).
pub proof fn lemma_outs_grow<P: LogProtocol, O>(outs: Seq<O>, l: Seq<Entry<P>>, l2: Seq<Entry<P>>, f: spec_fn(O) -> Witness<P>)
    requires outs_ok::<P, O>(outs, l, f), log_grows::<P>(l, l2), openers_at_boundaries::<P>(l2),
    ensures outs_ok::<P, O>(outs, l2, f),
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
        assert(openers_at_boundaries::<P>(l1)) by {
            assert forall|k: int| 0 <= k < l1.len() && is_opener::<P>(#[trigger] l1[k]) implies is_boundary::<P>(l1, k) by {
                assert(l2[k] == l1[k]);
                assert(is_boundary::<P>(l2, k));
                assert(l2 =~= l1.push(e));
                lemma_is_boundary_push::<P>(l1, e, k);
            }
        }
        lemma_outs_grow::<P, O>(outs, l, l1, f);
        if is_opener::<P>(e) {
            assert(is_boundary::<P>(l2, l1.len() as int));
            assert(l2 =~= l1.push(e));
            lemma_is_boundary_push::<P>(l1, e, l1.len() as int);
            lemma_boundary_le_last_boundary::<P>(l1, l1.len() as int);
            lemma_last_boundary_is_boundary::<P>(l1);
            assert(fully_closed::<P>(l1));
        }
        lemma_outs_push_auto::<P, O>(outs, l1, e, f);
        assert(l2 == l1.push(e));
    }
}

/// No outputs: nothing to witness.
pub proof fn lemma_outs_empty<P: LogProtocol, O>(l: Seq<Entry<P>>, f: spec_fn(O) -> Witness<P>)
    ensures outs_ok::<P, O>(Seq::<O>::empty(), l, f),
{
    reveal(outs_ok);
}

/// One more output, witnessed.
pub proof fn lemma_outs_push_out<P: LogProtocol, O>(outs: Seq<O>, l: Seq<Entry<P>>, r: O, f: spec_fn(O) -> Witness<P>)
    requires outs_ok::<P, O>(outs, l, f), out_ok::<P>(l, f(r)),
    ensures outs_ok::<P, O>(outs.push(r), l, f),
{
    reveal(outs_ok);
    assert forall|k: int| 0 <= k < outs.push(r).len() implies out_ok::<P>(l, f(#[trigger] outs.push(r)[k])) by {
        if k < outs.len() { assert(outs.push(r)[k] == outs[k]); }
    }
}

/// Outputs appended to witnessed ones, each witnessed: all witnessed.
pub proof fn lemma_outs_extend<P: LogProtocol, O>(outs0: Seq<O>, outs: Seq<O>, l: Seq<Entry<P>>, f: spec_fn(O) -> Witness<P>)
    requires
        outs_ok::<P, O>(outs0, l, f),
        outs.len() >= outs0.len(), outs.take(outs0.len() as int) == outs0,
        forall|t: int| outs0.len() <= t < outs.len() ==> out_ok::<P>(l, f(#[trigger] outs[t])),
    ensures outs_ok::<P, O>(outs, l, f),
{
    reveal(outs_ok);
    assert forall|k: int| 0 <= k < outs.len() implies out_ok::<P>(l, f(#[trigger] outs[k])) by {
        if k < outs0.len() { assert(outs.take(outs0.len() as int)[k] == outs[k]); assert(outs0[k] == outs[k]); }
    }
}

/// The segment just closed has the states of `w`: the log ends with a `Close`, the
/// segment's start state (the last boundary before it) and the log's replay satisfy `states`.
pub proof fn lemma_states_out_closed<P: LogProtocol>(l: Seq<Entry<P>>, w: Witness<P>)
    requires
        l.len() > 0, is_close::<P>(l.last()),
        (w.states)(replay::<P>(l.drop_last().take(last_boundary::<P>(l.drop_last()))), replay::<P>(l)),
    ensures out_ok::<P>(l, w),
{
    let l0 = l.drop_last();
    lemma_boundaries_basic::<P>(l0);
    lemma_boundaries_basic::<P>(l);
    let b0 = boundaries::<P>(l0);
    let b = boundaries::<P>(l);
    assert(b == b0.push(l.len() as int));
    let k0 = b0.len() - 1;
    assert(b[k0] == b0[k0] && b0[k0] <= last_boundary::<P>(l0));
    lemma_last_boundary_is_boundary::<P>(l0);
    assert(b[k0 + 1] == l.len());
    assert(l.take(l.len() as int) =~= l);
    assert(l.take(b[k0]) =~= l0.take(b[k0])) by {
        assert forall|i: int| 0 <= i < b[k0] implies #[trigger] l.take(b[k0])[i] == l0.take(b[k0])[i] by {}
    }
    // marks may follow the last Close of `l0`: passive
    lemma_replay_over_marks::<P>(l0, b0[k0], last_boundary::<P>(l0));
    assert(replay::<P>(l.take(b[k0])) == replay::<P>(l0.take(last_boundary::<P>(l0))));
    assert(seg_states_at::<P>(l, k0, w));
    assert(out_at::<P>(l, k0, w));
}

/// The log's trigger has `w`'s trigger: it witnesses the output, in the open segment
/// when there is one, else (the log closed) in the last closed segment.
pub proof fn lemma_trigger_out_now<P: LogProtocol>(l: Seq<Entry<P>>, w: Witness<P>)
    requires group_trigger::<P>(l, l.len() as int) is Some, (w.trigger)(group_trigger::<P>(l, l.len() as int).unwrap()),
    ensures out_ok::<P>(l, w),
{
    let b = boundaries::<P>(l);
    lemma_boundaries_basic::<P>(l);
    lemma_boundaries_increasing::<P>(l);
    lemma_last_boundary_is_boundary::<P>(l);
    assert(l.len() > 0);
    if !fully_closed::<P>(l) {
        let k0 = b.len() - 1;
        assert(seg_upto::<P>(l, k0) == l.len());
        assert(seg_trigger_at::<P>(l, k0, w));
        assert(out_at::<P>(l, k0, w));
    } else {
        // the log is closed: past its last Close only marks follow, so the trigger is
        // the last closed segment's
        let bl = b.last();
        assert forall|k: int| bl <= k < l.len() implies !is_opener::<P>(#[trigger] l[k]) by {
            if k >= bl { assert(crate::protocol::ghost_log_core::is_mark(l[k])); }
        }
        if b.len() == 1 {
            assert(bl == 0);
            lemma_group_trigger_back::<P>(l, l.len() as int, 0);
            assert(false);
        }
        lemma_boundaries_closes::<P>(l);
        assert(is_close::<P>(l[bl - 1]));
        assert forall|k: int| bl - 1 <= k < l.len() implies !is_opener::<P>(#[trigger] l[k]) by {}
        lemma_group_trigger_back::<P>(l, l.len() as int, bl - 1);
        let k0 = b.len() - 2;
        assert(seg_upto::<P>(l, k0) == bl - 1);
        assert(b[k0] < b[k0 + 1]);
        assert(seg_trigger_at::<P>(l, k0, w));
        assert(out_at::<P>(l, k0, w));
    }
}

/// Dropping a trailing opener that triggers no output's witness keeps every witness:
/// a closed segment's is a prefix fact, and the open segment's trigger would be that opener.
pub proof fn lemma_outs_drop_opener<P: LogProtocol, O>(outs: Seq<O>, l0: Seq<Entry<P>>, l: Seq<Entry<P>>, f: spec_fn(O) -> Witness<P>)
    requires
        outs_ok::<P, O>(outs, l, f), dangling_opener::<P>(l, l0), fully_closed::<P>(l0),
        forall|k: int| 0 <= k < outs.len() ==> !(f(#[trigger] outs[k]).trigger)(l.last()),
    ensures outs_ok::<P, O>(outs, l0, f),
{
    reveal(outs_ok);
    let e = l.last();
    assert(l == l0.push(e));
    assert(!is_close::<P>(e)) by { assert(is_opener::<P>(e)); }
    assert(l.take(l0.len() as int) =~= l0);
    assert(log_grows::<P>(l0, l));
    lemma_boundaries_basic::<P>(l0);
    lemma_boundaries_increasing::<P>(l0);
    assert(boundaries::<P>(l) == boundaries::<P>(l0));
    let b = boundaries::<P>(l0);
    assert forall|k: int| 0 <= k < outs.len() implies out_ok::<P>(l0, f(#[trigger] outs[k])) by {
        let w = f(outs[k]);
        assert(out_ok::<P>(l, w));
        let q = choose|q: int| #[trigger] out_at::<P>(l, q, w);
        if seg_states_at::<P>(l, q, w) {
            assert(l.take(b[q]) =~= l0.take(b[q])) by {
                assert forall|i: int| 0 <= i < b[q] implies #[trigger] l.take(b[q])[i] == l0.take(b[q])[i] by {}
            }
            assert(l.take(b[q + 1]) =~= l0.take(b[q + 1])) by {
                assert forall|i: int| 0 <= i < b[q + 1] implies #[trigger] l.take(b[q + 1])[i] == l0.take(b[q + 1])[i] by {}
            }
            assert(seg_states_at::<P>(l0, q, w));
        } else {
            if q + 1 < b.len() {
                assert(seg_upto::<P>(l, q) == b[q + 1] - 1 && seg_upto::<P>(l0, q) == b[q + 1] - 1);
                lemma_group_trigger_prefix::<P>(l0, l, b[q + 1] - 1);
                assert(b[q] < b[q + 1]);
                assert(seg_trigger_at::<P>(l0, q, w));
            } else {
                // the open segment's trigger is the opener just pushed: no witness
                assert(seg_upto::<P>(l, q) == l.len());
                assert(group_trigger::<P>(l, l.len() as int) == Some(e));
                assert(false);
            }
        }
        assert(out_at::<P>(l0, q, w));
    }
}

} // verus!

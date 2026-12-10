//! [experiment] Whole closed segments, recorded one event at a time under a permission.
//!
//! `GLog::extend_closed` appends a run of closed segments that are shown legal together. `record_closed` below
//! appends the same run with the handle's event operations only: for each segment it gives the permission first
//! (`open_with`, or `certify_with` for a segment that has no opener of its own), then records each write as the
//! permission's next write (`set_next`), each message as its next message (`send`), and closes with nothing left
//! to show (`close_done`); a mark between segments is recorded by `mark`. So the whole-segment form is a short
//! way of writing the event-by-event form, and every event a case records that way is an event of a permission.
//!
//! Two things `extend_closed` accepts cannot be recorded by the event operations, and `record_closed` asks that
//! the run has neither (`marks_plain`): a mark inside a segment, and a mark in the direction its protocol does
//! not declare.
//!
//! This module uses the handle through its public operations only.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol, replay_from, log_inv_from, refines_from, segment_refines_from, fully_closed,
    is_opener, is_close, is_mark, mark_of, mark_entry, close_label, is_boundary, adjacent_boundaries, last_boundary, sends_between,
    group_trigger, lemma_is_boundary_take, lemma_last_boundary_is_boundary, lemma_replay_from_push_set, lemma_replay_from_push_passive};
use crate::protocol::ghost_log_local::{LocalInv, wf, seg_sends, lemma_fully_closed_props_from, lemma_seg_open_from, lemma_seg_set_from,
    lemma_seg_send_from};
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::ghost_log_handle::{GLog, apply_all, pre_if, lemma_after_pre};

verus! {

/// The writes recorded in positions `[k, j)`, in order.
pub open spec fn sets_from<P: LogProtocol>(l: Seq<Entry<P>>, k: int, j: int) -> Seq<(P::Field, P::Value)>
    decreases j - k,
{
    if k >= j {
        Seq::<(P::Field, P::Value)>::empty()
    } else {
        match l[k] {
            Entry::Set(f, v) => seq![(f, v)] + sets_from::<P>(l, k + 1, j),
            _ => sets_from::<P>(l, k + 1, j),
        }
    }
}

/// The position of the first `Close` at or after `k` (the length if there is none).
pub open spec fn next_close<P: LogProtocol>(l: Seq<Entry<P>>, k: int) -> int
    decreases l.len() - k,
{
    if k >= l.len() { l.len() as int } else if is_close(l[k]) { k } else { next_close::<P>(l, k + 1) }
}

/// From position `from` on, every mark sits at a boundary and is in its protocol's direction: the marks the
/// handle's `mark` records.
pub open spec fn marks_plain<P: LogProtocol>(l: Seq<Entry<P>>, from: int) -> bool {
    forall|t: int| from <= t < l.len() && is_mark(#[trigger] l[t]) ==> is_boundary(l, t) && l[t] == mark_entry::<P>(mark_of(l[t]))
}

proof fn lemma_next_close<P: LogProtocol>(l: Seq<Entry<P>>, k: int)
    requires 0 <= k <= l.len(),
    ensures
        k <= next_close::<P>(l, k) <= l.len(),
        forall|t: int| k <= t < next_close::<P>(l, k) ==> !is_close(#[trigger] l[t]),
        next_close::<P>(l, k) < l.len() ==> is_close(l[next_close::<P>(l, k)]),
    decreases l.len() - k,
{
    if k < l.len() && !is_close(l[k]) {
        lemma_next_close::<P>(l, k + 1);
    }
}

/// Inside a segment that starts at `i` with something other than a mark, no position is a boundary.
proof fn lemma_no_inner_boundary<P: LogProtocol>(l: Seq<Entry<P>>, i: int, t: int)
    requires 0 <= i < t <= l.len(), !is_mark(l[i]), forall|u: int| i <= u < t ==> !is_close(#[trigger] l[u]),
    ensures !is_boundary(l, t),
    decreases t - i,
{
    assert(!is_close(l[t - 1]));
    if t - 1 > i {
        lemma_no_inner_boundary::<P>(l, i, t - 1);
    }
}

/// With no `Close` in `[i, t)` and no mark at `i`, the closed prefix of the first `t` records ends at `i` or below.
proof fn lemma_last_boundary_low<P: LogProtocol>(l: Seq<Entry<P>>, i: int, t: int)
    requires 0 <= i < t <= l.len(), !is_mark(l[i]), forall|u: int| i <= u < t ==> !is_close(#[trigger] l[u]),
    ensures last_boundary::<P>(l.take(t)) <= i,
    decreases t - i,
{
    let x = l.take(t);
    assert(x.last() == l[t - 1]);
    assert(!is_close(l[t - 1]));
    assert(x.drop_last() =~= l.take(t - 1));
    if t - 1 == i {
        lemma_last_boundary_is_boundary::<P>(l.take(i));
    } else {
        lemma_last_boundary_low::<P>(l, i, t - 1);
    }
}

/// The writes of `[k, j)` lead from the state at `k` to the state at `j`.
proof fn lemma_apply_sets<P: LogProtocol>(s0: P::State, l: Seq<Entry<P>>, k: int, j: int)
    requires 0 <= k <= j <= l.len(),
    ensures apply_all::<P>(replay_from::<P>(s0, l.take(k)), sets_from::<P>(l, k, j)) == replay_from::<P>(s0, l.take(j)),
    decreases j - k,
{
    if k < j {
        assert(l.take(k + 1) =~= l.take(k).push(l[k]));
        let s = replay_from::<P>(s0, l.take(k));
        if let Entry::Set(f, v) = l[k] {
            lemma_replay_from_push_set::<P>(s0, l.take(k), f, v);
            lemma_after_pre::<P>(s, true, f, v, sets_from::<P>(l, k + 1, j));
            assert(sets_from::<P>(l, k, j) == pre_if::<P>(true, f, v, sets_from::<P>(l, k + 1, j)));
        } else {
            lemma_replay_from_push_passive::<P>(s0, l.take(k), l[k]);
        }
        lemma_apply_sets::<P>(s0, l, k + 1, j);
    }
}

/// The messages of `[i, k)` are the first messages of `[i, j)`.
proof fn lemma_sends_prefix<P: LogProtocol>(l: Seq<Entry<P>>, i: int, k: int, j: int)
    requires 0 <= i <= k <= j <= l.len(),
    ensures
        sends_between::<P>(l, i, k).len() <= sends_between::<P>(l, i, j).len(),
        sends_between::<P>(l, i, j).take(sends_between::<P>(l, i, k).len() as int) == sends_between::<P>(l, i, k),
    decreases j - k,
{
    if k == j {
        assert(sends_between::<P>(l, i, j).take(sends_between::<P>(l, i, j).len() as int) =~= sends_between::<P>(l, i, j));
    } else {
        lemma_sends_prefix::<P>(l, i, k, j - 1);
        let a = sends_between::<P>(l, i, k);
        let b = sends_between::<P>(l, i, j - 1);
        assert(b.take(a.len() as int) == a);
        assert(sends_between::<P>(l, i, j).take(a.len() as int) =~= b.take(a.len() as int));
    }
}

/// With no opener in `[a, t)`, the group's trigger at `t` is the one at `a`.
proof fn lemma_trigger_same<P: LogProtocol>(l: Seq<Entry<P>>, a: int, t: int)
    requires 0 <= a <= t <= l.len(), forall|u: int| a <= u < t ==> !is_opener(#[trigger] l[u]),
    ensures group_trigger::<P>(l, t) == group_trigger::<P>(l, a),
    decreases t - a,
{
    if a < t {
        assert(!is_opener(l[t - 1]));
        lemma_trigger_same::<P>(l, a, t - 1);
    }
}

/// A prefix has the triggers of the log.
proof fn lemma_trigger_prefix<P: LogProtocol>(l: Seq<Entry<P>>, b: int, k: int)
    requires 0 <= k <= b <= l.len(),
    ensures group_trigger::<P>(l.take(b), k) == group_trigger::<P>(l, k),
    decreases k,
{
    if k > 0 {
        assert(l.take(b)[k - 1] == l[k - 1]);
        lemma_trigger_prefix::<P>(l, b, k - 1);
    }
}

/// The rest of one segment, `[k, j)` of `[i, j)`, recorded event by event under the segment's permission.
proof fn seg_tail<P: LocalInv>(tracked g: &mut GLog<P>, l: Seq<Entry<P>>, i: int, j: int, k: int, perm: Perm<P>)
    requires
        0 <= i <= k < j <= l.len(),
        is_close(l[j - 1]),
        forall|t: int| k <= t < j - 1 ==> !is_close(#[trigger] l[t]),
        forall|t: int| k <= t < j ==> !is_opener(#[trigger] l[t]) && !is_mark(l[t]),
        old(g)@ == l.take(k),
        old(g).perm() == Some(perm),
        old(g).owed() == Some(sets_from::<P>(l, k, j)),
        seg_sends::<P>(old(g)@) == sends_between::<P>(l, i, k),
        perm.sends == sends_between::<P>(l, i, j),
        perm.label == close_label(l[j - 1]),
    ensures
        g@ == l.take(j), g.perm() is None, fully_closed::<P>(g@),
        g.consts() == old(g).consts(), g.start() == old(g).start(),
    decreases j - k,
{
    let e = l[k];
    g.lemma_ok();
    assert(l.take(k).push(e) =~= l.take(k + 1));
    match e {
        Entry::Set(f, v) => {
            assert(k < j - 1);
            assert(sets_from::<P>(l, k, j) == seq![(f, v)] + sets_from::<P>(l, k + 1, j));
            assert((seq![(f, v)] + sets_from::<P>(l, k + 1, j)).drop_first() =~= sets_from::<P>(l, k + 1, j));
            lemma_seg_set_from::<P>(g.start(), g@, f, v, g.consts());
            g.set_next(f, v);
            assert(sends_between::<P>(l, i, k + 1) == sends_between::<P>(l, i, k));
            seg_tail::<P>(g, l, i, j, k + 1, perm);
        },
        Entry::Send(d, m) => {
            assert(k < j - 1);
            lemma_sends_prefix::<P>(l, i, k, j);
            lemma_sends_prefix::<P>(l, i, k + 1, j);
            assert(sends_between::<P>(l, i, k + 1) == sends_between::<P>(l, i, k).push(m));
            let n = sends_between::<P>(l, i, k).len() as int;
            assert(sends_between::<P>(l, i, j).take(n + 1)[n] == m);
            lemma_seg_send_from::<P>(g.start(), g@, d, m, g.consts());
            g.send(d, m);
            assert(sets_from::<P>(l, k, j) == sets_from::<P>(l, k + 1, j));
            seg_tail::<P>(g, l, i, j, k + 1, perm);
        },
        Entry::Close(lab) => {
            assert(k == j - 1);
            assert(sets_from::<P>(l, k + 1, j) =~= Seq::<(P::Field, P::Value)>::empty());
            assert(sets_from::<P>(l, k, j) =~= Seq::<(P::Field, P::Value)>::empty());
            assert(sends_between::<P>(l, i, j) == sends_between::<P>(l, i, k));
            g.close_done();
        },
        _ => {
            assert(is_opener(e) || is_mark(e));
        },
    }
}

/// The segment that starts at the boundary `i` (not a mark) of a closed, legal log: where it ends, what it holds
/// (no mark from `k` on), and that it is an action with the trigger its label fits.
pub open spec fn seg_facts<P: LocalInv>(s0: P::State, c: P::Consts, l: Seq<Entry<P>>, i: int, k: int, j: int) -> bool {
    &&& 0 <= i < j <= l.len()
    &&& is_close(l[j - 1])
    &&& forall|t: int| i <= t < j - 1 ==> !is_close(#[trigger] l[t])
    &&& forall|t: int| i < t < j ==> !is_opener(#[trigger] l[t]) && (t >= k ==> !is_mark(l[t]))
    &&& P::action_holds(close_label(l[j - 1]), replay_from::<P>(s0, l.take(i)), replay_from::<P>(s0, l.take(j)), c, sends_between::<P>(l, i, j))
    &&& P::label_compatible(close_label::<P>(l[j - 1]), group_trigger::<P>(l, j - 1))
    &&& apply_all::<P>(replay_from::<P>(s0, l.take(i)), sets_from::<P>(l, i, j)) == replay_from::<P>(s0, l.take(j))
}

proof fn lemma_seg_facts<P: LocalInv>(s0: P::State, c: P::Consts, l: Seq<Entry<P>>, i: int, k: int)
    requires
        0 <= i < l.len(), i <= k, is_boundary(l, i), !is_mark(l[i]),
        log_inv_from::<P>(s0, l, c), wf::<P>(l), fully_closed::<P>(l), marks_plain::<P>(l, k),
    ensures seg_facts::<P>(s0, c, l, i, k, next_close::<P>(l, i) + 1),
{
    lemma_next_close::<P>(l, i);
    let nc = next_close::<P>(l, i);
    if nc >= l.len() {
        lemma_last_boundary_low::<P>(l, i, l.len() as int);
        assert(l.take(l.len() as int) =~= l);
        assert(false);
    }
    let j = nc + 1;
    assert(adjacent_boundaries(l, i, j));
    assert(l.take(last_boundary(l)) =~= l);
    assert(segment_refines_from::<P>(s0, l, i, j, c)) by { reveal(refines_from); }
    assert forall|t: int| i < t < j implies !is_opener(#[trigger] l[t]) && (t >= k ==> !is_mark(l[t])) by {
        lemma_no_inner_boundary::<P>(l, i, t);
    }
    lemma_apply_sets::<P>(s0, l, i, j);
    assert(is_close(l[j - 1]));
}

/// One segment, `[i, j)`, recorded event by event: the permission first, then its events.
proof fn record_segment<P: LocalInv>(tracked g: &mut GLog<P>, l: Seq<Entry<P>>, i: int, j: int)
    requires
        old(g)@ == l.take(i), fully_closed::<P>(old(g)@), old(g).perm() is None,
        !is_mark(l[i]),
        seg_facts::<P>(old(g).start(), old(g).consts(), l, i, i, j),
    ensures
        g@ == l.take(j), g.perm() is None, fully_closed::<P>(g@),
        g.consts() == old(g).consts(), g.start() == old(g).start(),
{
    let l0 = g@;
    let s0 = g.start();
    let c = g.consts();
    let e0 = l[i];
    g.lemma_ok();
    let perm = Perm::<P> { label: close_label(l[j - 1]), post: replay_from::<P>(s0, l.take(j)), sends: sends_between::<P>(l, i, j) };
    lemma_fully_closed_props_from::<P>(s0, l0);
    assert(sends_between::<P>(l, i, i) =~= Seq::<P::Msg>::empty());
    if is_opener(e0) {
        assert(i + 1 <= j - 1);
        lemma_trigger_same::<P>(l, i + 1, j - 1);
        assert(group_trigger::<P>(l, i + 1) == Some(e0));
        assert(sets_from::<P>(l, i, j) == sets_from::<P>(l, i + 1, j));
        lemma_seg_open_from::<P>(s0, l0, e0, c);
        g.open_with(e0, perm, sets_from::<P>(l, i, j));
        assert(g@ =~= l.take(i + 1));
        assert(sends_between::<P>(l, i, i + 1) =~= Seq::<P::Msg>::empty());
        seg_tail::<P>(g, l, i, j, i + 1, perm);
    } else {
        lemma_trigger_same::<P>(l, i, j - 1);
        lemma_trigger_prefix::<P>(l, i, i);
        assert(l0.take(last_boundary::<P>(l0)) =~= l0);
        assert(perm.sends.take(0) =~= Seq::<P::Msg>::empty());
        g.certify_with(perm, sets_from::<P>(l, i, j));
        seg_tail::<P>(g, l, i, j, i, perm);
    }
}

/// A run with no mark in it satisfies `marks_plain` on any log.
pub proof fn lemma_marks_plain_none<P: LogProtocol>(l0: Seq<Entry<P>>, es: Seq<Entry<P>>)
    requires forall|k: int| 0 <= k < es.len() ==> !is_mark(#[trigger] es[k]),
    ensures marks_plain::<P>(l0 + es, l0.len() as int),
{
    assert forall|t: int| l0.len() <= t < (l0 + es).len() && is_mark(#[trigger] (l0 + es)[t]) implies false by {
        assert((l0 + es)[t] == es[t - l0.len()]);
    }
}

/// A run of closed segments, shown legal together, recorded with the handle's event operations: the result is
/// what `GLog::extend_closed` gives.
pub proof fn record_closed<P: LocalInv>(tracked g: &mut GLog<P>, es: Seq<Entry<P>>)
    requires
        fully_closed::<P>(old(g)@),
        log_inv_from::<P>(old(g).start(), old(g)@ + es, old(g).consts()), wf::<P>(old(g)@ + es), fully_closed::<P>(old(g)@ + es),
        marks_plain::<P>(old(g)@ + es, old(g)@.len() as int),
    ensures *g == GLog::<P>::spec_of_from(old(g).start(), old(g)@ + es, old(g).consts()),
    decreases es.len(),
{
    if g.perm() is Some {
        lemma_fully_closed_props_from::<P>(g.start(), g@);
        g.drop_cert();
    }
    let l0 = g@;
    let l = l0 + es;
    let i = l0.len() as int;
    if es.len() == 0 {
        assert(l =~= l0);
        GLog::<P>::lemma_of_view_from(*g);
    } else {
        let e0 = l[i];
        assert(l.take(i) =~= l0);
        if is_mark(e0) {
            g.mark(mark_of(e0));
            assert(g@ =~= l.take(i + 1));
            assert(g@.drop_last() =~= l0);
            assert(fully_closed::<P>(g@));
            let es2 = es.drop_first();
            assert(g@ + es2 =~= l);
            record_closed::<P>(g, es2);
        } else {
            let j = next_close::<P>(l, i) + 1;
            lemma_last_boundary_is_boundary::<P>(l0);
            lemma_is_boundary_take::<P>(l, i, i);
            lemma_seg_facts::<P>(g.start(), g.consts(), l, i, i);
            record_segment::<P>(g, l, i, j);
            let es2 = es.skip(j - i);
            assert(g@ + es2 =~= l);
            record_closed::<P>(g, es2);
        }
    }
}

/// A boundary of a log is at or below its last one.
proof fn lemma_boundary_le_last<P: LogProtocol>(l: Seq<Entry<P>>, t: int)
    requires 0 <= t <= l.len(), is_boundary(l, t),
    ensures t <= last_boundary::<P>(l),
    decreases l.len(),
{
    if l.len() > 0 {
        let dl = l.drop_last();
        lemma_last_boundary_is_boundary::<P>(dl);
        assert(dl =~= l.take(l.len() - 1));
        if t == l.len() {
            if !is_close(l.last()) {
                assert(is_mark(l[t - 1]) && is_boundary(l, t - 1));
                lemma_is_boundary_take::<P>(l, l.len() - 1, t - 1);
                lemma_boundary_le_last::<P>(dl, t - 1);
            }
        } else {
            lemma_is_boundary_take::<P>(l, l.len() - 1, t);
            lemma_boundary_le_last::<P>(dl, t);
        }
    }
}

/// A prefix has the messages of the log.
proof fn lemma_sends_take<P: LogProtocol>(l: Seq<Entry<P>>, b: int, lo: int, hi: int)
    requires 0 <= lo <= hi <= b <= l.len(),
    ensures sends_between::<P>(l.take(b), lo, hi) == sends_between::<P>(l, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        assert(l.take(b)[hi - 1] == l[hi - 1]);
        lemma_sends_take::<P>(l, b, lo, hi - 1);
    }
}

/// The log extended to a closed `l2`, shown legal as a whole, recorded with the handle's event operations: the
/// result is what `GLog::extend_to` gives. The open segment the handle may hold has recorded no message yet; it
/// gets its permission here, before its remaining events, and the segments after it are recorded by
/// `record_closed`.
pub proof fn record_to<P: LocalInv>(tracked g: &mut GLog<P>, l2: Seq<Entry<P>>)
    requires
        old(g)@.is_prefix_of(l2),
        log_inv_from::<P>(old(g).start(), l2, old(g).consts()), wf::<P>(l2), fully_closed::<P>(l2),
        seg_sends::<P>(old(g)@) == Seq::<P::Msg>::empty(),
        marks_plain::<P>(l2, old(g)@.len() as int),
    ensures *g == GLog::<P>::spec_of_from(old(g).start(), l2, old(g).consts()),
{
    let l0 = g@;
    let s0 = g.start();
    let c = g.consts();
    let k = l0.len() as int;
    let i = last_boundary::<P>(l0);
    assert(l2.take(k) =~= l0);
    lemma_last_boundary_is_boundary::<P>(l0);
    if i == k {
        let es = l2.skip(k);
        assert(l0 + es =~= l2);
        record_closed::<P>(g, es);
    } else {
        if g.perm() is Some {
            g.drop_cert();
        }
        lemma_is_boundary_take::<P>(l2, k, i);
        if is_mark(l2[i]) {
            assert(l0[i] == l2[i]);
            assert(is_boundary(l2, i + 1));
            lemma_is_boundary_take::<P>(l2, k, i + 1);
            lemma_boundary_le_last::<P>(l0, i + 1);
        }
        lemma_seg_facts::<P>(s0, c, l2, i, k);
        lemma_next_close::<P>(l2, i);
        let nc = next_close::<P>(l2, i);
        let j = nc + 1;
        if nc < k {
            assert(is_boundary(l2, nc + 1));
            lemma_is_boundary_take::<P>(l2, k, nc + 1);
            lemma_boundary_le_last::<P>(l0, nc + 1);
        }
        let perm = Perm::<P> { label: close_label(l2[j - 1]), post: replay_from::<P>(s0, l2.take(j)), sends: sends_between::<P>(l2, i, j) };
        assert(l0.take(i) =~= l2.take(i));
        lemma_trigger_same::<P>(l2, k, j - 1);
        lemma_trigger_prefix::<P>(l2, k, k);
        assert(perm.sends.take(0) =~= Seq::<P::Msg>::empty());
        lemma_apply_sets::<P>(s0, l2, k, j);
        g.certify_with(perm, sets_from::<P>(l2, k, j));
        lemma_sends_take::<P>(l2, k, i, k);
        seg_tail::<P>(g, l2, i, j, k, perm);
        let es2 = l2.skip(j);
        assert(g@ + es2 =~= l2);
        record_closed::<P>(g, es2);
    }
}

/// A record that is no mark keeps `marks_plain`.
pub proof fn lemma_marks_plain_push<P: LogProtocol>(l: Seq<Entry<P>>, e: Entry<P>, from: int)
    requires marks_plain::<P>(l, from), !is_mark(e),
    ensures marks_plain::<P>(l.push(e), from),
{
    let l1 = l.push(e);
    assert forall|t: int| from <= t < l1.len() && is_mark(#[trigger] l1[t]) implies is_boundary(l1, t) && l1[t] == mark_entry::<P>(mark_of(l1[t])) by {
        assert(t < l.len());
        assert(l1[t] == l[t]);
        assert(l1.take(l.len() as int) =~= l);
        lemma_is_boundary_take::<P>(l1, l.len() as int, t);
    }
}

/// A mark recorded on a closed log, in its protocol's direction, keeps `marks_plain`.
pub proof fn lemma_marks_plain_push_mark<P: LogProtocol>(l: Seq<Entry<P>>, m: P::Mark, from: int)
    requires marks_plain::<P>(l, from), fully_closed::<P>(l),
    ensures marks_plain::<P>(l.push(mark_entry::<P>(m)), from),
{
    let l1 = l.push(mark_entry::<P>(m));
    lemma_last_boundary_is_boundary::<P>(l);
    assert(l1.take(l.len() as int) =~= l);
    assert forall|t: int| from <= t < l1.len() && is_mark(#[trigger] l1[t]) implies is_boundary(l1, t) && l1[t] == mark_entry::<P>(mark_of(l1[t])) by {
        lemma_is_boundary_take::<P>(l1, l.len() as int, t);
        if t < l.len() {
            assert(l1[t] == l[t]);
        }
    }
}

/// `marks_plain` from an earlier position gives it from a later one.
pub proof fn lemma_marks_plain_later<P: LogProtocol>(l: Seq<Entry<P>>, a: int, b: int)
    requires marks_plain::<P>(l, a), a <= b,
    ensures marks_plain::<P>(l, b),
{
}

} // verus!

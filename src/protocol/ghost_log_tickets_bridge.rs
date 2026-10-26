//! [O10-6] The bridge: a log under the sequential discipline is a ticket history.
//!
//! The core's discipline (`ghost_log_core`, `ghost_log_local`): one segment open at
//! a time, its records contiguous, every segment opened by an opener, the closed
//! prefix refining (`log_inv`), openers only at boundaries and every `Close`
//! justified by its trigger (`wf`), sends routed (`routed`). `lift` reads such a log
//! as a ticket history: every entry is an effect, every `Close` certifies the
//! pendable positions of its segment under the next ticket. Tickets are issued in
//! closing order, which is the opening order, so every insertion is an append and
//! nothing is re-validated. `theorem_sequential_is_ticketed` says the lifted history
//! satisfies `log_refines` with the same raw replay and the certified state at the
//! closed prefix: raft-rs, Mako, kad and Timely are instances of the ticket model.
//!
//! Hypotheses beyond the discipline: `P::enabled` is total (as in the four
//! instances, whose local conditions are about the log's shape), and `opened`: a
//! segment's first entry after the boundary's marks is an opener.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from, valid_from, is_opener, is_close, is_mark, is_boundary,
    adjacent_boundaries, last_boundary, sends_between, log_inv_from, refines_from, segment_refines_from, fully_closed, group_trigger,
    lemma_take_push, lemma_is_boundary_push, lemma_last_boundary_push, lemma_last_boundary_is_boundary, lemma_no_close_after_last_boundary,
    lemma_boundary_le_last_boundary, lemma_group_trigger_push, lemma_sends_between_push};
use crate::protocol::ghost_log_local::{LocalInv, wf, routed, segment_routed};
use crate::protocol::ghost_log_bind::sends_of;
use crate::protocol::ghost_log_tickets::{Rec, CG, Ticket, pendable, effs, raw_replay_from, at, select, pending, cert_groups, fold_groups,
    certified_from, insert_sorted, sorted, has_ticket, path_ok, group_holds, group_shape_ok, trigger_of, log_refines_from, close_ok,
    valid_selection, remove, lemma_replay_from_push, lemma_valid_from_push, lemma_replay_from_concat, lemma_select_push,
    lemma_select_extension, lemma_remove_members, lemma_pending_range, lemma_effs_push, lemma_cert_groups_push,
    lemma_log_refines_push_eff, lemma_log_refines_push_close, lemma_path_ok_append, lemma_fold_groups_push, lemma_log_refines_empty};

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

// ---------------------------------------------------------------
// The lift
// ---------------------------------------------------------------

/// The pendable positions of `log` in `[lo, hi)`, in order.
pub open spec fn pend_ids<P: LogProtocol>(log: Seq<Entry<P>>, lo: int, hi: int) -> Seq<int>
    decreases hi - lo,
{
    if lo >= hi { Seq::empty() } else {
        let r = pend_ids::<P>(log, lo, hi - 1);
        if pendable::<P>(log[hi - 1]) { r.push(hi - 1) } else { r }
    }
}

/// The number of `Close` entries: the next ticket.
pub open spec fn nclose<P: LogProtocol>(log: Seq<Entry<P>>) -> nat
    decreases log.len(),
{
    if log.len() == 0 { 0 } else { nclose::<P>(log.drop_last()) + (if is_close::<P>(log.last()) { 1nat } else { 0nat }) }
}

/// The log as a ticket history.
pub open spec fn lift<P: LogProtocol>(log: Seq<Entry<P>>) -> Seq<Rec<P>>
    decreases log.len(),
{
    if log.len() == 0 { Seq::empty() } else {
        let d = log.drop_last();
        let h = lift::<P>(d);
        match log.last() {
            Entry::Close(label) => h.push(Rec::Close(label, pend_ids::<P>(log, last_boundary::<P>(d), d.len() as int), nclose::<P>(d))),
            e => h.push(Rec::Eff(e)),
        }
    }
}

/// Every segment is opened by an opener: at a boundary that is not a mark stands an opener.
pub open spec fn opened<P: LogProtocol>(log: Seq<Entry<P>>) -> bool {
    forall|k: int| 0 <= k < log.len() && is_boundary::<P>(log, k) && !is_mark::<P>(#[trigger] log[k]) ==> is_opener::<P>(log[k])
}

/// The protocol's local conditions are about the log's shape: every entry is enabled.
pub open spec fn enabled_total<P: LogProtocol>() -> bool {
    forall|s: P::State, e: Entry<P>| #[trigger] P::enabled(s, e)
}

// ---------------------------------------------------------------
// Structural lemmas
// ---------------------------------------------------------------

pub proof fn lemma_pend_ids_range<P: LogProtocol>(log: Seq<Entry<P>>, lo: int, hi: int)
    requires 0 <= lo,
    ensures
        forall|k: int| 0 <= k < pend_ids::<P>(log, lo, hi).len() ==> lo <= #[trigger] pend_ids::<P>(log, lo, hi)[k] < hi,
        forall|k1: int, k2: int| 0 <= k1 < k2 < pend_ids::<P>(log, lo, hi).len() ==> #[trigger] pend_ids::<P>(log, lo, hi)[k1] < #[trigger] pend_ids::<P>(log, lo, hi)[k2],
        pend_ids::<P>(log, lo, hi).no_duplicates(),
        forall|i: int| #![auto] pend_ids::<P>(log, lo, hi).contains(i) <==> lo <= i < hi && pendable::<P>(log[i]),
    decreases hi - lo,
{
    if lo < hi {
        lemma_pend_ids_range::<P>(log, lo, hi - 1);
        let r = pend_ids::<P>(log, lo, hi - 1);
        let p = pend_ids::<P>(log, lo, hi);
        if pendable::<P>(log[hi - 1]) {
            assert(p == r.push(hi - 1));
            assert forall|i: int| #![auto] p.contains(i) <==> lo <= i < hi && pendable::<P>(log[i]) by {
                if p.contains(i) {
                    let k = choose|k: int| 0 <= k < p.len() && p[k] == i;
                    if k < r.len() { assert(r.contains(i)); }
                }
                if lo <= i < hi && pendable::<P>(log[i]) {
                    if i < hi - 1 { assert(r.contains(i)); let k = choose|k: int| 0 <= k < r.len() && r[k] == i; assert(p[k] == i); }
                    else { assert(p[r.len() as int] == i); }
                }
            }
        } else {
            assert(p == r);
            assert forall|i: int| #![auto] p.contains(i) <==> lo <= i < hi && pendable::<P>(log[i]) by {
                if lo <= i < hi && pendable::<P>(log[i]) { assert(i != hi - 1); }
            }
        }
    } else {
        assert forall|i: int| #![auto] pend_ids::<P>(log, lo, hi).contains(i) <==> lo <= i < hi && pendable::<P>(log[i]) by {
            if pend_ids::<P>(log, lo, hi).contains(i) { assert(pend_ids::<P>(log, lo, hi).len() == 0); }
        }
    }
}

/// Positions below `hi` read the same after a push.
pub proof fn lemma_pend_ids_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, lo: int, hi: int)
    requires 0 <= lo, hi <= log.len(),
    ensures pend_ids::<P>(log.push(e), lo, hi) == pend_ids::<P>(log, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        lemma_pend_ids_push::<P>(log, e, lo, hi - 1);
        assert(log.push(e)[hi - 1] == log[hi - 1]);
    }
}

pub proof fn lemma_pend_ids_push_end<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, lo: int)
    requires 0 <= lo <= log.len(),
    ensures pend_ids::<P>(log.push(e), lo, log.len() as int + 1) == (if pendable::<P>(e) { pend_ids::<P>(log, lo, log.len() as int).push(log.len() as int) } else { pend_ids::<P>(log, lo, log.len() as int) }),
{
    lemma_pend_ids_push::<P>(log, e, lo, log.len() as int);
    assert(log.push(e)[log.len() as int] == e);
}

pub proof fn lemma_nclose_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>)
    ensures nclose::<P>(log.push(e)) == nclose::<P>(log) + (if is_close::<P>(e) { 1nat } else { 0nat }),
{
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn lemma_lift_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>)
    ensures lift::<P>(log.push(e)) == match e {
        Entry::Close(label) => lift::<P>(log).push(Rec::Close(label, pend_ids::<P>(log.push(e), last_boundary::<P>(log), log.len() as int), nclose::<P>(log))),
        _ => lift::<P>(log).push(Rec::Eff(e)),
    },
{
    assert(log.push(e).drop_last() =~= log);
}

/// The lift keeps positions: an effect at every non-Close position.
pub proof fn lemma_lift_positions<P: LogProtocol>(log: Seq<Entry<P>>)
    ensures
        lift::<P>(log).len() == log.len(),
        forall|k: int| 0 <= k < log.len() && !is_close::<P>(log[k]) ==> #[trigger] lift::<P>(log)[k] == Rec::<P>::Eff(log[k]),
        forall|k: int| 0 <= k < log.len() && !is_close::<P>(log[k]) ==> #[trigger] at::<P>(lift::<P>(log), k) == log[k],
        forall|k: int| 0 <= k < log.len() && is_close::<P>(log[k]) ==> !((#[trigger] lift::<P>(log)[k]) is Eff),
    decreases log.len(),
{
    if log.len() > 0 {
        let d = log.drop_last();
        lemma_lift_positions::<P>(d);
        assert(log =~= d.push(log.last()));
        lemma_lift_push::<P>(d, log.last());
        let h = lift::<P>(log);
        assert forall|k: int| 0 <= k < log.len() && !is_close::<P>(log[k]) implies #[trigger] h[k] == Rec::<P>::Eff(log[k]) by {
            if k < d.len() { assert(h[k] == lift::<P>(d)[k]); assert(log[k] == d[k]); }
        }
        assert forall|k: int| 0 <= k < log.len() && !is_close::<P>(log[k]) implies #[trigger] at::<P>(h, k) == log[k] by {
            assert(h[k] == Rec::<P>::Eff(log[k]));
        }
        assert forall|k: int| 0 <= k < log.len() && is_close::<P>(log[k]) implies !((#[trigger] h[k]) is Eff) by {
            if k < d.len() { assert(h[k] == lift::<P>(d)[k]); assert(log[k] == d[k]); }
        }
    }
}

/// Selecting the pendable positions of `[lo, hi)` from the lift replays and sends like the range itself:
/// what it leaves out (marks, closes) is passive.
pub proof fn lemma_select_pend<P: LogProtocol>(s: P::State, log: Seq<Entry<P>>, lo: int, hi: int)
    requires 0 <= lo <= hi <= log.len(),
    ensures
        replay_from::<P>(s, select::<P>(lift::<P>(log), pend_ids::<P>(log, lo, hi))) == replay_from::<P>(s, log.subrange(lo, hi)),
        sends_of::<P>(select::<P>(lift::<P>(log), pend_ids::<P>(log, lo, hi))) == sends_between::<P>(log, lo, hi),
    decreases hi - lo,
{
    lemma_lift_positions::<P>(log);
    if lo < hi {
        lemma_select_pend::<P>(s, log, lo, hi - 1);
        let e = log[hi - 1];
        let sub = log.subrange(lo, hi);
        assert(sub =~= log.subrange(lo, hi - 1).push(e));
        lemma_replay_from_push::<P>(s, log.subrange(lo, hi - 1), e);
        let r = pend_ids::<P>(log, lo, hi - 1);
        if pendable::<P>(e) {
            assert(pend_ids::<P>(log, lo, hi) == r.push(hi - 1));
            lemma_select_push::<P>(lift::<P>(log), r, hi - 1);
            assert(at::<P>(lift::<P>(log), hi - 1) == e);
            lemma_replay_from_push::<P>(s, select::<P>(lift::<P>(log), r), e);
            crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(select::<P>(lift::<P>(log), r), e);
        } else {
            assert(pend_ids::<P>(log, lo, hi) == r);
            assert(!(e is Set) && !(e is Send));
        }
        // sends_between unfolds one step at hi
        assert(sends_between::<P>(log, lo, hi) == match e { Entry::Send(_, m) => sends_between::<P>(log, lo, hi - 1).push(m), _ => sends_between::<P>(log, lo, hi - 1) });
    } else {
        assert(log.subrange(lo, hi) =~= Seq::<Entry<P>>::empty());
        assert(select::<P>(lift::<P>(log), pend_ids::<P>(log, lo, hi)) =~= Seq::<Entry<P>>::empty());
    }
}

/// `replay_from` of a prefix split at `i`.
pub proof fn lemma_replay_take_split<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, i: int, n: int)
    requires 0 <= i <= n <= log.len(),
    ensures replay_from::<P>(s0, log.take(n)) == replay_from::<P>(replay_from::<P>(s0, log.take(i)), log.subrange(i, n)),
{
    assert(log.take(n) =~= log.take(i) + log.subrange(i, n));
    lemma_replay_from_concat::<P>(s0, log.take(i), log.subrange(i, n));
}

/// A suffix of non-Set entries leaves the replay as it is.
pub proof fn lemma_replay_take_passive<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, m: int, n: int)
    requires 0 <= m <= n <= log.len(), forall|k: int| m <= k < n ==> !((#[trigger] log[k]) is Set),
    ensures replay_from::<P>(s0, log.take(n)) == replay_from::<P>(s0, log.take(m)),
    decreases n - m,
{
    if m < n {
        lemma_replay_take_passive::<P>(s0, log, m, n - 1);
        assert(log.take(n).drop_last() =~= log.take(n - 1));
        assert(log.take(n).last() == log[n - 1]);
    }
}

/// The entry at the end of the closed prefix is not a mark (the closed prefix runs over marks).
pub proof fn lemma_last_boundary_not_mark<P: LogProtocol>(log: Seq<Entry<P>>)
    requires last_boundary::<P>(log) < log.len(),
    ensures !is_mark::<P>(log[last_boundary::<P>(log)]),
{
    let i = last_boundary::<P>(log);
    lemma_last_boundary_is_boundary::<P>(log);
    if is_mark::<P>(log[i]) {
        assert(is_boundary::<P>(log, i + 1));
        lemma_boundary_le_last_boundary::<P>(log, i + 1);
    }
}

/// No boundary strictly inside the open tail.
pub proof fn lemma_no_boundary_in_tail<P: LogProtocol>(log: Seq<Entry<P>>, k: int)
    requires last_boundary::<P>(log) < k < log.len(),
    ensures !is_boundary::<P>(log, k),
    decreases k,
{
    let i = last_boundary::<P>(log);
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_no_close_after_last_boundary::<P>(log);
    lemma_last_boundary_not_mark::<P>(log);
    if is_boundary::<P>(log, k) {
        // not after a Close; so after a mark at a boundary
        assert(0 <= k - 1 < log.len());
        assert(!is_close::<P>(log[k - 1]));
        assert(is_mark::<P>(log[k - 1]));
        assert(is_boundary::<P>(log, k - 1));
        if k - 1 == i { assert(false); } else { lemma_no_boundary_in_tail::<P>(log, k - 1); }
    }
}

/// The group's trigger is the segment's opener: under `wf` and `opened`, the open tail starts
/// with an opener and holds no other.
pub proof fn lemma_tail_trigger<P: LocalInv>(log: Seq<Entry<P>>)
    requires wf::<P>(log), opened::<P>(log), last_boundary::<P>(log) < log.len(),
    ensures
        is_opener::<P>(log[last_boundary::<P>(log)]),
        forall|k: int| last_boundary::<P>(log) < k < log.len() ==> !is_opener::<P>(#[trigger] log[k]),
        group_trigger::<P>(log, log.len() as int) == Option::Some(log[last_boundary::<P>(log)]),
{
    let i = last_boundary::<P>(log);
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_last_boundary_not_mark::<P>(log);
    assert(is_opener::<P>(log[i]));
    assert forall|k: int| i < k < log.len() implies !is_opener::<P>(#[trigger] log[k]) by {
        lemma_no_boundary_in_tail::<P>(log, k);
    }
    lemma_group_trigger_back::<P>(log, i, log.len() as int);
}

/// `group_trigger` walks back over non-openers to the opener at `i`.
pub proof fn lemma_group_trigger_back<P: LogProtocol>(log: Seq<Entry<P>>, i: int, upto: int)
    requires 0 <= i < upto <= log.len(), is_opener::<P>(log[i]), forall|k: int| i < k < upto ==> !is_opener::<P>(#[trigger] log[k]),
    ensures group_trigger::<P>(log, upto) == Option::Some(log[i]),
    decreases upto - i,
{
    if upto - 1 > i { lemma_group_trigger_back::<P>(log, i, upto - 1); }
}

/// The group of the open tail: its first entry is the opener, every later entry no opener.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn lemma_tail_group_shape<P: LocalInv>(log: Seq<Entry<P>>, label: P::Label)
    requires wf::<P>(log), opened::<P>(log), last_boundary::<P>(log) < log.len(),
        P::label_compatible(label, group_trigger::<P>(log, log.len() as int)),
        forall|t: int| last_boundary::<P>(log) <= t < log.len() && (#[trigger] log[t]) is Send ==>
            P::dst_ok(label, group_trigger::<P>(log, log.len() as int), log[t]->Send_0),
    ensures ({
        let ids = pend_ids::<P>(log, last_boundary::<P>(log), log.len() as int);
        let group = select::<P>(lift::<P>(log), ids);
        &&& ids.len() > 0
        &&& group.len() == ids.len()
        &&& group[0] == log[last_boundary::<P>(log)]
        &&& group_shape_ok::<P>(label, group)
    }),
{
    let i = last_boundary::<P>(log);
    let n = log.len() as int;
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_tail_trigger::<P>(log);
    lemma_pend_ids_range::<P>(log, i, n);
    lemma_lift_positions::<P>(log);
    lemma_no_close_after_last_boundary::<P>(log);
    let ids = pend_ids::<P>(log, i, n);
    let group = select::<P>(lift::<P>(log), ids);
    lemma_select_len::<P>(lift::<P>(log), ids);
    assert(ids.contains(i));
    assert(ids[0] == i) by {
        let k = choose|k: int| 0 <= k < ids.len() && ids[k] == i;
        if k > 0 { assert(ids[0] < ids[k]); assert(i <= ids[0]); }
    }
    assert forall|k: int| 0 <= k < group.len() implies #[trigger] group[k] == log[ids[k]] by {
        lemma_select_index::<P>(lift::<P>(log), ids, k);
        assert(ids.contains(ids[k]));
        assert(pendable::<P>(log[ids[k]]));
        assert(!is_close::<P>(log[ids[k]]));
        assert(at::<P>(lift::<P>(log), ids[k]) == log[ids[k]]);
    }
    assert(group[0] == log[i]);
    assert forall|k: int| 1 <= k < group.len() implies !is_opener::<P>(#[trigger] group[k]) by {
        assert(ids[0] < ids[k]);
    }
    assert forall|k: int| 0 <= k < group.len() implies pendable::<P>(#[trigger] group[k]) by {
        assert(group[k] == log[ids[k]]);
        assert(ids.contains(ids[k]));
        assert(pendable::<P>(log[ids[k]]));
    }
    assert(trigger_of::<P>(group) == Option::Some(log[i]));
    assert forall|k: int| 0 <= k < group.len() && (#[trigger] group[k]) is Send implies
        P::dst_ok(label, trigger_of::<P>(group), group[k]->Send_0) by {}
}

pub proof fn lemma_select_len<P: LogProtocol>(h: Seq<Rec<P>>, ids: Seq<int>)
    ensures select::<P>(h, ids).len() == ids.len(),
    decreases ids.len(),
{
    if ids.len() > 0 { lemma_select_len::<P>(h, ids.drop_last()); }
}

pub proof fn lemma_select_index<P: LogProtocol>(h: Seq<Rec<P>>, ids: Seq<int>, k: int)
    requires 0 <= k < ids.len(),
    ensures select::<P>(h, ids)[k] == at::<P>(h, ids[k]),
    decreases ids.len(),
{
    lemma_select_len::<P>(h, ids);
    if k < ids.len() - 1 {
        lemma_select_index::<P>(h, ids.drop_last(), k);
        lemma_select_len::<P>(h, ids.drop_last());
    }
}

// ---------------------------------------------------------------
// The bridge
// ---------------------------------------------------------------

/// What the induction carries about the lift of a log under the discipline.
pub open spec fn lifted_ok<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts) -> bool {
    let h = lift::<P>(log);
    let gs = cert_groups::<P>(h);
    &&& log_refines_from::<P>(s0, h, c)
    &&& raw_replay_from::<P>(s0, h) == replay_from::<P>(s0, log)
    &&& pending::<P>(h) == pend_ids::<P>(log, last_boundary::<P>(log), log.len() as int)
    &&& gs.len() == nclose::<P>(log)
    &&& forall|k: int| 0 <= k < gs.len() ==> (#[trigger] gs[k]).t == k
    &&& fold_groups::<P>(s0, gs) == replay_from::<P>(s0, log.take(last_boundary::<P>(log)))
}

/// The discipline is prefix-closed where the induction needs it.
pub proof fn lemma_discipline_drop_last<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts)
    requires log.len() > 0, wf::<P>(log), routed::<P>(log), opened::<P>(log), non_empty_segments::<P>(log), log_inv_from::<P>(s0, log, c),
    ensures wf::<P>(log.drop_last()), routed::<P>(log.drop_last()), opened::<P>(log.drop_last()), non_empty_segments::<P>(log.drop_last()),
        log_inv_from::<P>(s0, log.drop_last(), c),
{
    let d = log.drop_last();
    let e = log.last();
    assert(log =~= d.push(e));
    // wf
    assert forall|k: int| 0 <= k < d.len() && is_opener::<P>(#[trigger] d[k]) implies is_boundary::<P>(d, k) by {
        assert(log[k] == d[k]);
        lemma_is_boundary_push::<P>(d, e, k);
    }
    assert forall|k: int| 0 <= k < d.len() && is_close::<P>(#[trigger] d[k]) implies
        P::label_compatible(crate::protocol::ghost_log_core::close_label::<P>(d[k]), group_trigger::<P>(d, k)) by {
        assert(log[k] == d[k]);
        lemma_group_trigger_push::<P>(d, e, k);
    }
    // opened
    assert forall|k: int| 0 <= k < d.len() && is_boundary::<P>(d, k) && !is_mark::<P>(#[trigger] d[k]) implies is_opener::<P>(d[k]) by {
        lemma_is_boundary_push::<P>(d, e, k);
        assert(log[k] == d[k]);
    }
    // routed
    assert forall|i: int, j: int| #![auto] adjacent_boundaries::<P>(d, i, j) implies segment_routed::<P>(d, i, j) by {
        lemma_is_boundary_push::<P>(d, e, i);
        assert(adjacent_boundaries::<P>(log, i, j)) by {
            assert forall|k: int| i <= k < j - 1 implies !is_close::<P>(#[trigger] log[k]) by { assert(log[k] == d[k]); }
        }
        assert(segment_routed::<P>(log, i, j));
        lemma_group_trigger_push::<P>(d, e, j - 1);
        assert forall|t: int| i <= t < j - 1 && (#[trigger] d[t]) is Send implies
            P::dst_ok(crate::protocol::ghost_log_core::close_label::<P>(d[j - 1]), group_trigger::<P>(d, j - 1), d[t]->Send_0) by {
            assert(log[t] == d[t]); assert(log[j - 1] == d[j - 1]);
        }
    }
    // non_empty_segments
    assert forall|k: int| 0 <= k < d.len() && is_close::<P>(#[trigger] d[k]) implies !is_boundary::<P>(d, k) by {
        assert(log[k] == d[k]);
        lemma_is_boundary_push::<P>(d, e, k);
    }
    // log_inv: the closed prefix of d is a prefix of the closed prefix of log
    let lbd = last_boundary::<P>(d);
    let lbl = last_boundary::<P>(log);
    lemma_last_boundary_is_boundary::<P>(d);
    if is_close::<P>(e) { assert(lbl == log.len()); } else { lemma_last_boundary_push::<P>(d, e); }
    assert(lbd <= lbl);
    crate::protocol::ghost_log_core::lemma_refines_restrict_from::<P>(s0, log.take(lbl), lbd, c);
    assert(log.take(lbl).take(lbd) =~= d.take(lbd));
}

/// A non-Close push keeps the lift's facts.
pub proof fn lemma_lifted_push_eff<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires lifted_ok::<P>(s0, log, c), !is_close::<P>(e), enabled_total::<P>(),
    ensures lifted_ok::<P>(s0, log.push(e), c),
{
    let log2 = log.push(e);
    let h = lift::<P>(log);
    lemma_lift_positions::<P>(log);
    lemma_lift_push::<P>(log, e);
    let h2 = h.push(Rec::Eff(e));
    assert(lift::<P>(log2) == h2);
    assert(P::enabled(raw_replay_from::<P>(s0, h), e));
    lemma_log_refines_push_eff::<P>(s0, h, e, c);
    lemma_replay_from_push::<P>(s0, log, e);
    lemma_nclose_push::<P>(log, e);
    lemma_last_boundary_push::<P>(log, e);
    let lb = last_boundary::<P>(log);
    let lb2 = last_boundary::<P>(log2);
    lemma_last_boundary_is_boundary::<P>(log);
    if pendable::<P>(e) {
        assert(lb2 == lb);
        lemma_pend_ids_push_end::<P>(log, e, lb);
        lemma_take_push::<P>(log, e, lb);
    } else {
        // a mark: never pending; it may extend the closed prefix over itself
        if fully_closed::<P>(log) {
            assert(lb2 == log.len() as int + 1);
            assert(pend_ids::<P>(log2, lb2, log2.len() as int) =~= Seq::<int>::empty());
            assert(pend_ids::<P>(log, lb, log.len() as int) =~= Seq::<int>::empty());
            assert(log2.take(lb2) =~= log2);
            assert(log.take(lb) =~= log);
        } else {
            assert(lb2 == lb);
            lemma_pend_ids_push_end::<P>(log, e, lb);
            lemma_take_push::<P>(log, e, lb);
        }
    }
    assert(P::enabled(raw_replay_from::<P>(s0, h), e));
    assert(log_refines_from::<P>(s0, h2, c));
    assert(raw_replay_from::<P>(s0, h2) == replay_from::<P>(s0, log2));
    assert(pending::<P>(h2) == pend_ids::<P>(log2, lb2, log2.len() as int));
    assert(cert_groups::<P>(h2) == cert_groups::<P>(h));
    assert(fold_groups::<P>(s0, cert_groups::<P>(h2)) == replay_from::<P>(s0, log2.take(lb2)));
}

/// A Close push keeps the lift's facts: the segment becomes the next ticket, appended.
pub proof fn lemma_lifted_push_close<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, label: P::Label, c: P::Consts)
    requires
        lifted_ok::<P>(s0, log, c), enabled_total::<P>(),
        wf::<P>(log.push(Entry::<P>::Close(label))), routed::<P>(log.push(Entry::<P>::Close(label))),
        opened::<P>(log.push(Entry::<P>::Close(label))), log_inv_from::<P>(s0, log.push(Entry::<P>::Close(label)), c),
        last_boundary::<P>(log) < log.len(),
    ensures lifted_ok::<P>(s0, log.push(Entry::<P>::Close(label)), c),
{
    let e: Entry<P> = Entry::Close(label);
    let log2 = log.push(e);
    let n = log.len() as int;
    let i = last_boundary::<P>(log);
    let h = lift::<P>(log);
    let t = nclose::<P>(log);
    let gs = cert_groups::<P>(h);
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_lift_push::<P>(log, e);
    lemma_pend_ids_push::<P>(log, e, i, n);
    let ids = pend_ids::<P>(log, i, n);
    assert(lift::<P>(log2) == h.push(Rec::Close(label, ids, t)));
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_no_close_after_last_boundary::<P>(log);
    lemma_pend_ids_range::<P>(log, i, n);
    lemma_lift_positions::<P>(log);
    // the shape of the group, from wf/routed of log2 at the new Close
    lemma_is_boundary_push::<P>(log, e, i);
    assert(adjacent_boundaries::<P>(log2, i, n + 1)) by {
        assert forall|k: int| i <= k < n implies !is_close::<P>(#[trigger] log2[k]) by { assert(log2[k] == log[k]); }
    }
    assert(segment_routed::<P>(log2, i, n + 1));
    lemma_group_trigger_push::<P>(log, e, n);
    assert(group_trigger::<P>(log2, n) == group_trigger::<P>(log, n));
    assert(P::label_compatible(label, group_trigger::<P>(log, n))) by {
        assert(is_close::<P>(log2[n]));
        assert(crate::protocol::ghost_log_core::close_label::<P>(log2[n]) == label);
    }
    // wf/opened of log restricted from log2 (prefix-closed)
    lemma_discipline_drop_last::<P>(s0, log2, c);
    assert(log2.drop_last() =~= log);
    assert forall|tt: int| i <= tt < n && (#[trigger] log[tt]) is Send implies P::dst_ok(label, group_trigger::<P>(log, n), log[tt]->Send_0) by {
        assert(log2[tt] == log[tt]);
    }
    lemma_tail_group_shape::<P>(log, label);
    let group = select::<P>(h, ids);
    // the action, from the closed prefix of log2 (everything)
    let s = fold_groups::<P>(s0, gs);
    assert(s == replay_from::<P>(s0, log.take(i)));
    assert(last_boundary::<P>(log2) == n + 1);
    assert(log2.take(n + 1) =~= log2);
    reveal(refines_from);
    assert(segment_refines_from::<P>(s0, log2, i, n + 1, c));
    lemma_select_pend::<P>(s, log, i, n);
    lemma_replay_take_split::<P>(s0, log2, i, n + 1);
    assert(log2.take(i) =~= log.take(i));
    assert(log2.subrange(i, n + 1) =~= log.subrange(i, n).push(e));
    lemma_replay_from_push::<P>(s, log.subrange(i, n), e);
    assert(replay_from::<P>(s, group) == replay_from::<P>(s0, log2));
    lemma_sends_between_push::<P>(log, e, i, n);
    assert(sends_between::<P>(log2, i, n + 1) == sends_between::<P>(log, i, n)) by {
        assert(log2[n] == e);
    }
    assert(sends_of::<P>(group) == sends_between::<P>(log2, i, n + 1));
    let g = CG { t, label, group };
    assert(group_holds::<P>(s, g, c));
    // the ticket is fresh and above every certified one
    assert forall|k: int| 0 <= k < gs.len() implies (#[trigger] gs[k]).t < t by {}
    assert(!has_ticket::<P>(gs, t)) by {
        if has_ticket::<P>(gs, t) { let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).t == t; }
    }
    lemma_path_ok_append::<P>(s0, gs, g, c);
    // close_ok
    lemma_pending_range::<P>(h);
    assert(valid_selection::<P>(h, ids)) by {
        assert forall|k: int| 0 <= k < ids.len() implies pending::<P>(h).contains(#[trigger] ids[k]) by { assert(ids.contains(ids[k])); }
    }
    let rest_ids = remove(pending::<P>(h), ids);
    lemma_remove_members(pending::<P>(h), ids);
    assert(rest_ids =~= Seq::<int>::empty()) by {
        if rest_ids.len() > 0 { assert(rest_ids.contains(rest_ids[0])); assert(ids.contains(rest_ids[0])); }
    }
    let gs2 = insert_sorted::<P>(gs, g);
    assert(fold_groups::<P>(s0, gs2) == replay_from::<P>(s0, log2));
    assert(select::<P>(h, rest_ids) =~= Seq::<Entry<P>>::empty());
    assert(replay_from::<P>(s0, log2) == replay_from::<P>(s0, log)) by { lemma_replay_from_push::<P>(s0, log, e); }
    assert(close_ok::<P>(s0, h, label, ids, t, c));
    lemma_log_refines_push_close::<P>(s0, h, label, ids, t, c);
    // the carried facts after the push
    lemma_nclose_push::<P>(log, e);
    assert(gs2 == gs.push(g));
    assert forall|k: int| 0 <= k < gs2.len() implies (#[trigger] gs2[k]).t == k by {
        if k < gs.len() { assert(gs2[k] == gs[k]); } else { assert(gs2[k] == g); }
    }
    assert(pend_ids::<P>(log2, n + 1, n + 1) =~= Seq::<int>::empty());
    lemma_effs_push::<P>(h, Rec::Close(label, ids, t));
}

/// The induction: the lift of a log under the discipline carries `lifted_ok`.
pub proof fn lemma_lifted<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts)
    requires wf::<P>(log), routed::<P>(log), opened::<P>(log), non_empty_segments::<P>(log), log_inv_from::<P>(s0, log, c), enabled_total::<P>(),
    ensures lifted_ok::<P>(s0, log, c),
    decreases log.len(),
{
    if log.len() == 0 {
        lemma_log_refines_empty::<P>(s0, c);
        assert(lift::<P>(log) =~= Seq::<Rec<P>>::empty());
        assert(log.take(0) =~= log);
        assert(pend_ids::<P>(log, 0, 0) =~= Seq::<int>::empty());
        assert(cert_groups::<P>(lift::<P>(log)) =~= Seq::<CG<P>>::empty());
    } else {
        let d = log.drop_last();
        let e = log.last();
        lemma_discipline_drop_last::<P>(s0, log, c);
        lemma_lifted::<P>(s0, d, c);
        assert(log =~= d.push(e));
        if is_close::<P>(e) {
            let label = e->Close_0;
            assert(e == Entry::<P>::Close(label));
            // the open tail of d is not empty: no Close sits at a boundary
            lemma_last_boundary_is_boundary::<P>(d);
            if last_boundary::<P>(d) == d.len() {
                lemma_is_boundary_push::<P>(d, e, d.len() as int);
                assert(is_close::<P>(log[d.len() as int]));
                assert(is_boundary::<P>(log, d.len() as int));
                assert(false);
            }
            lemma_lifted_push_close::<P>(s0, d, label, c);
        } else {
            lemma_lifted_push_eff::<P>(s0, d, e, c);
        }
    }
}

/// The bridge: a log under the sequential discipline is a ticket history that refines.
pub proof fn theorem_sequential_is_ticketed<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts)
    requires wf::<P>(log), routed::<P>(log), opened::<P>(log), non_empty_segments::<P>(log), log_inv_from::<P>(s0, log, c), enabled_total::<P>(),
    ensures
        log_refines_from::<P>(s0, lift::<P>(log), c),
        raw_replay_from::<P>(s0, lift::<P>(log)) == replay_from::<P>(s0, log),
        pending::<P>(lift::<P>(log)) == pend_ids::<P>(log, last_boundary::<P>(log), log.len() as int),
        certified_from::<P>(s0, lift::<P>(log)) == replay_from::<P>(s0, log.take(last_boundary::<P>(log))),
        cert_groups::<P>(lift::<P>(log)).len() == nclose::<P>(log),
{
    lemma_lifted::<P>(s0, log, c);
}

/// No `Close` sits right at a boundary: every segment holds at least one entry.
pub open spec fn non_empty_segments<P: LogProtocol>(log: Seq<Entry<P>>) -> bool {
    forall|k: int| 0 <= k < log.len() && is_close::<P>(#[trigger] log[k]) ==> !is_boundary::<P>(log, k)
}

} // verus!

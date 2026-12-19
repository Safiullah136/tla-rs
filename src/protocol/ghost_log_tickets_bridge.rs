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
use crate::protocol::ghost_log_local::{LocalInv, wf, routed, segment_routed, seg_dsts_ok, lemma_push_opener_from, lemma_push_plain_from,
    lemma_push_close_from, lemma_routed_push_non_close, lemma_routed_push_close, lemma_routed_empty};
use crate::protocol::ghost_log_core::{lemma_empty_log_refines_from, lemma_last_boundary_push_non_close, lemma_sends_between_push_send,
    lemma_sends_between_push_non_send, lemma_replay_from_push_passive, boundaries, lemma_boundaries_no_close_ext, close_label};
use crate::protocol::ghost_log_bind::sends_of;
use crate::protocol::ghost_log_group as gg;
use crate::protocol::ghost_log_tickets::{Book, ticket_group, ticket_open, ticket_close, range_ids, effs_of, raw_sends, lemma_record_all, lemma_range_ids_members};
use crate::protocol::ghost_log_tickets::{Rec, CG, Ticket, pendable, effs, raw_replay_from, at, select, pending, cert_groups, fold_groups,
    certified_from, insert_sorted, sorted, has_ticket, path_ok, group_holds, group_shape_ok, trigger_of, log_refines_from, close_ok, group_valid_hist, log_legal, shapes_ok, legal_path,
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
    broadcast use crate::protocol::ghost_log_tickets_split::lemma_path_ok_is; // path_ok = shapes_ok && legal_path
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

// ---------------------------------------------------------------
// The reverse bridge: the certified groups as a sequential log
// ---------------------------------------------------------------

/// The certified groups laid out as a sequential log: each group's entries, then its `Close`.
pub open spec fn flatten<P: LogProtocol>(gs: Seq<CG<P>>) -> Seq<Entry<P>>
    decreases gs.len(),
{
    if gs.len() == 0 { Seq::empty() } else { flatten::<P>(gs.drop_last()) + gs.last().group + seq![Entry::<P>::Close(gs.last().label)] }
}

/// Every group starts with its opener (the shape the sequential discipline's `wf` reads a segment by).
pub open spec fn groups_opened<P: LogProtocol>(gs: Seq<CG<P>>) -> bool {
    forall|k: int| 0 <= k < gs.len() ==> (#[trigger] gs[k]).group.len() > 0 && is_opener::<P>(gs[k].group[0])
}

pub proof fn lemma_flatten_push<P: LogProtocol>(gs: Seq<CG<P>>, g: CG<P>)
    ensures flatten::<P>(gs.push(g)) == flatten::<P>(gs) + g.group + seq![Entry::<P>::Close(g.label)],
{
    assert(gs.push(g).drop_last() =~= gs);
}

/// Appending a group's entries to a closed, refining, well-formed, routed log: an opener then
/// plain entries. What the segment lemmas say, one entry at a time.
pub proof fn lemma_append_group_entries<P: LocalInv>(s0: P::State, l: Seq<Entry<P>>, es: Seq<Entry<P>>, c: P::Consts)
    requires
        log_inv_from::<P>(s0, l, c), wf::<P>(l), routed::<P>(l), fully_closed::<P>(l),
        es.len() > 0, is_opener::<P>(es[0]),
        forall|k: int| 1 <= k < es.len() ==> !is_opener::<P>(#[trigger] es[k]),
        forall|k: int| 0 <= k < es.len() ==> pendable::<P>(#[trigger] es[k]),
    ensures
        log_inv_from::<P>(s0, l + es, c), wf::<P>(l + es), routed::<P>(l + es),
        last_boundary::<P>(l + es) == l.len(),
        (l + es).take(l.len() as int) == l,
        replay_from::<P>(s0, l + es) == replay_from::<P>(replay_from::<P>(s0, l), es),
        sends_between::<P>(l + es, l.len() as int, (l + es).len() as int) == sends_of::<P>(es),
        group_trigger::<P>(l + es, (l + es).len() as int) == Option::Some(es[0]),
    decreases es.len(),
{
    if es.len() == 1 {
        let e = es[0];
        assert(l + es =~= l.push(e));
        lemma_push_opener_from::<P>(s0, l, e, c);
        lemma_routed_push_non_close::<P>(l, e);
        lemma_last_boundary_push_non_close::<P>(l, e);
        lemma_take_push::<P>(l, e, l.len() as int);
        assert(l.take(l.len() as int) =~= l);
        lemma_replay_from_push::<P>(s0, l, e);
        assert(es =~= Seq::<Entry<P>>::empty().push(e));
        lemma_replay_from_push::<P>(replay_from::<P>(s0, l), Seq::<Entry<P>>::empty(), e);
        lemma_sends_between_push_non_send::<P>(l, e, l.len() as int);
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(Seq::<Entry<P>>::empty(), e);
    } else {
        let d = es.drop_last();
        let e = es.last();
        assert(d[0] == es[0]);
        assert forall|k: int| 1 <= k < d.len() implies !is_opener::<P>(#[trigger] d[k]) by { assert(d[k] == es[k]); }
        assert forall|k: int| 0 <= k < d.len() implies pendable::<P>(#[trigger] d[k]) by { assert(d[k] == es[k]); }
        lemma_append_group_entries::<P>(s0, l, d, c);
        let ld = l + d;
        assert(l + es =~= ld.push(e));
        assert(!is_opener::<P>(e));
        assert(pendable::<P>(e));
        lemma_push_plain_from::<P>(s0, ld, e, c);
        lemma_routed_push_non_close::<P>(ld, e);
        lemma_take_push::<P>(ld, e, l.len() as int);
        lemma_replay_from_push::<P>(s0, ld, e);
        lemma_replay_from_push::<P>(replay_from::<P>(s0, l), d, e);
        assert(es =~= d.push(e));
        if e is Send {
            lemma_sends_between_push_send::<P>(ld, e->Send_0, e->Send_1, l.len() as int);
        } else {
            lemma_sends_between_push_non_send::<P>(ld, e, l.len() as int);
        }
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(d, e);
    }
}

/// Appending one certified group, then its `Close`, to a flattened path.
pub proof fn lemma_flatten_step<P: LocalInv>(s0: P::State, l: Seq<Entry<P>>, g: CG<P>, c: P::Consts)
    requires
        log_inv_from::<P>(s0, l, c), wf::<P>(l), routed::<P>(l), fully_closed::<P>(l),
        g.group.len() > 0, is_opener::<P>(g.group[0]),
        group_holds::<P>(replay_from::<P>(s0, l), g, c),
    ensures ({
        let l2 = l + g.group + seq![Entry::<P>::Close(g.label)];
        &&& log_inv_from::<P>(s0, l2, c) && wf::<P>(l2) && routed::<P>(l2) && fully_closed::<P>(l2)
        &&& replay_from::<P>(s0, l2) == replay_from::<P>(replay_from::<P>(s0, l), g.group)
        &&& l2.take(l.len() as int) == l
        &&& boundaries::<P>(l2) == boundaries::<P>(l).push(l2.len() as int)
        &&& l2.len() == l.len() + g.group.len() + 1
    }),
{
    let es = g.group;
    assert forall|k: int| 1 <= k < es.len() implies !is_opener::<P>(#[trigger] es[k]) by {}
    lemma_append_group_entries::<P>(s0, l, es, c);
    let l1 = l + es;
    let label = g.label;
    let cl: Entry<P> = Entry::Close(label);
    let l2 = l1.push(cl);
    assert(l + g.group + seq![cl] =~= l2);
    // the close: the action from the frozen state, the label by the trigger, the sends routed
    assert(l1.take(last_boundary::<P>(l1)) == l);
    assert(P::label_compatible(label, group_trigger::<P>(l1, l1.len() as int)));
    lemma_push_close_from::<P>(s0, l1, label, c);
    assert(seg_dsts_ok::<P>(l1, label)) by {
        assert forall|t: int| last_boundary::<P>(l1) <= t < l1.len() && (#[trigger] l1[t]) is Send
            implies P::dst_ok(label, group_trigger::<P>(l1, l1.len() as int), l1[t]->Send_0) by {
            let k = t - l.len();
            assert(l1[t] == es[k]);
        }
    }
    lemma_routed_push_close::<P>(l1, label);
    lemma_replay_from_push_passive::<P>(s0, l1, cl);
    lemma_take_push::<P>(l1, cl, l.len() as int);
    // boundaries: no close over the group's entries, one at the end
    assert forall|k: int| l.len() <= k < l1.len() implies !is_close::<P>(#[trigger] l1[k]) by { assert(l1[k] == es[k - l.len()]); }
    lemma_boundaries_no_close_ext::<P>(l, l1);
    assert(l2.drop_last() =~= l1);
}

/// The reverse bridge: the certified groups of a ticket history, flattened, are a log under the
/// sequential discipline that replays to the certified state.
pub proof fn theorem_flatten<P: LocalInv>(s0: P::State, gs: Seq<CG<P>>, c: P::Consts)
    requires path_ok::<P>(s0, gs, c), groups_opened::<P>(gs),
    ensures
        log_inv_from::<P>(s0, flatten::<P>(gs), c), wf::<P>(flatten::<P>(gs)), routed::<P>(flatten::<P>(gs)), fully_closed::<P>(flatten::<P>(gs)),
        replay_from::<P>(s0, flatten::<P>(gs)) == fold_groups::<P>(s0, gs),
        boundaries::<P>(flatten::<P>(gs)).len() == gs.len() + 1,
    decreases gs.len(),
{
    if gs.len() == 0 {
        lemma_empty_log_refines_from::<P>(s0, c);
        lemma_routed_empty::<P>();
        assert(flatten::<P>(gs) =~= Seq::<Entry<P>>::empty());
    } else {
        let d = gs.drop_last();
        let g = gs.last();
        assert forall|k: int| 0 <= k < d.len() implies (#[trigger] d[k]).group.len() > 0 && is_opener::<P>(d[k].group[0]) by { assert(d[k] == gs[k]); }
        theorem_flatten::<P>(s0, d, c);
        assert(gs[gs.len() - 1] == g);
        lemma_flatten_step::<P>(s0, flatten::<P>(d), g, c);
        crate::protocol::ghost_log_core::lemma_boundaries_basic::<P>(flatten::<P>(d));
    }
}

// ---------------------------------------------------------------
// One segment as one ticket: the writer every sequential instance uses
// ---------------------------------------------------------------

/// The entries of the writes.
pub open spec fn set_entries<P: LogProtocol>(sets: Seq<(P::Field, P::Value)>) -> Seq<Entry<P>>
    decreases sets.len(),
{
    if sets.len() == 0 { Seq::empty() } else { set_entries::<P>(sets.drop_last()).push(Entry::<P>::Set(sets.last().0, sets.last().1)) }
}

/// The entries of the sends.
pub open spec fn send_entries<P: LogProtocol>(sends: Seq<(int, P::Msg)>) -> Seq<Entry<P>>
    decreases sends.len(),
{
    if sends.len() == 0 { Seq::empty() } else { send_entries::<P>(sends.drop_last()).push(Entry::<P>::Send(sends.last().0, sends.last().1)) }
}

/// A segment's entries: the opener, the writes, the sends.
pub open spec fn seg_entries<P: LogProtocol>(opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, sends: Seq<(int, P::Msg)>) -> Seq<Entry<P>> {
    seq![opener] + set_entries::<P>(sets) + send_entries::<P>(sends)
}

pub proof fn lemma_push_sets_is_concat<P: LogProtocol>(l: Seq<Entry<P>>, sets: Seq<(P::Field, P::Value)>)
    ensures gg::push_sets::<P>(l, sets) == l + set_entries::<P>(sets),
    decreases sets.len(),
{
    if sets.len() == 0 { assert(l + set_entries::<P>(sets) =~= l); }
    else {
        lemma_push_sets_is_concat::<P>(l, sets.drop_last());
        assert(l + set_entries::<P>(sets) =~= (l + set_entries::<P>(sets.drop_last())).push(Entry::<P>::Set(sets.last().0, sets.last().1)));
    }
}

pub proof fn lemma_push_sends_is_concat<P: LogProtocol>(l: Seq<Entry<P>>, sends: Seq<(int, P::Msg)>)
    ensures gg::push_sends::<P>(l, sends) == l + send_entries::<P>(sends),
    decreases sends.len(),
{
    if sends.len() == 0 { assert(l + send_entries::<P>(sends) =~= l); }
    else {
        lemma_push_sends_is_concat::<P>(l, sends.drop_last());
        assert(l + send_entries::<P>(sends) =~= (l + send_entries::<P>(sends.drop_last())).push(Entry::<P>::Send(sends.last().0, sends.last().1)));
    }
}

/// `group(l, …)` is `l` followed by the segment's entries and its Close.
pub proof fn lemma_group_is_concat<P: LogProtocol>(l: Seq<Entry<P>>, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, sends: Seq<(int, P::Msg)>, label: P::Label)
    ensures gg::group::<P>(l, opener, sets, sends, label) == l + seg_entries::<P>(opener, sets, sends) + seq![Entry::<P>::Close(label)],
{
    lemma_push_sets_is_concat::<P>(l.push(opener), sets);
    lemma_push_sends_is_concat::<P>(l.push(opener) + set_entries::<P>(sets), sends);
    assert(l.push(opener) =~= l + seq![opener]);
    assert(gg::group::<P>(l, opener, sets, sends, label) =~= l + seg_entries::<P>(opener, sets, sends) + seq![Entry::<P>::Close(label)]);
}

/// The segment's entries replay as the writes, send the sends, and have a segment's shape.
pub proof fn lemma_seg_entries_props<P: LocalInv>(s: P::State, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, sends: Seq<(int, P::Msg)>, label: P::Label, c: P::Consts)
    requires gg::group_ok_at::<P>(s, c, opener, sets, sends, label),
    ensures ({
        let es = seg_entries::<P>(opener, sets, sends);
        &&& es.len() == 1 + sets.len() + sends.len()
        &&& es[0] == opener
        &&& replay_from::<P>(s, es) == gg::apply_sets::<P>(s, sets)
        &&& sends_of::<P>(es) == gg::send_msgs::<P>(sends)
        &&& group_shape_ok::<P>(label, es)
        &&& P::action_holds(label, s, replay_from::<P>(s, es), c, sends_of::<P>(es))
    }),
{
    let es = seg_entries::<P>(opener, sets, sends);
    lemma_set_entries_len::<P>(sets);
    lemma_send_entries_len::<P>(sends);
    lemma_set_entries_props::<P>(s, opener, sets);
    let l1 = seq![opener] + set_entries::<P>(sets);
    lemma_send_entries_props::<P>(s, l1, sends);
    assert(es =~= l1 + send_entries::<P>(sends));
    assert(es[0] == opener);
    assert forall|k: int| 1 <= k < es.len() implies !is_opener::<P>(#[trigger] es[k]) by {
        if k < l1.len() { assert(es[k] == l1[k]); assert(l1[k] == set_entries::<P>(sets)[k - 1]); lemma_set_entries_index::<P>(sets, k - 1); }
        else { assert(es[k] == send_entries::<P>(sends)[k - l1.len()]); lemma_send_entries_index::<P>(sends, k - l1.len()); }
    }
    assert forall|k: int| 0 <= k < es.len() implies pendable::<P>(#[trigger] es[k]) by {
        if k == 0 {}
        else if k < l1.len() { assert(es[k] == set_entries::<P>(sets)[k - 1]); lemma_set_entries_index::<P>(sets, k - 1); }
        else { assert(es[k] == send_entries::<P>(sends)[k - l1.len()]); lemma_send_entries_index::<P>(sends, k - l1.len()); }
    }
    assert(trigger_of::<P>(es) == Option::Some(opener));
    assert forall|k: int| 0 <= k < es.len() && (#[trigger] es[k]) is Send implies P::dst_ok(label, trigger_of::<P>(es), es[k]->Send_0) by {
        if k < l1.len() {
            if k > 0 { assert(es[k] == set_entries::<P>(sets)[k - 1]); lemma_set_entries_index::<P>(sets, k - 1); }
        } else {
            let j = k - l1.len();
            assert(es[k] == send_entries::<P>(sends)[j]);
            lemma_send_entries_index::<P>(sends, j);
            assert(sends[j].0 == es[k]->Send_0);
        }
    }
}

pub proof fn lemma_set_entries_index<P: LogProtocol>(sets: Seq<(P::Field, P::Value)>, k: int)
    requires 0 <= k < sets.len(),
    ensures set_entries::<P>(sets).len() == sets.len(), set_entries::<P>(sets)[k] == Entry::<P>::Set(sets[k].0, sets[k].1),
    decreases sets.len(),
{
    lemma_set_entries_len::<P>(sets);
    if k < sets.len() - 1 { lemma_set_entries_index::<P>(sets.drop_last(), k); }
}

pub proof fn lemma_set_entries_len<P: LogProtocol>(sets: Seq<(P::Field, P::Value)>)
    ensures set_entries::<P>(sets).len() == sets.len(),
    decreases sets.len(),
{
    if sets.len() > 0 { lemma_set_entries_len::<P>(sets.drop_last()); }
}

pub proof fn lemma_send_entries_index<P: LogProtocol>(sends: Seq<(int, P::Msg)>, k: int)
    requires 0 <= k < sends.len(),
    ensures send_entries::<P>(sends).len() == sends.len(), send_entries::<P>(sends)[k] == Entry::<P>::Send(sends[k].0, sends[k].1),
    decreases sends.len(),
{
    lemma_send_entries_len::<P>(sends);
    if k < sends.len() - 1 { lemma_send_entries_index::<P>(sends.drop_last(), k); }
}

pub proof fn lemma_send_entries_len<P: LogProtocol>(sends: Seq<(int, P::Msg)>)
    ensures send_entries::<P>(sends).len() == sends.len(),
    decreases sends.len(),
{
    if sends.len() > 0 { lemma_send_entries_len::<P>(sends.drop_last()); }
}

/// The opener then the writes: replay is the writes' fold, no sends.
pub proof fn lemma_set_entries_props<P: LogProtocol>(s: P::State, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>)
    requires is_opener::<P>(opener),
    ensures
        replay_from::<P>(s, seq![opener] + set_entries::<P>(sets)) == gg::apply_sets::<P>(s, sets),
        sends_of::<P>(seq![opener] + set_entries::<P>(sets)) == Seq::<P::Msg>::empty(),
    decreases sets.len(),
{
    if sets.len() == 0 {
        assert(seq![opener] + set_entries::<P>(sets) =~= Seq::<Entry<P>>::empty().push(opener));
        lemma_replay_from_push::<P>(s, Seq::<Entry<P>>::empty(), opener);
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(Seq::<Entry<P>>::empty(), opener);
    } else {
        lemma_set_entries_props::<P>(s, opener, sets.drop_last());
        let d = seq![opener] + set_entries::<P>(sets.drop_last());
        let e: Entry<P> = Entry::Set(sets.last().0, sets.last().1);
        assert(seq![opener] + set_entries::<P>(sets) =~= d.push(e));
        lemma_replay_from_push::<P>(s, d, e);
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(d, e);
        gg::lemma_apply_sets_push::<P>(s, sets.drop_last(), sets.last());
        assert(sets.drop_last().push(sets.last()) =~= sets);
    }
}

/// Then the sends: replay unchanged, the sends in order.
pub proof fn lemma_send_entries_props<P: LogProtocol>(s: P::State, l1: Seq<Entry<P>>, sends: Seq<(int, P::Msg)>)
    requires sends_of::<P>(l1) == Seq::<P::Msg>::empty(),
    ensures
        replay_from::<P>(s, l1 + send_entries::<P>(sends)) == replay_from::<P>(s, l1),
        sends_of::<P>(l1 + send_entries::<P>(sends)) == gg::send_msgs::<P>(sends),
    decreases sends.len(),
{
    if sends.len() == 0 {
        assert(l1 + send_entries::<P>(sends) =~= l1);
    } else {
        lemma_send_entries_props::<P>(s, l1, sends.drop_last());
        let d = l1 + send_entries::<P>(sends.drop_last());
        let e: Entry<P> = Entry::Send(sends.last().0, sends.last().1);
        assert(l1 + send_entries::<P>(sends) =~= d.push(e));
        lemma_replay_from_push::<P>(s, d, e);
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(d, e);
        gg::lemma_send_msgs_push::<P>(sends.drop_last(), sends.last());
        assert(sends.drop_last().push(sends.last()) =~= sends);
    }
}

/// GroupValid: the history's part (`group_valid_hist`: ticket order, each group's shape, the accounting), the
/// ledger is well formed over the history (every pendable record has one owner; the open tickets own exactly
/// the pending records; the retired tickets are exactly the certified groups), and every certified group opens
/// with an opener. Nothing here mentions the specification's actions.
pub open spec fn group_valid<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book) -> bool {
    &&& group_valid_hist::<P>(s0, h)
    &&& b.wf::<P>(h)
    &&& groups_opened::<P>(cert_groups::<P>(h))
}

/// What a ticketed node keeps: GroupValid and LogLegal, side by side. (Before 2026-11-20:
/// `log_refines_from && b.wf(h) && groups_opened`, the same clauses grouped otherwise.)
pub open spec fn ticket_ok<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, c: P::Consts) -> bool {
    &&& group_valid::<P>(s0, h, b)
    &&& log_legal::<P>(s0, h, c)
}

/// The certified log of a ticketed node.
pub open spec fn cert_log<P: LogProtocol>(h: Seq<Rec<P>>) -> Seq<Entry<P>> {
    flatten::<P>(cert_groups::<P>(h))
}

/// The certified log is a log under the sequential discipline, replaying to the certified state.
pub proof fn lemma_cert_log_ok<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, c: P::Consts)
    requires ticket_ok::<P>(s0, h, b, c),
    ensures
        log_inv_from::<P>(s0, cert_log::<P>(h), c), wf::<P>(cert_log::<P>(h)), routed::<P>(cert_log::<P>(h)), fully_closed::<P>(cert_log::<P>(h)),
        replay_from::<P>(s0, cert_log::<P>(h)) == certified_from::<P>(s0, h),
        pending::<P>(h).len() == 0 ==> replay_from::<P>(s0, cert_log::<P>(h)) == raw_replay_from::<P>(s0, h),
{
    broadcast use crate::protocol::ghost_log_tickets_split::lemma_path_ok_is; // path_ok = shapes_ok && legal_path
    theorem_flatten::<P>(s0, cert_groups::<P>(h), c);
    if pending::<P>(h).len() == 0 {
        assert(select::<P>(h, pending::<P>(h)) =~= Seq::<Entry<P>>::empty());
    }
}

/// One segment as one fresh ticket on a quiescent history: the certified log grows by the
/// segment, exactly as the sequential discipline's `group` appends it.
pub proof fn ticket_segment<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, sends: Seq<(int, P::Msg)>, label: P::Label, c: P::Consts)
    -> (out: (Seq<Rec<P>>, Book))
    requires
        ticket_ok::<P>(s0, h, b, c), pending::<P>(h).len() == 0,
        gg::group_ok_at::<P>(raw_replay_from::<P>(s0, h), c, opener, sets, sends, label),
        forall|s: P::State, e: Entry<P>| #[trigger] P::enabled(s, e),
    ensures
        ticket_ok::<P>(s0, out.0, out.1, c), pending::<P>(out.0).len() == 0,
        out.0 == h + effs_of::<P>(seg_entries::<P>(opener, sets, sends)) + seq![Rec::<P>::Close(label, range_ids(h.len() as int, (1 + sets.len() + sends.len()) as int), b.next)],
        out.1 == (Book { next: b.next + 1, groups: b.groups.insert(b.next, range_ids(h.len() as int, (1 + sets.len() + sends.len()) as int)), closed: b.closed.insert(b.next) }),
        cert_log::<P>(out.0) == gg::group::<P>(cert_log::<P>(h), opener, sets, sends, label),
        raw_replay_from::<P>(s0, out.0) == gg::apply_sets::<P>(raw_replay_from::<P>(s0, h), sets),
        certified_from::<P>(s0, out.0) == raw_replay_from::<P>(s0, out.0),
        raw_sends::<P>(out.0) == raw_sends::<P>(h) + gg::send_msgs::<P>(sends),
        out.1.next == b.next + 1,
        forall|k: int| 0 <= k < h.len() ==> #[trigger] out.0[k] == h[k],
        h.len() <= out.0.len(),
{
    let s = raw_replay_from::<P>(s0, h);
    lemma_seg_entries_props::<P>(s, opener, sets, sends, label, c);
    let es = seg_entries::<P>(opener, sets, sends);
    let (h2, b2) = ticket_group::<P>(s0, h, b, es, label, c);
    let t = b.next;
    let g = CG { t, label, group: es };
    lemma_flatten_push::<P>(cert_groups::<P>(h), g);
    lemma_group_is_concat::<P>(cert_log::<P>(h), opener, sets, sends, label);
    assert(cert_log::<P>(h2) =~= gg::group::<P>(cert_log::<P>(h), opener, sets, sends, label));
    let gs2 = cert_groups::<P>(h2);
    assert forall|k: int| 0 <= k < gs2.len() implies (#[trigger] gs2[k]).group.len() > 0 && is_opener::<P>(gs2[k].group[0]) by {
        if k < gs2.len() - 1 { assert(gs2[k] == cert_groups::<P>(h)[k]); } else { assert(gs2[k] == g); }
    }
    assert(select::<P>(h2, pending::<P>(h2)) =~= Seq::<Entry<P>>::empty());
    (h2, b2)
}

// ---------------------------------------------------------------
// Extending a ticketed node by a sequential suffix: what the builders that compute their
// new log as a value use (openraft's eager sends, client batches, follower components)
// ---------------------------------------------------------------

/// No marks at all (the host-boundary marks of raft-rs; openraft records none).
pub open spec fn no_marks<P: LogProtocol>(log: Seq<Entry<P>>) -> bool {
    forall|k: int| 0 <= k < log.len() ==> !is_mark::<P>(#[trigger] log[k])
}

/// The first `Close` at or after `i` (`log.len()` if none).
pub open spec fn first_close<P: LogProtocol>(log: Seq<Entry<P>>, i: int) -> int
    decreases log.len() - i,
{
    if i < 0 || i >= log.len() { log.len() as int } else if is_close::<P>(log[i]) { i } else { first_close::<P>(log, i + 1) }
}

pub proof fn lemma_first_close<P: LogProtocol>(log: Seq<Entry<P>>, i: int)
    requires 0 <= i <= log.len(),
    ensures
        i <= first_close::<P>(log, i) <= log.len(),
        forall|k: int| i <= k < first_close::<P>(log, i) ==> !is_close::<P>(#[trigger] log[k]),
        first_close::<P>(log, i) < log.len() ==> is_close::<P>(log[first_close::<P>(log, i)]),
        (exists|k: int| i <= k < log.len() && is_close::<P>(#[trigger] log[k])) ==> first_close::<P>(log, i) < log.len(),
    decreases log.len() - i,
{
    if i < log.len() && !is_close::<P>(log[i]) { lemma_first_close::<P>(log, i + 1); }
}

/// The sends of a range are the sends of its entries.
pub proof fn lemma_sends_between_subrange<P: LogProtocol>(log: Seq<Entry<P>>, lo: int, hi: int)
    requires 0 <= lo <= hi <= log.len(),
    ensures sends_between::<P>(log, lo, hi) == sends_of::<P>(log.subrange(lo, hi)),
    decreases hi - lo,
{
    if lo < hi {
        lemma_sends_between_subrange::<P>(log, lo, hi - 1);
        assert(log.subrange(lo, hi) =~= log.subrange(lo, hi - 1).push(log[hi - 1]));
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(log.subrange(lo, hi - 1), log[hi - 1]);
    } else {
        assert(log.subrange(lo, hi) =~= Seq::<Entry<P>>::empty());
    }
}

/// A closed log without marks is empty or ends with a `Close`.
pub proof fn lemma_closed_no_marks_ends_close<P: LogProtocol>(log: Seq<Entry<P>>)
    requires fully_closed::<P>(log), no_marks::<P>(log), log.len() > 0,
    ensures is_close::<P>(log.last()),
{
    assert(!is_mark::<P>(log[log.len() - 1]));
    assert(log.last() == log[log.len() - 1]);
    lemma_last_boundary_is_boundary::<P>(log.drop_last());
    if !is_close::<P>(log.last()) {
        assert(last_boundary::<P>(log) == last_boundary::<P>(log.drop_last()));
        assert(last_boundary::<P>(log.drop_last()) <= log.len() - 1);
        assert(false);
    }
}

/// The certified log has no marks.
pub proof fn lemma_cert_log_no_marks<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, c: P::Consts)
    requires ticket_ok::<P>(s0, h, b, c),
    ensures no_marks::<P>(cert_log::<P>(h)),
{
    lemma_cert_groups_pendable::<P>(s0, h, b, c);
    lemma_flatten_no_marks::<P>(cert_groups::<P>(h));
}

pub proof fn lemma_flatten_no_marks<P: LogProtocol>(gs: Seq<CG<P>>)
    requires forall|k: int| 0 <= k < gs.len() ==> forall|j: int| 0 <= j < (#[trigger] gs[k]).group.len() ==> pendable::<P>(#[trigger] gs[k].group[j]),
    ensures no_marks::<P>(flatten::<P>(gs)),
    decreases gs.len(),
{
    if gs.len() > 0 {
        let d = gs.drop_last();
        let g = gs.last();
        assert forall|k: int| 0 <= k < d.len() implies forall|j: int| 0 <= j < (#[trigger] d[k]).group.len() ==> pendable::<P>(#[trigger] d[k].group[j]) by { assert(d[k] == gs[k]); }
        lemma_flatten_no_marks::<P>(d);
        let f = flatten::<P>(gs);
        let fd = flatten::<P>(d);
        assert(gs[gs.len() - 1] == g);
        assert forall|k: int| 0 <= k < f.len() implies !is_mark::<P>(#[trigger] f[k]) by {
            if k < fd.len() { assert(f[k] == fd[k]); }
            else if k < fd.len() + g.group.len() { assert(f[k] == g.group[k - fd.len()]); }
            else { assert(f[k] == Entry::<P>::Close(g.label)); }
        }
    }
}

/// `ticket_ok` says every certified group's entries are pendable (they were recorded as such).
pub proof fn lemma_cert_groups_pendable<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, c: P::Consts)
    requires ticket_ok::<P>(s0, h, b, c),
    ensures forall|k: int| 0 <= k < cert_groups::<P>(h).len() ==> forall|j: int| 0 <= j < (#[trigger] cert_groups::<P>(h)[k]).group.len() ==> pendable::<P>(#[trigger] cert_groups::<P>(h)[k].group[j]),
{
    broadcast use crate::protocol::ghost_log_tickets_split::lemma_path_ok_is; // path_ok = shapes_ok && legal_path
    let gs = cert_groups::<P>(h);
    lemma_path_ok_shape::<P>(s0, gs, c);
}

/// A path's groups have a segment's shape.
pub proof fn lemma_path_ok_shape<P: LocalInv>(s: P::State, gs: Seq<CG<P>>, c: P::Consts)
    requires path_ok::<P>(s, gs, c),
    ensures forall|k: int| 0 <= k < gs.len() ==> group_shape_ok::<P>((#[trigger] gs[k]).label, gs[k].group),
        forall|k: int| 0 <= k < gs.len() ==> forall|j: int| 0 <= j < (#[trigger] gs[k]).group.len() ==> pendable::<P>(#[trigger] gs[k].group[j]),
    decreases gs.len(),
{
    if gs.len() > 0 {
        lemma_path_ok_shape::<P>(s, gs.drop_last(), c);
        assert forall|k: int| 0 <= k < gs.len() implies group_shape_ok::<P>((#[trigger] gs[k]).label, gs[k].group) by {
            if k < gs.len() - 1 { assert(gs[k] == gs.drop_last()[k]); } else { assert(gs[k] == gs.last()); }
        }
    }
}

/// Extend a quiescent ticketed node to a longer log under the sequential discipline: every new
/// segment becomes the next ticket. The node's certified log becomes `l2`.
#[verifier::rlimit(120)]
#[verifier::spinoff_prover]
pub proof fn ticket_extend<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, l2: Seq<Entry<P>>, c: P::Consts)
    -> (out: (Seq<Rec<P>>, Book))
    requires
        ticket_ok::<P>(s0, h, b, c), pending::<P>(h).len() == 0,
        cert_log::<P>(h).is_prefix_of(l2),
        log_inv_from::<P>(s0, l2, c), wf::<P>(l2), routed::<P>(l2), fully_closed::<P>(l2),
        opened::<P>(l2), non_empty_segments::<P>(l2), no_marks::<P>(l2),
        forall|s: P::State, e: Entry<P>| #[trigger] P::enabled(s, e),
    ensures
        ticket_ok::<P>(s0, out.0, out.1, c), pending::<P>(out.0).len() == 0,
        cert_log::<P>(out.0) == l2,
        raw_replay_from::<P>(s0, out.0) == replay_from::<P>(s0, l2),
        certified_from::<P>(s0, out.0) == replay_from::<P>(s0, l2),
        forall|k: int| 0 <= k < h.len() ==> #[trigger] out.0[k] == h[k],
        h.len() <= out.0.len(), b.next <= out.1.next,
        (forall|u: Ticket| !b.open(u)) ==> (forall|u: Ticket| !out.1.open(u)),   // [O10-13] no ticket stays open
        raw_sends::<P>(out.0) == raw_sends::<P>(h) + sends_of::<P>(l2.skip(cert_log::<P>(h).len() as int)),   // [O10-13] the raw sends grow by the suffix's
    decreases l2.len() - cert_log::<P>(h).len(),
{
    let l = cert_log::<P>(h);
    lemma_cert_log_ok::<P>(s0, h, b, c);
    lemma_cert_log_no_marks::<P>(s0, h, b, c);
    assert(l.is_prefix_of(l2));
    if l.len() == l2.len() {
        assert(l2 =~= l);
        assert(l2.skip(l.len() as int) =~= Seq::<Entry<P>>::empty());
        assert(raw_sends::<P>(h) + sends_of::<P>(Seq::<Entry<P>>::empty()) =~= raw_sends::<P>(h));
        (h, b)
    } else {
        let i = l.len() as int;
        let (es, label) = lemma_first_segment::<P>(s0, l, l2, c);
        let j = i + es.len() as int;
        assert(l2.take(j + 1)[j] == Entry::<P>::Close(label));
        assert(l2[j] == Entry::<P>::Close(label));
        assert forall|k: int| 0 <= k < es.len() implies pendable::<P>(#[trigger] es[k]) by {}
        let raw = raw_replay_from::<P>(s0, h);
        assert(replay_from::<P>(s0, l) == raw);
        let (h1, b1) = ticket_group::<P>(s0, h, b, es, label, c);
        let g = CG { t: b.next, label, group: es };
        if forall|u: Ticket| !b.open(u) {
            assert forall|u: Ticket| !b1.open(u) by { if u != b.next { assert(!b.open(u)); } }
        }
        lemma_flatten_push::<P>(cert_groups::<P>(h), g);
        assert(cert_log::<P>(h1) =~= l2.take(j + 1));
        assert(cert_log::<P>(h1).is_prefix_of(l2)) by { assert(l2.take(j + 1).take(j + 1) =~= l2.take(j + 1)); }
        let gs1 = cert_groups::<P>(h1);
        assert forall|k: int| 0 <= k < gs1.len() implies (#[trigger] gs1[k]).group.len() > 0 && is_opener::<P>(gs1[k].group[0]) by {
            if k < gs1.len() - 1 { assert(gs1[k] == cert_groups::<P>(h)[k]); } else { assert(gs1[k] == g); }
        }
        assert(select::<P>(h1, pending::<P>(h1)) =~= Seq::<Entry<P>>::empty());
        let out = ticket_extend::<P>(s0, h1, b1, l2, c);
        assert forall|k: int| 0 <= k < h.len() implies #[trigger] out.0[k] == h[k] by { assert(out.0[k] == h1[k]); }
        assert(select::<P>(out.0, pending::<P>(out.0)) =~= Seq::<Entry<P>>::empty());
        // the raw sends: the segment's, then the rest's
        assert(l2.skip(i) =~= es.push(l2[j]) + l2.skip(j + 1));
        lemma_sends_of_concat::<P>(es.push(l2[j]), l2.skip(j + 1));
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(es, l2[j]);
        assert(sends_of::<P>(es.push(l2[j])) == sends_of::<P>(es));
        assert(cert_log::<P>(h1).len() == j + 1);
        assert(raw_sends::<P>(out.0) == raw_sends::<P>(h1) + sends_of::<P>(l2.skip(j + 1)));
        assert(raw_sends::<P>(h1) == raw_sends::<P>(h) + sends_of::<P>(es));
        assert(raw_sends::<P>(out.0) =~= raw_sends::<P>(h) + sends_of::<P>(l2.skip(i)));
        out
    }
}

/// The sends of a concatenation.
pub proof fn lemma_sends_of_concat<P: LogProtocol>(xs: Seq<Entry<P>>, ys: Seq<Entry<P>>)
    ensures sends_of::<P>(xs + ys) == sends_of::<P>(xs) + sends_of::<P>(ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
        assert(sends_of::<P>(xs) + sends_of::<P>(ys) =~= sends_of::<P>(xs));
    } else {
        let d = ys.drop_last();
        lemma_sends_of_concat::<P>(xs, d);
        assert(xs + ys =~= (xs + d).push(ys.last()));
        assert(ys =~= d.push(ys.last()));
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(xs + d, ys.last());
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(d, ys.last());
        if ys.last() is Send {
            assert(sends_of::<P>(xs) + sends_of::<P>(ys) =~= (sends_of::<P>(xs) + sends_of::<P>(d)).push(ys.last()->Send_1));
        }
    }
}

// ---------------------------------------------------------------
// The sequential discipline's shape, kept by appending a segment
// ---------------------------------------------------------------

/// The shape the bridges need of a sequential log beyond `wf`/`routed`/`log_inv`. Opaque: carried as
/// one fact by `layer_ok`, opened only where it is proved or consumed.
#[verifier::opaque]
pub open spec fn seq_disc<P: LogProtocol>(log: Seq<Entry<P>>) -> bool {
    &&& opened::<P>(log)
    &&& non_empty_segments::<P>(log)
    &&& no_marks::<P>(log)
}

/// With no marks, a boundary is the start or the position after a `Close`.
pub proof fn lemma_boundary_no_marks<P: LogProtocol>(log: Seq<Entry<P>>, k: int)
    requires no_marks::<P>(log), 0 <= k <= log.len(),
    ensures is_boundary::<P>(log, k) == (k == 0 || is_close::<P>(log[k - 1])),
{
    if k > 0 { assert(!is_mark::<P>(log[k - 1])); }
}

/// Appending a segment (an opener, then plain entries, then its `Close`) keeps the shape.
pub proof fn lemma_append_segment_disc<P: LocalInv>(l: Seq<Entry<P>>, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, sends: Seq<(int, P::Msg)>, label: P::Label)
    requires seq_disc::<P>(l), fully_closed::<P>(l), is_opener::<P>(opener),
    ensures seq_disc::<P>(l + seg_entries::<P>(opener, sets, sends) + seq![Entry::<P>::Close(label)]),
{
    reveal(seq_disc);
    let es = seg_entries::<P>(opener, sets, sends);
    lemma_set_entries_len::<P>(sets);
    lemma_send_entries_len::<P>(sends);
    let l2 = l + es + seq![Entry::<P>::Close(label)];
    let i = l.len() as int;
    let m = es.len() as int;
    assert(es[0] == opener);
    assert forall|k: int| 1 <= k < m implies !is_opener::<P>(#[trigger] es[k]) && pendable::<P>(es[k]) by {
        if k <= sets.len() { assert(es[k] == set_entries::<P>(sets)[k - 1]); lemma_set_entries_index::<P>(sets, k - 1); }
        else { assert(es[k] == send_entries::<P>(sends)[k - 1 - sets.len()]); lemma_send_entries_index::<P>(sends, k - 1 - sets.len()); }
    }
    assert forall|k: int| 0 <= k < l2.len() implies !is_mark::<P>(#[trigger] l2[k]) by {
        if k < i { assert(l2[k] == l[k]); } else if k < i + m { assert(l2[k] == es[k - i]); if k - i > 0 { assert(pendable::<P>(es[k - i])); } } else { assert(l2[k] == Entry::<P>::Close(label)); }
    }
    assert(no_marks::<P>(l2));
    // the closes of l2: those of l, and the new one at the end
    assert forall|k: int| 0 <= k < l2.len() && is_close::<P>(#[trigger] l2[k]) implies !is_boundary::<P>(l2, k) by {
        lemma_boundary_no_marks::<P>(l2, k);
        if k < i {
            assert(l2[k] == l[k]);
            lemma_boundary_no_marks::<P>(l, k);
            if k > 0 { assert(l2[k - 1] == l[k - 1]); }
        } else if k < i + m {
            assert(l2[k] == es[k - i]);
            if k - i > 0 { assert(pendable::<P>(es[k - i])); }
            assert(!is_close::<P>(l2[k]));
        } else {
            assert(k == i + m);
            assert(l2[k - 1] == es[m - 1]);
            if m - 1 > 0 { assert(pendable::<P>(es[m - 1])); }
            assert(!is_close::<P>(l2[k - 1]));
        }
    }
    assert(non_empty_segments::<P>(l2));
    assert forall|k: int| 0 <= k < l2.len() && is_boundary::<P>(l2, k) && !is_mark::<P>(#[trigger] l2[k]) implies is_opener::<P>(l2[k]) by {
        lemma_boundary_no_marks::<P>(l2, k);
        if k < i {
            assert(l2[k] == l[k]);
            lemma_boundary_no_marks::<P>(l, k);
            if k > 0 { assert(l2[k - 1] == l[k - 1]); }
        } else if k == i {
            assert(l2[k] == opener);
        } else {
            // inside the segment or its Close: the entry before is no Close
            assert(l2[k - 1] == es[k - 1 - i]);
            if k - 1 - i > 0 { assert(pendable::<P>(es[k - 1 - i])); }
            assert(!is_close::<P>(l2[k - 1]));
        }
    }
    assert(opened::<P>(l2));
}

/// The certified log of a ticketed node has the shape.
pub proof fn lemma_cert_log_disc<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, c: P::Consts)
    requires ticket_ok::<P>(s0, h, b, c),
    ensures seq_disc::<P>(cert_log::<P>(h)),
{
    broadcast use crate::protocol::ghost_log_tickets_split::lemma_path_ok_is; // path_ok = shapes_ok && legal_path
    reveal(seq_disc);
    lemma_flatten_disc::<P>(s0, cert_groups::<P>(h), c);
}

pub proof fn lemma_flatten_disc<P: LocalInv>(s0: P::State, gs: Seq<CG<P>>, c: P::Consts)
    requires path_ok::<P>(s0, gs, c), groups_opened::<P>(gs),
    ensures seq_disc::<P>(flatten::<P>(gs)),
    decreases gs.len(),
{
    reveal(seq_disc);
    if gs.len() == 0 {
        assert(flatten::<P>(gs) =~= Seq::<Entry<P>>::empty());
    } else {
        let d = gs.drop_last();
        let g = gs.last();
        assert forall|k: int| 0 <= k < d.len() implies (#[trigger] d[k]).group.len() > 0 && is_opener::<P>(d[k].group[0]) by { assert(d[k] == gs[k]); }
        lemma_flatten_disc::<P>(s0, d, c);
        theorem_flatten::<P>(s0, d, c);
        assert(gs[gs.len() - 1] == g);
        lemma_append_group_disc::<P>(flatten::<P>(d), g);
    }
}

/// Appending a group's entries and its `Close` keeps the shape (the group's entries: an opener,
/// then pendable non-openers).
pub proof fn lemma_append_group_disc<P: LocalInv>(l: Seq<Entry<P>>, g: CG<P>)
    requires
        seq_disc::<P>(l), fully_closed::<P>(l),
        g.group.len() > 0, is_opener::<P>(g.group[0]),
        forall|k: int| 1 <= k < g.group.len() ==> !is_opener::<P>(#[trigger] g.group[k]),
        forall|k: int| 0 <= k < g.group.len() ==> pendable::<P>(#[trigger] g.group[k]),
    ensures seq_disc::<P>(l + g.group + seq![Entry::<P>::Close(g.label)]),
{
    reveal(seq_disc);
    let es = g.group;
    let l2 = l + es + seq![Entry::<P>::Close(g.label)];
    let i = l.len() as int;
    let m = es.len() as int;
    assert forall|k: int| 0 <= k < l2.len() implies !is_mark::<P>(#[trigger] l2[k]) by {
        if k < i { assert(l2[k] == l[k]); } else if k < i + m { assert(l2[k] == es[k - i]); } else { assert(l2[k] == Entry::<P>::Close(g.label)); }
    }
    assert forall|k: int| 0 <= k < l2.len() && is_close::<P>(#[trigger] l2[k]) implies !is_boundary::<P>(l2, k) by {
        lemma_boundary_no_marks::<P>(l2, k);
        if k < i {
            assert(l2[k] == l[k]);
            lemma_boundary_no_marks::<P>(l, k);
            if k > 0 { assert(l2[k - 1] == l[k - 1]); }
        } else if k < i + m {
            assert(l2[k] == es[k - i]);
        } else {
            assert(l2[k - 1] == es[m - 1]);
        }
    }
    assert forall|k: int| 0 <= k < l2.len() && is_boundary::<P>(l2, k) && !is_mark::<P>(#[trigger] l2[k]) implies is_opener::<P>(l2[k]) by {
        lemma_boundary_no_marks::<P>(l2, k);
        if k < i {
            assert(l2[k] == l[k]);
            lemma_boundary_no_marks::<P>(l, k);
            if k > 0 { assert(l2[k - 1] == l[k - 1]); }
        } else if k == i {
            assert(l2[k] == es[0]);
        } else {
            assert(l2[k - 1] == es[k - 1 - i]);
        }
    }
}

// ---------------------------------------------------------------
// [O10-13] Open groups: a segment whose sends are recorded later than its writes, certified at
// its opening position once they are (the follower's append: the accept opens, the flush report
// closes). The swap rule: a `Send` is pulled back over the pending effects recorded after the
// group's writes; nothing else may be.
// ---------------------------------------------------------------

/// Strictly increasing positions.
pub open spec fn increasing(xs: Seq<int>) -> bool {
    forall|i: int, j: int| 0 <= i < j < xs.len() ==> xs[i] < xs[j]
}

/// `xs` restricted to the members of `selected`, order kept: the complement of `remove`.
pub open spec fn keep(xs: Seq<int>, selected: Seq<int>) -> Seq<int>
    decreases xs.len(),
{
    if xs.len() == 0 { Seq::empty() } else {
        let rest = keep(xs.drop_last(), selected);
        if selected.contains(xs.last()) { rest.push(xs.last()) } else { rest }
    }
}

/// The swap rule for a selection of pending positions: a selected effect that some unselected
/// pending effect precedes is a `Send`. Everything else of the selection stands at the front of
/// the pending effects, so certifying the selection first changes no replay.
pub open spec fn swap_ok<P: LogProtocol>(h: Seq<Rec<P>>, ids: Seq<int>) -> bool {
    forall|i: int, j: int| #![trigger ids.contains(i), pending::<P>(h).contains(j)]
        ids.contains(i) && pending::<P>(h).contains(j) && j < i && !ids.contains(j) ==> at::<P>(h, i) is Send
}

pub proof fn lemma_range_ids_index(lo: int, n: int, k: int)
    requires 0 <= k < n,
    ensures range_ids(lo, n).len() == n, range_ids(lo, n)[k] == lo + k,
    decreases n,
{
    lemma_range_ids_members(lo, n, lo);
    if k < n - 1 { lemma_range_ids_index(lo, n - 1, k); }
}

pub proof fn lemma_range_ids_increasing(lo: int, n: int)
    ensures increasing(range_ids(lo, n)),
{
    lemma_range_ids_members(lo, n, lo);
    assert forall|i: int, j: int| 0 <= i < j < range_ids(lo, n).len() implies range_ids(lo, n)[i] < range_ids(lo, n)[j] by {
        lemma_range_ids_index(lo, n, i);
        lemma_range_ids_index(lo, n, j);
    }
}

/// A selection reads the same entries from any history that agrees with `h` at its positions.
pub proof fn lemma_select_same<P: LogProtocol>(h: Seq<Rec<P>>, h2: Seq<Rec<P>>, ids: Seq<int>)
    requires forall|i: int| #[trigger] ids.contains(i) ==> 0 <= i < h.len() && i < h2.len() && h2[i] == h[i],
    ensures select::<P>(h2, ids) == select::<P>(h, ids),
    decreases ids.len(),
{
    reveal_with_fuel(select, 2);
    if ids.len() > 0 {
        assert(ids =~= ids.drop_last().push(ids.last()));
        assert forall|i: int| ids.drop_last().contains(i) implies 0 <= i < h.len() && i < h2.len() && h2[i] == h[i] by { assert(ids.contains(i)); }
        assert(ids.contains(ids.last()));
        lemma_select_same::<P>(h, h2, ids.drop_last());
        assert(at::<P>(h2, ids.last()) == at::<P>(h, ids.last()));
    }
}

pub proof fn lemma_select_concat<P: LogProtocol>(h: Seq<Rec<P>>, xs: Seq<int>, ys: Seq<int>)
    ensures select::<P>(h, xs + ys) == select::<P>(h, xs) + select::<P>(h, ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
        assert(select::<P>(h, xs) + select::<P>(h, ys) =~= select::<P>(h, xs));
    } else {
        let d = ys.drop_last();
        lemma_select_concat::<P>(h, xs, d);
        assert(xs + ys =~= (xs + d).push(ys.last()));
        lemma_select_push::<P>(h, xs + d, ys.last());
        assert(ys =~= d.push(ys.last()));
        lemma_select_push::<P>(h, d, ys.last());
        assert(select::<P>(h, xs) + select::<P>(h, ys) =~= (select::<P>(h, xs) + select::<P>(h, d)).push(at::<P>(h, ys.last())));
    }
}

pub proof fn lemma_increasing_concat(xs: Seq<int>, ys: Seq<int>)
    requires increasing(xs), increasing(ys), forall|i: int, j: int| xs.contains(i) && ys.contains(j) ==> i < j,
    ensures increasing(xs + ys),
{
    assert forall|i: int, j: int| 0 <= i < j < (xs + ys).len() implies (xs + ys)[i] < (xs + ys)[j] by {
        if j < xs.len() {}
        else if i < xs.len() { assert(xs.contains(xs[i])); assert(ys.contains(ys[j - xs.len()])); }
        else {}
    }
}

/// Under a total `enabled`, every entry stream is valid.
pub proof fn lemma_valid_from_total<P: LogProtocol>(s: P::State, es: Seq<Entry<P>>)
    requires forall|s: P::State, e: Entry<P>| #[trigger] P::enabled(s, e),
    ensures valid_from::<P>(s, es),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_valid_from_total::<P>(s, es.drop_last());
        assert(es =~= es.drop_last().push(es.last()));
        lemma_valid_from_push::<P>(s, es.drop_last(), es.last());
    }
}

pub proof fn lemma_remove_increasing(xs: Seq<int>, selected: Seq<int>)
    requires increasing(xs),
    ensures increasing(remove(xs, selected)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let p = xs.drop_last();
        assert(increasing(p)) by {
            assert forall|i: int, j: int| 0 <= i < j < p.len() implies p[i] < p[j] by { assert(p[i] == xs[i]); assert(p[j] == xs[j]); }
        }
        lemma_remove_increasing(p, selected);
        lemma_remove_members(p, selected);
        if !selected.contains(xs.last()) {
            let r = remove(p, selected);
            assert(remove(xs, selected) == r.push(xs.last()));
            assert forall|i: int, j: int| 0 <= i < j < r.push(xs.last()).len() implies r.push(xs.last())[i] < r.push(xs.last())[j] by {
                if j < r.len() {} else {
                    assert(r.contains(r[i]));
                    assert(p.contains(r[i]));
                    let k = choose|k: int| 0 <= k < p.len() && p[k] == r[i];
                    assert(xs[k] == r[i]);
                    assert(xs[k] < xs[xs.len() - 1]);
                }
            }
        }
    }
}

/// The pending positions are increasing (a new effect stands at the end; a `Close` only removes).
pub proof fn lemma_pending_increasing<P: LogProtocol>(h: Seq<Rec<P>>)
    ensures increasing(pending::<P>(h)),
    decreases h.len(),
{
    reveal_with_fuel(pending, 2);
    if h.len() > 0 {
        let p = h.drop_last();
        lemma_pending_increasing::<P>(p);
        lemma_pending_range::<P>(p);
        assert(h =~= p.push(h.last()));
        match h.last() {
            Rec::Eff(e) => {
                if pendable::<P>(e) {
                    let q = pending::<P>(p);
                    let last = h.len() - 1;
                    let q2 = q.push(last);
                    assert(pending::<P>(h) == q2);
                    assert forall|i: int, j: int| 0 <= i < j < q2.len() implies q2[i] < q2[j] by {
                        if j < q.len() {} else { assert(q.contains(q[i])); }
                    }
                }
            }
            Rec::Close(_, ids, _) => { lemma_remove_increasing(pending::<P>(p), ids); }
        }
    }
}

/// `keep` reads only the membership of the selection at the members of `xs`.
pub proof fn lemma_keep_ext(xs: Seq<int>, s1: Seq<int>, s2: Seq<int>)
    requires forall|x: int| xs.contains(x) ==> (s1.contains(x) <==> s2.contains(x)),
    ensures keep(xs, s1) == keep(xs, s2),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let p = xs.drop_last();
        assert forall|x: int| p.contains(x) implies (s1.contains(x) <==> s2.contains(x)) by { assert(xs.contains(x)); }
        lemma_keep_ext(p, s1, s2);
        assert(xs.contains(xs.last()));
    }
}

/// An increasing selection of an increasing sequence is what `keep` leaves.
pub proof fn lemma_keep_sorted(xs: Seq<int>, ids: Seq<int>)
    requires increasing(xs), increasing(ids), forall|i: int| ids.contains(i) ==> xs.contains(i),
    ensures keep(xs, ids) == ids,
    decreases xs.len(),
{
    if xs.len() == 0 {
        if ids.len() > 0 { assert(ids.contains(ids[0])); }
        assert(keep(xs, ids) =~= ids);
    } else {
        let p = xs.drop_last();
        let q = xs.last();
        assert(increasing(p)) by {
            assert forall|i: int, j: int| 0 <= i < j < p.len() implies p[i] < p[j] by { assert(p[i] == xs[i]); assert(p[j] == xs[j]); }
        }
        // every member of xs is at most q
        assert forall|x: int| xs.contains(x) implies x <= q by {
            let k = choose|k: int| 0 <= k < xs.len() && xs[k] == x;
            if k < xs.len() - 1 { assert(xs[k] < xs[xs.len() - 1]); }
        }
        // a member of xs other than q is a member of p
        assert forall|x: int| xs.contains(x) && x != q implies p.contains(x) by {
            let k = choose|k: int| 0 <= k < xs.len() && xs[k] == x;
            assert(k < xs.len() - 1);
            assert(p[k] == x);
        }
        if ids.contains(q) {
            let m = choose|m: int| 0 <= m < ids.len() && ids[m] == q;
            if m < ids.len() - 1 {
                assert(ids.contains(ids[m + 1]));
                assert(ids[m] < ids[m + 1]);
                assert(ids[m + 1] <= q);
            }
            assert(m == ids.len() - 1);
            let d = ids.drop_last();
            assert(ids =~= d.push(q));
            assert(increasing(d)) by {
                assert forall|i: int, j: int| 0 <= i < j < d.len() implies d[i] < d[j] by { assert(d[i] == ids[i]); assert(d[j] == ids[j]); }
            }
            assert forall|i: int| d.contains(i) implies p.contains(i) by {
                let k = choose|k: int| 0 <= k < d.len() && d[k] == i;
                assert(ids[k] == i);
                assert(ids[k] < ids[ids.len() - 1]);
                assert(ids.contains(i));
            }
            lemma_keep_sorted(p, d);
            assert forall|x: int| p.contains(x) implies (ids.contains(x) <==> d.contains(x)) by {
                let k = choose|k: int| 0 <= k < p.len() && p[k] == x;
                assert(xs[k] == x);
                assert(x < q);
                if ids.contains(x) {
                    let k2 = choose|k2: int| 0 <= k2 < ids.len() && ids[k2] == x;
                    assert(k2 < ids.len() - 1);
                    assert(d[k2] == x);
                }
                if d.contains(x) {
                    let k2 = choose|k2: int| 0 <= k2 < d.len() && d[k2] == x;
                    assert(ids[k2] == x);
                }
            }
            lemma_keep_ext(p, ids, d);
            assert(keep(xs, ids) == keep(p, ids).push(q));
        } else {
            assert forall|i: int| ids.contains(i) implies p.contains(i) by { assert(xs.contains(i)); assert(i != q); }
            lemma_keep_sorted(p, ids);
        }
    }
}

/// The swap: replaying an increasing sequence of positions equals replaying the kept positions
/// first and the removed ones after, when every kept position that a removed one precedes is a
/// `Send`.
pub proof fn lemma_swap_replay<P: LogProtocol>(s: P::State, h: Seq<Rec<P>>, xs: Seq<int>, ids: Seq<int>)
    requires
        increasing(xs),
        forall|i: int, j: int| #![trigger ids.contains(i), xs.contains(j)]
            ids.contains(i) && xs.contains(j) && j < i && !ids.contains(j) ==> at::<P>(h, i) is Send,
    ensures replay_from::<P>(s, select::<P>(h, xs)) == replay_from::<P>(replay_from::<P>(s, select::<P>(h, keep(xs, ids))), select::<P>(h, remove(xs, ids))),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(keep(xs, ids) =~= Seq::<int>::empty());
        assert(remove(xs, ids) =~= Seq::<int>::empty());
    } else {
        let p = xs.drop_last();
        let q = xs.last();
        let e = at::<P>(h, q);
        assert(increasing(p)) by {
            assert forall|i: int, j: int| 0 <= i < j < p.len() implies p[i] < p[j] by { assert(p[i] == xs[i]); assert(p[j] == xs[j]); }
        }
        assert forall|j: int| p.contains(j) implies xs.contains(j) && j < q by {
            let k = choose|k: int| 0 <= k < p.len() && p[k] == j;
            assert(xs[k] == j);
            assert(xs[k] < xs[xs.len() - 1]);
        }
        assert forall|i: int, j: int| #![trigger ids.contains(i), p.contains(j)]
            ids.contains(i) && p.contains(j) && j < i && !ids.contains(j) implies at::<P>(h, i) is Send by { assert(xs.contains(j)); }
        lemma_swap_replay::<P>(s, h, p, ids);
        assert(xs =~= p.push(q));
        lemma_select_push::<P>(h, p, q);
        lemma_replay_from_push::<P>(s, select::<P>(h, p), e);
        let c1 = replay_from::<P>(s, select::<P>(h, keep(p, ids)));
        let rem = remove(p, ids);
        if ids.contains(q) {
            assert(keep(xs, ids) == keep(p, ids).push(q));
            assert(remove(xs, ids) == rem);
            lemma_select_push::<P>(h, keep(p, ids), q);
            lemma_replay_from_push::<P>(s, select::<P>(h, keep(p, ids)), e);
            if e is Send {
                assert(replay_from::<P>(s, select::<P>(h, keep(xs, ids))) == c1);
            } else {
                lemma_remove_members(p, ids);
                assert(rem =~= Seq::<int>::empty()) by {
                    if rem.len() > 0 {
                        let j = rem[0];
                        assert(rem.contains(j));
                        assert(p.contains(j));
                        assert(xs.contains(j));
                        assert(xs.contains(q));
                        assert(ids.contains(q));
                        assert(at::<P>(h, q) is Send);
                    }
                }
                assert(select::<P>(h, rem) =~= Seq::<Entry<P>>::empty());
            }
        } else {
            assert(keep(xs, ids) == keep(p, ids));
            assert(remove(xs, ids) == rem.push(q));
            lemma_select_push::<P>(h, rem, q);
            lemma_replay_from_push::<P>(c1, select::<P>(h, rem), e);
        }
    }
}

/// The swap rule holds for a ticket whose writes precede every other open ticket's positions and
/// whose later positions are `Send`s: what the port keeps for its earliest open ticket.
pub proof fn lemma_swap_ok_of_order<P: LogProtocol>(h: Seq<Rec<P>>, b: Book, t: Ticket, n: int)
    requires
        b.wf::<P>(h), b.open(t), 0 <= n <= b.ids(t).len(),
        forall|k: int| n <= k < b.ids(t).len() ==> at::<P>(h, #[trigger] b.ids(t)[k]) is Send,
        forall|u: Ticket, k: int, j: int| #![trigger b.ids(u).contains(j), b.ids(t)[k]]
            b.open(u) && u != t && b.ids(u).contains(j) && 0 <= k < n ==> b.ids(t)[k] < j,
    ensures swap_ok::<P>(h, b.ids(t)),
{
    lemma_pending_range::<P>(h);
    assert forall|i: int, j: int| #![trigger b.ids(t).contains(i), pending::<P>(h).contains(j)]
        b.ids(t).contains(i) && pending::<P>(h).contains(j) && j < i && !b.ids(t).contains(j) implies at::<P>(h, i) is Send by {
        let k = choose|k: int| 0 <= k < b.ids(t).len() && b.ids(t)[k] == i;
        if k < n {
            let u = choose|u: Ticket| #![auto] u < b.next && b.ids(u).contains(j);
            assert(b.open(u));
            assert(u != t);
            assert(b.ids(t)[k] < j);
        }
    }
}

/// Open a group: the opener and the writes recorded under a fresh ticket; its sends and its
/// close come later. Nothing certified changes; the raw state takes the writes.
pub proof fn ticket_open_group<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, c: P::Consts)
    -> (out: (Seq<Rec<P>>, Book))
    requires
        ticket_ok::<P>(s0, h, b, c), is_opener::<P>(opener),
        forall|s: P::State, e: Entry<P>| #[trigger] P::enabled(s, e),
    ensures ({
        let t = b.next;
        let es = seq![opener] + set_entries::<P>(sets);
        let ids = range_ids(h.len() as int, 1 + sets.len() as int);
        &&& ticket_ok::<P>(s0, out.0, out.1, c)
        &&& out.0 == h + effs_of::<P>(es)
        &&& out.0.len() == h.len() + 1 + sets.len()
        &&& out.1 == (Book { next: b.next + 1, groups: b.groups.insert(t, ids), closed: b.closed })
        &&& out.1.open(t) && out.1.ids(t) == ids && increasing(ids) && ids.len() == 1 + sets.len()
        &&& select::<P>(out.0, ids) == es
        &&& forall|u: Ticket| #![auto] u < b.next ==> out.1.ids(u) == b.ids(u) && select::<P>(out.0, b.ids(u)) == select::<P>(h, b.ids(u))
        &&& raw_replay_from::<P>(s0, out.0) == gg::apply_sets::<P>(raw_replay_from::<P>(s0, h), sets)
        &&& raw_sends::<P>(out.0) == raw_sends::<P>(h)
        &&& cert_groups::<P>(out.0) == cert_groups::<P>(h)
        &&& pending::<P>(out.0) == pending::<P>(h) + ids
        &&& forall|k: int| 0 <= k < h.len() ==> #[trigger] out.0[k] == h[k]
    }),
{
    let t = b.next;
    let es = seq![opener] + set_entries::<P>(sets);
    let n = 1 + sets.len() as int;
    let ids = range_ids(h.len() as int, n);
    lemma_set_entries_len::<P>(sets);
    assert(es.len() == n);
    assert forall|k: int| 0 <= k < es.len() implies pendable::<P>(#[trigger] es[k]) by {
        if k > 0 { assert(es[k] == set_entries::<P>(sets)[k - 1]); lemma_set_entries_index::<P>(sets, k - 1); }
    }
    let b1 = ticket_open::<P>(h, b);
    assert(b1.ids(t) =~= Seq::<int>::empty());
    lemma_record_all::<P>(s0, h, b1, t, es, c);
    let h2 = h + effs_of::<P>(es);
    let b2 = Book { groups: b1.groups.insert(t, b1.ids(t) + ids), ..b1 };
    assert(b1.ids(t) + ids =~= ids);
    assert(b2.groups =~= b.groups.insert(t, ids));
    assert(b2 == Book { next: b.next + 1, groups: b.groups.insert(t, ids), closed: b.closed });
    lemma_range_ids_members(h.len() as int, n, h.len() as int);
    lemma_range_ids_increasing(h.len() as int, n);
    lemma_set_entries_props::<P>(raw_replay_from::<P>(s0, h), opener, sets);
    assert(raw_sends::<P>(h) + sends_of::<P>(es) =~= raw_sends::<P>(h));
    assert forall|u: Ticket| #![auto] u < b.next implies b2.ids(u) == b.ids(u) && select::<P>(h2, b.ids(u)) == select::<P>(h, b.ids(u)) by {
        assert(b1.ids(u) == b.ids(u));
        assert forall|i: int| #[trigger] b.ids(u).contains(i) implies 0 <= i < h.len() && i < h2.len() && h2[i] == h[i] by {}
        lemma_select_same::<P>(h, h2, b.ids(u));
    }
    (h2, b2)
}

/// Record a group's sends under its open ticket: the raw sends grow by them, the raw state and
/// everything certified stay, the ticket's selection grows by the send entries.
pub proof fn ticket_add_sends<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, t: Ticket, sends: Seq<(int, P::Msg)>, c: P::Consts)
    -> (out: (Seq<Rec<P>>, Book))
    requires
        ticket_ok::<P>(s0, h, b, c), b.open(t),
        forall|s: P::State, e: Entry<P>| #[trigger] P::enabled(s, e),
    ensures ({
        let ids = range_ids(h.len() as int, sends.len() as int);
        &&& ticket_ok::<P>(s0, out.0, out.1, c)
        &&& out.0 == h + effs_of::<P>(send_entries::<P>(sends))
        &&& out.0.len() == h.len() + sends.len()
        &&& out.1 == (Book { groups: b.groups.insert(t, b.ids(t) + ids), ..b })
        &&& out.1.next == b.next && out.1.closed == b.closed && out.1.open(t)
        &&& out.1.ids(t) == b.ids(t) + ids && ids.len() == sends.len()
        &&& increasing(b.ids(t)) ==> increasing(out.1.ids(t))
        &&& select::<P>(out.0, out.1.ids(t)) == select::<P>(h, b.ids(t)) + send_entries::<P>(sends)
        &&& forall|k: int| b.ids(t).len() <= k < out.1.ids(t).len() ==> at::<P>(out.0, #[trigger] out.1.ids(t)[k]) is Send
        &&& forall|u: Ticket| #![auto] u < b.next && u != t ==> out.1.ids(u) == b.ids(u) && select::<P>(out.0, b.ids(u)) == select::<P>(h, b.ids(u))
        &&& raw_replay_from::<P>(s0, out.0) == raw_replay_from::<P>(s0, h)
        &&& raw_sends::<P>(out.0) == raw_sends::<P>(h) + gg::send_msgs::<P>(sends)
        &&& cert_groups::<P>(out.0) == cert_groups::<P>(h)
        &&& pending::<P>(out.0) == pending::<P>(h) + ids
        &&& forall|k: int| 0 <= k < h.len() ==> #[trigger] out.0[k] == h[k]
    }),
{
    let es = send_entries::<P>(sends);
    let n = sends.len() as int;
    let ids = range_ids(h.len() as int, n);
    lemma_send_entries_len::<P>(sends);
    assert forall|k: int| 0 <= k < es.len() implies pendable::<P>(#[trigger] es[k]) by { lemma_send_entries_index::<P>(sends, k); }
    lemma_record_all::<P>(s0, h, b, t, es, c);
    let h2 = h + effs_of::<P>(es);
    let b2 = Book { groups: b.groups.insert(t, b.ids(t) + ids), ..b };
    lemma_range_ids_members(h.len() as int, n, h.len() as int);
    lemma_range_ids_increasing(h.len() as int, n);
    lemma_send_entries_props::<P>(raw_replay_from::<P>(s0, h), Seq::<Entry<P>>::empty(), sends);
    assert(Seq::<Entry<P>>::empty() + es =~= es);
    // the ticket's selection
    assert forall|i: int| #[trigger] b.ids(t).contains(i) implies 0 <= i < h.len() && i < h2.len() && h2[i] == h[i] by {}
    lemma_select_same::<P>(h, h2, b.ids(t));
    lemma_select_concat::<P>(h2, b.ids(t), ids);
    if increasing(b.ids(t)) {
        assert forall|i: int, j: int| b.ids(t).contains(i) && ids.contains(j) implies i < j by { lemma_range_ids_members(h.len() as int, n, j); }
        lemma_increasing_concat(b.ids(t), ids);
    }
    assert forall|k: int| b.ids(t).len() <= k < b2.ids(t).len() implies at::<P>(h2, #[trigger] b2.ids(t)[k]) is Send by {
        let j = k - b.ids(t).len();
        lemma_range_ids_index(h.len() as int, n, j);
        assert(b2.ids(t)[k] == ids[j]);
        lemma_select_index::<P>(h2, ids, j);
        lemma_send_entries_index::<P>(sends, j);
        assert(es[j] == at::<P>(h2, ids[j]));
    }
    assert forall|u: Ticket| #![auto] u < b.next && u != t implies b2.ids(u) == b.ids(u) && select::<P>(h2, b.ids(u)) == select::<P>(h, b.ids(u)) by {
        assert forall|i: int| #[trigger] b.ids(u).contains(i) implies 0 <= i < h.len() && i < h2.len() && h2[i] == h[i] by {}
        lemma_select_same::<P>(h, h2, b.ids(u));
    }
    (h2, b2)
}

/// Close an open group at its ticket's place once every closed ticket is below it: the group is
/// the segment (opener, writes, sends) its selection reads, it is its labelled action from the
/// certified state, and its sends are the only entries pulled back over later pending effects.
/// The certified log grows by the segment exactly as the sequential discipline appends it.
pub proof fn ticket_close_group<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, t: Ticket, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, sends: Seq<(int, P::Msg)>, label: P::Label, c: P::Consts)
    -> (out: (Seq<Rec<P>>, Book))
    requires
        ticket_ok::<P>(s0, h, b, c), b.open(t),
        forall|s: P::State, e: Entry<P>| #[trigger] P::enabled(s, e),
        forall|k: int| 0 <= k < cert_groups::<P>(h).len() ==> (#[trigger] cert_groups::<P>(h)[k]).t < t,
        increasing(b.ids(t)),
        select::<P>(h, b.ids(t)) == seg_entries::<P>(opener, sets, sends),
        swap_ok::<P>(h, b.ids(t)),
        gg::group_ok_at::<P>(certified_from::<P>(s0, h), c, opener, sets, sends, label),
    ensures ({
        let g = CG { t, label, group: seg_entries::<P>(opener, sets, sends) };
        &&& ticket_ok::<P>(s0, out.0, out.1, c)
        &&& out.0 == h.push(Rec::Close(label, b.ids(t), t))
        &&& out.0.len() == h.len() + 1
        &&& out.1 == b.retire(t) && !out.1.open(t) && out.1.next == b.next
        &&& forall|u: Ticket| #![auto] u < b.next ==> out.1.ids(u) == b.ids(u)
        &&& forall|u: Ticket| #![auto] u < b.next && u != t ==> select::<P>(out.0, b.ids(u)) == select::<P>(h, b.ids(u))
        &&& cert_groups::<P>(out.0) == cert_groups::<P>(h).push(g)
        &&& cert_log::<P>(out.0) == gg::group::<P>(cert_log::<P>(h), opener, sets, sends, label)
        &&& certified_from::<P>(s0, out.0) == gg::apply_sets::<P>(certified_from::<P>(s0, h), sets)
        &&& raw_replay_from::<P>(s0, out.0) == raw_replay_from::<P>(s0, h)
        &&& raw_sends::<P>(out.0) == raw_sends::<P>(h)
        &&& pending::<P>(out.0) == remove(pending::<P>(h), b.ids(t))
        &&& forall|k: int| 0 <= k < h.len() ==> #[trigger] out.0[k] == h[k]
    }),
{
    broadcast use crate::protocol::ghost_log_tickets_split::lemma_path_ok_is; // path_ok = shapes_ok && legal_path
    let ids = b.ids(t);
    let es = seg_entries::<P>(opener, sets, sends);
    let cert = certified_from::<P>(s0, h);
    let gs = cert_groups::<P>(h);
    let g = CG { t, label, group: es };
    lemma_seg_entries_props::<P>(cert, opener, sets, sends, label, c);
    lemma_select_len::<P>(h, ids);
    assert(ids.len() == es.len());
    // the selection is valid and the ticket fresh among the certified groups
    assert(valid_selection::<P>(h, ids)) by {
        assert forall|k: int| 0 <= k < ids.len() implies pending::<P>(h).contains(#[trigger] ids[k]) by { assert(ids.contains(ids[k])); }
    }
    assert(!has_ticket::<P>(gs, t));
    // the path: an append, the group holding from the certified state
    assert(group_holds::<P>(fold_groups::<P>(s0, gs), g, c));
    lemma_path_ok_append::<P>(s0, gs, g, c);
    let gs2 = insert_sorted::<P>(gs, g);
    assert(gs2 == gs.push(g));
    assert(fold_groups::<P>(s0, gs2) == gg::apply_sets::<P>(cert, sets));
    // the accounting: the swap
    lemma_pending_increasing::<P>(h);
    let pend = pending::<P>(h);
    assert forall|i: int| ids.contains(i) implies pend.contains(i) by {}
    lemma_keep_sorted(pend, ids);
    lemma_swap_replay::<P>(cert, h, pend, ids);
    let rest = select::<P>(h, remove(pend, ids));
    assert(replay_from::<P>(fold_groups::<P>(s0, gs2), rest) == raw_replay_from::<P>(s0, h));
    lemma_valid_from_total::<P>(fold_groups::<P>(s0, gs2), rest);
    assert(close_ok::<P>(s0, h, label, ids, t, c));
    let (h2, b2) = ticket_close::<P>(s0, h, b, t, label, c);
    // the certified log and its shape
    lemma_flatten_push::<P>(gs, g);
    lemma_group_is_concat::<P>(cert_log::<P>(h), opener, sets, sends, label);
    assert(cert_log::<P>(h2) =~= gg::group::<P>(cert_log::<P>(h), opener, sets, sends, label));
    assert forall|k: int| 0 <= k < gs2.len() implies (#[trigger] gs2[k]).group.len() > 0 && is_opener::<P>(gs2[k].group[0]) by {
        if k < gs2.len() - 1 { assert(gs2[k] == gs[k]); } else { assert(gs2[k] == g); assert(es[0] == opener); }
    }
    assert forall|u: Ticket| #![auto] u < b.next && u != t implies select::<P>(h2, b.ids(u)) == select::<P>(h, b.ids(u)) by {
        assert forall|i: int| b.ids(u).contains(i) implies 0 <= i < h.len() by {}
        lemma_select_extension::<P>(h, Rec::Close(label, ids, t), b.ids(u));
    }
    assert forall|k: int| 0 <= k < h.len() implies #[trigger] h2[k] == h[k] by {}
    (h2, b2)
}

// ---------------------------------------------------------------
// [O10-13] Canonical segments: the writes before the sends. What lets a closed sequential suffix
// computed as a value (openraft's builders) be read back as (opener, writes, sends) groups, and so
// opened as tickets whose sends may be owed.
// ---------------------------------------------------------------

/// No `Set` after a `Send` within a segment. Opaque: its two-trigger quantifier, left open, was instantiated millions of
/// times in openraft's larger step contexts (1.7M, 2.4M); a proof that reads it reveals it.
#[verifier::opaque]
pub open spec fn canonical<P: LogProtocol>(log: Seq<Entry<P>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < log.len() && (#[trigger] log[i]) is Send && (#[trigger] log[j]) is Set ==>
        exists|k: int| i < k < j && is_close::<P>(#[trigger] log[k])
}

/// The writes of an entry stream, in order.
pub open spec fn sets_of<P: LogProtocol>(es: Seq<Entry<P>>) -> Seq<(P::Field, P::Value)>
    decreases es.len(),
{
    if es.len() == 0 { Seq::empty() } else {
        let r = sets_of::<P>(es.drop_last());
        match es.last() { Entry::Set(f, v) => r.push((f, v)), _ => r }
    }
}

/// The sends of an entry stream, with their destinations, in order.
pub open spec fn send_pairs_of<P: LogProtocol>(es: Seq<Entry<P>>) -> Seq<(int, P::Msg)>
    decreases es.len(),
{
    if es.len() == 0 { Seq::empty() } else {
        let r = send_pairs_of::<P>(es.drop_last());
        match es.last() { Entry::Send(d, m) => r.push((d, m)), _ => r }
    }
}

pub proof fn lemma_no_send_pairs<P: LogProtocol>(es: Seq<Entry<P>>)
    requires forall|k: int| 0 <= k < es.len() ==> !((#[trigger] es[k]) is Send),
    ensures send_pairs_of::<P>(es) == Seq::<(int, P::Msg)>::empty(),
    decreases es.len(),
{
    if es.len() > 0 {
        assert forall|k: int| 0 <= k < es.drop_last().len() implies !((#[trigger] es.drop_last()[k]) is Send) by { assert(es.drop_last()[k] == es[k]); }
        lemma_no_send_pairs::<P>(es.drop_last());
        assert(es.last() == es[es.len() - 1]);
    }
}

/// A segment's entries (an opener, then writes and sends, the writes first) are the segment of its
/// writes and sends.
pub proof fn lemma_canonical_split<P: LogProtocol>(es: Seq<Entry<P>>)
    requires
        es.len() > 0, is_opener::<P>(es[0]),
        forall|k: int| 1 <= k < es.len() ==> (#[trigger] es[k]) is Set || es[k] is Send,
        forall|i: int, j: int| 0 <= i < j < es.len() && (#[trigger] es[i]) is Send ==> !((#[trigger] es[j]) is Set),
    ensures es == seg_entries::<P>(es[0], sets_of::<P>(es), send_pairs_of::<P>(es)),
    decreases es.len(),
{
    if es.len() == 1 {
        // [A20-7] the two unfoldings spelled out (the base case was at the solver's mercy)
        assert(es.last() == es[0]);
        assert(es.drop_last().len() == 0);
        assert(sets_of::<P>(es.drop_last()) =~= Seq::<(P::Field, P::Value)>::empty());
        assert(send_pairs_of::<P>(es.drop_last()) =~= Seq::<(int, P::Msg)>::empty());
        assert(sets_of::<P>(es) =~= Seq::<(P::Field, P::Value)>::empty());
        assert(send_pairs_of::<P>(es) =~= Seq::<(int, P::Msg)>::empty());
        assert(seg_entries::<P>(es[0], sets_of::<P>(es), send_pairs_of::<P>(es)) =~= es);
    } else {
        let d = es.drop_last();
        let e = es.last();
        assert(d[0] == es[0]);
        assert forall|k: int| 1 <= k < d.len() implies (#[trigger] d[k]) is Set || d[k] is Send by { assert(d[k] == es[k]); }
        assert forall|i: int, j: int| 0 <= i < j < d.len() && (#[trigger] d[i]) is Send implies !((#[trigger] d[j]) is Set) by { assert(d[i] == es[i]); assert(d[j] == es[j]); }
        lemma_canonical_split::<P>(d);
        let n = es.len() - 1;
        assert(e == es[n]);
        let a = sets_of::<P>(d);
        let b = send_pairs_of::<P>(d);
        if e is Send {
            let p = (e->Send_0, e->Send_1);
            assert(send_pairs_of::<P>(es) == b.push(p));
            assert(sets_of::<P>(es) == a);
            assert(b.push(p).drop_last() =~= b);
            assert(send_entries::<P>(b.push(p)) == send_entries::<P>(b).push(Entry::<P>::Send(p.0, p.1)));
            assert(seg_entries::<P>(es[0], a, b.push(p)) =~= (seq![es[0]] + set_entries::<P>(a) + send_entries::<P>(b)).push(e));
        } else {
            assert(e is Set);
            let q = (e->Set_0, e->Set_1);
            assert forall|k: int| 0 <= k < d.len() implies !((#[trigger] d[k]) is Send) by { assert(d[k] == es[k]); assert(es[n] is Set); }
            lemma_no_send_pairs::<P>(d);
            assert(sets_of::<P>(es) == a.push(q));
            assert(send_pairs_of::<P>(es) == b);
            assert(send_entries::<P>(b) =~= Seq::<Entry<P>>::empty());
            assert(a.push(q).drop_last() =~= a);
            assert(set_entries::<P>(a.push(q)) == set_entries::<P>(a).push(Entry::<P>::Set(q.0, q.1)));
            assert(seg_entries::<P>(es[0], a.push(q), b) =~= (seq![es[0]] + set_entries::<P>(a) + send_entries::<P>(b)).push(e));
        }
        assert(d.push(e) =~= es);
    }
}

/// Appending a segment keeps a closed, mark-free log canonical.
pub proof fn lemma_canonical_append<P: LogProtocol>(l: Seq<Entry<P>>, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, sends: Seq<(int, P::Msg)>, label: P::Label)
    requires canonical::<P>(l), fully_closed::<P>(l), no_marks::<P>(l), is_opener::<P>(opener),
    ensures canonical::<P>(l + seg_entries::<P>(opener, sets, sends) + seq![Entry::<P>::Close(label)]),
{
    reveal(canonical);
    let es = seg_entries::<P>(opener, sets, sends);
    let l2 = l + es + seq![Entry::<P>::Close(label)];
    let n = l.len() as int;
    lemma_set_entries_len::<P>(sets);
    lemma_send_entries_len::<P>(sends);
    let ns = sets.len() as int;
    assert forall|k: int| 1 <= k < 1 + ns implies (#[trigger] es[k]) is Set by { lemma_set_entries_index::<P>(sets, k - 1); }
    assert forall|k: int| 1 + ns <= k < es.len() implies (#[trigger] es[k]) is Send by { lemma_send_entries_index::<P>(sends, k - 1 - ns); }
    assert forall|i: int, j: int| 0 <= i < j < l2.len() && (#[trigger] l2[i]) is Send && (#[trigger] l2[j]) is Set implies
        exists|k: int| i < k < j && is_close::<P>(#[trigger] l2[k]) by {
        if j < n {
            assert(l[i] == l2[i]);
            assert(l[j] == l2[j]);
            let k = choose|k: int| i < k < j && is_close::<P>(#[trigger] l[k]);
            assert(is_close::<P>(l2[k]));
        } else if i < n {
            lemma_closed_no_marks_ends_close::<P>(l);
            assert(l2[n - 1] == l[n - 1]);
            assert(is_close::<P>(l2[n - 1]));
            assert(i != n - 1);
        } else {
            // both in the segment: a send lies after every write
            assert(i - n < es.len()) by { if i - n == es.len() { assert(l2[i] == Entry::<P>::Close(label)); } }
            assert(j - n < es.len()) by { if j - n == es.len() { assert(l2[j] == Entry::<P>::Close(label)); } }
            assert(l2[i] == es[i - n]);
            assert(l2[j] == es[j - n]);
            assert(es[0] == opener);
            assert(i - n != 0);
            assert(!(1 <= i - n < 1 + ns));
            assert(!(1 + ns <= j - n));
            assert(false);
        }
    }
}

/// [A26-6] The shape half of `lemma_first_segment`, apart (with marks of two kinds the one proof ran over its
/// resource limit): where the first segment past `l` closes, and what lies before that close.
#[verifier::spinoff_prover]
pub proof fn lemma_first_segment_shape<P: LocalInv>(s0: P::State, l: Seq<Entry<P>>, l2: Seq<Entry<P>>, c: P::Consts) -> (j: int)
    requires
        l.is_prefix_of(l2), l.len() < l2.len(), fully_closed::<P>(l), no_marks::<P>(l),
        log_inv_from::<P>(s0, l2, c), wf::<P>(l2), routed::<P>(l2), fully_closed::<P>(l2),
        opened::<P>(l2), non_empty_segments::<P>(l2), no_marks::<P>(l2),
    ensures
        l.len() < j < l2.len(),
        is_close::<P>(l2[j]),
        is_opener::<P>(l2[l.len() as int]),
        forall|k: int| l.len() < k < j ==> !is_opener::<P>(#[trigger] l2[k]),
        forall|k: int| l.len() <= k < j ==> !is_close::<P>(#[trigger] l2[k]) && !is_mark::<P>(l2[k]),
        group_trigger::<P>(l2, j) == Option::Some(l2[l.len() as int]),
        P::label_compatible(close_label::<P>(l2[j]), Option::Some(l2[l.len() as int])),
        adjacent_boundaries::<P>(l2, l.len() as int, j + 1),
        segment_routed::<P>(l2, l.len() as int, j + 1),
{
    let i = l.len() as int;
    let n = l2.len() as int;
    assert forall|k: int| 0 <= k < i implies #[trigger] l2[k] == l[k] by { assert(l2.take(i)[k] == l[k]); }
    assert(is_boundary::<P>(l2, i)) by {
        if i > 0 { lemma_closed_no_marks_ends_close::<P>(l); assert(l2[i - 1] == l[i - 1]); }
    }
    lemma_closed_no_marks_ends_close::<P>(l2);
    lemma_first_close::<P>(l2, i);
    let j = first_close::<P>(l2, i);
    assert(j < n) by { assert(is_close::<P>(l2[n - 1])); }
    assert(is_close::<P>(l2[j]));
    assert(j > i) by { if j == i { assert(is_boundary::<P>(l2, j)); } }
    assert(!is_mark::<P>(l2[i]));
    assert(is_opener::<P>(l2[i]));
    assert forall|k: int| i <= k < j implies !is_close::<P>(#[trigger] l2[k]) && !is_mark::<P>(l2[k]) by {}
    assert forall|k: int| i < k <= j implies !is_boundary::<P>(l2, k) by { assert(!is_close::<P>(l2[k - 1])); assert(!is_mark::<P>(l2[k - 1])); }
    assert forall|k: int| i < k < j implies !is_opener::<P>(#[trigger] l2[k]) by {}
    lemma_group_trigger_back::<P>(l2, i, j);
    assert(group_trigger::<P>(l2, j) == Option::Some(l2[i]));
    assert(P::label_compatible(close_label::<P>(l2[j]), Option::Some(l2[i])));
    assert(adjacent_boundaries::<P>(l2, i, j + 1));
    assert(segment_routed::<P>(l2, i, j + 1));
    j
}

/// The first segment of `l2` past its closed prefix `l`: its entries, its label, and that it is
/// the label's action from the state `l` leaves (what `ticket_extend` derives, factored out).
#[verifier::rlimit(120)]
#[verifier::spinoff_prover]
pub proof fn lemma_first_segment<P: LocalInv>(s0: P::State, l: Seq<Entry<P>>, l2: Seq<Entry<P>>, c: P::Consts) -> (r: (Seq<Entry<P>>, P::Label))
    requires
        l.is_prefix_of(l2), l.len() < l2.len(), fully_closed::<P>(l), no_marks::<P>(l),
        log_inv_from::<P>(s0, l2, c), wf::<P>(l2), routed::<P>(l2), fully_closed::<P>(l2),
        opened::<P>(l2), non_empty_segments::<P>(l2), no_marks::<P>(l2),
    ensures ({
        let (es, label) = r;
        let s = replay_from::<P>(s0, l);
        &&& es.len() > 0 && is_opener::<P>(es[0])
        &&& forall|k: int| 1 <= k < es.len() ==> !is_opener::<P>(#[trigger] es[k]) && !is_close::<P>(es[k]) && !is_mark::<P>(es[k])
        &&& forall|i: int, j: int| 0 <= i < j < es.len() ==> (es[i] == l2[l.len() + i] && es[j] == l2[l.len() + j])
        &&& group_shape_ok::<P>(label, es)
        &&& P::action_holds(label, s, replay_from::<P>(s, es), c, sends_of::<P>(es))
        &&& l + es + seq![Entry::<P>::Close(label)] == l2.take(l.len() as int + es.len() as int + 1)
        &&& l.len() + es.len() + 1 <= l2.len()
        &&& forall|k: int| 0 <= k < es.len() ==> #[trigger] es[k] == l2[l.len() + k]
    }),
{
    let i = l.len() as int;
    let n = l2.len() as int;
    let j = lemma_first_segment_shape::<P>(s0, l, l2, c);
    let es = l2.subrange(i, j);
    let label = close_label::<P>(l2[j]);
    assert(es.len() == j - i);
    assert(es[0] == l2[i]);
    assert forall|k: int| 0 <= k < es.len() implies #[trigger] es[k] == l2[i + k] by {}
    assert forall|k: int| 1 <= k < es.len() implies !is_opener::<P>(#[trigger] es[k]) && !is_close::<P>(es[k]) && !is_mark::<P>(es[k]) by { assert(es[k] == l2[i + k]); }
    assert forall|k: int| 0 <= k < es.len() implies pendable::<P>(#[trigger] es[k]) by { assert(es[k] == l2[i + k]); }
    assert(trigger_of::<P>(es) == Option::Some(l2[i]));
    assert forall|k: int| 0 <= k < es.len() && (#[trigger] es[k]) is Send implies P::dst_ok(label, trigger_of::<P>(es), es[k]->Send_0) by {
        assert(es[k] == l2[i + k]);
        assert(l2[i + k] is Send);
    }
    assert(group_shape_ok::<P>(label, es));
    assert(l2.take(last_boundary::<P>(l2)) =~= l2);
    reveal(refines_from);
    assert(segment_refines_from::<P>(s0, l2, i, j + 1, c));
    assert(l2.take(i) =~= l);
    let s = replay_from::<P>(s0, l);
    lemma_replay_take_split::<P>(s0, l2, i, j + 1);
    assert(l2.subrange(i, j + 1) =~= es.push(l2[j]));
    lemma_replay_from_push::<P>(s, es, l2[j]);
    assert(replay_from::<P>(s0, l2.take(j + 1)) == replay_from::<P>(s, es));
    lemma_sends_between_subrange::<P>(l2, i, j + 1);
    crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(es, l2[j]);
    assert(sends_between::<P>(l2, i, j + 1) == sends_of::<P>(es));
    assert(P::action_holds(label, s, replay_from::<P>(s, es), c, sends_of::<P>(es)));
    assert(l2[j] == Entry::<P>::Close(label));
    assert(l + es + seq![Entry::<P>::Close(label)] =~= l2.take(j + 1));
    (es, label)
}

} // verus!

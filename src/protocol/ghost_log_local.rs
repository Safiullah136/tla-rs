//! [A14 T1] The shape conditions a protocol states on its log beyond `log_inv`, and
//! the segment views, for any protocol. A `LocalInv` says which action labels a
//! trigger may justify (`label_compatible`: what makes a label's parameters
//! witnesses instead of fabrications) and where an action's sends may go (`dst_ok`:
//! what lets the per-node logs determine the distributed model's packets).
//!
//! - `wf`: openers only at segment boundaries (W1), every `Close` justified by its
//!   group's trigger (W2).
//! - `routed`: every closed segment's sends go where its label says.
//! - `seg_state`, `seg_sends`, `seg_trigger`: the open segment as a handler sees it,
//!   with one bundled lemma per kind of push, stated in those terms.
//!
//! The bodies come from the Raft library (`Raft/ghost_log.rs`), generalized; the
//! Raft module is an instance of this one.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay, is_close, close_label, is_boundary, adjacent_boundaries, last_boundary,
    sends_between, log_inv, fully_closed, is_opener, group_trigger, lemma_is_boundary_push, lemma_take_push, lemma_group_trigger_push,
    lemma_log_inv_push_non_close_from, lemma_log_inv_push_close_from, lemma_last_boundary_is_boundary, lemma_replay_from_push_set, lemma_replay_from_push_passive, replay_from, log_inv_from,
    lemma_sends_between_push_send, lemma_sends_between_push_non_send, lemma_no_close_after_last_boundary, lemma_marks_to_last_boundary,
    lemma_last_boundary_push_non_close};

verus! {

/// What a protocol states about the shape of its log.
pub trait LocalInv: LogProtocol {
    /// Which action labels the group's trigger can justify, and how the label's
    /// parameters must match the trigger's payload.
    spec fn label_compatible(label: Self::Label, trigger: Option<Entry<Self>>) -> bool;
    /// The destinations the action `label`, triggered by `trigger`, admits.
    spec fn dst_ok(label: Self::Label, trigger: Option<Entry<Self>>, dst: int) -> bool;
}

// ---------------------------------------------------------------
// Well-formedness
// ---------------------------------------------------------------

/// W1: openers appear only at segment boundaries (a trigger cannot fire in the
/// middle of an action); W2: every Close is justified by its group's trigger.
pub open spec fn wf<P: LocalInv>(log: Seq<Entry<P>>) -> bool {
    &&& forall|k: int| 0 <= k < log.len() && is_opener::<P>(#[trigger] log[k]) ==> is_boundary::<P>(log, k)
    &&& forall|k: int| 0 <= k < log.len() && is_close::<P>(#[trigger] log[k]) ==>
            P::label_compatible(close_label::<P>(log[k]), group_trigger::<P>(log, k))
}

/// The open segment has written nothing yet.
pub open spec fn no_open_writes_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>) -> bool {
    replay_from::<P>(s0, log.take(last_boundary::<P>(log))) == replay_from::<P>(s0, log)
}

/// The open segment has written nothing yet.
pub open spec fn no_open_writes<P: LogProtocol>(log: Seq<Entry<P>>) -> bool {
    no_open_writes_from::<P>(P::init(), log)
}

/// The open segment has sent nothing yet.
pub open spec fn no_open_sends<P: LogProtocol>(log: Seq<Entry<P>>) -> bool {
    sends_between::<P>(log, last_boundary::<P>(log), log.len() as int) == Seq::<P::Msg>::empty()
}

/// `fully_closed` subsumes the two open-segment disciplines.
pub proof fn lemma_fully_closed_props_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>)
    requires fully_closed::<P>(log),
    ensures no_open_writes_from::<P>(s0, log), no_open_sends::<P>(log), replay_from::<P>(s0, log.take(last_boundary::<P>(log))) == replay_from::<P>(s0, log),
{
    assert(log.take(log.len() as int) =~= log);
}

/// `fully_closed` subsumes the two open-segment disciplines.
pub proof fn lemma_fully_closed_props<P: LogProtocol>(log: Seq<Entry<P>>)
    requires fully_closed::<P>(log),
    ensures no_open_writes::<P>(log), no_open_sends::<P>(log), replay::<P>(log.take(last_boundary::<P>(log))) == replay::<P>(log),
{ lemma_fully_closed_props_from::<P>(P::init(), log); }

// ---------------------------------------------------------------
// Routing
// ---------------------------------------------------------------

/// The sends of one closed segment `(i, j)` are routed by its label.
pub open spec fn segment_routed<P: LocalInv>(log: Seq<Entry<P>>, i: int, j: int) -> bool {
    forall|t: int| i <= t < j - 1 && (#[trigger] log[t]) is Send ==>
        P::dst_ok(close_label::<P>(log[j - 1]), group_trigger::<P>(log, j - 1), log[t]->Send_0)
}

/// Every closed segment is routed.
pub open spec fn routed<P: LocalInv>(log: Seq<Entry<P>>) -> bool {
    forall|i: int, j: int| #![auto] adjacent_boundaries::<P>(log, i, j) ==> segment_routed::<P>(log, i, j)
}

/// What a close owes for routing: the open segment's sends go where the label says.
pub open spec fn seg_dsts_ok<P: LocalInv>(log: Seq<Entry<P>>, label: P::Label) -> bool {
    forall|t: int| last_boundary::<P>(log) <= t < log.len() && (#[trigger] log[t]) is Send ==>
        P::dst_ok(label, group_trigger::<P>(log, log.len() as int), log[t]->Send_0)
}

/// A range with no sends has no `Send` entries.
pub proof fn lemma_no_send_entries<P: LogProtocol>(log: Seq<Entry<P>>, lo: int, hi: int)
    requires sends_between::<P>(log, lo, hi).len() == 0,
    ensures forall|t: int| lo <= t < hi ==> !((#[trigger] log[t]) is Send),
    decreases hi - lo,
{
    if lo < hi { lemma_no_send_entries::<P>(log, lo, hi - 1); }
}

pub proof fn lemma_routed_empty<P: LocalInv>()
    ensures routed::<P>(Seq::<Entry<P>>::empty()),
{
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries::<P>(Seq::<Entry<P>>::empty(), i, j) implies segment_routed::<P>(Seq::<Entry<P>>::empty(), i, j)
    by {
        assert(j <= 0);
    }
}

/// A non-Close push touches no closed segment.
pub proof fn lemma_routed_push_non_close<P: LocalInv>(log: Seq<Entry<P>>, e: Entry<P>)
    requires routed::<P>(log), !is_close::<P>(e),
    ensures routed::<P>(log.push(e)),
{
    let pushed = log.push(e);
    let n = log.len() as int;
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries::<P>(pushed, i, j) implies segment_routed::<P>(pushed, i, j)
    by {
        assert(j <= n) by {
            if j == n + 1 { assert(pushed[n] == e); }
        }
        assert(adjacent_boundaries::<P>(log, i, j)) by {
            lemma_is_boundary_push::<P>(log, e, i);
            assert(pushed[j - 1] == log[j - 1]);
            assert forall|k: int| i <= k < j - 1 implies !is_close::<P>(#[trigger] log[k]) by {
                assert(pushed[k] == log[k]);
            }
        }
        lemma_group_trigger_push::<P>(log, e, j - 1);
        assert forall|t: int| i <= t < j - 1 && (#[trigger] pushed[t]) is Send implies
            P::dst_ok(close_label::<P>(pushed[j - 1]), group_trigger::<P>(pushed, j - 1), pushed[t]->Send_0)
        by {
            assert(pushed[t] == log[t]);
            assert(pushed[j - 1] == log[j - 1]);
        }
    }
}

/// A Close routes its own segment; older segments are untouched.
pub proof fn lemma_routed_push_close<P: LocalInv>(log: Seq<Entry<P>>, label: P::Label)
    requires routed::<P>(log), seg_dsts_ok::<P>(log, label),
    ensures routed::<P>(log.push(Entry::<P>::Close(label))),
{
    let b = last_boundary::<P>(log);
    let e = Entry::<P>::Close(label);
    let pushed = log.push(e);
    let n = log.len() as int;
    lemma_no_close_after_last_boundary::<P>(log);
    lemma_last_boundary_is_boundary::<P>(log);
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries::<P>(pushed, i, j) implies segment_routed::<P>(pushed, i, j)
    by {
        if j == n + 1 {
            // the segment starts at `b`, or at a mark just before it
            lemma_is_boundary_push::<P>(log, e, i);
            assert forall|k: int| i <= k < log.len() implies !is_close::<P>(#[trigger] log[k]) by { assert(pushed[k] == log[k]); }
            lemma_marks_to_last_boundary::<P>(log, i);
            lemma_group_trigger_push::<P>(log, e, n);
            assert(close_label::<P>(pushed[n]) == label);
            assert forall|t: int| i <= t < j - 1 && (#[trigger] pushed[t]) is Send implies
                P::dst_ok(close_label::<P>(pushed[j - 1]), group_trigger::<P>(pushed, j - 1), pushed[t]->Send_0)
            by {
                assert(pushed[t] == log[t]);
                assert(t >= b);
            }
        } else {
            assert(j - 1 < n);
            assert(pushed[j - 1] == log[j - 1]);
            assert(adjacent_boundaries::<P>(log, i, j)) by {
                lemma_is_boundary_push::<P>(log, e, i);
                assert forall|k: int| i <= k < j - 1 implies !is_close::<P>(#[trigger] log[k]) by {
                    assert(pushed[k] == log[k]);
                }
            }
            lemma_group_trigger_push::<P>(log, e, j - 1);
            assert forall|t: int| i <= t < j - 1 && (#[trigger] pushed[t]) is Send implies
                P::dst_ok(close_label::<P>(pushed[j - 1]), group_trigger::<P>(pushed, j - 1), pushed[t]->Send_0)
            by {
                assert(pushed[t] == log[t]);
            }
        }
    }
}

// ---------------------------------------------------------------
// One bundled lemma per kind of push, keeping `log_inv` and `wf`
// ---------------------------------------------------------------

/// Push a Set / Send: keeps `log_inv`, `wf`, the closed prefix, and the current group's trigger.
pub proof fn lemma_push_plain_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv_from::<P>(s0, log, c), wf::<P>(log), !is_opener::<P>(e), !is_close::<P>(e), !(crate::protocol::ghost_log_core::is_mark(e)),
    ensures
        log_inv_from::<P>(s0, log.push(e), c),
        wf::<P>(log.push(e)),
        last_boundary::<P>(log.push(e)) == last_boundary::<P>(log),
        log.push(e).take(last_boundary::<P>(log)) == log.take(last_boundary::<P>(log)),
        group_trigger::<P>(log.push(e), log.push(e).len() as int) == group_trigger::<P>(log, log.len() as int),
{
    let pushed = log.push(e);
    lemma_log_inv_push_non_close_from::<P>(s0, log, e, c);
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_take_push::<P>(log, e, last_boundary::<P>(log));
    lemma_group_trigger_push::<P>(log, e, log.len() as int);
    assert(pushed[pushed.len() - 1] == e);
    assert forall|k: int| 0 <= k < pushed.len() && is_opener::<P>(#[trigger] pushed[k]) implies is_boundary::<P>(pushed, k) by {
        if k < log.len() {
            assert(pushed[k] == log[k]);
            lemma_is_boundary_push::<P>(log, e, k);
        }
    }
    assert forall|k: int| 0 <= k < pushed.len() && is_close::<P>(#[trigger] pushed[k]) implies
        P::label_compatible(close_label::<P>(pushed[k]), group_trigger::<P>(pushed, k)) by {
        if k < log.len() {
            assert(pushed[k] == log[k]);
            lemma_group_trigger_push::<P>(log, e, k);
        }
    }
}

/// Push a Set / Send: keeps `log_inv`, `wf`, the closed prefix, and the current group's trigger.
pub proof fn lemma_push_plain<P: LocalInv>(log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv::<P>(log, c), wf::<P>(log), !is_opener::<P>(e), !is_close::<P>(e), !(crate::protocol::ghost_log_core::is_mark(e)),
    ensures
        log_inv::<P>(log.push(e), c),
        wf::<P>(log.push(e)),
        last_boundary::<P>(log.push(e)) == last_boundary::<P>(log),
        log.push(e).take(last_boundary::<P>(log)) == log.take(last_boundary::<P>(log)),
        group_trigger::<P>(log.push(e), log.push(e).len() as int) == group_trigger::<P>(log, log.len() as int),
{ lemma_push_plain_from::<P>(P::init(), log, e, c); }

/// [A26-6] Push a host-boundary mark of either direction. Only on a fully closed log: a Ready or a persistence
/// report comes between actions. The closed prefix grows over it.
pub proof fn lemma_push_mark_entry_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv_from::<P>(s0, log, c), wf::<P>(log), fully_closed::<P>(log), crate::protocol::ghost_log_core::is_mark::<P>(e),
    ensures
        log_inv_from::<P>(s0, log.push(e), c),
        wf::<P>(log.push(e)),
        fully_closed::<P>(log.push(e)),
        replay_from::<P>(s0, log.push(e)) == replay_from::<P>(s0, log),
        group_trigger::<P>(log.push(e), log.push(e).len() as int) == group_trigger::<P>(log, log.len() as int),
{
    let pushed = log.push(e);
    lemma_log_inv_push_non_close_from::<P>(s0, log, e, c);
    lemma_replay_from_push_passive::<P>(s0, log, e);
    lemma_group_trigger_push::<P>(log, e, log.len() as int);
    assert(pushed[pushed.len() - 1] == e);
    assert forall|k: int| 0 <= k < pushed.len() && is_opener::<P>(#[trigger] pushed[k]) implies is_boundary::<P>(pushed, k) by {
        assert(k < log.len());
        assert(pushed[k] == log[k]);
        lemma_is_boundary_push::<P>(log, e, k);
    }
    assert forall|k: int| 0 <= k < pushed.len() && is_close::<P>(#[trigger] pushed[k]) implies
        P::label_compatible(close_label::<P>(pushed[k]), group_trigger::<P>(pushed, k)) by {
        assert(k < log.len());
        assert(pushed[k] == log[k]);
        lemma_group_trigger_push::<P>(log, e, k);
    }
}

/// Push a host-boundary mark. Only on a fully closed log: a Ready or a persistence
/// report comes between actions. The closed prefix grows over it.
pub proof fn lemma_push_mark_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, m: P::Mark, c: P::Consts)
    requires log_inv_from::<P>(s0, log, c), wf::<P>(log), fully_closed::<P>(log),
    ensures
        log_inv_from::<P>(s0, log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m)), c),
        wf::<P>(log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m))),
        fully_closed::<P>(log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m))),
        replay_from::<P>(s0, log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m))) == replay_from::<P>(s0, log),
        group_trigger::<P>(log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m)), log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m)).len() as int)
            == group_trigger::<P>(log, log.len() as int),
{
    lemma_push_mark_entry_from::<P>(s0, log, crate::protocol::ghost_log_core::mark_entry::<P>(m), c);
}

/// Push a host-boundary mark. Only on a fully closed log: a Ready or a persistence
/// report comes between actions. The closed prefix grows over it.
pub proof fn lemma_push_mark<P: LocalInv>(log: Seq<Entry<P>>, m: P::Mark, c: P::Consts)
    requires log_inv::<P>(log, c), wf::<P>(log), fully_closed::<P>(log),
    ensures
        log_inv::<P>(log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m)), c),
        wf::<P>(log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m))),
        fully_closed::<P>(log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m))),
        replay::<P>(log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m))) == replay::<P>(log),
        group_trigger::<P>(log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m)), log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m)).len() as int)
            == group_trigger::<P>(log, log.len() as int),
{ lemma_push_mark_from::<P>(P::init(), log, m, c); }

/// Push a group opener (Recv / Tick). Only legal on a fully closed log: a trigger
/// cannot fire in the middle of an action (W1).
pub proof fn lemma_push_opener_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv_from::<P>(s0, log, c), wf::<P>(log), fully_closed::<P>(log), is_opener::<P>(e),
    ensures
        log_inv_from::<P>(s0, log.push(e), c),
        wf::<P>(log.push(e)),
        last_boundary::<P>(log.push(e)) == last_boundary::<P>(log),
        log.push(e).take(last_boundary::<P>(log)) == log.take(last_boundary::<P>(log)),
        group_trigger::<P>(log.push(e), log.push(e).len() as int) == Option::Some(e),
{
    let pushed = log.push(e);
    assert(!is_close::<P>(e));
    lemma_log_inv_push_non_close_from::<P>(s0, log, e, c);
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_take_push::<P>(log, e, last_boundary::<P>(log));
    lemma_is_boundary_push::<P>(log, e, log.len() as int);
    assert(is_boundary::<P>(pushed, log.len() as int));
    assert(pushed[pushed.len() - 1] == e);
    assert forall|k: int| 0 <= k < pushed.len() && is_opener::<P>(#[trigger] pushed[k]) implies is_boundary::<P>(pushed, k) by {
        if k < log.len() {
            assert(pushed[k] == log[k]);
            lemma_is_boundary_push::<P>(log, e, k);
        }
    }
    assert forall|k: int| 0 <= k < pushed.len() && is_close::<P>(#[trigger] pushed[k]) implies
        P::label_compatible(close_label::<P>(pushed[k]), group_trigger::<P>(pushed, k)) by {
        assert(k < log.len());
        assert(pushed[k] == log[k]);
        lemma_group_trigger_push::<P>(log, e, k);
    }
}

/// Push a group opener (Recv / Tick). Only legal on a fully closed log: a trigger
/// cannot fire in the middle of an action (W1).
pub proof fn lemma_push_opener<P: LocalInv>(log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv::<P>(log, c), wf::<P>(log), fully_closed::<P>(log), is_opener::<P>(e),
    ensures
        log_inv::<P>(log.push(e), c),
        wf::<P>(log.push(e)),
        last_boundary::<P>(log.push(e)) == last_boundary::<P>(log),
        log.push(e).take(last_boundary::<P>(log)) == log.take(last_boundary::<P>(log)),
        group_trigger::<P>(log.push(e), log.push(e).len() as int) == Option::Some(e),
{ lemma_push_opener_from::<P>(P::init(), log, e, c); }

/// Close the open segment. The caller owes exactly: the segment is one atomic
/// action and the label is justified by the group's trigger. Restores `fully_closed`.
pub proof fn lemma_push_close_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, label: P::Label, c: P::Consts)
    requires
        log_inv_from::<P>(s0, log, c), wf::<P>(log),
        P::action_holds(label, replay_from::<P>(s0, log.take(last_boundary::<P>(log))), replay_from::<P>(s0, log), c,
            sends_between::<P>(log, last_boundary::<P>(log), log.len() as int)),
        P::label_compatible(label, group_trigger::<P>(log, log.len() as int)),
    ensures
        log_inv_from::<P>(s0, log.push(Entry::<P>::Close(label)), c),
        wf::<P>(log.push(Entry::<P>::Close(label))),
        fully_closed::<P>(log.push(Entry::<P>::Close(label))),
        replay_from::<P>(s0, log.push(Entry::<P>::Close(label))) == replay_from::<P>(s0, log),
        group_trigger::<P>(log.push(Entry::<P>::Close(label)), log.push(Entry::<P>::Close(label)).len() as int)
            == group_trigger::<P>(log, log.len() as int),
{
    let e = Entry::<P>::Close(label);
    let pushed = log.push(e);
    lemma_log_inv_push_close_from::<P>(s0, log, label, c);
    lemma_replay_from_push_passive::<P>(s0, log, e);
    lemma_group_trigger_push::<P>(log, e, log.len() as int);
    assert(pushed[pushed.len() - 1] == e);
    assert forall|k: int| 0 <= k < pushed.len() && is_opener::<P>(#[trigger] pushed[k]) implies is_boundary::<P>(pushed, k) by {
        assert(k < log.len());
        assert(pushed[k] == log[k]);
        lemma_is_boundary_push::<P>(log, e, k);
    }
    assert forall|k: int| 0 <= k < pushed.len() && is_close::<P>(#[trigger] pushed[k]) implies
        P::label_compatible(close_label::<P>(pushed[k]), group_trigger::<P>(pushed, k)) by {
        if k < log.len() {
            assert(pushed[k] == log[k]);
            lemma_group_trigger_push::<P>(log, e, k);
        } else {
            assert(pushed[k] == e);
            lemma_group_trigger_push::<P>(log, e, log.len() as int);
        }
    }
}

/// Close the open segment. The caller owes exactly: the segment is one atomic
/// action and the label is justified by the group's trigger. Restores `fully_closed`.
pub proof fn lemma_push_close<P: LocalInv>(log: Seq<Entry<P>>, label: P::Label, c: P::Consts)
    requires
        log_inv::<P>(log, c), wf::<P>(log),
        P::action_holds(label, replay::<P>(log.take(last_boundary::<P>(log))), replay::<P>(log), c,
            sends_between::<P>(log, last_boundary::<P>(log), log.len() as int)),
        P::label_compatible(label, group_trigger::<P>(log, log.len() as int)),
    ensures
        log_inv::<P>(log.push(Entry::<P>::Close(label)), c),
        wf::<P>(log.push(Entry::<P>::Close(label))),
        fully_closed::<P>(log.push(Entry::<P>::Close(label))),
        replay::<P>(log.push(Entry::<P>::Close(label))) == replay::<P>(log),
        group_trigger::<P>(log.push(Entry::<P>::Close(label)), log.push(Entry::<P>::Close(label)).len() as int)
            == group_trigger::<P>(log, log.len() as int),
{ lemma_push_close_from::<P>(P::init(), log, label, c); }

// ---------------------------------------------------------------
// The segment views: the open segment as a handler sees it
// ---------------------------------------------------------------

/// The frozen state at the open segment's start.
pub open spec fn seg_state_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>) -> P::State {
    replay_from::<P>(s0, log.take(last_boundary::<P>(log)))
}

/// The frozen state at the open segment's start.
pub open spec fn seg_state<P: LogProtocol>(log: Seq<Entry<P>>) -> P::State {
    seg_state_from::<P>(P::init(), log)
}

/// What the open segment has sent so far.
pub open spec fn seg_sends<P: LogProtocol>(log: Seq<Entry<P>>) -> Seq<P::Msg> {
    sends_between::<P>(log, last_boundary::<P>(log), log.len() as int)
}

/// The current group's trigger.
pub open spec fn seg_trigger<P: LogProtocol>(log: Seq<Entry<P>>) -> Option<Entry<P>> {
    group_trigger::<P>(log, log.len() as int)
}

/// Open a group: fresh segment whose start state is the current replay.
pub proof fn lemma_seg_open_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv_from::<P>(s0, log, c), wf::<P>(log), fully_closed::<P>(log), is_opener::<P>(e),
    ensures
        log_inv_from::<P>(s0, log.push(e), c),
        wf::<P>(log.push(e)),
        replay_from::<P>(s0, log.push(e)) == replay_from::<P>(s0, log),
        seg_state_from::<P>(s0, log.push(e)) == replay_from::<P>(s0, log),
        seg_sends::<P>(log.push(e)) == Seq::<P::Msg>::empty(),
        seg_trigger::<P>(log.push(e)) == Option::Some(e),
        log.push(e).len() == log.len() + 1,
{
    lemma_push_opener_from::<P>(s0, log, e, c);
    lemma_replay_from_push_passive::<P>(s0, log, e);
    lemma_fully_closed_props_from::<P>(s0, log);
    lemma_sends_between_push_non_send::<P>(log, e, last_boundary::<P>(log));
    assert(log.take(last_boundary::<P>(log)) =~= log);
}

/// Open a group: fresh segment whose start state is the current replay.
pub proof fn lemma_seg_open<P: LocalInv>(log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv::<P>(log, c), wf::<P>(log), fully_closed::<P>(log), is_opener::<P>(e),
    ensures
        log_inv::<P>(log.push(e), c),
        wf::<P>(log.push(e)),
        replay::<P>(log.push(e)) == replay::<P>(log),
        seg_state::<P>(log.push(e)) == replay::<P>(log),
        seg_sends::<P>(log.push(e)) == Seq::<P::Msg>::empty(),
        seg_trigger::<P>(log.push(e)) == Option::Some(e),
        log.push(e).len() == log.len() + 1,
{ lemma_seg_open_from::<P>(P::init(), log, e, c); }

/// Append a state write: replay advances by exactly that write; the segment's
/// start state, sends and trigger are untouched.
pub proof fn lemma_seg_set_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, f: P::Field, v: P::Value, c: P::Consts)
    requires log_inv_from::<P>(s0, log, c), wf::<P>(log),
    ensures
        log_inv_from::<P>(s0, log.push(Entry::<P>::Set(f, v)), c),
        wf::<P>(log.push(Entry::<P>::Set(f, v))),
        replay_from::<P>(s0, log.push(Entry::<P>::Set(f, v))) == P::apply(replay_from::<P>(s0, log), f, v),
        seg_state_from::<P>(s0, log.push(Entry::<P>::Set(f, v))) == seg_state_from::<P>(s0, log),
        seg_sends::<P>(log.push(Entry::<P>::Set(f, v))) == seg_sends::<P>(log),
        seg_trigger::<P>(log.push(Entry::<P>::Set(f, v))) == seg_trigger::<P>(log),
{
    let e = Entry::<P>::Set(f, v);
    lemma_push_plain_from::<P>(s0, log, e, c);
    lemma_replay_from_push_set::<P>(s0, log, f, v);
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_sends_between_push_non_send::<P>(log, e, last_boundary::<P>(log));
}

/// Append a state write: replay advances by exactly that write; the segment's
/// start state, sends and trigger are untouched.
pub proof fn lemma_seg_set<P: LocalInv>(log: Seq<Entry<P>>, f: P::Field, v: P::Value, c: P::Consts)
    requires log_inv::<P>(log, c), wf::<P>(log),
    ensures
        log_inv::<P>(log.push(Entry::<P>::Set(f, v)), c),
        wf::<P>(log.push(Entry::<P>::Set(f, v))),
        replay::<P>(log.push(Entry::<P>::Set(f, v))) == P::apply(replay::<P>(log), f, v),
        seg_state::<P>(log.push(Entry::<P>::Set(f, v))) == seg_state::<P>(log),
        seg_sends::<P>(log.push(Entry::<P>::Set(f, v))) == seg_sends::<P>(log),
        seg_trigger::<P>(log.push(Entry::<P>::Set(f, v))) == seg_trigger::<P>(log),
{ lemma_seg_set_from::<P>(P::init(), log, f, v, c); }

/// Append a send: it lands at the end of the segment's output; the replayed state
/// and the segment's start state are untouched.
pub proof fn lemma_seg_send_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, dst: int, m: P::Msg, c: P::Consts)
    requires log_inv_from::<P>(s0, log, c), wf::<P>(log),
    ensures
        log_inv_from::<P>(s0, log.push(Entry::<P>::Send(dst, m)), c),
        wf::<P>(log.push(Entry::<P>::Send(dst, m))),
        replay_from::<P>(s0, log.push(Entry::<P>::Send(dst, m))) == replay_from::<P>(s0, log),
        seg_state_from::<P>(s0, log.push(Entry::<P>::Send(dst, m))) == seg_state_from::<P>(s0, log),
        seg_sends::<P>(log.push(Entry::<P>::Send(dst, m))) == seg_sends::<P>(log).push(m),
        seg_trigger::<P>(log.push(Entry::<P>::Send(dst, m))) == seg_trigger::<P>(log),
{
    let e = Entry::<P>::Send(dst, m);
    lemma_push_plain_from::<P>(s0, log, e, c);
    lemma_replay_from_push_passive::<P>(s0, log, e);
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_sends_between_push_send::<P>(log, dst, m, last_boundary::<P>(log));
}

/// Append a send: it lands at the end of the segment's output; the replayed state
/// and the segment's start state are untouched.
pub proof fn lemma_seg_send<P: LocalInv>(log: Seq<Entry<P>>, dst: int, m: P::Msg, c: P::Consts)
    requires log_inv::<P>(log, c), wf::<P>(log),
    ensures
        log_inv::<P>(log.push(Entry::<P>::Send(dst, m)), c),
        wf::<P>(log.push(Entry::<P>::Send(dst, m))),
        replay::<P>(log.push(Entry::<P>::Send(dst, m))) == replay::<P>(log),
        seg_state::<P>(log.push(Entry::<P>::Send(dst, m))) == seg_state::<P>(log),
        seg_sends::<P>(log.push(Entry::<P>::Send(dst, m))) == seg_sends::<P>(log).push(m),
        seg_trigger::<P>(log.push(Entry::<P>::Send(dst, m))) == seg_trigger::<P>(log),
{ lemma_seg_send_from::<P>(P::init(), log, dst, m, c); }

/// Close the segment. The caller owes exactly the two tickets, in segment-view
/// terms: the segment is the claimed atomic action, and the label matches the trigger.
pub proof fn lemma_seg_close_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, label: P::Label, c: P::Consts)
    requires
        log_inv_from::<P>(s0, log, c), wf::<P>(log),
        P::action_holds(label, seg_state_from::<P>(s0, log), replay_from::<P>(s0, log), c, seg_sends::<P>(log)),
        P::label_compatible(label, seg_trigger::<P>(log)),
    ensures
        log_inv_from::<P>(s0, log.push(Entry::<P>::Close(label)), c),
        wf::<P>(log.push(Entry::<P>::Close(label))),
        fully_closed::<P>(log.push(Entry::<P>::Close(label))),
        replay_from::<P>(s0, log.push(Entry::<P>::Close(label))) == replay_from::<P>(s0, log),
        seg_trigger::<P>(log.push(Entry::<P>::Close(label))) == seg_trigger::<P>(log),
{
    lemma_push_close_from::<P>(s0, log, label, c);
}

/// Close the segment. The caller owes exactly the two tickets, in segment-view
/// terms: the segment is the claimed atomic action, and the label matches the trigger.
pub proof fn lemma_seg_close<P: LocalInv>(log: Seq<Entry<P>>, label: P::Label, c: P::Consts)
    requires
        log_inv::<P>(log, c), wf::<P>(log),
        P::action_holds(label, seg_state::<P>(log), replay::<P>(log), c, seg_sends::<P>(log)),
        P::label_compatible(label, seg_trigger::<P>(log)),
    ensures
        log_inv::<P>(log.push(Entry::<P>::Close(label)), c),
        wf::<P>(log.push(Entry::<P>::Close(label))),
        fully_closed::<P>(log.push(Entry::<P>::Close(label))),
        replay::<P>(log.push(Entry::<P>::Close(label))) == replay::<P>(log),
        seg_trigger::<P>(log.push(Entry::<P>::Close(label))) == seg_trigger::<P>(log),
{ lemma_seg_close_from::<P>(P::init(), log, label, c); }

// ---------------------------------------------------------------
// [A14 T3] The ghost operations in proof form
// ---------------------------------------------------------------
//
// For a node whose log is written in ghost code (Mako records a whole group in
// one ghost assignment and proves its shape afterwards), the operations of
// `ghost_log_node` as lemmas over the log: each keeps `group_ok` (`log_inv`,
// `wf`, `routed`) and carries the single-destination routing ticket
// (`seg_sends_to`) a close discharges. Bodies from Mako's `coupling.rs`
// (`lemma_g_open` … `lemma_g_close`), generalized.

/// What a group operation keeps, from the initial state `s0`: the log refines, is well-formed and routed.
pub open spec fn group_ok_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts) -> bool {
    &&& log_inv_from::<P>(s0, log, c)
    &&& wf::<P>(log)
    &&& routed::<P>(log)
}

/// Open a group at a boundary with the opener `e`, from `s0`.
pub proof fn lemma_group_open_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires group_ok_from::<P>(s0, log, c), fully_closed::<P>(log), is_opener::<P>(e),
    ensures
        group_ok_from::<P>(s0, log.push(e), c),
        replay_from::<P>(s0, log.push(e)) == replay_from::<P>(s0, log),
        seg_state_from::<P>(s0, log.push(e)) == replay_from::<P>(s0, log),
        seg_sends::<P>(log.push(e)) == Seq::<P::Msg>::empty(),
        seg_trigger::<P>(log.push(e)) == Option::Some(e),
        last_boundary::<P>(log.push(e)) == log.len(),
{
    lemma_seg_open_from::<P>(s0, log, e, c);
    lemma_routed_push_non_close::<P>(log, e);
    lemma_fully_closed_props_from::<P>(s0, log);
    lemma_last_boundary_push_non_close::<P>(log, e);
}

/// Record a write, from `s0`.
pub proof fn lemma_group_set_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, f: P::Field, v: P::Value, c: P::Consts)
    requires group_ok_from::<P>(s0, log, c),
    ensures
        group_ok_from::<P>(s0, log.push(Entry::<P>::Set(f, v)), c),
        replay_from::<P>(s0, log.push(Entry::<P>::Set(f, v))) == P::apply(replay_from::<P>(s0, log), f, v),
        seg_state_from::<P>(s0, log.push(Entry::<P>::Set(f, v))) == seg_state_from::<P>(s0, log),
        seg_sends::<P>(log.push(Entry::<P>::Set(f, v))) == seg_sends::<P>(log),
        seg_trigger::<P>(log.push(Entry::<P>::Set(f, v))) == seg_trigger::<P>(log),
        last_boundary::<P>(log.push(Entry::<P>::Set(f, v))) == last_boundary::<P>(log),
{
    let e: Entry<P> = Entry::Set(f, v);
    lemma_seg_set_from::<P>(s0, log, f, v, c);
    lemma_routed_push_non_close::<P>(log, e);
    lemma_last_boundary_push_non_close::<P>(log, e);
}

/// Record a send, from `s0`.
pub proof fn lemma_group_send_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, dst: int, m: P::Msg, c: P::Consts)
    requires group_ok_from::<P>(s0, log, c),
    ensures
        group_ok_from::<P>(s0, log.push(Entry::<P>::Send(dst, m)), c),
        replay_from::<P>(s0, log.push(Entry::<P>::Send(dst, m))) == replay_from::<P>(s0, log),
        seg_state_from::<P>(s0, log.push(Entry::<P>::Send(dst, m))) == seg_state_from::<P>(s0, log),
        seg_sends::<P>(log.push(Entry::<P>::Send(dst, m))) == seg_sends::<P>(log).push(m),
        seg_trigger::<P>(log.push(Entry::<P>::Send(dst, m))) == seg_trigger::<P>(log),
        last_boundary::<P>(log.push(Entry::<P>::Send(dst, m))) == last_boundary::<P>(log),
{
    let e: Entry<P> = Entry::Send(dst, m);
    lemma_seg_send_from::<P>(s0, log, dst, m, c);
    lemma_routed_push_non_close::<P>(log, e);
    lemma_last_boundary_push_non_close::<P>(log, e);
}

/// Close the open segment as one action, from `s0`. The caller owes the action, the label's binding to
/// the trigger, and the sends' routing in the general form (`seg_dsts_ok`: each send to a destination
/// the label admits).
pub proof fn lemma_group_close_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, label: P::Label, c: P::Consts)
    requires
        group_ok_from::<P>(s0, log, c),
        P::action_holds(label, seg_state_from::<P>(s0, log), replay_from::<P>(s0, log), c, seg_sends::<P>(log)),
        P::label_compatible(label, seg_trigger::<P>(log)),
        seg_dsts_ok::<P>(log, label),
    ensures
        group_ok_from::<P>(s0, log.push(Entry::<P>::Close(label)), c),
        fully_closed::<P>(log.push(Entry::<P>::Close(label))),
        replay_from::<P>(s0, log.push(Entry::<P>::Close(label))) == replay_from::<P>(s0, log),
        seg_trigger::<P>(log.push(Entry::<P>::Close(label))) == seg_trigger::<P>(log),
{
    lemma_seg_close_from::<P>(s0, log, label, c);
    lemma_routed_push_close::<P>(log, label);
}

/// What a group operation keeps: the log refines, is well-formed and routed.
pub open spec fn group_ok<P: LocalInv>(log: Seq<Entry<P>>, c: P::Consts) -> bool {
    group_ok_from::<P>(P::init(), log, c)
}

/// Every send of the open segment goes to `d`.
pub open spec fn seg_sends_to<P: LogProtocol>(log: Seq<Entry<P>>, d: int) -> bool {
    forall|t: int| last_boundary::<P>(log) <= t < log.len() && (#[trigger] log[t]) is Send ==> log[t]->Send_0 == d
}

/// Open a group at a boundary with the opener `e` (a receipt or a tick).
pub proof fn lemma_group_open<P: LocalInv>(log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires group_ok::<P>(log, c), fully_closed::<P>(log), is_opener::<P>(e),
    ensures
        group_ok::<P>(log.push(e), c),
        replay::<P>(log.push(e)) == replay::<P>(log),
        seg_state::<P>(log.push(e)) == replay::<P>(log),
        seg_sends::<P>(log.push(e)) == Seq::<P::Msg>::empty(),
        seg_trigger::<P>(log.push(e)) == Option::Some(e),
        forall|d: int| seg_sends_to::<P>(log.push(e), d),
{
    lemma_seg_open::<P>(log, e, c);
    lemma_routed_push_non_close::<P>(log, e);
    lemma_fully_closed_props::<P>(log);
    lemma_last_boundary_push_non_close::<P>(log, e);
    assert forall|d: int| seg_sends_to::<P>(log.push(e), d) by {
        assert forall|t: int| last_boundary::<P>(log.push(e)) <= t < log.push(e).len()
            && (#[trigger] log.push(e)[t]) is Send implies log.push(e)[t]->Send_0 == d by {
            assert(t == log.len());
        }
    }
}

/// Record a write to a field the protocol tracks.
pub proof fn lemma_group_set<P: LocalInv>(log: Seq<Entry<P>>, f: P::Field, v: P::Value, c: P::Consts)
    requires group_ok::<P>(log, c),
    ensures
        group_ok::<P>(log.push(Entry::<P>::Set(f, v)), c),
        replay::<P>(log.push(Entry::<P>::Set(f, v))) == P::apply(replay::<P>(log), f, v),
        seg_state::<P>(log.push(Entry::<P>::Set(f, v))) == seg_state::<P>(log),
        seg_sends::<P>(log.push(Entry::<P>::Set(f, v))) == seg_sends::<P>(log),
        seg_trigger::<P>(log.push(Entry::<P>::Set(f, v))) == seg_trigger::<P>(log),
        forall|d: int| #[trigger] seg_sends_to::<P>(log, d) ==> seg_sends_to::<P>(log.push(Entry::<P>::Set(f, v)), d),
{
    let e: Entry<P> = Entry::Set(f, v);
    lemma_seg_set::<P>(log, f, v, c);
    lemma_routed_push_non_close::<P>(log, e);
    lemma_last_boundary_push_non_close::<P>(log, e);
    assert forall|d: int| #[trigger] seg_sends_to::<P>(log, d) implies seg_sends_to::<P>(log.push(e), d) by {
        assert forall|t: int| last_boundary::<P>(log.push(e)) <= t < log.push(e).len()
            && (#[trigger] log.push(e)[t]) is Send implies log.push(e)[t]->Send_0 == d by {
            if t < log.len() {
                assert(log.push(e)[t] == log[t]);
            }
        }
    }
}

/// Record a message sent to `dst`.
pub proof fn lemma_group_send<P: LocalInv>(log: Seq<Entry<P>>, dst: int, m: P::Msg, c: P::Consts)
    requires group_ok::<P>(log, c),
    ensures
        group_ok::<P>(log.push(Entry::<P>::Send(dst, m)), c),
        replay::<P>(log.push(Entry::<P>::Send(dst, m))) == replay::<P>(log),
        seg_state::<P>(log.push(Entry::<P>::Send(dst, m))) == seg_state::<P>(log),
        seg_sends::<P>(log.push(Entry::<P>::Send(dst, m))) == seg_sends::<P>(log).push(m),
        seg_trigger::<P>(log.push(Entry::<P>::Send(dst, m))) == seg_trigger::<P>(log),
        seg_sends_to::<P>(log, dst) ==> seg_sends_to::<P>(log.push(Entry::<P>::Send(dst, m)), dst),
{
    let e: Entry<P> = Entry::Send(dst, m);
    lemma_seg_send::<P>(log, dst, m, c);
    lemma_routed_push_non_close::<P>(log, e);
    lemma_last_boundary_push_non_close::<P>(log, e);
    if seg_sends_to::<P>(log, dst) {
        assert forall|t: int| last_boundary::<P>(log.push(e)) <= t < log.push(e).len()
            && (#[trigger] log.push(e)[t]) is Send implies log.push(e)[t]->Send_0 == dst by {
            if t < log.len() {
                assert(log.push(e)[t] == log[t]);
            }
        }
    }
}

/// Close the open segment as one atomic action. The caller owes the action
/// (between the segment's start and now, with its sends), the label's binding
/// to the trigger, and the sends' routing: none, or all to one admitted
/// destination `d`. A group may hold several segments (a step-down before the
/// message's own action): the next starts from the closed state, with the same
/// trigger and nothing sent.
pub proof fn lemma_group_close<P: LocalInv>(log: Seq<Entry<P>>, label: P::Label, d: int, c: P::Consts)
    requires
        group_ok::<P>(log, c),
        P::action_holds(label, seg_state::<P>(log), replay::<P>(log), c, seg_sends::<P>(log)),
        P::label_compatible(label, seg_trigger::<P>(log)),
        seg_sends::<P>(log) == Seq::<P::Msg>::empty()
            || (seg_sends_to::<P>(log, d) && P::dst_ok(label, seg_trigger::<P>(log), d)),
    ensures
        group_ok::<P>(log.push(Entry::<P>::Close(label)), c),
        fully_closed::<P>(log.push(Entry::<P>::Close(label))),
        replay::<P>(log.push(Entry::<P>::Close(label))) == replay::<P>(log),
        seg_trigger::<P>(log.push(Entry::<P>::Close(label))) == seg_trigger::<P>(log),
        seg_state::<P>(log.push(Entry::<P>::Close(label))) == replay::<P>(log),
        seg_sends::<P>(log.push(Entry::<P>::Close(label))) == Seq::<P::Msg>::empty(),
        forall|d2: int| seg_sends_to::<P>(log.push(Entry::<P>::Close(label)), d2),
{
    if seg_sends::<P>(log) == Seq::<P::Msg>::empty() {
        lemma_no_send_entries::<P>(log, last_boundary::<P>(log), log.len() as int);
    }
    assert(seg_dsts_ok::<P>(log, label));
    lemma_seg_close::<P>(log, label, c);
    lemma_routed_push_close::<P>(log, label);
    let l2 = log.push(Entry::<P>::Close(label));
    lemma_fully_closed_props::<P>(l2);
    assert(last_boundary::<P>(l2) == l2.len());
    assert(l2.take(l2.len() as int) =~= l2);
}

} // verus!

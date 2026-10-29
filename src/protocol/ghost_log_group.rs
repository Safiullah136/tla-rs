//! [O10] One closed group at once: an opener, the writes, the sends and the close,
//! appended by a single ghost assignment.
//!
//! The operations of `ghost_log_node` record entry by entry, next to the code's
//! statements. Where a step's recording depends on a ghost condition the code
//! cannot branch on (a step-down only when the term is higher), or where a
//! proof-form instance writes its log in one go (Mako, openraft's handlers), the
//! whole closed group is appended as one value: `group(l, opener, sets, sends,
//! label)`. `lemma_group_closed` proves once, from the per-entry segment lemmas,
//! that it keeps `log_inv`, `wf`, `routed` and `fully_closed`, replays to the
//! writes' fold, and places every send at a known position. The bodies come
//! from openraft's `coupling/segment.rs`, generalized.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay, log_inv, fully_closed, is_opener, is_mark, last_boundary, group_trigger,
    lemma_last_boundary_push_non_close};
use crate::protocol::ghost_log_local::{LocalInv, wf, routed, seg_state, seg_sends, seg_trigger, seg_dsts_ok,
    lemma_seg_open, lemma_seg_set, lemma_seg_send, lemma_seg_close, lemma_routed_push_non_close, lemma_routed_push_close,
    lemma_fully_closed_props};

verus! {

/// The log with the writes appended, in order.
pub open spec fn push_sets<P: LogProtocol>(l: Seq<Entry<P>>, sets: Seq<(P::Field, P::Value)>) -> Seq<Entry<P>>
    decreases sets.len(),
{
    if sets.len() == 0 { l } else { push_sets::<P>(l, sets.drop_last()).push(Entry::<P>::Set(sets.last().0, sets.last().1)) }
}

/// The log with the sends appended, in order.
pub open spec fn push_sends<P: LogProtocol>(l: Seq<Entry<P>>, sends: Seq<(int, P::Msg)>) -> Seq<Entry<P>>
    decreases sends.len(),
{
    if sends.len() == 0 { l } else { push_sends::<P>(l, sends.drop_last()).push(Entry::<P>::Send(sends.last().0, sends.last().1)) }
}

/// The state after the writes.
pub open spec fn apply_sets<P: LogProtocol>(s: P::State, sets: Seq<(P::Field, P::Value)>) -> P::State
    decreases sets.len(),
{
    if sets.len() == 0 { s } else { P::apply(apply_sets::<P>(s, sets.drop_last()), sets.last().0, sets.last().1) }
}

/// The messages of the sends.
pub open spec fn send_msgs<P: LogProtocol>(sends: Seq<(int, P::Msg)>) -> Seq<P::Msg>
    decreases sends.len(),
{
    if sends.len() == 0 { Seq::<P::Msg>::empty() } else { send_msgs::<P>(sends.drop_last()).push(sends.last().1) }
}

/// `apply_sets` and `send_msgs` one push at a time (a literal list unfolds by these).
pub broadcast proof fn lemma_apply_sets_push<P: LogProtocol>(s: P::State, sets: Seq<(P::Field, P::Value)>, p: (P::Field, P::Value))
    ensures #[trigger] apply_sets::<P>(s, sets.push(p)) == P::apply(apply_sets::<P>(s, sets), p.0, p.1),
{
    assert(sets.push(p).drop_last() =~= sets);
}

pub broadcast proof fn lemma_send_msgs_push<P: LogProtocol>(sends: Seq<(int, P::Msg)>, p: (int, P::Msg))
    ensures #[trigger] send_msgs::<P>(sends.push(p)) == send_msgs::<P>(sends).push(p.1),
{
    assert(sends.push(p).drop_last() =~= sends);
}

pub proof fn lemma_apply_sets_empty<P: LogProtocol>(s: P::State)
    ensures apply_sets::<P>(s, Seq::<(P::Field, P::Value)>::empty()) == s,
        send_msgs::<P>(Seq::<(int, P::Msg)>::empty()) == Seq::<P::Msg>::empty(),
{
}

/// The closed group appended to `l`.
pub open spec fn group<P: LogProtocol>(l: Seq<Entry<P>>, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, sends: Seq<(int, P::Msg)>, label: P::Label) -> Seq<Entry<P>> {
    push_sends::<P>(push_sets::<P>(l.push(opener), sets), sends).push(Entry::<P>::Close(label))
}

/// What a group owes: the opener opens, the step is the label's action, the label
/// fits the trigger, and every send goes where the label routes it.
pub open spec fn group_ok_at<P: LocalInv>(s: P::State, c: P::Consts, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, sends: Seq<(int, P::Msg)>, label: P::Label) -> bool {
    &&& is_opener::<P>(opener)
    &&& P::action_holds(label, s, apply_sets::<P>(s, sets), c, send_msgs::<P>(sends))
    &&& P::label_compatible(label, Option::Some(opener))
    &&& forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> P::dst_ok(label, Option::Some(opener), sends[k].0)
}

proof fn lemma_prefix_refl<P: LogProtocol>(l: Seq<Entry<P>>)
    ensures l.is_prefix_of(l),
{
    assert(l.take(l.len() as int) =~= l);
}

proof fn lemma_prefix_push<P: LogProtocol>(a: Seq<Entry<P>>, b: Seq<Entry<P>>, e: Entry<P>)
    requires a.is_prefix_of(b),
    ensures a.is_prefix_of(b.push(e)),
{
    assert(b.push(e).take(a.len() as int) =~= b.take(a.len() as int));
}

pub proof fn lemma_push_sets<P: LocalInv>(l: Seq<Entry<P>>, sets: Seq<(P::Field, P::Value)>, c: P::Consts)
    requires log_inv::<P>(l, c), wf::<P>(l), routed::<P>(l),
    ensures
        log_inv::<P>(push_sets::<P>(l, sets), c),
        wf::<P>(push_sets::<P>(l, sets)),
        routed::<P>(push_sets::<P>(l, sets)),
        replay::<P>(push_sets::<P>(l, sets)) == apply_sets::<P>(replay::<P>(l), sets),
        seg_state::<P>(push_sets::<P>(l, sets)) == seg_state::<P>(l),
        seg_sends::<P>(push_sets::<P>(l, sets)) == seg_sends::<P>(l),
        seg_trigger::<P>(push_sets::<P>(l, sets)) == seg_trigger::<P>(l),
        last_boundary::<P>(push_sets::<P>(l, sets)) == last_boundary::<P>(l),
        l.is_prefix_of(push_sets::<P>(l, sets)),
        push_sets::<P>(l, sets).len() == l.len() + sets.len(),
        forall|t: int| #![trigger push_sets::<P>(l, sets)[t]] l.len() <= t < push_sets::<P>(l, sets).len() ==> !(push_sets::<P>(l, sets)[t] is Send) && !is_mark::<P>(push_sets::<P>(l, sets)[t]),
    decreases sets.len(),
{
    if sets.len() == 0 {
        lemma_prefix_refl::<P>(l);
    } else {
        let d = sets.drop_last();
        lemma_push_sets::<P>(l, d, c);
        let lm = push_sets::<P>(l, d);
        let e: Entry<P> = Entry::Set(sets.last().0, sets.last().1);
        lemma_seg_set::<P>(lm, sets.last().0, sets.last().1, c);
        lemma_routed_push_non_close::<P>(lm, e);
        lemma_last_boundary_push_non_close::<P>(lm, e);
        lemma_prefix_push::<P>(l, lm, e);
        let l2 = lm.push(e);
        assert forall|t: int| #![trigger l2[t]] l.len() <= t < l2.len() implies !(l2[t] is Send) && !is_mark::<P>(l2[t]) by {
            if t < lm.len() { assert(l2[t] == lm[t]); }
        }
    }
}

pub proof fn lemma_push_sends<P: LocalInv>(l: Seq<Entry<P>>, sends: Seq<(int, P::Msg)>, c: P::Consts)
    requires log_inv::<P>(l, c), wf::<P>(l), routed::<P>(l),
    ensures
        log_inv::<P>(push_sends::<P>(l, sends), c),
        wf::<P>(push_sends::<P>(l, sends)),
        routed::<P>(push_sends::<P>(l, sends)),
        replay::<P>(push_sends::<P>(l, sends)) == replay::<P>(l),
        seg_state::<P>(push_sends::<P>(l, sends)) == seg_state::<P>(l),
        seg_sends::<P>(push_sends::<P>(l, sends)) == seg_sends::<P>(l) + send_msgs::<P>(sends),
        seg_trigger::<P>(push_sends::<P>(l, sends)) == seg_trigger::<P>(l),
        last_boundary::<P>(push_sends::<P>(l, sends)) == last_boundary::<P>(l),
        l.is_prefix_of(push_sends::<P>(l, sends)),
        push_sends::<P>(l, sends).len() == l.len() + sends.len(),
        forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> push_sends::<P>(l, sends)[l.len() + k] == Entry::<P>::Send(sends[k].0, sends[k].1),
        forall|t: int| #![trigger push_sends::<P>(l, sends)[t]] l.len() <= t < push_sends::<P>(l, sends).len() ==> !is_mark::<P>(push_sends::<P>(l, sends)[t]),
    decreases sends.len(),
{
    if sends.len() == 0 {
        lemma_prefix_refl::<P>(l);
        assert(seg_sends::<P>(l) + send_msgs::<P>(sends) =~= seg_sends::<P>(l));
    } else {
        let d = sends.drop_last();
        lemma_push_sends::<P>(l, d, c);
        let lm = push_sends::<P>(l, d);
        let (dst, m) = sends.last();
        let e: Entry<P> = Entry::Send(dst, m);
        lemma_seg_send::<P>(lm, dst, m, c);
        lemma_routed_push_non_close::<P>(lm, e);
        lemma_last_boundary_push_non_close::<P>(lm, e);
        lemma_prefix_push::<P>(l, lm, e);
        assert(seg_sends::<P>(l) + send_msgs::<P>(sends) =~= (seg_sends::<P>(l) + send_msgs::<P>(d)).push(m));
        let l2 = lm.push(e);
        assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies l2[l.len() + k] == Entry::<P>::Send(sends[k].0, sends[k].1) by {
            if k < d.len() { assert(d[k] == sends[k]); assert(l2[l.len() + k] == lm[l.len() + k]); }
        }
        assert forall|t: int| #![trigger l2[t]] l.len() <= t < l2.len() implies !is_mark::<P>(l2[t]) by {
            if t < lm.len() { assert(l2[t] == lm[t]); }
        }
    }
}

/// A closed group appended to a closed, refining, well-formed, routed log keeps it so;
/// the group's sends sit at `l.len() + 1 + sets.len() + k`.
pub proof fn lemma_group_closed<P: LocalInv>(l: Seq<Entry<P>>, opener: Entry<P>, sets: Seq<(P::Field, P::Value)>, sends: Seq<(int, P::Msg)>, label: P::Label, c: P::Consts)
    requires
        log_inv::<P>(l, c), wf::<P>(l), routed::<P>(l), fully_closed::<P>(l),
        group_ok_at::<P>(replay::<P>(l), c, opener, sets, sends, label),
    ensures
        log_inv::<P>(group::<P>(l, opener, sets, sends, label), c),
        wf::<P>(group::<P>(l, opener, sets, sends, label)),
        routed::<P>(group::<P>(l, opener, sets, sends, label)),
        fully_closed::<P>(group::<P>(l, opener, sets, sends, label)),
        replay::<P>(group::<P>(l, opener, sets, sends, label)) == apply_sets::<P>(replay::<P>(l), sets),
        l.is_prefix_of(group::<P>(l, opener, sets, sends, label)),
        group::<P>(l, opener, sets, sends, label).len() == l.len() + 2 + sets.len() + sends.len(),
        forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==>
            group::<P>(l, opener, sets, sends, label)[l.len() + 1 + sets.len() + k] == Entry::<P>::Send(sends[k].0, sends[k].1),
        // [O10-9] a group carries no mark: what keeps the certificates of the log it extends
        forall|t: int| #![trigger group::<P>(l, opener, sets, sends, label)[t]] l.len() <= t < group::<P>(l, opener, sets, sends, label).len() ==>
            !is_mark::<P>(group::<P>(l, opener, sets, sends, label)[t]),
{
    let l1 = l.push(opener);
    lemma_seg_open::<P>(l, opener, c);
    lemma_routed_push_non_close::<P>(l, opener);
    lemma_last_boundary_push_non_close::<P>(l, opener);
    lemma_prefix_refl::<P>(l);
    lemma_prefix_push::<P>(l, l, opener);
    lemma_push_sets::<P>(l1, sets, c);
    let l2 = push_sets::<P>(l1, sets);
    lemma_push_sends::<P>(l2, sends, c);
    let l3 = push_sends::<P>(l2, sends);
    assert(seg_sends::<P>(l3) =~= send_msgs::<P>(sends));
    assert(last_boundary::<P>(l3) == l.len());
    assert(seg_dsts_ok::<P>(l3, label)) by {
        assert forall|t: int| last_boundary::<P>(l3) <= t < l3.len() && (#[trigger] l3[t]) is Send
            implies P::dst_ok(label, group_trigger::<P>(l3, l3.len() as int), l3[t]->Send_0) by {
            assert(group_trigger::<P>(l3, l3.len() as int) == Option::Some(opener));
            if t < l2.len() {
                assert(l3[t] == l2[t]);
                if t == l.len() { assert(l2[t] == l1[t]); }
                else { assert(l2[t] is Send == false); }
            } else {
                let k = t - l2.len();
                assert(l3[l2.len() + k] == Entry::<P>::Send(sends[k].0, sends[k].1));
            }
        }
    }
    lemma_seg_close::<P>(l3, label, c);
    lemma_routed_push_close::<P>(l3, label);
    let l4 = l3.push(Entry::<P>::Close(label));
    assert(l.is_prefix_of(l4)) by {
        assert(l4.take(l.len() as int) =~= l) by {
            assert(l2.take(l1.len() as int) =~= l1);
            assert(l3.take(l2.len() as int) =~= l2);
        }
    }
    lemma_fully_closed_props::<P>(l4);
    assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies l4[l.len() + 1 + sets.len() + k] == Entry::<P>::Send(sends[k].0, sends[k].1) by {
        assert(l4[l2.len() + k] == l3[l2.len() + k]);
    }
    assert forall|t: int| #![trigger l4[t]] l.len() <= t < l4.len() implies !is_mark::<P>(l4[t]) by {
        if t < l3.len() {
            assert(l4[t] == l3[t]);
            if t < l2.len() {
                assert(l3[t] == l2[t]);
                if t == l.len() { assert(l2[t] == l1[t]); assert(l1[t] == opener); }
            }
        }
    }
}

} // verus!

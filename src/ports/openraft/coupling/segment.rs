//! [O4] One closed segment at once: an opener, a list of state writes, a list of sends and the close.
//!
//! The ghost operations of `gstate.rs` record entry by entry, next to the code's statements (raft-rs A3). Where a
//! step's recording depends on a ghost condition (a step down only when the term is higher), the code cannot branch
//! on it; `record_segment_if` appends a whole segment, or nothing, as one ghost assignment. `lemma_segment` proves it
//! once, from the spec's per-entry segment lemmas, by induction over the writes and the sends.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{
    Entry, LogField, LogValue, ActionLabel, replay, apply_set, log_inv, wf as log_wf, fully_closed, is_opener,
    is_close, seg_state, seg_sends, seg_trigger, last_boundary, group_trigger, action_holds, label_compatible, routed,
    seg_dsts_ok, dst_ok, lemma_seg_open, lemma_seg_set, lemma_seg_send, lemma_seg_close, lemma_routed_push_non_close,
    lemma_routed_push_close, lemma_fully_closed_props, lemma_last_boundary_push_non_close,
};
use crate::ports::openraft::coupling::gstate::{GhostState, recorded};
use crate::ports::openraft::raft_state::RaftState;

verus! {

/// The log with the writes appended, in order.
pub open spec fn push_sets(l: Seq<Entry>, sets: Seq<(LogField, LogValue)>) -> Seq<Entry>
    decreases sets.len(),
{
    if sets.len() == 0 { l } else { push_sets(l, sets.drop_last()).push(Entry::Set(sets.last().0, sets.last().1)) }
}

/// The log with the sends appended, in order.
pub open spec fn push_sends(l: Seq<Entry>, sends: Seq<(int, LRaftMessage)>) -> Seq<Entry>
    decreases sends.len(),
{
    if sends.len() == 0 { l } else { push_sends(l, sends.drop_last()).push(Entry::Send(sends.last().0, sends.last().1)) }
}

/// The state after the writes.
pub open spec fn apply_sets(s: LState, sets: Seq<(LogField, LogValue)>) -> LState
    decreases sets.len(),
{
    if sets.len() == 0 { s } else { apply_set(apply_sets(s, sets.drop_last()), sets.last().0, sets.last().1) }
}

/// The messages of the sends.
pub open spec fn send_msgs(sends: Seq<(int, LRaftMessage)>) -> Seq<LRaftMessage>
    decreases sends.len(),
{
    if sends.len() == 0 { Seq::<LRaftMessage>::empty() } else { send_msgs(sends.drop_last()).push(sends.last().1) }
}

/// `apply_sets` and `send_msgs` one push at a time (a literal list unfolds by these).
pub broadcast proof fn lemma_apply_sets_push(s: LState, sets: Seq<(LogField, LogValue)>, p: (LogField, LogValue))
    ensures #[trigger] apply_sets(s, sets.push(p)) == apply_set(apply_sets(s, sets), p.0, p.1),
{
    assert(sets.push(p).drop_last() =~= sets);
}

pub broadcast proof fn lemma_send_msgs_push(sends: Seq<(int, LRaftMessage)>, p: (int, LRaftMessage))
    ensures #[trigger] send_msgs(sends.push(p)) == send_msgs(sends).push(p.1),
{
    assert(sends.push(p).drop_last() =~= sends);
}

pub proof fn lemma_apply_sets_empty(s: LState)
    ensures apply_sets(s, Seq::<(LogField, LogValue)>::empty()) == s, send_msgs(Seq::<(int, LRaftMessage)>::empty()) == Seq::<LRaftMessage>::empty(),
{
}

/// The closed segment appended to `l`.
pub open spec fn segment(l: Seq<Entry>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel) -> Seq<Entry> {
    push_sends(push_sets(l.push(opener), sets), sends).push(Entry::Close(label))
}

/// What a segment owes: the opener opens, the step is the label's action, the label fits the trigger, and every
/// send goes where the label routes it.
pub open spec fn segment_ok(s: LState, c: LConstants, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel) -> bool {
    &&& is_opener(opener)
    &&& action_holds(label, s, apply_sets(s, sets), c, send_msgs(sends))
    &&& label_compatible(label, Option::Some(opener))
    &&& forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> dst_ok(label, Option::Some(opener), sends[k].0)
}

pub proof fn lemma_prefix_refl(l: Seq<Entry>)
    ensures l.is_prefix_of(l),
{
    assert(l.take(l.len() as int) =~= l);
}

pub proof fn lemma_prefix_trans(a: Seq<Entry>, b: Seq<Entry>, c: Seq<Entry>)
    requires a.is_prefix_of(b), b.is_prefix_of(c),
    ensures a.is_prefix_of(c),
{
    assert(c.take(a.len() as int) =~= b.take(a.len() as int));
}

pub proof fn lemma_prefix_push(a: Seq<Entry>, b: Seq<Entry>, e: Entry)
    requires a.is_prefix_of(b),
    ensures a.is_prefix_of(b.push(e)),
{
    assert(b.push(e).take(a.len() as int) =~= b.take(a.len() as int));
}

pub proof fn lemma_push_sets(l: Seq<Entry>, sets: Seq<(LogField, LogValue)>, c: LConstants)
    requires log_inv(l, c), log_wf(l), routed(l),
    ensures
        log_inv(push_sets(l, sets), c),
        log_wf(push_sets(l, sets)),
        routed(push_sets(l, sets)),
        replay(push_sets(l, sets)) == apply_sets(replay(l), sets),
        seg_state(push_sets(l, sets)) == seg_state(l),
        seg_sends(push_sets(l, sets)) == seg_sends(l),
        seg_trigger(push_sets(l, sets)) == seg_trigger(l),
        last_boundary(push_sets(l, sets)) == last_boundary(l),
        l.is_prefix_of(push_sets(l, sets)),
        push_sets(l, sets).len() == l.len() + sets.len(),
        forall|t: int| #![trigger push_sets(l, sets)[t]] l.len() <= t < push_sets(l, sets).len() ==> !(push_sets(l, sets)[t] is Send),
    decreases sets.len(),
{
    if sets.len() == 0 {
        lemma_prefix_refl(l);
    } else {
        let d = sets.drop_last();
        lemma_push_sets(l, d, c);
        let lm = push_sets(l, d);
        let e = Entry::Set(sets.last().0, sets.last().1);
        lemma_seg_set(lm, sets.last().0, sets.last().1, c);
        lemma_routed_push_non_close(lm, e);
        lemma_last_boundary_push_non_close(lm, e);
        lemma_prefix_push(l, lm, e);
        let l2 = lm.push(e);
        assert forall|t: int| #![trigger l2[t]] l.len() <= t < l2.len() implies !(l2[t] is Send) by {
            if t < lm.len() { assert(l2[t] == lm[t]); }
        }
    }
}

pub proof fn lemma_push_sends(l: Seq<Entry>, sends: Seq<(int, LRaftMessage)>, c: LConstants)
    requires log_inv(l, c), log_wf(l), routed(l),
    ensures
        log_inv(push_sends(l, sends), c),
        log_wf(push_sends(l, sends)),
        routed(push_sends(l, sends)),
        replay(push_sends(l, sends)) == replay(l),
        seg_state(push_sends(l, sends)) == seg_state(l),
        seg_sends(push_sends(l, sends)) == seg_sends(l) + send_msgs(sends),
        seg_trigger(push_sends(l, sends)) == seg_trigger(l),
        last_boundary(push_sends(l, sends)) == last_boundary(l),
        l.is_prefix_of(push_sends(l, sends)),
        push_sends(l, sends).len() == l.len() + sends.len(),
        forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> push_sends(l, sends)[l.len() + k] == Entry::Send(sends[k].0, sends[k].1),
    decreases sends.len(),
{
    if sends.len() == 0 {
        lemma_prefix_refl(l);
        assert(seg_sends(l) + send_msgs(sends) =~= seg_sends(l));
    } else {
        let d = sends.drop_last();
        lemma_push_sends(l, d, c);
        let lm = push_sends(l, d);
        let (dst, m) = sends.last();
        let e = Entry::Send(dst, m);
        lemma_seg_send(lm, dst, m, c);
        lemma_routed_push_non_close(lm, e);
        lemma_last_boundary_push_non_close(lm, e);
        lemma_prefix_push(l, lm, e);
        assert(seg_sends(l) + send_msgs(sends) =~= (seg_sends(l) + send_msgs(d)).push(m));
        let l2 = lm.push(e);
        assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies l2[l.len() + k] == Entry::Send(sends[k].0, sends[k].1) by {
            if k < d.len() { assert(d[k] == sends[k]); assert(l2[l.len() + k] == lm[l.len() + k]); }
        }
    }
}

/// A closed segment appended to a closed, refining, well-formed, routed log keeps it so.
pub proof fn lemma_segment(l: Seq<Entry>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel, c: LConstants)
    requires
        log_inv(l, c), log_wf(l), routed(l), fully_closed(l),
        segment_ok(replay(l), c, opener, sets, sends, label),
    ensures
        log_inv(segment(l, opener, sets, sends, label), c),
        log_wf(segment(l, opener, sets, sends, label)),
        routed(segment(l, opener, sets, sends, label)),
        fully_closed(segment(l, opener, sets, sends, label)),
        replay(segment(l, opener, sets, sends, label)) == apply_sets(replay(l), sets),
        l.is_prefix_of(segment(l, opener, sets, sends, label)),
        forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> recorded(segment(l, opener, sets, sends, label), sends[k].1),
{
    let l1 = l.push(opener);
    lemma_seg_open(l, opener, c);
    lemma_routed_push_non_close(l, opener);
    lemma_last_boundary_push_non_close(l, opener);
    lemma_prefix_push(l, l, opener);
    lemma_prefix_refl(l);
    lemma_prefix_push(l, l, opener);
    lemma_push_sets(l1, sets, c);
    let l2 = push_sets(l1, sets);
    lemma_push_sends(l2, sends, c);
    let l3 = push_sends(l2, sends);
    assert(seg_sends(l3) =~= send_msgs(sends));
    assert(last_boundary(l3) == l.len());
    assert(seg_dsts_ok(l3, label)) by {
        assert forall|t: int| last_boundary(l3) <= t < l3.len() && (#[trigger] l3[t]) is Send
            implies dst_ok(label, group_trigger(l3, l3.len() as int), l3[t]->Send_0) by {
            assert(group_trigger(l3, l3.len() as int) == Option::Some(opener));
            if t < l2.len() {
                assert(l3[t] == l2[t]);
                if t == l.len() { assert(l2[t] == l1[t]); }
                else { assert(l2[t] is Send == false); }
            } else {
                let k = t - l2.len();
                assert(l3[l2.len() + k] == Entry::Send(sends[k].0, sends[k].1));
            }
        }
    }
    lemma_seg_close(l3, label, c);
    lemma_routed_push_close(l3, label);
    let l4 = l3.push(Entry::Close(label));
    assert(l.is_prefix_of(l4)) by {
        assert(l4.take(l.len() as int) =~= l) by {
            assert(l2.take(l1.len() as int) =~= l1);
            assert(l3.take(l2.len() as int) =~= l2);
        }
    }
    assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies recorded(l4, sends[k].1) by {
        assert(l4[l2.len() + k] == l3[l2.len() + k]);
    }
}

impl RaftState {
    /// Appends one closed segment if `cond`, nothing otherwise: one ghost assignment.
    pub fn record_segment_if(&mut self, Ghost(cond): Ghost<bool>, Ghost(opener): Ghost<Entry>, Ghost(sets): Ghost<Seq<(LogField, LogValue)>>,
        Ghost(sends): Ghost<Seq<(int, LRaftMessage)>>, Ghost(label): Ghost<ActionLabel>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            cond ==> segment_ok(replay(old(self).glog()), old(self).gc(), opener, sets, sends, label),
        ensures
            self.log_ok(),
            fully_closed(self.glog()),
            cond ==> self.glog() == segment(old(self).glog(), opener, sets, sends, label),
            cond ==> replay(self.glog()) == apply_sets(replay(old(self).glog()), sets),
            cond ==> forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> recorded(self.glog(), sends[k].1),
            !cond ==> self.glog() == old(self).glog(),
            old(self).glog().is_prefix_of(self.glog()),
            *self == (RaftState { gs: GhostState { log: self.gs.log, ..old(self).gs }, ..*old(self) }),
    {
        let ghost l = self.gs.log@;
        proof {
            if cond { lemma_segment(l, opener, sets, sends, label, self.gc()); }
            lemma_prefix_refl(l);
        }
        self.gs.log = Ghost(if cond { segment(l, opener, sets, sends, label) } else { l });
    }
}

} // verus!

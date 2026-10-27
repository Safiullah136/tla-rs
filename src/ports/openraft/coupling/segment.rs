//! [O4] One closed segment at once: an opener, a list of state writes, a list of sends and the close.
//!
//! The ghost operations of `gstate.rs` record entry by entry, next to the code's statements (raft-rs A3). Where a
//! step's recording depends on a ghost condition (a step down only when the term is higher), the code cannot branch
//! on it; `record_segment_if` appends a whole segment, or nothing, as one ghost assignment.
//!
//! [O10] The definitions and the proof are the library's (`src/protocol/ghost_log_group.rs`, generic over the
//! protocol); this file keeps the names the coupling uses, at RaftOR, and adds `recorded` to the group lemma's
//! position fact.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, RaftOrP, replay, fully_closed};
use crate::protocol::ghost_log_group as gg;
use crate::ports::openraft::coupling::gstate::{GhostState, recorded, settle_count, lemma_settle_count};
use crate::ports::openraft::coupling::tickets::{TLog, view, cert, raw_recorded, open_at, tl_group_open, tl_close_upto, lemma_view_ok, lemma_send_msgs_member};
use crate::protocol::ghost_log_tickets_bridge::{seq_disc, canonical, no_marks, lemma_append_segment_disc, lemma_canonical_append, lemma_group_is_concat};
use crate::ports::openraft::raft_state::RaftState;

verus! {

/// The log with the writes appended, in order.
pub open spec fn push_sets(l: Seq<Entry>, sets: Seq<(LogField, LogValue)>) -> Seq<Entry> { gg::push_sets::<RaftOrP>(l, sets) }

/// The log with the sends appended, in order.
pub open spec fn push_sends(l: Seq<Entry>, sends: Seq<(int, LRaftMessage)>) -> Seq<Entry> { gg::push_sends::<RaftOrP>(l, sends) }

/// The state after the writes.
pub open spec fn apply_sets(s: LState, sets: Seq<(LogField, LogValue)>) -> LState { gg::apply_sets::<RaftOrP>(s, sets) }

/// The messages of the sends.
pub open spec fn send_msgs(sends: Seq<(int, LRaftMessage)>) -> Seq<LRaftMessage> { gg::send_msgs::<RaftOrP>(sends) }

/// `apply_sets` and `send_msgs` one push at a time (a literal list unfolds by these).
pub broadcast proof fn lemma_apply_sets_push(s: LState, sets: Seq<(LogField, LogValue)>, p: (LogField, LogValue))
    ensures #[trigger] apply_sets(s, sets.push(p)) == crate::protocol::RaftOR::ghost_log::apply_set(apply_sets(s, sets), p.0, p.1),
{
    gg::lemma_apply_sets_push::<RaftOrP>(s, sets, p);
}

pub broadcast proof fn lemma_send_msgs_push(sends: Seq<(int, LRaftMessage)>, p: (int, LRaftMessage))
    ensures #[trigger] send_msgs(sends.push(p)) == send_msgs(sends).push(p.1),
{
    gg::lemma_send_msgs_push::<RaftOrP>(sends, p);
}

pub proof fn lemma_apply_sets_empty(s: LState)
    ensures apply_sets(s, Seq::<(LogField, LogValue)>::empty()) == s, send_msgs(Seq::<(int, LRaftMessage)>::empty()) == Seq::<LRaftMessage>::empty(),
{
}

/// The closed segment appended to `l`.
pub open spec fn segment(l: Seq<Entry>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel) -> Seq<Entry> {
    gg::group::<RaftOrP>(l, opener, sets, sends, label)
}

/// What a segment owes: the opener opens, the step is the label's action, the label fits the trigger, and every
/// send goes where the label routes it.
pub open spec fn segment_ok(s: LState, c: LConstants, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel) -> bool {
    gg::group_ok_at::<RaftOrP>(s, c, opener, sets, sends, label)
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

/// A closed segment appended to a closed, refining, well-formed, routed log keeps it so.
pub proof fn lemma_segment(l: Seq<Entry>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel, c: LConstants)
    requires
        crate::protocol::RaftOR::ghost_log::log_inv(l, c), crate::protocol::RaftOR::ghost_log::wf(l),
        crate::protocol::RaftOR::ghost_log::routed(l), fully_closed(l),
        segment_ok(replay(l), c, opener, sets, sends, label),
    ensures
        crate::protocol::RaftOR::ghost_log::log_inv(segment(l, opener, sets, sends, label), c),
        crate::protocol::RaftOR::ghost_log::wf(segment(l, opener, sets, sends, label)),
        crate::protocol::RaftOR::ghost_log::routed(segment(l, opener, sets, sends, label)),
        fully_closed(segment(l, opener, sets, sends, label)),
        replay(segment(l, opener, sets, sends, label)) == apply_sets(replay(l), sets),
        l.is_prefix_of(segment(l, opener, sets, sends, label)),
        forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> recorded(segment(l, opener, sets, sends, label), sends[k].1),
        segment(l, opener, sets, sends, label).len() == l.len() + 2 + sets.len() + sends.len(),
        forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> segment(l, opener, sets, sends, label)[l.len() + 1 + sets.len() + k] == Entry::Send(sends[k].0, sends[k].1),   // [O10-13] where
        // [O10-9] a segment carries no mark
        forall|t: int| l.len() <= t < segment(l, opener, sets, sends, label).len() ==> !crate::protocol::ghost_log_core::is_mark(#[trigger] segment(l, opener, sets, sends, label)[t]),
        // [O10-13] a segment keeps the shape the ticket layer reads segments back by: opener first, no empty
        // segment, no mark, the writes before the sends
        (seq_disc::<RaftOrP>(l) && canonical::<RaftOrP>(l)) ==> (seq_disc::<RaftOrP>(segment(l, opener, sets, sends, label)) && canonical::<RaftOrP>(segment(l, opener, sets, sends, label))),
{
    gg::lemma_group_closed::<RaftOrP>(l, opener, sets, sends, label, c);
    let l4 = segment(l, opener, sets, sends, label);
    if seq_disc::<RaftOrP>(l) && canonical::<RaftOrP>(l) {
        lemma_group_is_concat::<RaftOrP>(l, opener, sets, sends, label);
        lemma_append_segment_disc::<RaftOrP>(l, opener, sets, sends, label);
        assert(no_marks::<RaftOrP>(l)) by { reveal(seq_disc); }
        lemma_canonical_append::<RaftOrP>(l, opener, sets, sends, label);
    }
    assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies recorded(l4, sends[k].1) by {
        let t = l.len() + 1 + sets.len() + k;
        assert(l4[t] == Entry::Send(sends[k].0, sends[k].1));
    }
}

impl RaftState {
    /// Appends one closed segment to the view if `cond`, nothing otherwise. [O10-13] The segment is a
    /// ticket on the accepted io: its opener and writes are recorded now, its sends now unless `owed`
    /// (then at the close, where the host sends them); the tickets the flushed io releases are then
    /// closed. The view is the segment appended, as the sequential discipline would have it.
    pub fn record_segment_if(&mut self, Ghost(cond): Ghost<bool>, Ghost(opener): Ghost<Entry>, Ghost(sets): Ghost<Seq<(LogField, LogValue)>>,
        Ghost(sends): Ghost<Seq<(int, LRaftMessage)>>, Ghost(label): Ghost<ActionLabel>, Ghost(owed): Ghost<bool>)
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
            forall|t: int| old(self).glog().len() <= t < self.glog().len() ==> !crate::protocol::ghost_log_core::is_mark(#[trigger] self.glog()[t]),   // [O10-9]
            // [O10-13] the honest record: the sends are in the raw history now unless owed, and then they are
            // either already released or owed by a ticket on the accepted io
            Self::sends_bound(*old(self), *self, cond, owed, sends),
            Self::raw_grows(old(self), self),
            old(self).gcert().is_prefix_of(self.gcert()),
            *self == (RaftState { gs: GhostState { tl: self.gs.tl, ..old(self).gs }, ..*old(self) }),
    {
        let ghost tl = self.gs.tl@;
        let ghost c = self.gc();
        let ghost dep = self.dep_now();
        let ghost flushed = self.flushed_now();
        let ghost l = self.glog();
        let ghost mut r: TLog = tl;
        proof {
            lemma_prefix_refl(l);
            lemma_prefix_refl(cert(tl));
            if cond {
                let r1 = tl_group_open(tl, c, dep, owed, opener, sets, sends, label);
                let n = settle_count(r1, flushed);
                lemma_settle_count(r1, flushed);
                r = tl_close_upto(r1, c, n);
                lemma_segment(l, opener, sets, sends, label, c);
                lemma_view_ok(r, c);
                crate::ports::openraft::coupling::tickets::lemma_fold_ok(r1, c, n);
                let t0 = tl.opens.len() as int;
                assert(open_at(r1, t0).sends == sends && open_at(r1, t0).owed == owed && open_at(r1, t0).dep == dep);
                if owed {
                    assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies raw_recorded(r, sends[k].1)
                        || (exists|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).dep == dep && open_at(r, i).owed && send_msgs(open_at(r, i).sends).contains(sends[k].1)) by {
                        if t0 < n {
                            assert(raw_recorded(r, open_at(r1, t0).sends[k].1));
                        } else {
                            assert(open_at(r, t0 - n) == open_at(r1, t0));
                            lemma_send_msgs_member(sends, k);
                            assert(send_msgs(open_at(r, t0 - n).sends)[k] == sends[k].1);
                        }
                    }
                }
            }
        }
        self.gs.tl = Ghost(r);
        proof { reveal(RaftState::sends_bound); }
    }
}

} // verus!

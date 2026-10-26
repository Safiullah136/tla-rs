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
use crate::ports::openraft::coupling::gstate::{GhostState, TLog, recorded};
use crate::ports::openraft::raft_state::RaftState;
use crate::protocol::RaftOR::ghost_log::init_state;
use crate::protocol::ghost_log_tickets::{Book, raw_replay_from, range_ids, effs_of, pending};
use crate::protocol::ghost_log_tickets_bridge::{ticket_segment, seg_entries, seq_disc, lemma_append_segment_disc, lemma_group_is_concat, lemma_send_entries_index, lemma_set_entries_len};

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
        seq_disc::<RaftOrP>(l) ==> seq_disc::<RaftOrP>(segment(l, opener, sets, sends, label)),
{
    gg::lemma_group_closed::<RaftOrP>(l, opener, sets, sends, label, c);
    if seq_disc::<RaftOrP>(l) {
        lemma_group_is_concat::<RaftOrP>(l, opener, sets, sends, label);
        lemma_append_segment_disc::<RaftOrP>(l, opener, sets, sends, label);
    }
    let l4 = segment(l, opener, sets, sends, label);
    assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies recorded(l4, sends[k].1) by {
        let t = l.len() + 1 + sets.len() + k;
        assert(l4[t] == Entry::Send(sends[k].0, sends[k].1));
    }
}

impl RaftState {
    /// Appends one closed segment if `cond`, nothing otherwise: one ghost assignment. [O10] The segment is one
    /// fresh ticket of the history (`ticket_segment`); the certified log grows by the segment.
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
        let ghost h = self.ghist();
        let ghost b = self.gbook();
        let ghost c = self.gc();
        let ghost l = self.glog();
        let ghost n = 1 + sets.len() + sends.len();
        let ghost ids = range_ids(h.len() as int, n as int);
        let ghost h2 = h + effs_of::<RaftOrP>(seg_entries::<RaftOrP>(opener, sets, sends)) + seq![crate::protocol::ghost_log_tickets::Rec::<RaftOrP>::Close(label, ids, b.next)];
        let ghost b2 = Book { next: b.next + 1, groups: b.groups.insert(b.next, ids), closed: b.closed.insert(b.next) };
        proof {
            self.lemma_log_ok_props();
            lemma_prefix_refl(l);
            if cond {
                assert forall|s: LState, e: Entry| #[trigger] <RaftOrP as crate::protocol::ghost_log_core::LogProtocol>::enabled(s, e) by {}
                let out = ticket_segment::<RaftOrP>(init_state(), h, b, opener, sets, sends, label, c);
                assert(out.0 == h2 && out.1 == b2);
                lemma_cert_log_ok_after(h2, b2, c);
                lemma_segment(l, opener, sets, sends, label, c);
            }
        }
        self.gs.log = Ghost(if cond { TLog { hist: h2, book: b2 } } else { self.gs.log@ });
    }
}

/// The certified log of a ticketed node whose history refines and is quiescent is fully closed (what the
/// callers of `record_segment_if` read off `log_ok`).
pub proof fn lemma_cert_log_ok_after(h: Seq<crate::protocol::ghost_log_tickets::Rec<RaftOrP>>, b: Book, c: LConstants)
    requires crate::protocol::ghost_log_tickets_bridge::ticket_ok::<RaftOrP>(init_state(), h, b, c),
    ensures fully_closed(crate::protocol::ghost_log_tickets_bridge::cert_log::<RaftOrP>(h)),
{
    crate::protocol::ghost_log_tickets_bridge::lemma_cert_log_ok::<RaftOrP>(init_state(), h, b, c);
}

/// [O10] Extend a quiescent ticketed node by a sequential suffix of segments computed as a value (the
/// builders: the eager sends, the client batch, the follower's components): the library's `ticket_extend`
/// at RaftOR, with the shape taken from `layer_ok`.
pub proof fn extend_by(h: Seq<crate::protocol::ghost_log_tickets::Rec<RaftOrP>>, b: Book, l2: Seq<Entry>, c: LConstants)
    -> (out: (Seq<crate::protocol::ghost_log_tickets::Rec<RaftOrP>>, Book))
    requires
        crate::protocol::ghost_log_tickets_bridge::ticket_ok::<RaftOrP>(init_state(), h, b, c),
        pending::<RaftOrP>(h).len() == 0,
        crate::protocol::ghost_log_tickets_bridge::cert_log::<RaftOrP>(h).is_prefix_of(l2),
        crate::ports::openraft::coupling::sends::layer_ok(l2, c),
    ensures
        crate::protocol::ghost_log_tickets_bridge::ticket_ok::<RaftOrP>(init_state(), out.0, out.1, c),
        pending::<RaftOrP>(out.0).len() == 0,
        crate::protocol::ghost_log_tickets_bridge::cert_log::<RaftOrP>(out.0) == l2,
{
    reveal(crate::protocol::ghost_log_tickets_bridge::seq_disc);
    assert forall|s: LState, e: Entry| #[trigger] <RaftOrP as crate::protocol::ghost_log_core::LogProtocol>::enabled(s, e) by {}
    crate::protocol::ghost_log_tickets_bridge::ticket_extend::<RaftOrP>(init_state(), h, b, l2, c)
}

} // verus!

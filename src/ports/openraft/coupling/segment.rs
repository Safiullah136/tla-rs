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
use crate::ports::openraft::coupling::gstate::{GhostState, recorded};
use crate::ports::openraft::coupling::tickets::{TLog, view, cert, raw_recorded, open_at, tl_group_open, tl_ok, lemma_send_msgs_member, lemma_send_msgs_len};
use crate::ports::openraft::raft_state::IOId;
use crate::protocol::ghost_log_tickets_bridge::{seq_disc, canonical, no_marks, lemma_append_segment_disc, lemma_canonical_append, lemma_group_is_concat};
use crate::ports::openraft::raft_state::RaftState;

verus! {

/// [A20-7] Every `Recv` of `l` at or past `lo` reads one of `allowed` (a message with its sender).
pub open spec fn recvs_in(l: Seq<Entry>, lo: int, allowed: Set<(int, LRaftMessage)>) -> bool {
    forall|q: int| lo <= q < l.len() && (#[trigger] l[q]) is Recv ==> allowed.contains((l[q]->Recv_0, l[q]->Recv_1))
}

/// [A20-7] What a segment's opener reads: itself if it is a receipt, nothing otherwise.
pub open spec fn opener_reads(cond: bool, opener: Entry) -> Set<(int, LRaftMessage)> {
    if cond && opener is Recv { set![(opener->Recv_0, opener->Recv_1)] } else { Set::empty() }
}

/// [A20-7] A segment's only receipt is its opener.
pub proof fn lemma_segment_recvs(l: Seq<Entry>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel)
    ensures recvs_in(segment(l, opener, sets, sends, label), l.len() as int, opener_reads(true, opener)),
{
    use crate::protocol::ghost_log_tickets_bridge::{set_entries, send_entries, lemma_set_entries_index, lemma_send_entries_index, lemma_set_entries_len, lemma_send_entries_len};
    let g = segment(l, opener, sets, sends, label);
    let se = set_entries::<RaftOrP>(sets);
    let sn = send_entries::<RaftOrP>(sends);
    lemma_group_is_concat::<RaftOrP>(l, opener, sets, sends, label);
    lemma_set_entries_len::<RaftOrP>(sets);
    lemma_send_entries_len::<RaftOrP>(sends);
    assert(g =~= l + seq![opener] + se + sn + seq![Entry::Close(label)]);
    let n = l.len() as int;
    assert forall|q: int| n <= q < g.len() && (#[trigger] g[q]) is Recv implies opener_reads(true, opener).contains((g[q]->Recv_0, g[q]->Recv_1)) by {
        if q == n {
            assert(g[q] == opener);
        } else if q < n + 1 + se.len() {
            lemma_set_entries_index::<RaftOrP>(sets, q - n - 1);
            assert(g[q] == se[q - n - 1]);
        } else if q < n + 1 + se.len() + sn.len() {
            lemma_send_entries_index::<RaftOrP>(sends, q - n - 1 - se.len());
            assert(g[q] == sn[q - n - 1 - se.len()]);
        } else {
            assert(g[q] == Entry::Close(label));
        }
    }
}

/// [A20-7] `l2` extends `l` and records no receipt past it.
pub open spec fn quiet(l: Seq<Entry>, l2: Seq<Entry>) -> bool {
    l.is_prefix_of(l2) && recvs_in(l2, l.len() as int, Set::empty())
}

pub proof fn lemma_quiet_refl(l: Seq<Entry>)
    ensures quiet(l, l),
{
    lemma_prefix_refl(l);
}

pub proof fn lemma_quiet_trans(a: Seq<Entry>, b: Seq<Entry>, c: Seq<Entry>)
    requires quiet(a, b), quiet(b, c),
    ensures quiet(a, c),
{
    lemma_prefix_trans(a, b, c);
    assert forall|q: int| a.len() <= q < c.len() && (#[trigger] c[q]) is Recv implies false by {
        if q < b.len() { assert(c[q] == b[q]); }
    }
}

/// [A20-7] A segment a `Tick` opens records no receipt.
pub proof fn lemma_quiet_tick(l: Seq<Entry>, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel)
    ensures quiet(l, segment(l, Entry::Tick, sets, sends, label)),
{
    lemma_segment_recvs(l, Entry::Tick, sets, sends, label);
    lemma_group_is_concat::<RaftOrP>(l, Entry::Tick, sets, sends, label);
    let g = segment(l, Entry::Tick, sets, sends, label);
    assert(g.subrange(0, l.len() as int) =~= l);
}

/// [A20-7] One more segment on a log whose receipts past `l0` read `allowed`: so do the longer log's, when the
/// opener, if a receipt, is one of them.
pub proof fn lemma_recvs_in_segment(l0: Seq<Entry>, l: Seq<Entry>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel, allowed: Set<(int, LRaftMessage)>)
    requires
        l0.is_prefix_of(l),
        recvs_in(l, l0.len() as int, allowed),
        opener is Recv ==> allowed.contains((opener->Recv_0, opener->Recv_1)),
    ensures
        l0.is_prefix_of(segment(l, opener, sets, sends, label)),
        recvs_in(segment(l, opener, sets, sends, label), l0.len() as int, allowed),
{
    let g = segment(l, opener, sets, sends, label);
    lemma_segment_recvs(l, opener, sets, sends, label);
    lemma_group_is_concat::<RaftOrP>(l, opener, sets, sends, label);
    assert(g.subrange(0, l.len() as int) =~= l);
    lemma_prefix_trans(l0, l, g);
    assert forall|q: int| l0.len() <= q < g.len() && (#[trigger] g[q]) is Recv implies allowed.contains((g[q]->Recv_0, g[q]->Recv_1)) by {
        if q < l.len() { assert(g[q] == l[q]); }
    }
}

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
    /// ticket: its opener and writes are recorded now; its sends are held by the host until io `hold`
    /// flushes (none: the host sends them at the step), and are recorded when a flush report covers `hold`;
    /// the ticket is certified when a flush report covers its dependency (the accepted io). The settle that
    /// follows records and certifies at once what is covered already.
    pub fn record_segment_if(&mut self, Ghost(cond): Ghost<bool>, Ghost(opener): Ghost<Entry>, Ghost(sets): Ghost<Seq<(LogField, LogValue)>>,
        Ghost(sends): Ghost<Seq<(int, LRaftMessage)>>, Ghost(label): Ghost<ActionLabel>, Ghost(hold): Ghost<Option<IOId>>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            cond ==> segment_ok(replay(old(self).glog()), old(self).gc(), opener, sets, sends, label),
            cond ==> old(self).rec_ok(sets, label, hold),   // [O12-2] what the recording owes the coverage invariant
            cond ==> old(self).rec_keep(sets, sends, label, hold),   // [O12-3] ... and what a restart may keep
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(old(self), self, opener_reads(cond, opener)), // [O11] the log only grows; [A20-7] its one new receipt is the opener
            !(cond && opener is Recv) ==> crate::ports::openraft::raft_state::RaftState::log_grows(old(self), self),
            self.log_ok(),
            fully_closed(self.glog()),
            cond ==> self.glog() == segment(old(self).glog(), opener, sets, sends, label),
            cond ==> replay(self.glog()) == apply_sets(replay(old(self).glog()), sets),
            cond ==> forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> recorded(self.glog(), sends[k].1),
            cond ==> forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> crate::ports::openraft::coupling::sends::sent_from(self.glog(), old(self).glog().len() as int, sends[k].0, sends[k].1),   // [A20-7] ... to its destination
            cond ==> forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> self.glog()[old(self).glog().len() + 1 + sets.len() + k] == Entry::Send(sends[k].0, sends[k].1),   // [A20-7] ... at this position
            !cond ==> self.glog() == old(self).glog(),
            old(self).glog().is_prefix_of(self.glog()),
            forall|t: int| old(self).glog().len() <= t < self.glog().len() ==> !crate::protocol::ghost_log_core::is_mark(#[trigger] self.glog()[t]),   // [O10-9]
            Self::sends_bound(*old(self), *self, cond, hold, sends),
            Self::tick_post(*old(self), *self),
            *self == (RaftState { gs: GhostState { tl: self.gs.tl, ..old(self).gs }, ..*old(self) }),
            cond ==> crate::ports::openraft::coupling::cover::no_new_plain_reject(old(self).gs.tl@@, self.gs.tl@@),   // [O12-2] coverage: a refusal is recorded early
            old(self).raised() ==> self.raised(),   // [O12-2] carried across a recording: every open dependency below the vote's io
            // [O12-2] ... and a flat history (a restart's), when the recording keeps the term
            crate::ports::openraft::coupling::cover::flat(old(self).gs.tl@@, old(self).dep_now())
                && (cond ==> !crate::ports::openraft::coupling::ahead::may_raise_term(label) || apply_sets(replay(old(self).glog()), sets).current_term == replay(old(self).glog()).current_term)
                ==> crate::ports::openraft::coupling::cover::flat(self.gs.tl@@, self.dep_now()),
    {
        let ghost tl = self.gs.tl@@;
        let ghost c = self.gc();
        let ghost dep = crate::ports::openraft::coupling::gstate::next_dep(tl, self.dep_now());
        let ghost flushed = self.flushed_now();
        let ghost l = self.glog();
        let ghost mut r: TLog = tl;
        proof {
            lemma_prefix_refl(l);
            lemma_prefix_refl(cert(tl));
            if cond {
                crate::ports::openraft::coupling::gstate::lemma_next_dep(tl, self.dep_now());
                // [O12-2] the new dependency is bounded by the vote; right after a strict vote raise it is below the vote's io
                crate::ports::openraft::coupling::cover::lemma_next_dep_dvl(tl, self.vote.data, self.dep_now());
                if self.dep_now() == Some(IOId::of_vote_spec(self.vote.data)) && crate::ports::openraft::coupling::cover::all_below(tl, self.vote.data) {
                    crate::ports::openraft::coupling::cover::lemma_next_dep_below(tl, self.vote.data);
                }
                assert(crate::ports::openraft::coupling::cover::rec_cover_pre(tl, self.vote.data, dep, hold, sets, label));
                if crate::ports::openraft::coupling::cover::flat(tl, self.dep_now()) { crate::ports::openraft::coupling::cover::lemma_next_dep_flat(tl, self.dep_now()); }
                r = record_ticket(tl, c, dep, hold, opener, sets, sends, label, flushed);
                lemma_segment(l, opener, sets, sends, label, c);
            } else {
                r = crate::ports::openraft::coupling::gstate::settle_tickets(tl, c, flushed);
            }
        }
        proof { self.gs.tl.borrow_mut().update(r, c); } // [A21]
        proof { reveal(RaftState::sends_bound); reveal(RaftState::tick_post); }
        proof { if cond { lemma_segment_recvs(l, opener, sets, sends, label); } }   // [A20-7]
        proof {   // [A20-7] the sends' positions
            if cond {
                let g = self.glog();
                assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies crate::ports::openraft::coupling::sends::sent_from(g, l.len() as int, sends[k].0, sends[k].1) by {
                    assert(g[l.len() + 1 + sets.len() + k] == Entry::Send(sends[k].0, sends[k].1));
                }
            }
        }
    }
}

/// [O10-13] One segment as a ticket, then the settle; the honest facts about its sends.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn record_ticket(tl: TLog, c: LConstants, dep: Option<IOId>, hold: Option<IOId>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel, flushed: Option<IOId>) -> (r: TLog)
    requires
        tl_ok(tl, c), segment_ok(replay(view(tl)), c, opener, sets, sends, label),
        tl.opens.len() > 0 ==> crate::ports::openraft::coupling::tickets::dep_le(open_at(tl, tl.opens.len() - 1).dep, dep),
    ensures
        tl_ok(r, c), view(r) == segment(view(tl), opener, sets, sends, label),
        crate::protocol::ghost_log_tickets_bridge::seq_disc::<crate::protocol::RaftOR::ghost_log::RaftOrP>(view(r)), crate::protocol::ghost_log_tickets_bridge::canonical::<crate::protocol::RaftOR::ghost_log::RaftOrP>(view(r)),
        crate::protocol::RaftOR::ghost_log::log_inv(view(r), c), crate::protocol::RaftOR::ghost_log::wf(view(r)), crate::protocol::RaftOR::ghost_log::routed(view(r)), fully_closed(view(r)),
        forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m),
        cert(tl).is_prefix_of(cert(r)),
        forall|i: int| 0 <= i < r.opens.len() ==> !crate::ports::openraft::coupling::tickets::releasable((#[trigger] open_at(r, i)).dep, flushed),
        crate::ports::openraft::coupling::tickets::settled_now(r, flushed), crate::ports::openraft::coupling::tickets::released_now(r, flushed),
        hold is None ==> forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> raw_recorded(r, sends[k].1),
        forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> raw_recorded(r, sends[k].1)
            || (exists|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).rel == hold && open_at(r, i).sent is None && send_msgs(open_at(r, i).sends).contains(sends[k].1)),
        crate::ports::openraft::coupling::gstate::tl_bounds_kept(tl, r),
        crate::ports::openraft::coupling::kept::outs_stay(tl, r),   // [O13-6]
        crate::ports::openraft::coupling::ahead::ahead_ok(tl, c) ==> crate::ports::openraft::coupling::ahead::ahead_ok(r, c),   // [O12]
        // [O12-2] the coverage invariant, at any vote and accepted io the recording respects
        forall|v: crate::ports::openraft::type_config::alias::VoteOf, acc: Option<IOId>| #![trigger crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc)]
            crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc) && crate::ports::openraft::coupling::ahead::ahead_ok(tl, c)
            && crate::ports::openraft::coupling::cover::rec_cover_pre(tl, v, dep, hold, sets, label) && crate::ports::openraft::coupling::tickets::dep_le(dep, acc)
            ==> crate::ports::openraft::coupling::cover::cover_ok(r, v, acc),
        // [O12-3] what a restart may keep
        crate::ports::openraft::coupling::keep::keep_ok(tl) && crate::ports::openraft::coupling::keep::rec_keep_pre(replay(view(tl)), hold, sets, sends, label)
            ==> crate::ports::openraft::coupling::keep::keep_ok(r),
        // [O12-2] coverage: under the invariant, a refusal that writes nothing and is held on the vote's io is marked
        // early; so the recording leaves no open refusal unmarked that was not there before
        (!(label is RejectVote) || (exists|v: crate::ports::openraft::type_config::alias::VoteOf, acc: Option<IOId>| #![trigger crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc)]
            crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc) && crate::ports::openraft::coupling::ahead::ahead_ok(tl, c) && sets.len() == 0 && hold == Some(IOId::of_vote_spec(v))))
            ==> crate::ports::openraft::coupling::cover::no_new_plain_reject(tl, r),
        forall|v: crate::ports::openraft::type_config::alias::VoteOf| #![trigger crate::ports::openraft::coupling::cover::all_below(tl, v)]
            crate::ports::openraft::coupling::cover::all_below(tl, v) && crate::ports::openraft::coupling::tickets::dep_le(dep, Some(IOId::of_vote_spec(v)))
            ==> crate::ports::openraft::coupling::cover::all_below(r, v),
        forall|d: Option<IOId>| #![trigger crate::ports::openraft::coupling::cover::flat(tl, d)]
            crate::ports::openraft::coupling::cover::flat(tl, d) && dep == d
            && (!crate::ports::openraft::coupling::ahead::may_raise_term(label) || apply_sets(replay(view(tl)), sets).current_term == replay(view(tl)).current_term)
            ==> crate::ports::openraft::coupling::cover::flat(r, d),
{
    let r0 = tl_group_open(tl, c, dep, hold, opener, sets, sends, label);
    let t0 = tl.opens.len() as int;
    // [O12] a vote refusal that writes nothing, behind tickets that keep the term or whose io its release io covers,
    // may be released ahead of them: marked early before the settle that may release it
    if crate::ports::openraft::coupling::ahead::ahead_ok(tl, c) { crate::ports::openraft::coupling::ahead::lemma_ahead_opened(tl, r0, c); }
    let r1 = if crate::ports::openraft::coupling::ahead::ahead_ok(tl, c) && crate::ports::openraft::coupling::ahead::can_mark(r0, t0) { crate::ports::openraft::coupling::ahead::tl_mark_early(r0, c, t0) } else { r0 };
    assert(view(r1) == view(r0) && cert(r1) == cert(r0));
    assert forall|m: LRaftMessage| raw_recorded(r0, m) implies raw_recorded(r1, m) by {}
    assert forall|j: int| 0 <= j < tl.opens.len() implies #[trigger] open_at(r1, j) == open_at(tl, j) by { assert(open_at(r0, j) == open_at(tl, j)); }
    let o = open_at(r1, t0);
    assert(o.sends == sends && o.rel == hold && o.sent is None && o.dep == dep);
    if crate::ports::openraft::coupling::keep::keep_ok(tl) && crate::ports::openraft::coupling::keep::rec_keep_pre(replay(view(tl)), hold, sets, sends, label) {   // [O12-3]
        crate::ports::openraft::coupling::tickets::lemma_view_ok(tl, c);
        lemma_segment(view(tl), opener, sets, sends, label, c);
        assert forall|i: int| 0 <= i < tl.opens.len() implies #[trigger] r1.opens[i] == tl.opens[i] by { assert(r0.opens[i] == tl.opens[i]); }
        crate::ports::openraft::coupling::keep::lemma_keep_recorded(tl, r1, c, hold, opener, sets, sends, label);
    }
    let r = crate::ports::openraft::coupling::gstate::settle_tickets(r1, c, flushed);
    assert(crate::ports::openraft::coupling::kept::outs_stay(tl, r)) by {   // [O13-6] the recording keeps the old tickets, then the settle
        assert forall|i: int| 0 <= i < tl.opens.len() implies #[trigger] r1.opens[i] == tl.opens[i] by { assert(r0.opens[i] == tl.opens[i]); }
        assert(crate::ports::openraft::coupling::keep::front_out(tl, r1));
        crate::ports::openraft::coupling::kept::lemma_outs_front(tl, r1);
    }
    assert forall|v: crate::ports::openraft::type_config::alias::VoteOf, acc: Option<IOId>| #![trigger crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc)]
        crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc) && crate::ports::openraft::coupling::ahead::ahead_ok(tl, c)
        && crate::ports::openraft::coupling::cover::rec_cover_pre(tl, v, dep, hold, sets, label) && crate::ports::openraft::coupling::tickets::dep_le(dep, acc)
        implies crate::ports::openraft::coupling::cover::cover_ok(r, v, acc) by {   // [O12-2]
        crate::ports::openraft::coupling::tickets::lemma_view_ok(tl, c);
        lemma_segment(view(tl), opener, sets, sends, label, c);
        crate::ports::openraft::coupling::cover::lemma_cover_recorded(tl, r1, c, v, acc, dep, hold, opener, sets, sends, label);
        assert(crate::ports::openraft::coupling::cover::cover_ok(r1, v, acc));
    }
    assert forall|v: crate::ports::openraft::type_config::alias::VoteOf| #![trigger crate::ports::openraft::coupling::cover::all_below(tl, v)]
        crate::ports::openraft::coupling::cover::all_below(tl, v) && crate::ports::openraft::coupling::tickets::dep_le(dep, Some(IOId::of_vote_spec(v)))
        implies crate::ports::openraft::coupling::cover::all_below(r, v) by {
        assert(crate::ports::openraft::coupling::cover::front_kept(tl, r1));
        crate::ports::openraft::coupling::cover::lemma_all_below_front(tl, r1, v);
    }
    assert forall|d: Option<IOId>| #![trigger crate::ports::openraft::coupling::cover::flat(tl, d)]
        crate::ports::openraft::coupling::cover::flat(tl, d) && dep == d
        && (!crate::ports::openraft::coupling::ahead::may_raise_term(label) || apply_sets(replay(view(tl)), sets).current_term == replay(view(tl)).current_term)
        implies crate::ports::openraft::coupling::cover::flat(r, d) by {
        crate::ports::openraft::coupling::tickets::lemma_view_ok(tl, c);
        lemma_segment(view(tl), opener, sets, sends, label, c);
        crate::ports::openraft::coupling::cover::lemma_flat_recorded(tl, r1, c, d, opener, sets, sends, label);
    }
    if !(label is RejectVote) || (exists|v: crate::ports::openraft::type_config::alias::VoteOf, acc: Option<IOId>| #![trigger crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc)]
        crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc) && crate::ports::openraft::coupling::ahead::ahead_ok(tl, c) && sets.len() == 0 && hold == Some(IOId::of_vote_spec(v))) {   // [O12-2] coverage
        if label is RejectVote {
            let (v, acc) = choose|v: crate::ports::openraft::type_config::alias::VoteOf, acc: Option<IOId>| #![trigger crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc)]
                crate::ports::openraft::coupling::cover::cover_ok(tl, v, acc) && crate::ports::openraft::coupling::ahead::ahead_ok(tl, c) && sets.len() == 0 && hold == Some(IOId::of_vote_spec(v));
            crate::ports::openraft::coupling::cover::lemma_cover_can_mark(tl, r0, v, acc);
            assert(open_at(r1, t0).early);
        }
        assert forall|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).label is RejectVote && !open_at(r, i).early
            implies exists|j: int| 0 <= j < tl.opens.len() && crate::ports::openraft::coupling::tickets::grp(#[trigger] open_at(tl, j)) == crate::ports::openraft::coupling::tickets::grp(open_at(r, i)) && !open_at(tl, j).early by {
            let j = choose|j: int| 0 <= j < r1.opens.len() && crate::ports::openraft::coupling::tickets::grp(#[trigger] open_at(r1, j)) == crate::ports::openraft::coupling::tickets::grp(#[trigger] open_at(r, i)) && open_at(r1, j).early == open_at(r, i).early;
            assert(j != t0);
            assert(open_at(r1, j) == open_at(tl, j));
        }
    }
    lemma_send_msgs_len(sends);
    assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies raw_recorded(r, sends[k].1)
        || (exists|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).rel == hold && open_at(r, i).sent is None && send_msgs(open_at(r, i).sends).contains(sends[k].1)) by {
        lemma_send_msgs_member(sends, k);
        if crate::ports::openraft::coupling::tickets::releasable(hold, flushed) || crate::ports::openraft::coupling::tickets::releasable(dep, flushed) {
            assert(raw_recorded(r, open_at(r1, t0).sends[k].1));
        } else {
            let i = choose|i: int| 0 <= i < r.opens.len() && #[trigger] open_at(r, i) == open_at(r1, t0);
            assert(send_msgs(open_at(r, i).sends)[k] == sends[k].1);
        }
    }
    assert forall|rl: Option<IOId>, m: LRaftMessage| #[trigger] crate::ports::openraft::coupling::gstate::tl_owed_by(tl, rl, m) implies raw_recorded(r, m) || crate::ports::openraft::coupling::gstate::tl_owed_by(r, rl, m) by {
        let j = choose|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(tl, j)).rel == rl && open_at(tl, j).sent is None && send_msgs(open_at(tl, j).sends).contains(m);
        assert(open_at(r1, j) == open_at(tl, j));
        assert(crate::ports::openraft::coupling::gstate::tl_owed_by(r1, rl, m));
    }
    if hold is None {
        assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies raw_recorded(r, sends[k].1) by {
            lemma_send_msgs_member(sends, k);
            assert(crate::ports::openraft::coupling::tickets::releasable(hold, flushed));
            assert(raw_recorded(r, open_at(r1, t0).sends[k].1));
        }
    }
    r
}

} // verus!

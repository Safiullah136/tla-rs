//! [O10-13] The ticket layer of the openraft port: the node's ghost log is a history with open
//! tickets (`src/protocol/ghost_log_tickets.rs`, the paper's S4), not a sequential log.
//!
//! Every step opens a ticket (`tl_group_open`): it records its opener and its writes when it
//! runs, and its sends when the host sends them: at the step, if the host sends them at the step
//! (a leader's eager sends, a refusal), or at the close, if the host holds them until an io has
//! flushed (`owed`: the follower's reply to an append, which waits for `IOFlushed`). The ticket
//! names the io whose flush releases the step (`dep`) and closes when the host reports that io
//! flushed (`tl_close_first`, driven by `RaftState::ghost_settle` in `gstate.rs`), so that a
//! ticket whose io is already flushed closes at once. The close pulls the owed sends back into
//! the ticket's group (the swap: a `Send` commutes with everything recorded after the group's
//! writes). The specification's order is the opening order; tickets close in that order, so every
//! close is an append to the certified path.
//!
//! Two views of one history. The *raw* history (`raw_state`, `raw_recorded`) is what happened:
//! every write and every send, in the order they happened; the coupling with the code is against
//! it. The *certified* log (`cert`) is the sequential log of the closed tickets: the refinement,
//! the composition and a restart read it. For the step lemmas, which compute logs as values,
//! `view` is the sequential log the discipline would have produced had every open ticket closed
//! at once (its owed sends included); it replays to the raw state (`tl_ok`'s last clause), so a
//! coupling clause stated over `replay(view)` is a clause over the raw history.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, RaftOrP, replay, log_inv, wf as log_wf, routed, fully_closed, init_state};
use crate::protocol::ghost_log_core::is_opener;
use crate::protocol::ghost_log_tickets::{Rec, Book, Ticket, CG, empty_book, pending, cert_groups, certified_from, raw_replay_from, raw_sends, select, range_ids, at, effs,
    lemma_pending_range, lemma_book_empty, lemma_log_refines_empty, lemma_range_ids_members, lemma_effs_push};
use crate::protocol::ghost_log_tickets_bridge::{ticket_ok, cert_log, lemma_cert_log_ok, lemma_cert_log_no_marks, lemma_cert_log_disc, lemma_append_segment_disc, lemma_canonical_append, ticket_segment, ticket_open_group, ticket_add_sends, ticket_close_group,
    set_entries, send_entries, seg_entries, increasing, lemma_swap_ok_of_order, lemma_range_ids_index, lemma_range_ids_increasing, lemma_select_index,
    lemma_send_entries_index, lemma_set_entries_len, lemma_send_entries_len, lemma_increasing_concat,
    seq_disc, canonical, no_marks, opened, non_empty_segments, sets_of, send_pairs_of, lemma_first_segment, lemma_canonical_split,
    lemma_set_entries_props, lemma_send_entries_props, lemma_group_is_concat};
use crate::protocol::ghost_log_tickets::{group_shape_ok, trigger_of};
use crate::protocol::ghost_log_core::{is_close, is_mark, log_inv_from};
use crate::protocol::ghost_log_bind::sends_of;
use crate::protocol::ghost_log_bind::lemma_sends_of_push;
use crate::ports::openraft::coupling::segment::{segment, segment_ok, apply_sets, send_msgs, lemma_segment, lemma_prefix_refl, lemma_prefix_trans};
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::type_config::alias::LogIdOf;

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

/// An open ticket's group.
pub struct Open {
    /// the io whose flush certifies the step (the io the Engine had accepted by the step, or a later
    /// one: the dependencies of the open tickets are monotone); `None`: nothing was pending at the step
    pub dep: Option<IOId>,
    /// the io whose flush releases the step's sends: the host's condition on the reply (`IOFlushed`),
    /// `None` when the host sends at the step
    pub rel: Option<IOId>,
    /// the position of the opener in the history
    pub pos: int,
    pub opener: Entry,
    pub sets: Seq<(LogField, LogValue)>,
    pub sends: Seq<(int, LRaftMessage)>,
    /// where the sends were recorded, once the host released them (`None`: still owed)
    pub sent: Option<int>,
    pub label: ActionLabel,
    /// [O12] the host may send this step's messages while earlier tickets are still open (`ahead.rs`):
    /// the group is then its action from the certified state as well. Set by `tl_mark_early`.
    pub early: bool,
}

/// The ghost log: the history, its ledger, the open tickets in opening order and their groups.
pub struct TLog {
    pub hist: Seq<Rec<RaftOrP>>,
    pub book: Book,
    pub opens: Seq<Ticket>,
    pub open: Map<Ticket, Open>,
}

pub open spec fn empty_tlog() -> TLog {
    TLog { hist: Seq::empty(), book: empty_book(), opens: Seq::empty(), open: Map::empty() }
}

/// The open groups as closed segments after `l`, in opening order.
pub open spec fn fold_opens(l: Seq<Entry>, open: Map<Ticket, Open>, opens: Seq<Ticket>) -> Seq<Entry>
    decreases opens.len(),
{
    if opens.len() == 0 { l } else {
        let o = open[opens.last()];
        segment(fold_opens(l, open, opens.drop_last()), o.opener, o.sets, o.sends, o.label)
    }
}

/// The certified log of the closed tickets.
pub open spec fn cert(tl: TLog) -> Seq<Entry> { cert_log::<RaftOrP>(tl.hist) }

/// The sequential view: the certified log, then every open ticket's group as if closed at once.
pub open spec fn view(tl: TLog) -> Seq<Entry> { fold_opens(cert(tl), tl.open, tl.opens) }

/// The view of the open tickets before the `i`-th: what the `i`-th group's action starts from.
pub open spec fn view_upto(tl: TLog, i: int) -> Seq<Entry> { fold_opens(cert(tl), tl.open, tl.opens.take(i)) }

/// The raw state: every write replayed in the order it happened.
pub open spec fn raw_state(tl: TLog) -> LState { raw_replay_from::<RaftOrP>(init_state(), tl.hist) }

/// The message was sent: a `Send` of it stands in the raw history.
pub open spec fn raw_recorded(tl: TLog, m: LRaftMessage) -> bool { raw_sends::<RaftOrP>(tl.hist).contains(m) }

pub open spec fn open_at(tl: TLog, i: int) -> Open { tl.open[tl.opens[i]] }

/// The tickets open in `r` have in `r`'s table the entries they had in `tl`'s. What a close keeps: the closed
/// ticket's entry leaves the table (its group is in the history, named by its `Close`), the others stay.
pub open spec fn open_kept(tl: TLog, r: TLog) -> bool {
    forall|i: int| 0 <= i < r.opens.len() ==> r.open.dom().contains(#[trigger] r.opens[i]) && r.open[r.opens[i]] == tl.open[r.opens[i]]
}

/// The group's content: what the view and the close read of an open ticket.
pub open spec fn grp(o: Open) -> (Entry, Seq<(LogField, LogValue)>, Seq<(int, LRaftMessage)>, ActionLabel) { (o.opener, o.sets, o.sends, o.label) }

/// The opener and the writes: how many, their positions.
pub open spec fn nwr(o: Open) -> int { 1 + o.sets.len() as int }
pub open spec fn wr_ids(o: Open) -> Seq<int> { range_ids(o.pos, nwr(o)) }

/// The positions of the sends, once recorded.
pub open spec fn send_ids(o: Open) -> Seq<int> {
    match o.sent { Some(p) => range_ids(p, o.sends.len() as int), None => Seq::empty() }
}

/// The positions of the entries recorded for the ticket so far.
pub open spec fn set_ids(o: Open) -> Seq<int> { wr_ids(o) + send_ids(o) }

/// The entries recorded for the ticket so far.
pub open spec fn rec_entries(o: Open) -> Seq<Entry> {
    seq![o.opener] + set_entries::<RaftOrP>(o.sets) + (if o.sent is Some { send_entries::<RaftOrP>(o.sends) } else { Seq::<Entry>::empty() })
}

// ---------------------------------------------------------------
// The io order the dependencies use
// ---------------------------------------------------------------

pub open spec fn io_le(a: IOId, b: IOId) -> bool {
    <IOId as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)
}

/// `None` (no dependency) is below everything.
pub open spec fn dep_le(a: Option<IOId>, b: Option<IOId>) -> bool {
    match a { None => true, Some(x) => match b { None => false, Some(y) => io_le(x, y) } }
}

/// Whether a dependency is covered by the reported flushed io.
pub open spec fn releasable(dep: Option<IOId>, flushed: Option<IOId>) -> bool {
    match dep { None => true, Some(d) => match flushed { None => false, Some(f) => io_le(d, f) } }
}

pub proof fn lemma_io_le_refl(a: IOId)
    ensures io_le(a, a),
{
    crate::ports::openraft::shims::verus_glue::lemma_io_id_order(a, a);
}

/// The vote parts' order is transitive through less-or-equal steps (the type configuration's total order).
proof fn lemma_vote_le_trans(a: IOId, b: IOId, c: IOId)
    requires
        crate::ports::openraft::shims::verus_glue::is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a.io_vote_parts().0, a.io_vote_parts().1, b.io_vote_parts().0, b.io_vote_parts().1)),
        crate::ports::openraft::shims::verus_glue::is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(b.io_vote_parts().0, b.io_vote_parts().1, c.io_vote_parts().0, c.io_vote_parts().1)),
    ensures crate::ports::openraft::shims::verus_glue::is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a.io_vote_parts().0, a.io_vote_parts().1, c.io_vote_parts().0, c.io_vote_parts().1)),
{
    let (va, ca) = a.io_vote_parts();
    let (vb, cb) = b.io_vote_parts();
    let (vc, cc) = c.io_vote_parts();
    crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(vb, cb, vc, cc);
    crate::ports::openraft::shims::verus_glue::lemma_ref_vote_le_trans(va, ca, vb, cb, vc, cc);
}

/// The order on optional log ids is transitive through less-or-equal steps.
proof fn lemma_opt_log_id_le_trans(x: Option<LogIdOf>, y: Option<LogIdOf>, z: Option<LogIdOf>)
    requires
        crate::ports::openraft::shims::verus_glue::is_le(<Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&x, &y)),
        crate::ports::openraft::shims::verus_glue::is_le(<Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&y, &z)),
    ensures crate::ports::openraft::shims::verus_glue::is_le(<Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&x, &z)),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
    if let (Some(p), Some(q)) = (x, y) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(p, q); }
    if let (Some(p), Some(q)) = (y, z) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(p, q); }
    if let (Some(p), Some(q)) = (x, z) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(p, q); }
}

/// The io order is transitive: the vote parts lexicographically, then the log ids.
pub proof fn lemma_io_le_trans(a: IOId, b: IOId, c: IOId)
    requires io_le(a, b), io_le(b, c),
    ensures io_le(a, c),
{
    let (va, ca) = a.io_vote_parts();
    let (vb, cb) = b.io_vote_parts();
    let (vc, cc) = c.io_vote_parts();
    let ab = crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(va, ca, vb, cb);
    let bc = crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vb, cb, vc, cc);
    let ac = crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(va, ca, vc, cc);
    crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(va, ca, vb, cb);
    crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(vb, cb, vc, cc);
    crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(va, ca, vc, cc);
    lemma_vote_le_trans(a, b, c);
    if ab == Some(core::cmp::Ordering::Equal) && bc == Some(core::cmp::Ordering::Equal) {
        assert(va == vb && ca == cb && vb == vc && cb == cc);
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(va, ca);
        lemma_opt_log_id_le_trans(a.last_log_id_spec(), b.last_log_id_spec(), c.last_log_id_spec());
    } else if ab == Some(core::cmp::Ordering::Equal) {
        assert(va == vb && ca == cb);
        assert(bc == Some(core::cmp::Ordering::Less));
        assert(ac == bc);
    } else if bc == Some(core::cmp::Ordering::Equal) {
        assert(vb == vc && cb == cc);
        assert(ab == Some(core::cmp::Ordering::Less));
        assert(ac == ab);
    } else {
        assert(ab == Some(core::cmp::Ordering::Less) && bc == Some(core::cmp::Ordering::Less));
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_gt_trans(vc, cc, vb, cb, va, ca);
        assert(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vc, cc, va, ca) == Some(core::cmp::Ordering::Greater));
        assert(ac == Some(core::cmp::Ordering::Less));
    }
}

pub proof fn lemma_dep_le_trans(a: Option<IOId>, b: Option<IOId>, c: Option<IOId>)
    requires dep_le(a, b), dep_le(b, c),
    ensures dep_le(a, c),
{
    if let (Some(x), Some(y), Some(z)) = (a, b, c) { lemma_io_le_trans(x, y, z); }
}

/// A dependency below a covered one is covered.
pub proof fn lemma_releasable_below(a: Option<IOId>, b: Option<IOId>, flushed: Option<IOId>)
    requires dep_le(a, b), releasable(b, flushed),
    ensures releasable(a, flushed),
{
    if let (Some(x), Some(y), Some(f)) = (a, b, flushed) { lemma_io_le_trans(x, y, f); }
}

// ---------------------------------------------------------------
// The invariant, by clause
// ---------------------------------------------------------------

/// The open tickets, in opening order, are exactly the ledger's open tickets, and have groups.
pub open spec fn opens_ok(tl: TLog) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < tl.opens.len() ==> #[trigger] tl.opens[i] < #[trigger] tl.opens[j]
    &&& forall|t: Ticket| #[trigger] tl.book.open(t) <==> tl.opens.contains(t)
    &&& forall|i: int| 0 <= i < tl.opens.len() ==> tl.open.dom().contains(#[trigger] tl.opens[i])
}

/// The `i`-th open group: an opener, its recorded entries at its positions, its action from the
/// state the groups before it leave.
pub open spec fn group_ok_at(tl: TLog, c: LConstants, i: int) -> bool {
    let o = open_at(tl, i);
    &&& is_opener::<RaftOrP>(o.opener)
    &&& tl.book.ids(tl.opens[i]) == set_ids(o)
    &&& select::<RaftOrP>(tl.hist, set_ids(o)) == rec_entries(o)
    &&& segment_ok(replay(view_upto(tl, i)), c, o.opener, o.sets, o.sends, o.label)
}

pub open spec fn groups_ok(tl: TLog, c: LConstants) -> bool {
    forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] group_ok_at(tl, c, i)
}

/// A later ticket's writes lie above an earlier ticket's writes; a ticket's sends, once recorded,
/// lie above its writes.
pub open spec fn positions_ok(tl: TLog) -> bool {
    &&& forall|i: int, j: int| #![trigger open_at(tl, i), open_at(tl, j)] 0 <= i < j < tl.opens.len() ==> open_at(tl, i).pos + nwr(open_at(tl, i)) <= open_at(tl, j).pos
    &&& forall|i: int| 0 <= i < tl.opens.len() ==> ((#[trigger] open_at(tl, i)).sent matches Some(p) ==> p >= open_at(tl, i).pos + nwr(open_at(tl, i)))
}

/// Every closed ticket is below every open one.
pub open spec fn below_ok(tl: TLog) -> bool {
    forall|k: int, i: int| 0 <= k < cert_groups::<RaftOrP>(tl.hist).len() && 0 <= i < tl.opens.len() ==> (#[trigger] cert_groups::<RaftOrP>(tl.hist)[k]).t < #[trigger] tl.opens[i]
}

/// Every open ticket whose release io the flushed io covers has its sends recorded: what a settle
/// leaves, and what turns "owed on `rel`" + "`rel` flushed" into "raw-recorded".
pub open spec fn released_now(tl: TLog, flushed: Option<IOId>) -> bool {
    forall|i: int| 0 <= i < tl.opens.len() && releasable((#[trigger] open_at(tl, i)).rel, flushed) ==> open_at(tl, i).sent is Some
}

/// Nothing closable is open.
pub open spec fn settled_now(tl: TLog, flushed: Option<IOId>) -> bool {
    forall|i: int| 0 <= i < tl.opens.len() ==> !releasable((#[trigger] open_at(tl, i)).dep, flushed)
}

/// The dependencies are monotone in opening order: a flush report that covers a ticket's io covers
/// every earlier ticket's, so the leading closable prefix is every closable ticket.
pub open spec fn deps_mono(tl: TLog) -> bool {
    forall|i: int, j: int| #![trigger open_at(tl, i), open_at(tl, j)] 0 <= i < j < tl.opens.len() ==> dep_le(open_at(tl, i).dep, open_at(tl, j).dep)
}

/// What the port keeps of its ghost log.
pub open spec fn tl_ok(tl: TLog, c: LConstants) -> bool {
    &&& ticket_ok::<RaftOrP>(init_state(), tl.hist, tl.book, c)
    &&& opens_ok(tl)
    &&& groups_ok(tl, c)
    &&& positions_ok(tl)
    &&& below_ok(tl)
    &&& deps_mono(tl)
    &&& raw_state(tl) == replay(view(tl))
    // the certified log's segments have the writes before the sends (what the builders' values are read back by)
    &&& canonical::<RaftOrP>(cert(tl))
}

// ---------------------------------------------------------------
// Structural lemmas
// ---------------------------------------------------------------

pub proof fn lemma_tl_empty(c: LConstants)
    ensures tl_ok(empty_tlog(), c), view(empty_tlog()) == Seq::<Entry>::empty(), cert(empty_tlog()) == Seq::<Entry>::empty(),
        crate::ports::openraft::coupling::ahead::ahead_ok(empty_tlog(), c),   // [O12]
{
    reveal(canonical);   // [8.7] the empty certified log is canonical
    lemma_book_empty::<RaftOrP>();
    lemma_log_refines_empty::<RaftOrP>(init_state(), c);
    let tl = empty_tlog();
    assert(raw_sends::<RaftOrP>(tl.hist) =~= Seq::<LRaftMessage>::empty()) by {
        assert(effs::<RaftOrP>(tl.hist) =~= Seq::<Entry>::empty());
    }
    assert forall|m: LRaftMessage| !raw_recorded(tl, m) by {}
    crate::ports::openraft::coupling::ahead::lemma_ahead_no_opens(tl, c);
    assert(cert_groups::<RaftOrP>(tl.hist) =~= Seq::<CG<RaftOrP>>::empty());
    assert forall|t: Ticket| #[trigger] tl.book.open(t) <==> tl.opens.contains(t) by {}
}

/// Folding from the front: the first open group's segment, then the rest.
pub proof fn lemma_fold_opens_shift(l: Seq<Entry>, open: Map<Ticket, Open>, opens: Seq<Ticket>)
    requires opens.len() > 0,
    ensures ({
        let o = open[opens[0]];
        fold_opens(l, open, opens) == fold_opens(segment(l, o.opener, o.sets, o.sends, o.label), open, opens.skip(1))
    }),
    decreases opens.len(),
{
    let o = open[opens[0]];
    let l1 = segment(l, o.opener, o.sets, o.sends, o.label);
    let s = opens.skip(1);
    if opens.len() == 1 {
        assert(opens.drop_last() =~= Seq::<Ticket>::empty());
        assert(s =~= Seq::<Ticket>::empty());
        assert(fold_opens(l, open, opens.drop_last()) == l);
        assert(fold_opens(l1, open, s) == l1);
    } else {
        let d = opens.drop_last();
        assert(d[0] == opens[0]);
        lemma_fold_opens_shift(l, open, d);
        assert(fold_opens(l, open, d) == fold_opens(l1, open, d.skip(1)));
        assert(s.len() > 0);
        assert(s.drop_last() =~= d.skip(1));
        assert(s.last() == opens.last());
        let ol = open[opens.last()];
        assert(fold_opens(l, open, opens) == segment(fold_opens(l, open, d), ol.opener, ol.sets, ol.sends, ol.label));
        assert(fold_opens(l1, open, s) == segment(fold_opens(l1, open, s.drop_last()), ol.opener, ol.sets, ol.sends, ol.label));
    }
}

/// The view of a prefix of the open tickets, one more group.
pub proof fn lemma_fold_opens_take(l: Seq<Entry>, open: Map<Ticket, Open>, opens: Seq<Ticket>, i: int)
    requires 0 <= i < opens.len(),
    ensures ({
        let o = open[opens[i]];
        fold_opens(l, open, opens.take(i + 1)) == segment(fold_opens(l, open, opens.take(i)), o.opener, o.sets, o.sends, o.label)
    }),
{
    assert(opens.take(i + 1).drop_last() =~= opens.take(i));
    assert(opens.take(i + 1).last() == opens[i]);
}

/// The fold reads only the groups' content.
pub proof fn lemma_fold_opens_same(l: Seq<Entry>, open1: Map<Ticket, Open>, open2: Map<Ticket, Open>, opens: Seq<Ticket>)
    requires forall|i: int| 0 <= i < opens.len() ==> grp(open1[#[trigger] opens[i]]) == grp(open2[opens[i]]),
    ensures fold_opens(l, open1, opens) == fold_opens(l, open2, opens),
    decreases opens.len(),
{
    if opens.len() > 0 {
        assert forall|i: int| 0 <= i < opens.drop_last().len() implies grp(open1[#[trigger] opens.drop_last()[i]]) == grp(open2[opens.drop_last()[i]]) by { assert(opens.drop_last()[i] == opens[i]); }
        lemma_fold_opens_same(l, open1, open2, opens.drop_last());
        assert(opens.last() == opens[opens.len() - 1]);
    }
}

/// With no open ticket, nothing is pending.
pub proof fn lemma_no_opens_pending(tl: TLog, c: LConstants)
    requires tl_ok(tl, c), tl.opens.len() == 0,
    ensures pending::<RaftOrP>(tl.hist).len() == 0,
{
    let p = pending::<RaftOrP>(tl.hist);
    if p.len() > 0 {
        let i = p[0];
        assert(p.contains(i));
        lemma_pending_range::<RaftOrP>(tl.hist);
        let t = choose|t: Ticket| #![auto] t < tl.book.next && tl.book.ids(t).contains(i);
        assert(tl.book.open(t));
        assert(tl.opens.contains(t));
    }
}

/// The sequential facts of the open prefixes: each open group is a closed segment on a closed,
/// refining, well-formed, routed log.
pub proof fn lemma_fold_ok(tl: TLog, c: LConstants, i: int)
    requires ticket_ok::<RaftOrP>(init_state(), tl.hist, tl.book, c), groups_ok(tl, c), canonical::<RaftOrP>(cert(tl)), 0 <= i <= tl.opens.len(),
    ensures ({
        let l = view_upto(tl, i);
        &&& log_inv(l, c) && log_wf(l) && routed(l) && fully_closed(l)
        &&& seq_disc::<RaftOrP>(l) && canonical::<RaftOrP>(l)
        &&& cert(tl).is_prefix_of(l)
    }),
    decreases i,
{
    lemma_cert_log_ok::<RaftOrP>(init_state(), tl.hist, tl.book, c);
    lemma_cert_log_disc::<RaftOrP>(init_state(), tl.hist, tl.book, c);
    if i == 0 {
        assert(tl.opens.take(0) =~= Seq::<Ticket>::empty());
        assert(view_upto(tl, 0) == cert(tl));
        lemma_prefix_refl(cert(tl));
        assert(seq_disc::<RaftOrP>(cert(tl)));
        assert(canonical::<RaftOrP>(cert(tl)));
    } else {
        lemma_fold_ok(tl, c, i - 1);
        let lp = view_upto(tl, i - 1);
        let o = open_at(tl, i - 1);
        lemma_fold_opens_take(cert(tl), tl.open, tl.opens, i - 1);
        assert(group_ok_at(tl, c, i - 1));
        assert(seq_disc::<RaftOrP>(lp) && canonical::<RaftOrP>(lp));
        lemma_segment(lp, o.opener, o.sets, o.sends, o.label, c);
        let l = segment(lp, o.opener, o.sets, o.sends, o.label);
        assert(seq_disc::<RaftOrP>(l) && canonical::<RaftOrP>(l));
        assert(view_upto(tl, i) == l);
        lemma_prefix_trans(cert(tl), lp, l);
    }
}

pub proof fn lemma_view_ok(tl: TLog, c: LConstants)
    requires tl_ok(tl, c),
    ensures log_inv(view(tl), c), log_wf(view(tl)), routed(view(tl)), fully_closed(view(tl)), cert(tl).is_prefix_of(view(tl)),
        seq_disc::<RaftOrP>(view(tl)), canonical::<RaftOrP>(view(tl)),
{
    lemma_fold_ok(tl, c, tl.opens.len() as int);
    assert(tl.opens.take(tl.opens.len() as int) =~= tl.opens);
}

pub proof fn lemma_send_msgs_len(sends: Seq<(int, LRaftMessage)>)
    ensures send_msgs(sends).len() == sends.len(),
    decreases sends.len(),
{
    if sends.len() > 0 { lemma_send_msgs_len(sends.drop_last()); }
}

/// A message of the sends is among their messages.
pub proof fn lemma_send_msgs_member(sends: Seq<(int, LRaftMessage)>, k: int)
    requires 0 <= k < sends.len(),
    ensures send_msgs(sends).len() == sends.len(), send_msgs(sends)[k] == sends[k].1,
    decreases sends.len(),
{
    lemma_send_msgs_len(sends);
    let d = sends.drop_last();
    lemma_send_msgs_len(d);
    if k < sends.len() - 1 {
        lemma_send_msgs_member(d, k);
        assert(send_msgs(sends) == send_msgs(d).push(sends.last().1));
        assert(send_msgs(sends)[k] == send_msgs(d)[k]);
        assert(d[k] == sends[k]);
    } else {
        assert(send_msgs(sends) == send_msgs(d).push(sends.last().1));
    }
}

/// Consecutive ranges concatenate.
pub proof fn lemma_range_ids_concat(lo: int, n: int, m: int)
    requires n >= 0, m >= 0,
    ensures range_ids(lo, n) + range_ids(lo + n, m) == range_ids(lo, n + m),
    decreases m,
{
    if m == 0 {
        assert(range_ids(lo, n) + range_ids(lo + n, 0) =~= range_ids(lo, n));
    } else {
        lemma_range_ids_concat(lo, n, m - 1);
        assert(range_ids(lo, n) + range_ids(lo + n, m) =~= (range_ids(lo, n) + range_ids(lo + n, m - 1)).push(lo + n + m - 1));
    }
}

/// A `Send` effect at a position of the history is among the raw sends.
pub proof fn lemma_raw_sends_at(h: Seq<Rec<RaftOrP>>, i: int)
    requires 0 <= i < h.len(), h[i] is Eff, at::<RaftOrP>(h, i) is Send,
    ensures raw_sends::<RaftOrP>(h).contains(at::<RaftOrP>(h, i)->Send_1),
    decreases h.len(),
{
    let p = h.drop_last();
    assert(h =~= p.push(h.last()));
    lemma_effs_push::<RaftOrP>(p, h.last());
    let m = at::<RaftOrP>(h, i)->Send_1;
    if i < h.len() - 1 {
        assert(at::<RaftOrP>(p, i) == at::<RaftOrP>(h, i));
        lemma_raw_sends_at(p, i);
        let k = choose|k: int| 0 <= k < raw_sends::<RaftOrP>(p).len() && raw_sends::<RaftOrP>(p)[k] == m;
        match h.last() {
            Rec::Eff(e) => {
                lemma_sends_of_push::<RaftOrP>(effs::<RaftOrP>(p), e);
                assert(raw_sends::<RaftOrP>(h)[k] == m);
            }
            Rec::Close(_, _, _) => { assert(raw_sends::<RaftOrP>(h) == raw_sends::<RaftOrP>(p)); }
        }
    } else {
        let e = at::<RaftOrP>(h, i);
        assert(h.last() == Rec::<RaftOrP>::Eff(e));
        lemma_sends_of_push::<RaftOrP>(effs::<RaftOrP>(p), e);
        assert(raw_sends::<RaftOrP>(h) == raw_sends::<RaftOrP>(p).push(m));
        assert(raw_sends::<RaftOrP>(h)[raw_sends::<RaftOrP>(p).len() as int] == m);
    }
}

/// The certified log stays canonical when a segment is appended to it.
pub proof fn lemma_cert_canonical_append(tl: TLog, c: LConstants, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel)
    requires tl_ok(tl, c), is_opener::<RaftOrP>(opener),
    ensures canonical::<RaftOrP>(segment(cert(tl), opener, sets, sends, label)),
{
    lemma_cert_log_ok::<RaftOrP>(init_state(), tl.hist, tl.book, c);
    lemma_cert_log_no_marks::<RaftOrP>(init_state(), tl.hist, tl.book, c);
    lemma_group_is_concat::<RaftOrP>(cert(tl), opener, sets, sends, label);
    lemma_canonical_append::<RaftOrP>(cert(tl), opener, sets, sends, label);
}

/// The members and indices of the writes' positions.
pub proof fn lemma_wr_ids(o: Open)
    requires o.pos >= 0,
    ensures wr_ids(o).len() == nwr(o), increasing(wr_ids(o)),
        forall|i: int| #[trigger] wr_ids(o).contains(i) <==> o.pos <= i < o.pos + nwr(o),
        forall|k: int| 0 <= k < nwr(o) ==> #[trigger] wr_ids(o)[k] == o.pos + k,
{
    lemma_range_ids_members(o.pos, nwr(o), o.pos);
    lemma_range_ids_increasing(o.pos, nwr(o));
    assert forall|i: int| #[trigger] wr_ids(o).contains(i) <==> o.pos <= i < o.pos + nwr(o) by { lemma_range_ids_members(o.pos, nwr(o), i); }
    assert forall|k: int| 0 <= k < nwr(o) implies #[trigger] wr_ids(o)[k] == o.pos + k by { lemma_range_ids_index(o.pos, nwr(o), k); }
}

/// A write's position is a recorded position.
pub proof fn lemma_wr_in_set(o: Open, x: int)
    requires wr_ids(o).contains(x),
    ensures set_ids(o).contains(x),
{
    let k = choose|k: int| 0 <= k < wr_ids(o).len() && wr_ids(o)[k] == x;
    assert(set_ids(o)[k] == x);
}

/// The recorded positions of a group: the writes, then (if recorded) the sends above them.
pub proof fn lemma_set_ids(o: Open)
    requires o.pos >= 0, o.sent matches Some(p) ==> p >= o.pos + nwr(o),
    ensures
        set_ids(o).len() == nwr(o) + (if o.sent is Some { o.sends.len() as int } else { 0int }),
        increasing(set_ids(o)),
        forall|i: int| #[trigger] set_ids(o).contains(i) ==> i >= o.pos,
        forall|k: int| 0 <= k < nwr(o) ==> #[trigger] set_ids(o)[k] == o.pos + k,
        forall|k: int| nwr(o) <= k < set_ids(o).len() ==> #[trigger] set_ids(o)[k] == o.sent.unwrap() + (k - nwr(o)),
        o.sent is None ==> set_ids(o) == wr_ids(o),
{
    lemma_wr_ids(o);
    match o.sent {
        None => {
            assert(send_ids(o) =~= Seq::<int>::empty());
            assert(set_ids(o) =~= wr_ids(o));
        }
        Some(p) => {
            let n = o.sends.len() as int;
            lemma_range_ids_members(p, n, p);
            lemma_range_ids_increasing(p, n);
            assert forall|i: int, j: int| wr_ids(o).contains(i) && range_ids(p, n).contains(j) implies i < j by { lemma_range_ids_members(p, n, j); }
            lemma_increasing_concat(wr_ids(o), range_ids(p, n));
            assert forall|i: int| #[trigger] set_ids(o).contains(i) implies i >= o.pos by {
                let k = choose|k: int| 0 <= k < set_ids(o).len() && set_ids(o)[k] == i;
                if k < nwr(o) { assert(wr_ids(o)[k] == i); assert(wr_ids(o).contains(i)); }
                else { assert(range_ids(p, n)[k - nwr(o)] == i); lemma_range_ids_index(p, n, k - nwr(o)); }
            }
            assert forall|k: int| nwr(o) <= k < set_ids(o).len() implies #[trigger] set_ids(o)[k] == p + (k - nwr(o)) by { lemma_range_ids_index(p, n, k - nwr(o)); }
        }
    }
}

// ---------------------------------------------------------------
// The clauses across the operations
// ---------------------------------------------------------------

/// `opens_ok` after a ticket is pushed.
proof fn lemma_opens_ok_push(tl: TLog, r: TLog, t: Ticket)
    requires
        opens_ok(tl), r.opens == tl.opens.push(t), r.open.dom().contains(t),
        forall|i: int| 0 <= i < tl.opens.len() ==> r.open.dom().contains(#[trigger] tl.opens[i]),
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] tl.opens[i] < t,
        r.book.open(t),
        forall|u: Ticket| u != t ==> (#[trigger] r.book.open(u) == tl.book.open(u)),
    ensures opens_ok(r),
{
    let n = tl.opens.len() as int;
    assert forall|u: Ticket| #[trigger] r.book.open(u) <==> r.opens.contains(u) by {
        if u == t {
            assert(r.opens[n] == t);
        } else if r.opens.contains(u) {
            let k = choose|k: int| 0 <= k < r.opens.len() && r.opens[k] == u;
            assert(k < n);
            assert(tl.opens[k] == u);
            assert(tl.opens.contains(u));
        } else {
            if tl.opens.contains(u) {
                let k = choose|k: int| 0 <= k < tl.opens.len() && tl.opens[k] == u;
                assert(r.opens[k] == u);
            }
        }
    }
}

/// `opens_ok` after the first ticket is retired.
proof fn lemma_opens_ok_shift(tl: TLog, r: TLog)
    requires
        opens_ok(tl), tl.opens.len() > 0, r.opens == tl.opens.skip(1), open_kept(tl, r),
        !r.book.open(tl.opens[0]),
        forall|u: Ticket| u != tl.opens[0] ==> (#[trigger] r.book.open(u) == tl.book.open(u)),
    ensures opens_ok(r),
{
    let t = tl.opens[0];
    assert forall|u: Ticket| #[trigger] r.book.open(u) <==> r.opens.contains(u) by {
        if r.book.open(u) {
            assert(u != t);
            assert(tl.opens.contains(u));
            let i = choose|i: int| 0 <= i < tl.opens.len() && tl.opens[i] == u;
            assert(i >= 1);
            assert(r.opens[i - 1] == u);
        }
        if r.opens.contains(u) {
            let i = choose|i: int| 0 <= i < r.opens.len() && r.opens[i] == u;
            assert(tl.opens[i + 1] == u);
            assert(tl.opens[0] < tl.opens[i + 1]);
            assert(tl.opens.contains(u));
        }
    }
}

/// `groups_ok` after a ticket is pushed: the old groups read the same, the new one is given.
proof fn lemma_groups_ok_push(tl: TLog, r: TLog, c: LConstants, t: Ticket, o: Open)
    requires
        groups_ok(tl, c), r.opens == tl.opens.push(t), r.open == tl.open.insert(t, o), cert(r) == cert(tl),
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] tl.opens[i] != t,
        forall|i: int| 0 <= i < tl.opens.len() ==> r.book.ids(#[trigger] tl.opens[i]) == tl.book.ids(tl.opens[i])
            && select::<RaftOrP>(r.hist, tl.book.ids(tl.opens[i])) == select::<RaftOrP>(tl.hist, tl.book.ids(tl.opens[i])),
        is_opener::<RaftOrP>(o.opener), r.book.ids(t) == set_ids(o), select::<RaftOrP>(r.hist, set_ids(o)) == rec_entries(o),
        segment_ok(replay(view(tl)), c, o.opener, o.sets, o.sends, o.label),
    ensures groups_ok(r, c),
{
    let n = tl.opens.len() as int;
    assert forall|i: int| 0 <= i <= n implies view_upto(r, i) == view_upto(tl, i) by {
        assert(r.opens.take(i) =~= tl.opens.take(i));
        lemma_fold_opens_same(cert(tl), tl.open, r.open, tl.opens.take(i));
    }
    assert(tl.opens.take(n) =~= tl.opens);
    assert forall|i: int| 0 <= i < r.opens.len() implies #[trigger] group_ok_at(r, c, i) by {
        if i < n {
            assert(group_ok_at(tl, c, i));
            assert(open_at(r, i) == open_at(tl, i));
        } else {
            assert(r.opens[i] == t);
            assert(open_at(r, i) == o);
        }
    }
}

/// `groups_ok` after the first ticket is retired: the certified log took its group.
proof fn lemma_groups_ok_shift(tl: TLog, r: TLog, c: LConstants)
    requires
        groups_ok(tl, c), tl.opens.len() > 0, r.opens == tl.opens.skip(1), open_kept(tl, r),
        forall|i: int, j: int| 0 <= i < j < tl.opens.len() ==> #[trigger] tl.opens[i] < #[trigger] tl.opens[j],
        ({ let o = open_at(tl, 0); cert(r) == segment(cert(tl), o.opener, o.sets, o.sends, o.label) }),
        forall|i: int| 1 <= i < tl.opens.len() ==> r.book.ids(#[trigger] tl.opens[i]) == tl.book.ids(tl.opens[i])
            && select::<RaftOrP>(r.hist, tl.book.ids(tl.opens[i])) == select::<RaftOrP>(tl.hist, tl.book.ids(tl.opens[i])),
    ensures groups_ok(r, c),
{
    let t = tl.opens[0];
    assert forall|i: int| 0 <= i <= r.opens.len() implies view_upto(r, i) == view_upto(tl, i + 1) by {
        lemma_fold_opens_shift(cert(tl), tl.open, tl.opens.take(i + 1));
        assert(tl.opens.take(i + 1)[0] == t);
        assert(tl.opens.take(i + 1).skip(1) =~= r.opens.take(i));
        assert forall|k: int| 0 <= k < r.opens.take(i).len() implies grp(tl.open[#[trigger] r.opens.take(i)[k]]) == grp(r.open[r.opens.take(i)[k]]) by {
            assert(r.opens.take(i)[k] == r.opens[k]);
        }
        lemma_fold_opens_same(cert(r), tl.open, r.open, r.opens.take(i));
    }
    assert forall|i: int| 0 <= i < r.opens.len() implies #[trigger] group_ok_at(r, c, i) by {
        assert(r.opens[i] == tl.opens[i + 1]);
        assert(group_ok_at(tl, c, i + 1));
        assert(open_at(r, i) == open_at(tl, i + 1));
    }
}

/// `groups_ok` after the `i`-th ticket's sends were recorded: its selection grew by them, the rest read the same.
proof fn lemma_groups_ok_release(tl: TLog, r: TLog, c: LConstants, i: int, p: int)
    requires
        groups_ok(tl, c), 0 <= i < tl.opens.len(), r.opens == tl.opens, cert(r) == cert(tl),
        open_at(tl, i).sent is None,
        r.open == tl.open.insert(tl.opens[i], Open { sent: Some(p), ..open_at(tl, i) }),
        forall|j: int| 0 <= j < tl.opens.len() && j != i ==> r.book.ids(#[trigger] tl.opens[j]) == tl.book.ids(tl.opens[j])
            && select::<RaftOrP>(r.hist, tl.book.ids(tl.opens[j])) == select::<RaftOrP>(tl.hist, tl.book.ids(tl.opens[j])),
        r.book.ids(tl.opens[i]) == tl.book.ids(tl.opens[i]) + range_ids(p, open_at(tl, i).sends.len() as int),
        select::<RaftOrP>(r.hist, r.book.ids(tl.opens[i])) == select::<RaftOrP>(tl.hist, tl.book.ids(tl.opens[i])) + send_entries::<RaftOrP>(open_at(tl, i).sends),
        forall|a: int, b: int| 0 <= a < b < tl.opens.len() ==> #[trigger] tl.opens[a] < #[trigger] tl.opens[b],
    ensures groups_ok(r, c),
{
    let t = tl.opens[i];
    let o = open_at(tl, i);
    let o2 = Open { sent: Some(p), ..o };
    assert forall|j: int| 0 <= j < tl.opens.len() implies grp(tl.open[#[trigger] tl.opens[j]]) == grp(r.open[tl.opens[j]]) by {}
    assert forall|j: int| 0 <= j <= tl.opens.len() implies view_upto(r, j) == view_upto(tl, j) by {
        assert forall|k: int| 0 <= k < tl.opens.take(j).len() implies grp(tl.open[#[trigger] tl.opens.take(j)[k]]) == grp(r.open[tl.opens.take(j)[k]]) by { assert(tl.opens.take(j)[k] == tl.opens[k]); }
        lemma_fold_opens_same(cert(tl), tl.open, r.open, tl.opens.take(j));
    }
    assert forall|j: int| 0 <= j < r.opens.len() implies #[trigger] group_ok_at(r, c, j) by {
        assert(group_ok_at(tl, c, j));
        if j != i {
            assert(tl.opens[j] != t);
            assert(open_at(r, j) == open_at(tl, j));
        } else {
            assert(open_at(r, i) == o2);
            assert(send_ids(o) =~= Seq::<int>::empty());
            assert(set_ids(o) =~= wr_ids(o));
            assert(set_ids(o2) == wr_ids(o) + range_ids(p, o.sends.len() as int));
            assert(rec_entries(o) =~= seq![o.opener] + set_entries::<RaftOrP>(o.sets));
            assert(rec_entries(o2) =~= rec_entries(o) + send_entries::<RaftOrP>(o.sends));
        }
    }
}

/// `positions_ok` after a ticket is pushed whose position is past every recorded entry.
proof fn lemma_positions_ok_push(tl: TLog, r: TLog, t: Ticket, o: Open)
    requires
        positions_ok(tl), r.opens == tl.opens.push(t), r.open == tl.open.insert(t, o), o.sent is None,
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] tl.opens[i] != t,
        forall|i: int| 0 <= i < tl.opens.len() ==> (#[trigger] open_at(tl, i)).pos + nwr(open_at(tl, i)) <= o.pos,
    ensures positions_ok(r),
{
    let n = tl.opens.len() as int;
    assert forall|i: int, j: int| #![trigger open_at(r, i), open_at(r, j)] 0 <= i < j < r.opens.len() implies open_at(r, i).pos + nwr(open_at(r, i)) <= open_at(r, j).pos by {
        assert(open_at(r, i) == open_at(tl, i));
        if j < n { assert(open_at(r, j) == open_at(tl, j)); } else { assert(open_at(r, j) == o); }
    }
    assert forall|i: int| 0 <= i < r.opens.len() implies ((#[trigger] open_at(r, i)).sent matches Some(p) ==> p >= open_at(r, i).pos + nwr(open_at(r, i))) by {
        if i < n { assert(open_at(r, i) == open_at(tl, i)); } else { assert(open_at(r, i) == o); }
    }
}

proof fn lemma_positions_ok_shift(tl: TLog, r: TLog)
    requires positions_ok(tl), tl.opens.len() > 0, r.opens == tl.opens.skip(1), open_kept(tl, r),
    ensures positions_ok(r),
{
    assert forall|i: int, j: int| #![trigger open_at(r, i), open_at(r, j)] 0 <= i < j < r.opens.len() implies open_at(r, i).pos + nwr(open_at(r, i)) <= open_at(r, j).pos by {
        assert(open_at(r, i) == open_at(tl, i + 1));
        assert(open_at(r, j) == open_at(tl, j + 1));
    }
    assert forall|i: int| 0 <= i < r.opens.len() implies ((#[trigger] open_at(r, i)).sent matches Some(p) ==> p >= open_at(r, i).pos + nwr(open_at(r, i))) by {
        assert(open_at(r, i) == open_at(tl, i + 1));
    }
}

proof fn lemma_deps_mono_shift(tl: TLog, r: TLog)
    requires deps_mono(tl), tl.opens.len() > 0, r.opens == tl.opens.skip(1), open_kept(tl, r),
    ensures deps_mono(r),
{
    assert forall|i: int, j: int| #![trigger open_at(r, i), open_at(r, j)] 0 <= i < j < r.opens.len() implies dep_le(open_at(r, i).dep, open_at(r, j).dep) by {
        assert(open_at(r, i) == open_at(tl, i + 1));
        assert(open_at(r, j) == open_at(tl, j + 1));
    }
}

// ---------------------------------------------------------------
// The operations
// ---------------------------------------------------------------

/// A step certified at once: no ticket is open, so the group is opened, recorded and closed in one
/// move; its sends are recorded now.
pub proof fn tl_group_now(tl: TLog, c: LConstants, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel) -> (r: TLog)
    requires tl_ok(tl, c), tl.opens.len() == 0, segment_ok(replay(view(tl)), c, opener, sets, sends, label),
    ensures
        tl_ok(r, c), r.opens == tl.opens, r.open == tl.open, r.book.next == tl.book.next + 1,
        view(r) == segment(view(tl), opener, sets, sends, label),
        cert(r) == segment(cert(tl), opener, sets, sends, label),
        raw_state(r) == apply_sets(raw_state(tl), sets),
        raw_sends::<RaftOrP>(r.hist) == raw_sends::<RaftOrP>(tl.hist) + send_msgs(sends),
        forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> raw_recorded(r, sends[k].1),
        forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m),
        forall|k: int| 0 <= k < tl.hist.len() ==> #[trigger] r.hist[k] == tl.hist[k],
        tl.hist.len() <= r.hist.len(),
{
    lemma_no_opens_pending(tl, c);
    assert(view(tl) == cert(tl));
    lemma_view_ok(tl, c);
    let (h2, b2) = ticket_segment::<RaftOrP>(init_state(), tl.hist, tl.book, opener, sets, sends, label, c);
    let r = TLog { hist: h2, book: b2, ..tl };
    assert(view(r) == cert(r));
    lemma_segment(cert(tl), opener, sets, sends, label, c);
    lemma_cert_canonical_append(tl, c, opener, sets, sends, label);
    // the ledger's open tickets: none
    assert forall|t: Ticket| #[trigger] r.book.open(t) <==> r.opens.contains(t) by {
        if r.book.open(t) { assert(t != tl.book.next); assert(tl.book.open(t)); }
    }
    assert(opens_ok(r));
    assert(groups_ok(r, c));
    assert(positions_ok(r));
    assert(below_ok(r));
    assert(deps_mono(r));
    // the raw sends
    lemma_send_msgs_len(sends);
    assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies raw_recorded(r, sends[k].1) by {
        lemma_send_msgs_member(sends, k);
        assert(raw_sends::<RaftOrP>(r.hist)[raw_sends::<RaftOrP>(tl.hist).len() + k] == sends[k].1);
    }
    assert forall|m: LRaftMessage| raw_recorded(tl, m) implies raw_recorded(r, m) by {
        let k = choose|k: int| 0 <= k < raw_sends::<RaftOrP>(tl.hist).len() && raw_sends::<RaftOrP>(tl.hist)[k] == m;
        assert(raw_sends::<RaftOrP>(r.hist)[k] == m);
    }
    r
}

/// A step that opens a ticket: its opener and writes recorded, its label kept for the close, its
/// sends owed until the host releases them (`tl_release`). The view grows by the group as if closed.
pub proof fn tl_group_open(tl: TLog, c: LConstants, dep: Option<IOId>, rel: Option<IOId>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel) -> (r: TLog)
    requires
        tl_ok(tl, c), segment_ok(replay(view(tl)), c, opener, sets, sends, label),
        tl.opens.len() > 0 ==> dep_le(open_at(tl, tl.opens.len() - 1).dep, dep),
    ensures ({
        let t = tl.book.next;
        let o = Open { dep, rel, pos: tl.hist.len() as int, opener, sets, sends, sent: None, label, early: false };
        &&& tl_ok(r, c)
        &&& r.opens == tl.opens.push(t) && r.open == tl.open.insert(t, o) && r.book.next == t + 1
        &&& forall|i: int| 0 <= i < tl.opens.len() ==> open_at(r, i) == #[trigger] open_at(tl, i)
        &&& open_at(r, tl.opens.len() as int) == o
        &&& view(r) == segment(view(tl), opener, sets, sends, label)
        &&& cert(r) == cert(tl)
        &&& raw_state(r) == apply_sets(raw_state(tl), sets)
        &&& raw_sends::<RaftOrP>(r.hist) == raw_sends::<RaftOrP>(tl.hist)
        &&& forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m)
        &&& forall|k: int| 0 <= k < tl.hist.len() ==> #[trigger] r.hist[k] == tl.hist[k]
        &&& tl.hist.len() <= r.hist.len()
    }),
{
    let t = tl.book.next;
    let n = tl.opens.len() as int;
    let o = Open { dep, rel, pos: tl.hist.len() as int, opener, sets, sends, sent: None, label, early: false };
    let (h2, b2) = ticket_open_group::<RaftOrP>(init_state(), tl.hist, tl.book, opener, sets, c);
    let r = TLog { hist: h2, book: b2, opens: tl.opens.push(t), open: tl.open.insert(t, o) };
    // the new ticket's selection: the writes
    assert(send_ids(o) =~= Seq::<int>::empty());
    assert(set_ids(o) =~= wr_ids(o));
    assert(b2.ids(t) == set_ids(o));
    assert(rec_entries(o) =~= seq![opener] + set_entries::<RaftOrP>(sets));
    assert(select::<RaftOrP>(h2, set_ids(o)) == rec_entries(o));
    assert(b2.next == t + 1);
    assert(b2.open(t));
    // the old tickets
    assert forall|i: int| 0 <= i < tl.opens.len() implies #[trigger] tl.opens[i] < t by {
        assert(tl.opens.contains(tl.opens[i]));
        assert(tl.book.open(tl.opens[i]));
    }
    assert forall|u: Ticket| u != t implies (#[trigger] r.book.open(u) == tl.book.open(u)) by {}
    lemma_opens_ok_push(tl, r, t);
    lemma_groups_ok_push(tl, r, c, t, o);
    assert forall|i: int| 0 <= i < tl.opens.len() implies (#[trigger] open_at(tl, i)).pos + nwr(open_at(tl, i)) <= o.pos by {
        let oi = open_at(tl, i);
        assert(group_ok_at(tl, c, i));
        assert(tl.book.ids(tl.opens[i]) == set_ids(oi));
        lemma_range_ids_members(oi.pos, nwr(oi), oi.pos + nwr(oi) - 1);
        assert(wr_ids(oi).contains(oi.pos + nwr(oi) - 1));
        lemma_wr_in_set(oi, oi.pos + nwr(oi) - 1);
        assert(tl.book.ids(tl.opens[i]).contains(oi.pos + nwr(oi) - 1));
    }
    lemma_positions_ok_push(tl, r, t, o);
    assert forall|k: int, i: int| 0 <= k < cert_groups::<RaftOrP>(r.hist).len() && 0 <= i < r.opens.len() implies (#[trigger] cert_groups::<RaftOrP>(r.hist)[k]).t < #[trigger] r.opens[i] by {
        if i == n {
            let u = cert_groups::<RaftOrP>(tl.hist)[k].t;
            assert(crate::protocol::ghost_log_tickets::has_ticket::<RaftOrP>(cert_groups::<RaftOrP>(tl.hist), u));
            assert(tl.book.closed.contains(u));
            assert(tl.book.groups.dom().contains(u));
        } else { assert(r.opens[i] == tl.opens[i]); }
    }
    // the dependencies stay monotone
    assert forall|i: int, j: int| #![trigger open_at(r, i), open_at(r, j)] 0 <= i < j < r.opens.len() implies dep_le(open_at(r, i).dep, open_at(r, j).dep) by {
        if j < n { assert(open_at(r, i) == open_at(tl, i)); assert(open_at(r, j) == open_at(tl, j)); }
        else {
            assert(open_at(r, i) == open_at(tl, i));
            assert(open_at(r, j) == o);
            if i < n - 1 { assert(dep_le(open_at(tl, i).dep, open_at(tl, n - 1).dep)); lemma_dep_le_trans(open_at(tl, i).dep, open_at(tl, n - 1).dep, dep); }
        }
    }
    // the view and the raw state
    assert(r.opens.drop_last() =~= tl.opens);
    lemma_fold_opens_same(cert(tl), tl.open, r.open, tl.opens);
    assert(view(r) == segment(view(tl), opener, sets, sends, label));
    lemma_view_ok(tl, c);
    lemma_segment(view(tl), opener, sets, sends, label, c);
    assert forall|i: int| 0 <= i < tl.opens.len() implies open_at(r, i) == #[trigger] open_at(tl, i) by {}
    assert forall|m: LRaftMessage| raw_recorded(tl, m) implies raw_recorded(r, m) by {
        let k = choose|k: int| 0 <= k < raw_sends::<RaftOrP>(tl.hist).len() && raw_sends::<RaftOrP>(tl.hist)[k] == m;
        assert(raw_sends::<RaftOrP>(r.hist)[k] == m);
    }
    r
}

/// The host released the `i`-th open ticket's sends: record them now, above everything recorded so
/// far. Nothing certified changes; the view does not change (it had them already); the raw sends grow.
pub proof fn tl_release(tl: TLog, c: LConstants, i: int) -> (r: TLog)
    requires tl_ok(tl, c), 0 <= i < tl.opens.len(), open_at(tl, i).sent is None,
    ensures ({
        let o = open_at(tl, i);
        &&& tl_ok(r, c)
        &&& r.opens == tl.opens && r.book.next == tl.book.next
        &&& r.open == tl.open.insert(tl.opens[i], Open { sent: Some(tl.hist.len() as int), ..o })
        &&& forall|j: int| 0 <= j < tl.opens.len() && j != i ==> open_at(r, j) == #[trigger] open_at(tl, j)
        &&& open_at(r, i) == Open { sent: Some(tl.hist.len() as int), ..o }
        &&& view(r) == view(tl) && cert(r) == cert(tl)
        &&& raw_state(r) == raw_state(tl)
        &&& raw_sends::<RaftOrP>(r.hist) == raw_sends::<RaftOrP>(tl.hist) + send_msgs(o.sends)
        &&& forall|k: int| #![trigger o.sends[k]] 0 <= k < o.sends.len() ==> raw_recorded(r, o.sends[k].1)
        &&& forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m)
        &&& forall|k: int| 0 <= k < tl.hist.len() ==> #[trigger] r.hist[k] == tl.hist[k]
        &&& tl.hist.len() <= r.hist.len()
    }),
{
    let t = tl.opens[i];
    let o = open_at(tl, i);
    let p = tl.hist.len() as int;
    let o2 = Open { sent: Some(p), ..o };
    assert(tl.opens.contains(t));
    assert(tl.book.open(t));
    assert(group_ok_at(tl, c, i));
    let (h2, b2) = ticket_add_sends::<RaftOrP>(init_state(), tl.hist, tl.book, t, o.sends, c);
    let r = TLog { hist: h2, book: b2, opens: tl.opens, open: tl.open.insert(t, o2) };
    assert forall|j: int| 0 <= j < tl.opens.len() && j != i implies open_at(r, j) == #[trigger] open_at(tl, j) by { assert(tl.opens[j] != t); }
    assert(open_at(r, i) == o2);
    // the ledger's open tickets
    assert forall|u: Ticket| #[trigger] r.book.open(u) <==> r.opens.contains(u) by {
        assert(r.book.next == tl.book.next && r.book.closed == tl.book.closed);
        assert(r.book.open(u) == tl.book.open(u));
    }
    assert(opens_ok(r));
    // the groups
    assert forall|j: int| 0 <= j < tl.opens.len() && j != i implies r.book.ids(#[trigger] tl.opens[j]) == tl.book.ids(tl.opens[j])
        && select::<RaftOrP>(r.hist, tl.book.ids(tl.opens[j])) == select::<RaftOrP>(tl.hist, tl.book.ids(tl.opens[j])) by {
        assert(tl.opens.contains(tl.opens[j]));
        assert(tl.book.open(tl.opens[j]));
        assert(tl.opens[j] != t);
    }
    lemma_groups_ok_release(tl, r, c, i, p);
    // the positions: the sends lie above the writes
    assert forall|j: int| 0 <= j < r.opens.len() implies ((#[trigger] open_at(r, j)).sent matches Some(q) ==> q >= open_at(r, j).pos + nwr(open_at(r, j))) by {
        if j == i {
            lemma_range_ids_members(o.pos, nwr(o), o.pos + nwr(o) - 1);
            assert(wr_ids(o).contains(o.pos + nwr(o) - 1));
            lemma_wr_in_set(o, o.pos + nwr(o) - 1);
            assert(tl.book.ids(t).contains(o.pos + nwr(o) - 1));
        } else { assert(open_at(r, j) == open_at(tl, j)); }
    }
    assert forall|a: int, b: int| #![trigger open_at(r, a), open_at(r, b)] 0 <= a < b < r.opens.len() implies open_at(r, a).pos + nwr(open_at(r, a)) <= open_at(r, b).pos by {
        assert(open_at(r, a).pos == open_at(tl, a).pos && open_at(r, a).sets == open_at(tl, a).sets && open_at(r, b).pos == open_at(tl, b).pos);
    }
    assert(positions_ok(r));
    assert forall|a: int, b: int| #![trigger open_at(r, a), open_at(r, b)] 0 <= a < b < r.opens.len() implies dep_le(open_at(r, a).dep, open_at(r, b).dep) by {
        assert(open_at(r, a).dep == open_at(tl, a).dep && open_at(r, b).dep == open_at(tl, b).dep);
    }
    assert(deps_mono(r));
    assert(below_ok(r));
    // the view is unchanged: the groups' content is
    assert forall|j: int| 0 <= j < tl.opens.len() implies grp(tl.open[#[trigger] tl.opens[j]]) == grp(r.open[tl.opens[j]]) by {}
    lemma_fold_opens_same(cert(tl), tl.open, r.open, tl.opens);
    assert(view(r) == view(tl));
    // the raw sends
    lemma_send_msgs_len(o.sends);
    assert forall|k: int| #![trigger o.sends[k]] 0 <= k < o.sends.len() implies raw_recorded(r, o.sends[k].1) by {
        lemma_send_msgs_member(o.sends, k);
        assert(raw_sends::<RaftOrP>(r.hist)[raw_sends::<RaftOrP>(tl.hist).len() + k] == o.sends[k].1);
    }
    assert forall|m: LRaftMessage| raw_recorded(tl, m) implies raw_recorded(r, m) by {
        let k = choose|k: int| 0 <= k < raw_sends::<RaftOrP>(tl.hist).len() && raw_sends::<RaftOrP>(tl.hist)[k] == m;
        assert(raw_sends::<RaftOrP>(r.hist)[k] == m);
    }
    r
}

/// The first open ticket's recorded positions, with its sends in the history: the segment, increasing,
/// the entries past the writes sends.
proof fn lemma_first_selection(tl: TLog, c: LConstants, h2: Seq<Rec<RaftOrP>>, b2: Book, sp: int)
    requires
        tl_ok(tl, c), tl.opens.len() > 0,
        ({ let o = open_at(tl, 0); let t = tl.opens[0];
            &&& sp >= o.pos + nwr(o)
            &&& b2.ids(t) == wr_ids(o) + range_ids(sp, o.sends.len() as int)
            &&& select::<RaftOrP>(h2, b2.ids(t)) == seg_entries::<RaftOrP>(o.opener, o.sets, o.sends)
        }),
    ensures ({ let o = open_at(tl, 0); let t = tl.opens[0];
        &&& b2.ids(t).len() == nwr(o) + o.sends.len()
        &&& increasing(b2.ids(t))
        &&& forall|k: int| nwr(o) <= k < b2.ids(t).len() ==> at::<RaftOrP>(h2, #[trigger] b2.ids(t)[k]) is Send
        &&& forall|k: int| 0 <= k < nwr(o) ==> #[trigger] b2.ids(t)[k] == o.pos + k
    }),
{
    let o = open_at(tl, 0);
    let t = tl.opens[0];
    let n = nwr(o);
    assert(group_ok_at(tl, c, 0));
    assert(tl.opens.contains(t));
    assert(tl.book.open(t));
    assert(o.pos >= 0) by {
        lemma_range_ids_members(o.pos, n, o.pos);
        assert(wr_ids(o).contains(o.pos));
        lemma_wr_in_set(o, o.pos);
        assert(tl.book.ids(t).contains(o.pos));
    }
    let o2 = Open { sent: Some(sp), ..o };
    lemma_set_ids(o2);
    assert(set_ids(o2) == b2.ids(t));
    lemma_set_entries_len::<RaftOrP>(o.sets);
    lemma_send_entries_len::<RaftOrP>(o.sends);
    assert forall|k: int| n <= k < b2.ids(t).len() implies at::<RaftOrP>(h2, #[trigger] b2.ids(t)[k]) is Send by {
        lemma_select_index::<RaftOrP>(h2, b2.ids(t), k);
        let es = seg_entries::<RaftOrP>(o.opener, o.sets, o.sends);
        assert(es[k] == send_entries::<RaftOrP>(o.sends)[k - n]);
        lemma_send_entries_index::<RaftOrP>(o.sends, k - n);
    }
}

/// Close the earliest open ticket: its sends, recorded by the host's release or recorded now, are
/// pulled back into its group (the swap), which is certified at the ticket's place. The view does
/// not change; the certified log grows by the group.
pub proof fn tl_close_first(tl: TLog, c: LConstants) -> (r: TLog)
    requires tl_ok(tl, c), tl.opens.len() > 0,
    ensures ({
        let o = open_at(tl, 0);
        &&& tl_ok(r, c)
        &&& r.opens == tl.opens.skip(1) && r.open == tl.open.remove(tl.opens[0]) && open_kept(tl, r) && r.book.next == tl.book.next
        &&& forall|i: int| 0 <= i < r.opens.len() ==> open_at(r, i) == #[trigger] open_at(tl, i + 1)
        &&& view(r) == view(tl)
        &&& cert(r) == segment(cert(tl), o.opener, o.sets, o.sends, o.label)
        &&& raw_state(r) == raw_state(tl)
        &&& raw_sends::<RaftOrP>(r.hist) == (if o.sent is None { raw_sends::<RaftOrP>(tl.hist) + send_msgs(o.sends) } else { raw_sends::<RaftOrP>(tl.hist) })
        &&& forall|k: int| #![trigger o.sends[k]] 0 <= k < o.sends.len() ==> raw_recorded(r, o.sends[k].1)
        &&& forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m)
        &&& forall|k: int| 0 <= k < tl.hist.len() ==> #[trigger] r.hist[k] == tl.hist[k]
        &&& tl.hist.len() <= r.hist.len()
    }),
{
    let t = tl.opens[0];
    let o = open_at(tl, 0);
    let n = nwr(o);
    assert(tl.opens.contains(t));
    assert(tl.book.open(t));
    assert(group_ok_at(tl, c, 0));
    assert(o.pos >= 0) by {
        lemma_range_ids_members(o.pos, n, o.pos);
        assert(wr_ids(o).contains(o.pos));
        lemma_wr_in_set(o, o.pos);
        assert(tl.book.ids(t).contains(o.pos));
    }
    // the sends: recorded now if still owed
    let (h2, b2, sp) = if o.sent is None {
        let (h2, b2) = ticket_add_sends::<RaftOrP>(init_state(), tl.hist, tl.book, t, o.sends, c);
        (h2, b2, tl.hist.len() as int)
    } else { (tl.hist, tl.book, o.sent.unwrap()) };
    lemma_set_entries_len::<RaftOrP>(o.sets);
    lemma_send_entries_len::<RaftOrP>(o.sends);
    if o.sent is None {
        assert(send_ids(o) =~= Seq::<int>::empty());
        assert(set_ids(o) =~= wr_ids(o));
        assert(b2.ids(t) == wr_ids(o) + range_ids(sp, o.sends.len() as int));
        assert(rec_entries(o) =~= seq![o.opener] + set_entries::<RaftOrP>(o.sets));
        assert(select::<RaftOrP>(h2, b2.ids(t)) =~= seg_entries::<RaftOrP>(o.opener, o.sets, o.sends));
        lemma_range_ids_members(o.pos, n, o.pos + n - 1);
        assert(wr_ids(o).contains(o.pos + n - 1));
        lemma_wr_in_set(o, o.pos + n - 1);
        assert(tl.book.ids(t).contains(o.pos + n - 1));
        assert(sp >= o.pos + n);
    } else {
        assert(b2.ids(t) == wr_ids(o) + range_ids(sp, o.sends.len() as int));
        assert(rec_entries(o) =~= seg_entries::<RaftOrP>(o.opener, o.sets, o.sends));
    }
    lemma_first_selection(tl, c, h2, b2, sp);
    assert(b2.open(t));
    assert(b2.next == tl.book.next);
    assert forall|k: int| 0 <= k < tl.hist.len() implies #[trigger] h2[k] == tl.hist[k] by {}
    // the other tickets' selections are unchanged
    assert forall|i: int| 1 <= i < tl.opens.len() implies b2.ids(#[trigger] tl.opens[i]) == tl.book.ids(tl.opens[i])
        && select::<RaftOrP>(h2, tl.book.ids(tl.opens[i])) == select::<RaftOrP>(tl.hist, tl.book.ids(tl.opens[i])) by {
        assert(tl.opens[0] < tl.opens[i]);
        assert(tl.opens.contains(tl.opens[i]));
        assert(tl.book.open(tl.opens[i]));
    }
    // the swap rule: the writes of `t` lie below every other open ticket's positions, the rest are sends
    assert forall|u: Ticket, k: int, j: int| #![trigger b2.ids(u).contains(j), b2.ids(t)[k]]
        b2.open(u) && u != t && b2.ids(u).contains(j) && 0 <= k < n implies b2.ids(t)[k] < j by {
        assert(tl.book.open(u));
        assert(tl.opens.contains(u));
        let i = choose|i: int| 0 <= i < tl.opens.len() && tl.opens[i] == u;
        assert(i != 0);
        let ou = open_at(tl, i);
        assert(group_ok_at(tl, c, i));
        assert(b2.ids(u) == set_ids(ou));
        assert(ou.pos >= o.pos + n);
        lemma_set_ids(ou);
        assert(j >= ou.pos);
    }
    lemma_swap_ok_of_order::<RaftOrP>(h2, b2, t, n);
    // the group holds from the certified state
    lemma_cert_log_ok::<RaftOrP>(init_state(), tl.hist, tl.book, c);
    assert(tl.opens.take(0) =~= Seq::<Ticket>::empty());
    assert(certified_from::<RaftOrP>(init_state(), h2) == replay(cert(tl))) by {
        assert(cert_groups::<RaftOrP>(h2) == cert_groups::<RaftOrP>(tl.hist));
    }
    assert forall|k: int| 0 <= k < cert_groups::<RaftOrP>(h2).len() implies (#[trigger] cert_groups::<RaftOrP>(h2)[k]).t < t by {
        assert(cert_groups::<RaftOrP>(tl.hist)[k].t < tl.opens[0]);
    }
    let (h3, b3) = ticket_close_group::<RaftOrP>(init_state(), h2, b2, t, o.opener, o.sets, o.sends, o.label, c);
    let r = TLog { hist: h3, book: b3, opens: tl.opens.skip(1), open: tl.open.remove(t) }; // a closed ticket leaves the table: its group is in the history (the Close names it)
    assert(cert(r) == segment(cert(tl), o.opener, o.sets, o.sends, o.label));
    // the clauses
    assert forall|u: Ticket| u != t implies (#[trigger] r.book.open(u) == tl.book.open(u)) by {}
    // the remaining tickets keep their entries: none of them is the retired one
    assert(open_kept(tl, r)) by {
        assert forall|i: int| 0 <= i < r.opens.len() implies r.open.dom().contains(#[trigger] r.opens[i]) && r.open[r.opens[i]] == tl.open[r.opens[i]] by {
            assert(r.opens[i] == tl.opens[i + 1]);
            assert(tl.opens[0] < tl.opens[i + 1]);
            assert(tl.open.dom().contains(tl.opens[i + 1]));
        }
    }
    lemma_opens_ok_shift(tl, r);
    assert forall|i: int| 1 <= i < tl.opens.len() implies r.book.ids(#[trigger] tl.opens[i]) == tl.book.ids(tl.opens[i])
        && select::<RaftOrP>(r.hist, tl.book.ids(tl.opens[i])) == select::<RaftOrP>(tl.hist, tl.book.ids(tl.opens[i])) by {
        assert(tl.opens[0] < tl.opens[i]);
        assert(tl.opens.contains(tl.opens[i]));
        assert(tl.book.open(tl.opens[i]));
        assert(tl.opens[i] < b2.next);
        assert(b2.ids(tl.opens[i]) == tl.book.ids(tl.opens[i]));
        assert(select::<RaftOrP>(h3, b2.ids(tl.opens[i])) == select::<RaftOrP>(h2, b2.ids(tl.opens[i])));
    }
    lemma_groups_ok_shift(tl, r, c);
    lemma_positions_ok_shift(tl, r);
    lemma_deps_mono_shift(tl, r);
    assert forall|k: int, i: int| 0 <= k < cert_groups::<RaftOrP>(r.hist).len() && 0 <= i < r.opens.len() implies (#[trigger] cert_groups::<RaftOrP>(r.hist)[k]).t < #[trigger] r.opens[i] by {
        let gs = cert_groups::<RaftOrP>(h2);
        assert(cert_groups::<RaftOrP>(r.hist) == gs.push(CG { t, label: o.label, group: seg_entries::<RaftOrP>(o.opener, o.sets, o.sends) }));
        assert(r.opens[i] == tl.opens[i + 1]);
        if k < gs.len() { assert(gs[k].t < tl.opens[i + 1]); } else { assert(tl.opens[0] < tl.opens[i + 1]); }
    }
    assert forall|i: int| 0 <= i < r.opens.len() implies open_at(r, i) == #[trigger] open_at(tl, i + 1) by {}
    // the view is unchanged
    lemma_fold_opens_shift(cert(tl), tl.open, tl.opens);
    lemma_fold_opens_same(cert(r), tl.open, r.open, r.opens);
    assert(view(r) == view(tl));
    lemma_cert_canonical_append(tl, c, o.opener, o.sets, o.sends, o.label);
    assert(tl_ok(r, c));
    // the raw sends
    lemma_send_msgs_len(o.sends);
    assert forall|k: int| #![trigger o.sends[k]] 0 <= k < o.sends.len() implies raw_recorded(r, o.sends[k].1) by {
        lemma_send_msgs_member(o.sends, k);
        if o.sent is None {
            assert(raw_sends::<RaftOrP>(r.hist)[raw_sends::<RaftOrP>(tl.hist).len() + k] == o.sends[k].1);
        } else {
            lemma_sent_recorded(tl, c, 0, k);
        }
    }
    assert forall|m: LRaftMessage| raw_recorded(tl, m) implies raw_recorded(r, m) by {
        let k = choose|k: int| 0 <= k < raw_sends::<RaftOrP>(tl.hist).len() && raw_sends::<RaftOrP>(tl.hist)[k] == m;
        assert(raw_sends::<RaftOrP>(r.hist)[k] == m);
    }
    assert forall|k: int| 0 <= k < tl.hist.len() implies #[trigger] r.hist[k] == tl.hist[k] by { assert(h3[k] == h2[k]); }
    r
}

/// A send an open ticket recorded (the host released it) is in the raw history.
pub proof fn lemma_sent_recorded(tl: TLog, c: LConstants, i: int, k: int)
    requires tl_ok(tl, c), 0 <= i < tl.opens.len(), open_at(tl, i).sent is Some, 0 <= k < open_at(tl, i).sends.len(),
    ensures raw_recorded(tl, open_at(tl, i).sends[k].1),
{
    let o = open_at(tl, i);
    let t = tl.opens[i];
    let n = nwr(o);
    assert(group_ok_at(tl, c, i));
    assert(tl.opens.contains(t));
    assert(tl.book.open(t));
    assert(o.pos >= 0) by {
        lemma_range_ids_members(o.pos, n, o.pos);
        assert(wr_ids(o).contains(o.pos));
        lemma_wr_in_set(o, o.pos);
        assert(tl.book.ids(t).contains(o.pos));
    }
    lemma_set_ids(o);
    lemma_set_entries_len::<RaftOrP>(o.sets);
    lemma_send_entries_len::<RaftOrP>(o.sends);
    let j = o.sent.unwrap() + k;
    assert(set_ids(o)[n + k] == j);
    assert(set_ids(o).contains(j));
    assert(tl.book.ids(t).contains(j));
    lemma_select_index::<RaftOrP>(tl.hist, set_ids(o), n + k);
    assert(rec_entries(o) =~= seg_entries::<RaftOrP>(o.opener, o.sets, o.sends));
    let es = seg_entries::<RaftOrP>(o.opener, o.sets, o.sends);
    assert(es[n + k] == send_entries::<RaftOrP>(o.sends)[k]);
    lemma_send_entries_index::<RaftOrP>(o.sends, k);
    assert(at::<RaftOrP>(tl.hist, j) == Entry::Send(o.sends[k].0, o.sends[k].1));
    lemma_raw_sends_at(tl.hist, j);
}

/// Close the first `n` open tickets, in order.
pub proof fn tl_close_upto(tl: TLog, c: LConstants, n: int) -> (r: TLog)
    requires tl_ok(tl, c), 0 <= n <= tl.opens.len(),
    ensures
        tl_ok(r, c), r.opens == tl.opens.skip(n), open_kept(tl, r), r.book.next == tl.book.next,
        forall|i: int| 0 <= i < r.opens.len() ==> open_at(r, i) == #[trigger] open_at(tl, i + n),
        view(r) == view(tl),
        cert(r) == view_upto(tl, n),
        raw_state(r) == raw_state(tl),
        forall|i: int, k: int| #![trigger open_at(tl, i).sends[k]] 0 <= i < n && 0 <= k < open_at(tl, i).sends.len() ==> raw_recorded(r, open_at(tl, i).sends[k].1),
        forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m),
        forall|k: int| 0 <= k < tl.hist.len() ==> #[trigger] r.hist[k] == tl.hist[k],
        tl.hist.len() <= r.hist.len(),
        crate::ports::openraft::coupling::ahead::tl_ok2(tl) ==> crate::ports::openraft::coupling::ahead::tl_ok2(r),   // [O12]
    decreases n,
{
    if n == 0 {
        assert(tl.opens.skip(0) =~= tl.opens);
        assert(tl.opens.take(0) =~= Seq::<Ticket>::empty());
        tl
    } else {
        let r1 = tl_close_first(tl, c);
        if crate::ports::openraft::coupling::ahead::tl_ok2(tl) { crate::ports::openraft::coupling::ahead::lemma_ok2_close_first(tl, r1, c); }
        let r = tl_close_upto(r1, c, n - 1);
        assert(r.opens =~= tl.opens.skip(n));
        assert(open_kept(tl, r)) by {
            assert forall|i: int| 0 <= i < r.opens.len() implies r.open.dom().contains(#[trigger] r.opens[i]) && r.open[r.opens[i]] == tl.open[r.opens[i]] by {
                assert(r.opens[i] == r1.opens[i + n - 1]);
            }
        }
        assert forall|i: int| 0 <= i < r.opens.len() implies open_at(r, i) == #[trigger] open_at(tl, i + n) by {
            assert(open_at(r, i) == open_at(r1, i + n - 1));
        }
        // the certified log: the first group, then the next n-1
        lemma_fold_opens_shift(cert(tl), tl.open, tl.opens.take(n));
        assert(tl.opens.take(n)[0] == tl.opens[0]);
        assert(tl.opens.take(n).skip(1) =~= r1.opens.take(n - 1));
        assert forall|k: int| 0 <= k < r1.opens.take(n - 1).len() implies grp(tl.open[#[trigger] r1.opens.take(n - 1)[k]]) == grp(r1.open[r1.opens.take(n - 1)[k]]) by {
            assert(r1.opens.take(n - 1)[k] == r1.opens[k]);
        }
        lemma_fold_opens_same(cert(r1), tl.open, r1.open, r1.opens.take(n - 1));
        assert(cert(r) == view_upto(tl, n));
        assert forall|i: int, k: int| #![trigger open_at(tl, i).sends[k]] 0 <= i < n && 0 <= k < open_at(tl, i).sends.len() implies raw_recorded(r, open_at(tl, i).sends[k].1) by {
            if i == 0 {} else { assert(open_at(r1, i - 1) == open_at(tl, i)); }
        }
        assert forall|k: int| 0 <= k < tl.hist.len() implies #[trigger] r.hist[k] == tl.hist[k] by { assert(r.hist[k] == r1.hist[k]); }
        r
    }
}

/// Release every open ticket from `i` on whose `rel` the flushed io covers and whose sends are still
/// owed: record their sends now. The tickets, their order and the view are unchanged.
pub proof fn tl_release_from(tl: TLog, c: LConstants, flushed: Option<IOId>, i: int) -> (r: TLog)
    requires tl_ok(tl, c), 0 <= i <= tl.opens.len(),
    ensures
        tl_ok(r, c), r.opens == tl.opens, r.book.next == tl.book.next,
        view(r) == view(tl), cert(r) == cert(tl), raw_state(r) == raw_state(tl),
        forall|j: int| 0 <= j < i ==> open_at(r, j) == #[trigger] open_at(tl, j),
        forall|j: int| i <= j < tl.opens.len() ==> (#[trigger] open_at(r, j)).dep == open_at(tl, j).dep && open_at(r, j).rel == open_at(tl, j).rel
            && grp(open_at(r, j)) == grp(open_at(tl, j)) && open_at(r, j).pos == open_at(tl, j).pos && open_at(r, j).early == open_at(tl, j).early
            && ((open_at(tl, j).sent is Some || !releasable(open_at(tl, j).rel, flushed)) ==> open_at(r, j) == open_at(tl, j)),
        forall|j: int| i <= j < tl.opens.len() && releasable(open_at(tl, j).rel, flushed) ==> (#[trigger] open_at(r, j)).sent is Some,
        forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m),
        forall|k: int| 0 <= k < tl.hist.len() ==> #[trigger] r.hist[k] == tl.hist[k],
        tl.hist.len() <= r.hist.len(),
        crate::ports::openraft::coupling::ahead::tl_ok2(tl) ==> crate::ports::openraft::coupling::ahead::tl_ok2(r),   // [O12]
        forall|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(r, j)).sent is Some ==> open_at(tl, j).sent is Some || releasable(open_at(tl, j).rel, flushed),   // [O12]
    decreases tl.opens.len() - i,
{
    if i == tl.opens.len() {
        tl
    } else {
        let o = open_at(tl, i);
        let r1 = if o.sent is None && releasable(o.rel, flushed) { tl_release(tl, c, i) } else { tl };
        if o.sent is None && releasable(o.rel, flushed) && crate::ports::openraft::coupling::ahead::tl_ok2(tl) { crate::ports::openraft::coupling::ahead::lemma_ok2_release(tl, r1, i); }
        let r = tl_release_from(r1, c, flushed, i + 1);
        assert forall|j: int| 0 <= j < i implies open_at(r, j) == #[trigger] open_at(tl, j) by { assert(open_at(r, j) == open_at(r1, j)); }
        assert forall|k: int| 0 <= k < tl.hist.len() implies #[trigger] r.hist[k] == tl.hist[k] by { assert(r.hist[k] == r1.hist[k]); }
        r
    }
}

/// What the step lemmas establish of a log they compute: the sequential layer's facts and the
/// shape the ticket layer reads segments back by.
pub open spec fn layer_disc(l: Seq<Entry>, c: LConstants) -> bool {
    &&& log_inv(l, c) && log_wf(l) && routed(l) && fully_closed(l)
    &&& seq_disc::<RaftOrP>(l) && canonical::<RaftOrP>(l)
}

/// The first segment of `l2` past the view, read as (opener, writes, sends, label): it is its
/// label's action from the raw state, and every send of it is among the sends read.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
proof fn lemma_next_group(tl: TLog, c: LConstants, l2: Seq<Entry>) -> (r: (Entry, Seq<(LogField, LogValue)>, Seq<(int, LRaftMessage)>, ActionLabel))
    requires tl_ok(tl, c), view(tl).is_prefix_of(l2), view(tl).len() < l2.len(), layer_disc(l2, c),
    ensures ({
        let (opener, sets, sends, label) = r;
        let n = view(tl).len() as int;
        let m = 1 + sets.len() as int + sends.len() as int;
        &&& segment_ok(replay(view(tl)), c, opener, sets, sends, label)
        &&& segment(view(tl), opener, sets, sends, label) == l2.take(n + m + 1)
        &&& n + m + 1 <= l2.len()
        &&& forall|k: int| n <= k < n + m + 1 && (#[trigger] l2[k]) is Send ==> send_msgs(sends).contains(l2[k]->Send_1)
    }),
{
    reveal(seq_disc);
    reveal(canonical);   // [8.7] canonical is opaque in the library: the segment's shape is read from it
    let l = view(tl);
    let n = l.len() as int;
    lemma_view_ok(tl, c);
    assert(no_marks::<RaftOrP>(l)) by {
        assert forall|k: int| 0 <= k < l.len() implies !is_mark::<RaftOrP>(#[trigger] l[k]) by { assert(l[k] == l2.take(n)[k]); assert(l2.take(n)[k] == l2[k]); }
    }
    let (es, label) = lemma_first_segment::<RaftOrP>(init_state(), l, l2, c);
    let m = es.len() as int;
    // the segment is canonical: no close inside, so no write after a send
    assert forall|k: int| 1 <= k < es.len() implies (#[trigger] es[k]) is Set || es[k] is Send by {
        match es[k] { Entry::Recv(..) => {}, Entry::Tick => {}, Entry::Set(..) => {}, Entry::Send(..) => {}, Entry::Close(_) => {}, Entry::Expose(_) => {}, Entry::Confirm(_) => {} }
    }
    assert forall|i: int, j: int| 0 <= i < j < es.len() && (#[trigger] es[i]) is Send implies !((#[trigger] es[j]) is Set) by {
        if es[j] is Set {
            assert(l2[n + i] == es[i]);
            assert(l2[n + j] == es[j]);
            let k = choose|k: int| n + i < k < n + j && is_close::<RaftOrP>(#[trigger] l2[k]);
            assert(l2[k] == es[k - n]);
            assert(!is_close::<RaftOrP>(es[k - n]));
        }
    }
    lemma_canonical_split::<RaftOrP>(es);
    let opener = es[0];
    let sets = sets_of::<RaftOrP>(es);
    let sends = send_pairs_of::<RaftOrP>(es);
    lemma_set_entries_len::<RaftOrP>(sets);
    lemma_send_entries_len::<RaftOrP>(sends);
    assert(m == 1 + sets.len() + sends.len());
    // the action, in the group's terms
    let s = replay(l);
    lemma_set_entries_props::<RaftOrP>(s, opener, sets);
    let l1 = seq![opener] + set_entries::<RaftOrP>(sets);
    lemma_send_entries_props::<RaftOrP>(s, l1, sends);
    assert(es =~= l1 + send_entries::<RaftOrP>(sends));
    assert(crate::protocol::ghost_log_core::replay_from::<RaftOrP>(s, es) == apply_sets(s, sets));
    assert(sends_of::<RaftOrP>(es) == send_msgs(sends));
    assert(trigger_of::<RaftOrP>(es) == Option::Some(opener));
    assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies crate::protocol::ghost_log_local::LocalInv::dst_ok(label, Option::Some(opener), sends[k].0) by {
        let j = 1 + sets.len() as int + k;
        lemma_send_entries_index::<RaftOrP>(sends, k);
        assert(es[j] == Entry::Send(sends[k].0, sends[k].1));
    }
    assert(segment_ok(s, c, opener, sets, sends, label));
    lemma_group_is_concat::<RaftOrP>(l, opener, sets, sends, label);
    assert(segment(l, opener, sets, sends, label) == l2.take(n + m + 1));
    // every send of the segment is among the sends read
    lemma_send_msgs_len(sends);
    assert forall|k: int| n <= k < n + m + 1 && (#[trigger] l2[k]) is Send implies send_msgs(sends).contains(l2[k]->Send_1) by {
        assert(k - n < m) by { if k - n == m { assert(l2.take(n + m + 1)[k] == Entry::Close(label)); } }
        assert(l2[k] == es[k - n]);
        let j = k - n;
        assert(j >= 1 + sets.len()) by {
            if j == 0 { assert(is_opener::<RaftOrP>(es[0])); }
            else if j < 1 + sets.len() { crate::protocol::ghost_log_tickets_bridge::lemma_set_entries_index::<RaftOrP>(sets, j - 1); assert(es[j] == l1[j]); }
        }
        let q = j - 1 - sets.len() as int;
        lemma_send_entries_index::<RaftOrP>(sends, q);
        assert(es[j] == Entry::Send(sends[q].0, sends[q].1));
        lemma_send_msgs_member(sends, q);
        assert(send_msgs(sends)[q] == l2[k]->Send_1);
    }
    (opener, sets, sends, label)
}

/// Open every segment of `l2` past the view as a ticket, in order, all with the same dependency
/// and the same release io, their sends owed. The view becomes `l2`; nothing is certified.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn tl_extend(tl: TLog, c: LConstants, l2: Seq<Entry>, dep: Option<IOId>, rel: Option<IOId>) -> (r: TLog)
    requires tl_ok(tl, c), view(tl).is_prefix_of(l2), layer_disc(l2, c),
        tl.opens.len() > 0 ==> dep_le(open_at(tl, tl.opens.len() - 1).dep, dep),
    ensures
        tl_ok(r, c), view(r) == l2, cert(r) == cert(tl), r.book.next >= tl.book.next,
        tl.opens.len() <= r.opens.len(),
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] r.opens[i] == tl.opens[i] && open_at(r, i) == open_at(tl, i),
        forall|i: int| tl.opens.len() <= i < r.opens.len() ==> (#[trigger] open_at(r, i)).dep == dep && open_at(r, i).rel == rel && open_at(r, i).sent is None && !open_at(r, i).early,
        raw_state(r) == replay(l2),
        raw_sends::<RaftOrP>(r.hist) == raw_sends::<RaftOrP>(tl.hist),
        forall|k: int| view(tl).len() <= k < l2.len() && (#[trigger] l2[k]) is Send ==>
            exists|i: int| tl.opens.len() <= i < r.opens.len() && send_msgs((#[trigger] open_at(r, i)).sends).contains(l2[k]->Send_1),
        forall|k: int| 0 <= k < tl.hist.len() ==> #[trigger] r.hist[k] == tl.hist[k],
        tl.hist.len() <= r.hist.len(),
    decreases l2.len() - view(tl).len(),
{
    let l = view(tl);
    let n = l.len() as int;
    if n == l2.len() {
        assert(l2 =~= l);
        tl
    } else {
        let (opener, sets, sends, label) = lemma_next_group(tl, c, l2);
        let m = 1 + sets.len() as int + sends.len() as int;
        let r1 = tl_group_open(tl, c, dep, rel, opener, sets, sends, label);
        let t = tl.book.next;
        let o = Open { dep, rel, pos: tl.hist.len() as int, opener, sets, sends, sent: None, label, early: false };
        assert(view(r1) == l2.take(n + m + 1));
        assert(view(r1).is_prefix_of(l2)) by { assert(l2.take(n + m + 1).take(n + m + 1) =~= l2.take(n + m + 1)); }
        assert(view(r1).len() == n + m + 1);
        if let Some(d) = dep { lemma_io_le_refl(d); }
        assert(open_at(r1, r1.opens.len() - 1) == o);
        let r = tl_extend(r1, c, l2, dep, rel);
        let n1 = tl.opens.len() as int;
        assert forall|i: int| 0 <= i < tl.opens.len() implies #[trigger] r.opens[i] == tl.opens[i] && open_at(r, i) == open_at(tl, i) by {
            assert(r1.opens[i] == tl.opens[i]);
            assert(open_at(r1, i) == open_at(tl, i));
        }
        assert(open_at(r1, n1) == o);
        assert(r1.opens[n1] == t);
        assert forall|i: int| tl.opens.len() <= i < r.opens.len() implies (#[trigger] open_at(r, i)).dep == dep && open_at(r, i).rel == rel && open_at(r, i).sent is None && !open_at(r, i).early by {
            if i == n1 { assert(open_at(r, i) == open_at(r1, i)); }
        }
        assert(replay(view(r1)) == apply_sets(replay(l), sets));
        assert forall|k: int| view(tl).len() <= k < l2.len() && (#[trigger] l2[k]) is Send implies
            exists|i: int| tl.opens.len() <= i < r.opens.len() && send_msgs((#[trigger] open_at(r, i)).sends).contains(l2[k]->Send_1) by {
            if k < n + m + 1 {
                assert(send_msgs(sends).contains(l2[k]->Send_1));
                assert(open_at(r, n1) == o);
                assert(send_msgs(open_at(r, n1).sends).contains(l2[k]->Send_1));
            } else {
                let i = choose|i: int| r1.opens.len() <= i < r.opens.len() && send_msgs((#[trigger] open_at(r, i)).sends).contains(l2[k]->Send_1);
                assert(tl.opens.len() <= i);
            }
        }
        assert forall|k: int| 0 <= k < tl.hist.len() implies #[trigger] r.hist[k] == tl.hist[k] by { assert(r.hist[k] == r1.hist[k]); }
        r
    }
}

} // verus!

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

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

/// An open ticket's group.
pub struct Open {
    /// the io whose flush releases the step's outputs (`None`: nothing was pending at the step)
    pub dep: Option<IOId>,
    /// the position of the opener in the history
    pub pos: int,
    pub opener: Entry,
    pub sets: Seq<(LogField, LogValue)>,
    pub sends: Seq<(int, LRaftMessage)>,
    /// the sends are owed (recorded at the close, where the host sends them) rather than recorded at
    /// the open (the host sent them at the step)
    pub owed: bool,
    pub label: ActionLabel,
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

/// How many entries of the group the open recorded: the opener and the writes, and the sends unless owed.
pub open spec fn nrec(o: Open) -> int { 1 + o.sets.len() as int + (if o.owed { 0int } else { o.sends.len() as int }) }

/// The positions of the entries the open recorded.
pub open spec fn set_ids(o: Open) -> Seq<int> { range_ids(o.pos, nrec(o)) }

/// The entries the open recorded.
pub open spec fn rec_entries(o: Open) -> Seq<Entry> {
    if o.owed { seq![o.opener] + set_entries::<RaftOrP>(o.sets) } else { seg_entries::<RaftOrP>(o.opener, o.sets, o.sends) }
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

/// A later ticket's positions lie above an earlier ticket's recorded entries.
pub open spec fn positions_ok(tl: TLog) -> bool {
    forall|i: int, j: int| #![trigger open_at(tl, i), open_at(tl, j)] 0 <= i < j < tl.opens.len() ==> open_at(tl, i).pos + nrec(open_at(tl, i)) <= open_at(tl, j).pos
}

/// Every closed ticket is below every open one.
pub open spec fn below_ok(tl: TLog) -> bool {
    forall|k: int, i: int| 0 <= k < cert_groups::<RaftOrP>(tl.hist).len() && 0 <= i < tl.opens.len() ==> (#[trigger] cert_groups::<RaftOrP>(tl.hist)[k]).t < #[trigger] tl.opens[i]
}

/// What the port keeps of its ghost log.
pub open spec fn tl_ok(tl: TLog, c: LConstants) -> bool {
    &&& ticket_ok::<RaftOrP>(init_state(), tl.hist, tl.book, c)
    &&& opens_ok(tl)
    &&& groups_ok(tl, c)
    &&& positions_ok(tl)
    &&& below_ok(tl)
    &&& raw_state(tl) == replay(view(tl))
    // the certified log's segments have the writes before the sends (what the builders' values are read back by)
    &&& canonical::<RaftOrP>(cert(tl))
}

// ---------------------------------------------------------------
// Structural lemmas
// ---------------------------------------------------------------

pub proof fn lemma_tl_empty(c: LConstants)
    ensures tl_ok(empty_tlog(), c), view(empty_tlog()) == Seq::<Entry>::empty(), cert(empty_tlog()) == Seq::<Entry>::empty(),
{
    lemma_book_empty::<RaftOrP>();
    lemma_log_refines_empty::<RaftOrP>(init_state(), c);
    let tl = empty_tlog();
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

/// The fold reads only the groups of the tickets it folds.
pub proof fn lemma_fold_opens_same(l: Seq<Entry>, open1: Map<Ticket, Open>, open2: Map<Ticket, Open>, opens: Seq<Ticket>)
    requires forall|i: int| 0 <= i < opens.len() ==> open1[#[trigger] opens[i]] == open2[opens[i]],
    ensures fold_opens(l, open1, opens) == fold_opens(l, open2, opens),
    decreases opens.len(),
{
    if opens.len() > 0 {
        assert forall|i: int| 0 <= i < opens.drop_last().len() implies open1[#[trigger] opens.drop_last()[i]] == open2[opens.drop_last()[i]] by { assert(opens.drop_last()[i] == opens[i]); }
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

/// The members of `set_ids(o)` and their count.
pub proof fn lemma_set_ids(o: Open)
    requires o.pos >= 0,
    ensures set_ids(o).len() == nrec(o), increasing(set_ids(o)),
        forall|i: int| #[trigger] set_ids(o).contains(i) <==> o.pos <= i < o.pos + nrec(o),
        forall|k: int| 0 <= k < nrec(o) ==> #[trigger] set_ids(o)[k] == o.pos + k,
{
    lemma_range_ids_members(o.pos, nrec(o), o.pos);
    lemma_range_ids_increasing(o.pos, nrec(o));
    assert forall|i: int| #[trigger] set_ids(o).contains(i) <==> o.pos <= i < o.pos + nrec(o) by { lemma_range_ids_members(o.pos, nrec(o), i); }
    assert forall|k: int| 0 <= k < nrec(o) implies #[trigger] set_ids(o)[k] == o.pos + k by { lemma_range_ids_index(o.pos, nrec(o), k); }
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
        opens_ok(tl), tl.opens.len() > 0, r.opens == tl.opens.skip(1), r.open == tl.open,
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
        groups_ok(tl, c), tl.opens.len() > 0, r.opens == tl.opens.skip(1), r.open == tl.open,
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
    }
    assert forall|i: int| 0 <= i < r.opens.len() implies #[trigger] group_ok_at(r, c, i) by {
        assert(r.opens[i] == tl.opens[i + 1]);
        assert(group_ok_at(tl, c, i + 1));
        assert(open_at(r, i) == open_at(tl, i + 1));
    }
}

/// `positions_ok` after a ticket is pushed whose position is past every recorded entry.
proof fn lemma_positions_ok_push(tl: TLog, r: TLog, t: Ticket, o: Open)
    requires
        positions_ok(tl), r.opens == tl.opens.push(t), r.open == tl.open.insert(t, o),
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] tl.opens[i] != t,
        forall|i: int| 0 <= i < tl.opens.len() ==> (#[trigger] open_at(tl, i)).pos + nrec(open_at(tl, i)) <= o.pos,
    ensures positions_ok(r),
{
    let n = tl.opens.len() as int;
    assert forall|i: int, j: int| #![trigger open_at(r, i), open_at(r, j)] 0 <= i < j < r.opens.len() implies open_at(r, i).pos + nrec(open_at(r, i)) <= open_at(r, j).pos by {
        assert(open_at(r, i) == open_at(tl, i));
        if j < n { assert(open_at(r, j) == open_at(tl, j)); } else { assert(open_at(r, j) == o); }
    }
}

proof fn lemma_positions_ok_shift(tl: TLog, r: TLog)
    requires positions_ok(tl), tl.opens.len() > 0, r.opens == tl.opens.skip(1), r.open == tl.open,
    ensures positions_ok(r),
{
    assert forall|i: int, j: int| #![trigger open_at(r, i), open_at(r, j)] 0 <= i < j < r.opens.len() implies open_at(r, i).pos + nrec(open_at(r, i)) <= open_at(r, j).pos by {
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

/// A step that opens a ticket: its opener and writes recorded, its label kept for the close; its
/// sends recorded now if the host sends them now, owed until the close otherwise. The view grows by
/// the group as if closed.
pub proof fn tl_group_open(tl: TLog, c: LConstants, dep: Option<IOId>, owed: bool, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel) -> (r: TLog)
    requires tl_ok(tl, c), segment_ok(replay(view(tl)), c, opener, sets, sends, label),
    ensures ({
        let t = tl.book.next;
        let o = Open { dep, pos: tl.hist.len() as int, opener, sets, sends, owed, label };
        &&& tl_ok(r, c)
        &&& r.opens == tl.opens.push(t) && r.open == tl.open.insert(t, o) && r.book.next == t + 1
        &&& forall|i: int| 0 <= i < tl.opens.len() ==> open_at(r, i) == #[trigger] open_at(tl, i)
        &&& open_at(r, tl.opens.len() as int) == o
        &&& view(r) == segment(view(tl), opener, sets, sends, label)
        &&& cert(r) == cert(tl)
        &&& raw_state(r) == apply_sets(raw_state(tl), sets)
        &&& raw_sends::<RaftOrP>(r.hist) == (if owed { raw_sends::<RaftOrP>(tl.hist) } else { raw_sends::<RaftOrP>(tl.hist) + send_msgs(sends) })
        &&& !owed ==> forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() ==> raw_recorded(r, sends[k].1)
        &&& forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m)
        &&& forall|k: int| 0 <= k < tl.hist.len() ==> #[trigger] r.hist[k] == tl.hist[k]
        &&& tl.hist.len() <= r.hist.len()
    }),
{
    let t = tl.book.next;
    let n = tl.opens.len() as int;
    let o = Open { dep, pos: tl.hist.len() as int, opener, sets, sends, owed, label };
    let ids = set_ids(o);
    let (h1, b1) = ticket_open_group::<RaftOrP>(init_state(), tl.hist, tl.book, opener, sets, c);
    let (h2, b2) = if owed { (h1, b1) } else { ticket_add_sends::<RaftOrP>(init_state(), h1, b1, t, sends, c) };
    let r = TLog { hist: h2, book: b2, opens: tl.opens.push(t), open: tl.open.insert(t, o) };
    // the new ticket's selection
    if !owed {
        lemma_range_ids_concat(tl.hist.len() as int, 1 + sets.len() as int, sends.len() as int);
        assert(b2.ids(t) == ids);
        assert(select::<RaftOrP>(h2, ids) =~= rec_entries(o));
    } else {
        assert(b2.ids(t) == ids);
    }
    assert(b2.next == t + 1);
    assert(b2.open(t));
    assert forall|k: int| 0 <= k < tl.hist.len() implies #[trigger] r.hist[k] == tl.hist[k] by { assert(h2[k] == h1[k]); }
    // the old tickets
    assert forall|i: int| 0 <= i < tl.opens.len() implies #[trigger] tl.opens[i] < t by {
        assert(tl.opens.contains(tl.opens[i]));
        assert(tl.book.open(tl.opens[i]));
    }
    assert forall|i: int| 0 <= i < tl.opens.len() implies r.book.ids(#[trigger] tl.opens[i]) == tl.book.ids(tl.opens[i])
        && select::<RaftOrP>(r.hist, tl.book.ids(tl.opens[i])) == select::<RaftOrP>(tl.hist, tl.book.ids(tl.opens[i])) by {
        assert(b1.ids(tl.opens[i]) == tl.book.ids(tl.opens[i]));
        assert(select::<RaftOrP>(h1, tl.book.ids(tl.opens[i])) == select::<RaftOrP>(tl.hist, tl.book.ids(tl.opens[i])));
    }
    assert forall|u: Ticket| u != t implies (#[trigger] r.book.open(u) == tl.book.open(u)) by {}
    lemma_opens_ok_push(tl, r, t);
    lemma_groups_ok_push(tl, r, c, t, o);
    assert forall|i: int| 0 <= i < tl.opens.len() implies (#[trigger] open_at(tl, i)).pos + nrec(open_at(tl, i)) <= o.pos by {
        let oi = open_at(tl, i);
        assert(group_ok_at(tl, c, i));
        assert(tl.book.ids(tl.opens[i]) == set_ids(oi));
        lemma_range_ids_members(oi.pos, nrec(oi), oi.pos + nrec(oi) - 1);
        assert(tl.book.ids(tl.opens[i]).contains(oi.pos + nrec(oi) - 1));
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
    // the view and the raw state
    assert(r.opens.drop_last() =~= tl.opens);
    lemma_fold_opens_same(cert(tl), tl.open, r.open, tl.opens);
    assert(view(r) == segment(view(tl), opener, sets, sends, label));
    lemma_view_ok(tl, c);
    lemma_segment(view(tl), opener, sets, sends, label, c);
    // the sends
    assert forall|i: int| 0 <= i < tl.opens.len() implies open_at(r, i) == #[trigger] open_at(tl, i) by {}
    if !owed {
        lemma_send_msgs_len(sends);
        assert forall|k: int| #![trigger sends[k]] 0 <= k < sends.len() implies raw_recorded(r, sends[k].1) by {
            lemma_send_msgs_member(sends, k);
            assert(raw_sends::<RaftOrP>(r.hist)[raw_sends::<RaftOrP>(tl.hist).len() + k] == sends[k].1);
        }
    }
    assert forall|m: LRaftMessage| raw_recorded(tl, m) implies raw_recorded(r, m) by {
        let k = choose|k: int| 0 <= k < raw_sends::<RaftOrP>(tl.hist).len() && raw_sends::<RaftOrP>(tl.hist)[k] == m;
        assert(raw_sends::<RaftOrP>(r.hist)[k] == m);
    }
    r
}

/// The first open ticket's group, with its sends in the history, reads as the segment, is
/// increasing, and its entries past the writes are sends.
proof fn lemma_first_selection(tl: TLog, c: LConstants, h2: Seq<Rec<RaftOrP>>, b2: Book)
    requires
        tl_ok(tl, c), tl.opens.len() > 0,
        ({ let o = open_at(tl, 0); let t = tl.opens[0];
            if o.owed {
                &&& h2.len() == tl.hist.len() + o.sends.len()
                &&& b2.ids(t) == set_ids(o) + range_ids(tl.hist.len() as int, o.sends.len() as int)
                &&& select::<RaftOrP>(h2, b2.ids(t)) == select::<RaftOrP>(tl.hist, set_ids(o)) + send_entries::<RaftOrP>(o.sends)
                &&& forall|k: int| set_ids(o).len() <= k < b2.ids(t).len() ==> at::<RaftOrP>(h2, #[trigger] b2.ids(t)[k]) is Send
            } else {
                &&& h2 == tl.hist && b2 == tl.book
            }
        }),
    ensures ({ let o = open_at(tl, 0); let t = tl.opens[0];
        &&& b2.ids(t).len() == 1 + o.sets.len() + o.sends.len()
        &&& increasing(b2.ids(t))
        &&& select::<RaftOrP>(h2, b2.ids(t)) == seg_entries::<RaftOrP>(o.opener, o.sets, o.sends)
        &&& forall|k: int| 1 + o.sets.len() <= k < b2.ids(t).len() ==> at::<RaftOrP>(h2, #[trigger] b2.ids(t)[k]) is Send
        &&& forall|k: int| 0 <= k < 1 + o.sets.len() ==> #[trigger] b2.ids(t)[k] == o.pos + k
    }),
{
    let o = open_at(tl, 0);
    let t = tl.opens[0];
    let n = 1 + o.sets.len() as int;
    assert(group_ok_at(tl, c, 0));
    assert(tl.opens.contains(t));
    assert(tl.book.open(t));
    assert(o.pos >= 0) by {
        lemma_range_ids_members(o.pos, nrec(o), o.pos);
        assert(set_ids(o).contains(o.pos));
        assert(tl.book.ids(t).contains(o.pos));
    }
    lemma_set_ids(o);
    lemma_set_entries_len::<RaftOrP>(o.sets);
    lemma_send_entries_len::<RaftOrP>(o.sends);
    if o.owed {
        let sids = range_ids(tl.hist.len() as int, o.sends.len() as int);
        lemma_range_ids_increasing(tl.hist.len() as int, o.sends.len() as int);
        lemma_range_ids_members(tl.hist.len() as int, o.sends.len() as int, 0);
        assert forall|i: int, j: int| set_ids(o).contains(i) && sids.contains(j) implies i < j by {
            assert(tl.book.ids(t).contains(i));
            lemma_range_ids_members(tl.hist.len() as int, o.sends.len() as int, j);
        }
        lemma_increasing_concat(set_ids(o), sids);
        assert(select::<RaftOrP>(h2, b2.ids(t)) =~= seg_entries::<RaftOrP>(o.opener, o.sets, o.sends));
        assert forall|k: int| 0 <= k < n implies #[trigger] b2.ids(t)[k] == o.pos + k by { assert(b2.ids(t)[k] == set_ids(o)[k]); }
    } else {
        assert(b2.ids(t) == set_ids(o));
        assert forall|k: int| n <= k < b2.ids(t).len() implies at::<RaftOrP>(h2, #[trigger] b2.ids(t)[k]) is Send by {
            lemma_select_index::<RaftOrP>(h2, b2.ids(t), k);
            let es = seg_entries::<RaftOrP>(o.opener, o.sets, o.sends);
            assert(es[k] == send_entries::<RaftOrP>(o.sends)[k - n]);
            lemma_send_entries_index::<RaftOrP>(o.sends, k - n);
        }
    }
}

/// Close the earliest open ticket: its owed sends are recorded (they leave now) and pulled back into
/// its group, which is certified at the ticket's place. The view does not change; the certified log
/// grows by the group.
pub proof fn tl_close_first(tl: TLog, c: LConstants) -> (r: TLog)
    requires tl_ok(tl, c), tl.opens.len() > 0,
    ensures ({
        let o = open_at(tl, 0);
        &&& tl_ok(r, c)
        &&& r.opens == tl.opens.skip(1) && r.open == tl.open && r.book.next == tl.book.next
        &&& forall|i: int| 0 <= i < r.opens.len() ==> open_at(r, i) == #[trigger] open_at(tl, i + 1)
        &&& view(r) == view(tl)
        &&& cert(r) == segment(cert(tl), o.opener, o.sets, o.sends, o.label)
        &&& raw_state(r) == raw_state(tl)
        &&& raw_sends::<RaftOrP>(r.hist) == (if o.owed { raw_sends::<RaftOrP>(tl.hist) + send_msgs(o.sends) } else { raw_sends::<RaftOrP>(tl.hist) })
        &&& forall|k: int| #![trigger o.sends[k]] 0 <= k < o.sends.len() ==> raw_recorded(r, o.sends[k].1)
        &&& forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m)
        &&& forall|k: int| 0 <= k < tl.hist.len() ==> #[trigger] r.hist[k] == tl.hist[k]
        &&& tl.hist.len() <= r.hist.len()
    }),
{
    let t = tl.opens[0];
    let o = open_at(tl, 0);
    let n = 1 + o.sets.len() as int;
    assert(tl.opens.contains(t));
    assert(tl.book.open(t));
    assert(group_ok_at(tl, c, 0));
    // record the owed sends, if owed
    let (h2, b2) = if o.owed { ticket_add_sends::<RaftOrP>(init_state(), tl.hist, tl.book, t, o.sends, c) } else { (tl.hist, tl.book) };
    lemma_first_selection(tl, c, h2, b2);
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
        lemma_range_ids_members(ou.pos, nrec(ou), j);
        assert(o.pos + nrec(o) <= ou.pos);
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
    let r = TLog { hist: h3, book: b3, opens: tl.opens.skip(1), open: tl.open };
    assert(cert(r) == segment(cert(tl), o.opener, o.sets, o.sends, o.label));
    lemma_cert_canonical_append(tl, c, o.opener, o.sets, o.sends, o.label);
    // the clauses
    assert forall|u: Ticket| u != t implies (#[trigger] r.book.open(u) == tl.book.open(u)) by {}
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
    assert forall|k: int, i: int| 0 <= k < cert_groups::<RaftOrP>(r.hist).len() && 0 <= i < r.opens.len() implies (#[trigger] cert_groups::<RaftOrP>(r.hist)[k]).t < #[trigger] r.opens[i] by {
        let gs = cert_groups::<RaftOrP>(h2);
        assert(cert_groups::<RaftOrP>(r.hist) == gs.push(CG { t, label: o.label, group: seg_entries::<RaftOrP>(o.opener, o.sets, o.sends) }));
        assert(r.opens[i] == tl.opens[i + 1]);
        if k < gs.len() { assert(gs[k].t < tl.opens[i + 1]); } else { assert(tl.opens[0] < tl.opens[i + 1]); }
    }
    assert forall|i: int| 0 <= i < r.opens.len() implies open_at(r, i) == #[trigger] open_at(tl, i + 1) by {}
    // the view is unchanged
    lemma_fold_opens_shift(cert(tl), tl.open, tl.opens);
    assert(view(r) == view(tl));
    assert(tl_ok(r, c));
    // the raw sends
    lemma_send_msgs_len(o.sends);
    assert forall|k: int| #![trigger o.sends[k]] 0 <= k < o.sends.len() implies raw_recorded(r, o.sends[k].1) by {
        lemma_send_msgs_member(o.sends, k);
        if o.owed {
            assert(raw_sends::<RaftOrP>(r.hist)[raw_sends::<RaftOrP>(tl.hist).len() + k] == o.sends[k].1);
        } else {
            lemma_sent_at_open(tl, c, k);
        }
    }
    assert forall|m: LRaftMessage| raw_recorded(tl, m) implies raw_recorded(r, m) by {
        let k = choose|k: int| 0 <= k < raw_sends::<RaftOrP>(tl.hist).len() && raw_sends::<RaftOrP>(tl.hist)[k] == m;
        assert(raw_sends::<RaftOrP>(r.hist)[k] == m);
    }
    assert forall|k: int| 0 <= k < tl.hist.len() implies #[trigger] r.hist[k] == tl.hist[k] by { assert(h3[k] == h2[k]); }
    r
}

/// A send the first open ticket recorded at its open is in the raw history.
proof fn lemma_sent_at_open(tl: TLog, c: LConstants, k: int)
    requires tl_ok(tl, c), tl.opens.len() > 0, !open_at(tl, 0).owed, 0 <= k < open_at(tl, 0).sends.len(),
    ensures raw_recorded(tl, open_at(tl, 0).sends[k].1),
{
    let o = open_at(tl, 0);
    let t = tl.opens[0];
    let n = 1 + o.sets.len() as int;
    assert(group_ok_at(tl, c, 0));
    assert(tl.opens.contains(t));
    assert(tl.book.open(t));
    assert(o.pos >= 0) by {
        lemma_range_ids_members(o.pos, nrec(o), o.pos);
        assert(set_ids(o).contains(o.pos));
        assert(tl.book.ids(t).contains(o.pos));
    }
    lemma_set_ids(o);
    lemma_set_entries_len::<RaftOrP>(o.sets);
    lemma_send_entries_len::<RaftOrP>(o.sends);
    let i = o.pos + n + k;
    assert(set_ids(o)[n + k] == i);
    assert(set_ids(o).contains(i));
    assert(tl.book.ids(t).contains(i));
    lemma_select_index::<RaftOrP>(tl.hist, set_ids(o), n + k);
    let es = seg_entries::<RaftOrP>(o.opener, o.sets, o.sends);
    assert(es[n + k] == send_entries::<RaftOrP>(o.sends)[k]);
    lemma_send_entries_index::<RaftOrP>(o.sends, k);
    assert(at::<RaftOrP>(tl.hist, i) == Entry::Send(o.sends[k].0, o.sends[k].1));
    lemma_raw_sends_at(tl.hist, i);
}

/// Close the first `n` open tickets, in order.
pub proof fn tl_close_upto(tl: TLog, c: LConstants, n: int) -> (r: TLog)
    requires tl_ok(tl, c), 0 <= n <= tl.opens.len(),
    ensures
        tl_ok(r, c), r.opens == tl.opens.skip(n), r.open == tl.open, r.book.next == tl.book.next,
        forall|i: int| 0 <= i < r.opens.len() ==> open_at(r, i) == #[trigger] open_at(tl, i + n),
        view(r) == view(tl),
        cert(r) == view_upto(tl, n),
        raw_state(r) == raw_state(tl),
        forall|i: int, k: int| #![trigger open_at(tl, i).sends[k]] 0 <= i < n && 0 <= k < open_at(tl, i).sends.len() ==> raw_recorded(r, open_at(tl, i).sends[k].1),
        forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m),
        forall|k: int| 0 <= k < tl.hist.len() ==> #[trigger] r.hist[k] == tl.hist[k],
        tl.hist.len() <= r.hist.len(),
    decreases n,
{
    if n == 0 {
        assert(tl.opens.skip(0) =~= tl.opens);
        assert(tl.opens.take(0) =~= Seq::<Ticket>::empty());
        tl
    } else {
        let r1 = tl_close_first(tl, c);
        let r = tl_close_upto(r1, c, n - 1);
        assert(r.opens =~= tl.opens.skip(n));
        assert forall|i: int| 0 <= i < r.opens.len() implies open_at(r, i) == #[trigger] open_at(tl, i + n) by {
            assert(open_at(r, i) == open_at(r1, i + n - 1));
        }
        // the certified log: the first group, then the next n-1
        lemma_fold_opens_shift(cert(tl), tl.open, tl.opens.take(n));
        assert(tl.opens.take(n)[0] == tl.opens[0]);
        assert(tl.opens.take(n).skip(1) =~= r1.opens.take(n - 1));
        assert(cert(r) == view_upto(tl, n));
        assert forall|i: int, k: int| #![trigger open_at(tl, i).sends[k]] 0 <= i < n && 0 <= k < open_at(tl, i).sends.len() implies raw_recorded(r, open_at(tl, i).sends[k].1) by {
            if i == 0 {} else { assert(open_at(r1, i - 1) == open_at(tl, i)); }
        }
        assert forall|k: int| 0 <= k < tl.hist.len() implies #[trigger] r.hist[k] == tl.hist[k] by { assert(r.hist[k] == r1.hist[k]); }
        r
    }
}

// ---------------------------------------------------------------
// A closed sequential suffix, computed as a value, opened as tickets: one per segment
// ---------------------------------------------------------------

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
        match es[k] { Entry::Recv(..) => {}, Entry::Tick => {}, Entry::Set(..) => {}, Entry::Send(..) => {}, Entry::Close(_) => {}, Entry::Mark(_) => {} }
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
/// and the same owing. The view becomes `l2`; nothing is certified.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn tl_extend(tl: TLog, c: LConstants, l2: Seq<Entry>, dep: Option<IOId>, owed: bool) -> (r: TLog)
    requires tl_ok(tl, c), view(tl).is_prefix_of(l2), layer_disc(l2, c),
    ensures
        tl_ok(r, c), view(r) == l2, cert(r) == cert(tl), r.book.next >= tl.book.next,
        tl.opens.len() <= r.opens.len(),
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] r.opens[i] == tl.opens[i] && open_at(r, i) == open_at(tl, i),
        forall|i: int| tl.opens.len() <= i < r.opens.len() ==> (#[trigger] open_at(r, i)).dep == dep && open_at(r, i).owed == owed,
        raw_state(r) == replay(l2),
        forall|m: LRaftMessage| raw_recorded(tl, m) ==> raw_recorded(r, m),
        forall|k: int| view(tl).len() <= k < l2.len() && (#[trigger] l2[k]) is Send ==>
            (if owed { exists|i: int| tl.opens.len() <= i < r.opens.len() && send_msgs((#[trigger] open_at(r, i)).sends).contains(l2[k]->Send_1) }
             else { raw_recorded(r, l2[k]->Send_1) }),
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
        let r1 = tl_group_open(tl, c, dep, owed, opener, sets, sends, label);
        let t = tl.book.next;
        let o = Open { dep, pos: tl.hist.len() as int, opener, sets, sends, owed, label };
        assert(view(r1) == l2.take(n + m + 1));
        assert(view(r1).is_prefix_of(l2)) by { assert(l2.take(n + m + 1).take(n + m + 1) =~= l2.take(n + m + 1)); }
        assert(view(r1).len() == n + m + 1);
        let r = tl_extend(r1, c, l2, dep, owed);
        let n1 = tl.opens.len() as int;
        assert forall|i: int| 0 <= i < tl.opens.len() implies #[trigger] r.opens[i] == tl.opens[i] && open_at(r, i) == open_at(tl, i) by {
            assert(r1.opens[i] == tl.opens[i]);
            assert(open_at(r1, i) == open_at(tl, i));
        }
        assert(open_at(r1, n1) == o);
        assert(r1.opens[n1] == t);
        assert forall|i: int| tl.opens.len() <= i < r.opens.len() implies (#[trigger] open_at(r, i)).dep == dep && open_at(r, i).owed == owed by {
            if i == n1 { assert(open_at(r, i) == open_at(r1, i)); }
        }
        assert(replay(view(r1)) == apply_sets(replay(l), sets));
        assert forall|k: int| view(tl).len() <= k < l2.len() && (#[trigger] l2[k]) is Send implies
            (if owed { exists|i: int| tl.opens.len() <= i < r.opens.len() && send_msgs((#[trigger] open_at(r, i)).sends).contains(l2[k]->Send_1) }
             else { raw_recorded(r, l2[k]->Send_1) }) by {
            if k < n + m + 1 {
                assert(send_msgs(sends).contains(l2[k]->Send_1));
                let q = choose|q: int| 0 <= q < send_msgs(sends).len() && send_msgs(sends)[q] == l2[k]->Send_1;
                lemma_send_msgs_len(sends);
                if owed {
                    assert(open_at(r, n1) == o);
                    assert(send_msgs(open_at(r, n1).sends).contains(l2[k]->Send_1));
                } else {
                    assert(sends[q].1 == l2[k]->Send_1) by { lemma_send_msgs_member(sends, q); }
                    assert(raw_recorded(r1, sends[q].1));
                }
            } else {
                if owed {
                    let i = choose|i: int| r1.opens.len() <= i < r.opens.len() && send_msgs((#[trigger] open_at(r, i)).sends).contains(l2[k]->Send_1);
                    assert(tl.opens.len() <= i);
                }
            }
        }
        assert forall|k: int| 0 <= k < tl.hist.len() implies #[trigger] r.hist[k] == tl.hist[k] by { assert(r.hist[k] == r1.hist[k]); }
        r
    }
}

} // verus!

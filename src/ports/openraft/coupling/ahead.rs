//! [O12] Sends ahead of the certified log (`docs/ghost-log/openraft/roadmap.md` §0.5).
//!
//! The exposure rule asks that a message the host has sent belongs to a certified action. The
//! ticket layer certifies in opening order, so a ticket whose sends the host releases while an
//! earlier ticket is still open (a vote refusal behind unflushed appends: `rel` is the vote's io,
//! `dep` the appends') has its sends in the raw history and not in the certified log. Closing it
//! out of order would reorder the sequential view the coupling reads. This module states what
//! makes the early send legal instead, as an invariant:
//!
//! - `Open.early` marks a ticket the host may release ahead (`tl_mark_early`): it writes nothing,
//!   and every earlier open ticket that changes the term has a dependency its release io covers
//!   (`early_ok`). So once the release io has flushed and the settle has closed what it covers,
//!   no ticket still open before it changes the term.
//! - `ahead_at`: the ticket's group is its action from the certified state and from the state
//!   after each earlier open ticket: it could be certified now, or after any prefix of the
//!   tickets before it (what a restart needs, which closes a prefix and drops the rest).
//!   `lemma_ahead` derives it at a settled history for a released early ticket.
//! - `sends_acc`: every message of the raw history is in the certified log or among the sends a
//!   still-open ticket has recorded (the accounting of the raw sends).
//!
//! `theorem_sent_ahead` puts them together: every message sent is certified, or it is the send of
//! an open ticket, and if that ticket is early its action holds from the certified state. The
//! released tickets that are not early (a leader's eager sends, the snapshot-install reply) are
//! what the restart row still assumes.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, RaftOrP, replay};
use crate::protocol::ghost_log_tickets::{Ticket, raw_sends};
use crate::ports::openraft::coupling::tickets::{TLog, Open, open_at, view_upto, view, cert, raw_recorded, raw_state, tl_ok, grp, dep_le, releasable,
    settled_now, fold_opens, lemma_fold_opens_same, lemma_fold_opens_shift, lemma_releasable_below, groups_ok, group_ok_at, opens_ok, positions_ok,
    below_ok, deps_mono, lemma_fold_ok, set_ids, rec_entries};
use crate::ports::openraft::coupling::segment::{segment, segment_ok, apply_sets, send_msgs, lemma_segment, lemma_apply_sets_empty};
use crate::ports::openraft::coupling::gstate::{recorded, lemma_recorded_prefix};
use crate::ports::openraft::raft_state::IOId;

verus! {

// ---------------------------------------------------------------
// The invariant
// ---------------------------------------------------------------

/// The term of the state the first `j` open tickets leave.
pub open spec fn term_at(tl: TLog, j: int) -> int { replay(view_upto(tl, j)).current_term }

/// An early ticket is a vote refusal that writes nothing, and every earlier open ticket that
/// changes the term has a dependency the early ticket's release io covers.
pub open spec fn early_ok(tl: TLog) -> bool {
    &&& forall|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).early ==> open_at(tl, i).label is RejectVote && open_at(tl, i).sets.len() == 0
    &&& forall|j: int, i: int| #![trigger open_at(tl, j), open_at(tl, i)] 0 <= j < i < tl.opens.len() && open_at(tl, i).early && term_at(tl, j) != term_at(tl, j + 1)
        ==> dep_le(open_at(tl, j).dep, open_at(tl, i).rel)
}

/// The message is among the sends an open ticket has recorded.
pub open spec fn sent_open(tl: TLog, m: LRaftMessage) -> bool {
    exists|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && send_msgs(open_at(tl, i).sends).contains(m)
}

/// The accounting of the raw sends: certified, or recorded by a ticket that is still open.
pub open spec fn sends_acc(tl: TLog) -> bool {
    forall|m: LRaftMessage| #[trigger] raw_recorded(tl, m) ==> recorded(cert(tl), m) || sent_open(tl, m)
}

/// What the port keeps of its ghost log beside `tl_ok`.
pub open spec fn tl_ok2(tl: TLog) -> bool {
    &&& early_ok(tl)
    &&& sends_acc(tl)
}

/// The `i`-th open ticket's group is its action from the certified state and from the state after
/// each earlier open ticket.
pub open spec fn ahead_at(tl: TLog, c: LConstants, i: int) -> bool {
    let o = open_at(tl, i);
    forall|j: int| 0 <= j <= i ==> segment_ok(replay(#[trigger] view_upto(tl, j)), c, o.opener, o.sets, o.sends, o.label)
}

/// Every early ticket whose sends are recorded could be certified now.
pub open spec fn sent_ahead(tl: TLog, c: LConstants) -> bool {
    forall|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && open_at(tl, i).early ==> ahead_at(tl, c, i)
}

/// [O12] What the port keeps of its ghost log beside `tl_ok` (a clause of `RaftState::log_ok`).
/// Opaque: one atom in `log_ok`, so the steps that only carry it do not see its quantifiers
/// (open, it pushed `ghost_vote_req` and `lemma_commit_guard` over their rlimits).
#[verifier::opaque]
pub open spec fn ahead_ok(tl: TLog, c: LConstants) -> bool {
    &&& tl_ok2(tl)
    &&& sent_ahead(tl, c)
}

pub proof fn lemma_ahead_ok_parts(tl: TLog, c: LConstants)
    requires ahead_ok(tl, c),
    ensures tl_ok2(tl), sent_ahead(tl, c),
{
    reveal(ahead_ok);
}

pub proof fn lemma_ahead_ok_make(tl: TLog, c: LConstants)
    requires tl_ok2(tl), sent_ahead(tl, c),
    ensures ahead_ok(tl, c),
{
    reveal(ahead_ok);
}

/// What marking the `i`-th open ticket early needs: a vote refusal that writes nothing, its sends
/// still owed, behind tickets that keep the term or whose dependency its release io covers.
pub open spec fn can_mark(tl: TLog, i: int) -> bool {
    &&& open_at(tl, i).label is RejectVote
    &&& open_at(tl, i).sets.len() == 0
    &&& open_at(tl, i).sent is None
    &&& forall|j: int| 0 <= j < i && term_at(tl, j) != term_at(tl, j + 1) ==> dep_le((#[trigger] open_at(tl, j)).dep, open_at(tl, i).rel)
}

// ---------------------------------------------------------------
// The views of a changed history
// ---------------------------------------------------------------

/// Folding two runs of tickets is folding their concatenation.
pub proof fn lemma_fold_opens_concat(l: Seq<Entry>, open: Map<Ticket, Open>, a: Seq<Ticket>, b: Seq<Ticket>)
    ensures fold_opens(fold_opens(l, open, a), open, b) == fold_opens(l, open, a + b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_fold_opens_concat(l, open, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// The old tickets keep their groups, dependencies and marks, at their places; the new ones are not early.
pub open spec fn same_front(tl: TLog, r: TLog) -> bool {
    &&& cert(r) == cert(tl)
    &&& tl.opens.len() <= r.opens.len()
    &&& forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] r.opens[i] == tl.opens[i]
    &&& forall|i: int| 0 <= i < tl.opens.len() ==> grp(#[trigger] open_at(r, i)) == grp(open_at(tl, i)) && open_at(r, i).dep == open_at(tl, i).dep
        && open_at(r, i).rel == open_at(tl, i).rel && open_at(r, i).early == open_at(tl, i).early
    &&& forall|i: int| tl.opens.len() <= i < r.opens.len() ==> !(#[trigger] open_at(r, i)).early
}

pub proof fn lemma_same_front_views(tl: TLog, r: TLog, j: int)
    requires same_front(tl, r), 0 <= j <= tl.opens.len(),
    ensures view_upto(r, j) == view_upto(tl, j),
{
    assert(r.opens.take(j) =~= tl.opens.take(j)) by {
        assert forall|k: int| 0 <= k < j implies r.opens.take(j)[k] == tl.opens.take(j)[k] by { assert(r.opens[k] == tl.opens[k]); }
    }
    assert forall|k: int| 0 <= k < tl.opens.take(j).len() implies grp(tl.open[#[trigger] tl.opens.take(j)[k]]) == grp(r.open[tl.opens.take(j)[k]]) by {
        assert(tl.opens.take(j)[k] == tl.opens[k]);
        assert(r.opens[k] == tl.opens[k]);
        assert(grp(open_at(r, k)) == grp(open_at(tl, k)));
    }
    lemma_fold_opens_same(cert(tl), tl.open, r.open, tl.opens.take(j));
}

/// `early_ok` survives an operation that keeps the old tickets in front and opens no early one.
pub proof fn lemma_early_kept(tl: TLog, r: TLog)
    requires early_ok(tl), same_front(tl, r),
    ensures early_ok(r),
{
    assert forall|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).early implies open_at(r, i).label is RejectVote && open_at(r, i).sets.len() == 0 by {
        assert(i < tl.opens.len());
        assert(grp(open_at(r, i)) == grp(open_at(tl, i)));
        assert(open_at(tl, i).early);
    }
    assert forall|j: int, i: int| #![trigger open_at(r, j), open_at(r, i)] 0 <= j < i < r.opens.len() && open_at(r, i).early && term_at(r, j) != term_at(r, j + 1)
        implies dep_le(open_at(r, j).dep, open_at(r, i).rel) by {
        assert(i < tl.opens.len());
        lemma_same_front_views(tl, r, j);
        lemma_same_front_views(tl, r, j + 1);
        assert(open_at(tl, i).early);
        assert(grp(open_at(r, j)) == grp(open_at(tl, j)));
        assert(dep_le(open_at(tl, j).dep, open_at(tl, i).rel));
    }
}

/// The first `n` open tickets closed: the views shift by `n`.
pub open spec fn closed_front(tl: TLog, r: TLog, n: int) -> bool {
    &&& 0 <= n <= tl.opens.len()
    &&& r.opens == tl.opens.skip(n)
    &&& crate::ports::openraft::coupling::tickets::open_kept(tl, r)
    &&& cert(r) == view_upto(tl, n)
}

pub proof fn lemma_closed_front_views(tl: TLog, r: TLog, n: int, j: int)
    requires closed_front(tl, r, n), 0 <= j <= r.opens.len(),
    ensures view_upto(r, j) == view_upto(tl, j + n),
{
    lemma_fold_opens_concat(cert(tl), tl.open, tl.opens.take(n), tl.opens.skip(n).take(j));
    assert(tl.opens.take(n) + tl.opens.skip(n).take(j) =~= tl.opens.take(j + n));
    assert forall|k: int| 0 <= k < r.opens.take(j).len() implies grp(tl.open[#[trigger] r.opens.take(j)[k]]) == grp(r.open[r.opens.take(j)[k]]) by {
        assert(r.opens.take(j)[k] == r.opens[k]);
    }
    crate::ports::openraft::coupling::tickets::lemma_fold_opens_same(cert(r), tl.open, r.open, r.opens.take(j));
}

pub proof fn lemma_early_closed(tl: TLog, r: TLog, n: int)
    requires early_ok(tl), closed_front(tl, r, n),
    ensures early_ok(r),
{
    assert forall|i: int| 0 <= i < r.opens.len() implies #[trigger] open_at(r, i) == open_at(tl, i + n) by {}
    assert forall|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).early implies open_at(r, i).label is RejectVote && open_at(r, i).sets.len() == 0 by {
        assert(open_at(tl, i + n).early);
    }
    assert forall|j: int, i: int| #![trigger open_at(r, j), open_at(r, i)] 0 <= j < i < r.opens.len() && open_at(r, i).early && term_at(r, j) != term_at(r, j + 1)
        implies dep_le(open_at(r, j).dep, open_at(r, i).rel) by {
        lemma_closed_front_views(tl, r, n, j);
        lemma_closed_front_views(tl, r, n, j + 1);
        assert(open_at(r, j) == open_at(tl, j + n));
        assert(open_at(r, i) == open_at(tl, i + n));
        assert(open_at(tl, i + n).early);
        assert(dep_le(open_at(tl, j + n).dep, open_at(tl, i + n).rel));
    }
}

// ---------------------------------------------------------------
// The invariant across the ticket operations (from their postconditions)
// ---------------------------------------------------------------

/// A ticket opened (`tl_group_open`) or a suffix opened as tickets (`tl_extend`): nothing sent, nothing certified.
pub proof fn lemma_ok2_opened(tl: TLog, r: TLog)
    requires
        tl_ok2(tl), cert(r) == cert(tl), tl.opens.len() <= r.opens.len(),
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] r.opens[i] == tl.opens[i] && open_at(r, i) == open_at(tl, i),
        forall|i: int| tl.opens.len() <= i < r.opens.len() ==> !(#[trigger] open_at(r, i)).early,
        raw_sends::<RaftOrP>(r.hist) == raw_sends::<RaftOrP>(tl.hist),
    ensures tl_ok2(r), same_front(tl, r),
{
    assert(same_front(tl, r)) by {
        assert forall|i: int| 0 <= i < tl.opens.len() implies grp(#[trigger] open_at(r, i)) == grp(open_at(tl, i)) && open_at(r, i).dep == open_at(tl, i).dep
            && open_at(r, i).rel == open_at(tl, i).rel && open_at(r, i).early == open_at(tl, i).early by { assert(r.opens[i] == tl.opens[i]); }
    }
    lemma_early_kept(tl, r);
    assert forall|m: LRaftMessage| #[trigger] raw_recorded(r, m) implies recorded(cert(r), m) || sent_open(r, m) by {
        assert(raw_recorded(tl, m));
        if !recorded(cert(tl), m) {
            let i = choose|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && send_msgs(open_at(tl, i).sends).contains(m);
            assert(r.opens[i] == tl.opens[i]);
            assert(open_at(r, i) == open_at(tl, i));
        }
    }
}

/// The same for the whole clause: the old tickets' views are the same.
pub proof fn lemma_ahead_opened(tl: TLog, r: TLog, c: LConstants)
    requires
        ahead_ok(tl, c), cert(r) == cert(tl), tl.opens.len() <= r.opens.len(),
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] r.opens[i] == tl.opens[i] && open_at(r, i) == open_at(tl, i),
        forall|i: int| tl.opens.len() <= i < r.opens.len() ==> !(#[trigger] open_at(r, i)).early,
        raw_sends::<RaftOrP>(r.hist) == raw_sends::<RaftOrP>(tl.hist),
    ensures ahead_ok(r, c),
{
    reveal(ahead_ok);
    lemma_ok2_opened(tl, r);
    assert forall|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).sent is Some && open_at(r, i).early implies ahead_at(r, c, i) by {
        assert(i < tl.opens.len());
        assert(r.opens[i] == tl.opens[i]);
        assert(open_at(r, i) == open_at(tl, i));
        assert(ahead_at(tl, c, i));
        let o = open_at(tl, i);
        assert forall|j: int| 0 <= j <= i implies segment_ok(replay(#[trigger] view_upto(r, j)), c, o.opener, o.sets, o.sends, o.label) by {
            lemma_same_front_views(tl, r, j);
            assert(segment_ok(replay(view_upto(tl, j)), c, o.opener, o.sets, o.sends, o.label));
        }
    }
}

/// The `i`-th open ticket's sends recorded (`tl_release`).
pub proof fn lemma_ok2_release(tl: TLog, r: TLog, i: int)
    requires
        tl_ok2(tl), 0 <= i < tl.opens.len(), r.opens == tl.opens, cert(r) == cert(tl),
        forall|j: int| 0 <= j < tl.opens.len() && j != i ==> open_at(r, j) == #[trigger] open_at(tl, j),
        open_at(r, i) == (Open { sent: Some(tl.hist.len() as int), ..open_at(tl, i) }),
        raw_sends::<RaftOrP>(r.hist) == raw_sends::<RaftOrP>(tl.hist) + send_msgs(open_at(tl, i).sends),
    ensures tl_ok2(r),
{
    assert(same_front(tl, r)) by {
        assert forall|j: int| 0 <= j < tl.opens.len() implies grp(#[trigger] open_at(r, j)) == grp(open_at(tl, j)) && open_at(r, j).dep == open_at(tl, j).dep
            && open_at(r, j).rel == open_at(tl, j).rel && open_at(r, j).early == open_at(tl, j).early by {
            if j != i { assert(open_at(r, j) == open_at(tl, j)); }
        }
    }
    lemma_early_kept(tl, r);
    let ms = send_msgs(open_at(tl, i).sends);
    assert forall|m: LRaftMessage| #[trigger] raw_recorded(r, m) implies recorded(cert(r), m) || sent_open(r, m) by {
        let rs = raw_sends::<RaftOrP>(r.hist);
        let ts = raw_sends::<RaftOrP>(tl.hist);
        let k = choose|k: int| 0 <= k < rs.len() && rs[k] == m;
        if k < ts.len() {
            assert(ts[k] == m);
            assert(raw_recorded(tl, m));
            if !recorded(cert(tl), m) {
                let j = choose|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(tl, j)).sent is Some && send_msgs(open_at(tl, j).sends).contains(m);
                if j != i { assert(open_at(r, j) == open_at(tl, j)); }
                assert(open_at(r, j).sent is Some && send_msgs(open_at(r, j).sends).contains(m));
            }
        } else {
            assert(ms[k - ts.len()] == m);
            assert(open_at(r, i).sent is Some && send_msgs(open_at(r, i).sends).contains(m));
        }
    }
}

/// The earliest open ticket closed (`tl_close_first`).
pub proof fn lemma_ok2_close_first(tl: TLog, r: TLog, c: LConstants)
    requires
        tl_ok(tl, c), tl_ok2(tl), tl.opens.len() > 0,
        r.opens == tl.opens.skip(1), crate::ports::openraft::coupling::tickets::open_kept(tl, r),
        cert(r) == segment(cert(tl), open_at(tl, 0).opener, open_at(tl, 0).sets, open_at(tl, 0).sends, open_at(tl, 0).label),
        raw_sends::<RaftOrP>(r.hist) == (if open_at(tl, 0).sent is None { raw_sends::<RaftOrP>(tl.hist) + send_msgs(open_at(tl, 0).sends) } else { raw_sends::<RaftOrP>(tl.hist) }),
    ensures tl_ok2(r),
{
    let o = open_at(tl, 0);
    // the certified log is the view up to the first ticket
    assert(tl.opens.take(0) =~= Seq::<Ticket>::empty());
    assert(view_upto(tl, 0) == cert(tl));
    assert(tl.opens.take(1).drop_last() =~= Seq::<Ticket>::empty());
    assert(tl.opens.take(1).last() == tl.opens[0]);
    assert(view_upto(tl, 1) == cert(r));
    assert(closed_front(tl, r, 1));
    lemma_early_closed(tl, r, 1);
    // the accounting
    lemma_fold_ok(tl, c, 0);
    assert(group_ok_at(tl, c, 0));
    lemma_segment(cert(tl), o.opener, o.sets, o.sends, o.label, c);
    crate::ports::openraft::coupling::tickets::lemma_send_msgs_len(o.sends);
    let ms = send_msgs(o.sends);
    assert forall|q: int| 0 <= q < ms.len() implies recorded(cert(r), #[trigger] ms[q]) by {
        crate::ports::openraft::coupling::tickets::lemma_send_msgs_member(o.sends, q);
        assert(recorded(cert(r), o.sends[q].1));
    }
    assert forall|m: LRaftMessage| #[trigger] raw_recorded(r, m) implies recorded(cert(r), m) || sent_open(r, m) by {
        let rs = raw_sends::<RaftOrP>(r.hist);
        let ts = raw_sends::<RaftOrP>(tl.hist);
        let k = choose|k: int| 0 <= k < rs.len() && rs[k] == m;
        if k < ts.len() {
            assert(ts[k] == m);
            assert(raw_recorded(tl, m));
            if recorded(cert(tl), m) {
                lemma_recorded_prefix(cert(tl), cert(r), m);
            } else {
                let j = choose|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(tl, j)).sent is Some && send_msgs(open_at(tl, j).sends).contains(m);
                if j == 0 {
                    let q = choose|q: int| 0 <= q < ms.len() && ms[q] == m;
                    assert(recorded(cert(r), ms[q]));
                } else {
                    assert(open_at(r, j - 1) == open_at(tl, j));
                    assert(open_at(r, j - 1).sent is Some && send_msgs(open_at(r, j - 1).sends).contains(m));
                }
            }
        } else {
            assert(ms[k - ts.len()] == m);
            assert(recorded(cert(r), ms[k - ts.len()]));
        }
    }
}

// ---------------------------------------------------------------
// Marking a ticket early
// ---------------------------------------------------------------

/// Mark the `i`-th open ticket early: a vote refusal that writes nothing, behind tickets that
/// either keep the term or have a dependency its release io covers.
pub proof fn tl_mark_early(tl: TLog, c: LConstants, i: int) -> (r: TLog)
    requires
        tl_ok(tl, c), ahead_ok(tl, c), 0 <= i < tl.opens.len(), can_mark(tl, i),
    ensures
        tl_ok(r, c), ahead_ok(r, c),
        r == (TLog { open: tl.open.insert(tl.opens[i], Open { early: true, ..open_at(tl, i) }), ..tl }),
        r.opens == tl.opens,
        forall|j: int| 0 <= j < tl.opens.len() && j != i ==> open_at(r, j) == #[trigger] open_at(tl, j),
        open_at(r, i) == (Open { early: true, ..open_at(tl, i) }),
        view(r) == view(tl), cert(r) == cert(tl), raw_state(r) == raw_state(tl), r.hist == tl.hist, r.book == tl.book,
{
    reveal(ahead_ok);
    let t = tl.opens[i];
    let o = open_at(tl, i);
    let o2 = Open { early: true, ..o };
    let r = TLog { open: tl.open.insert(t, o2), ..tl };
    assert(opens_ok(tl));
    assert forall|j: int| 0 <= j < tl.opens.len() && j != i implies open_at(r, j) == #[trigger] open_at(tl, j) by {
        if j < i { assert(tl.opens[j] < tl.opens[i]); } else { assert(tl.opens[i] < tl.opens[j]); }
    }
    assert(open_at(r, i) == o2);
    assert forall|j: int| 0 <= j < tl.opens.len() implies grp(#[trigger] open_at(r, j)) == grp(open_at(tl, j)) && open_at(r, j).dep == open_at(tl, j).dep
        && open_at(r, j).rel == open_at(tl, j).rel && open_at(r, j).pos == open_at(tl, j).pos && open_at(r, j).sent == open_at(tl, j).sent by {
        if j != i { assert(open_at(r, j) == open_at(tl, j)); }
    }
    // the views
    assert forall|j: int| 0 <= j <= tl.opens.len() implies view_upto(r, j) == #[trigger] view_upto(tl, j) by {
        assert forall|k: int| 0 <= k < tl.opens.take(j).len() implies grp(tl.open[#[trigger] tl.opens.take(j)[k]]) == grp(r.open[tl.opens.take(j)[k]]) by {
            assert(tl.opens.take(j)[k] == tl.opens[k]);
            assert(grp(open_at(r, k)) == grp(open_at(tl, k)));
        }
        lemma_fold_opens_same(cert(tl), tl.open, r.open, tl.opens.take(j));
    }
    assert(tl.opens.take(tl.opens.len() as int) =~= tl.opens);
    assert(view(r) == view_upto(r, tl.opens.len() as int));
    assert(view(tl) == view_upto(tl, tl.opens.len() as int));
    // tl_ok
    assert(opens_ok(r));
    assert(groups_ok(r, c)) by {
        assert forall|j: int| 0 <= j < r.opens.len() implies #[trigger] group_ok_at(r, c, j) by {
            assert(group_ok_at(tl, c, j));
            assert(set_ids(open_at(r, j)) == set_ids(open_at(tl, j)));
            assert(rec_entries(open_at(r, j)) == rec_entries(open_at(tl, j)));
            assert(view_upto(r, j) == view_upto(tl, j));
        }
    }
    assert(positions_ok(r)) by {
        assert(positions_ok(tl));
        assert forall|a: int, b: int| #![trigger open_at(r, a), open_at(r, b)] 0 <= a < b < r.opens.len() implies open_at(r, a).pos + crate::ports::openraft::coupling::tickets::nwr(open_at(r, a)) <= open_at(r, b).pos by {
            assert(open_at(tl, a).pos + crate::ports::openraft::coupling::tickets::nwr(open_at(tl, a)) <= open_at(tl, b).pos);
        }
        assert forall|a: int| 0 <= a < r.opens.len() implies ((#[trigger] open_at(r, a)).sent matches Some(p) ==> p >= open_at(r, a).pos + crate::ports::openraft::coupling::tickets::nwr(open_at(r, a))) by {
            assert(open_at(tl, a).sent matches Some(p) ==> p >= open_at(tl, a).pos + crate::ports::openraft::coupling::tickets::nwr(open_at(tl, a)));
        }
    }
    assert(below_ok(r));
    assert(deps_mono(r)) by {
        assert(deps_mono(tl));
        assert forall|a: int, b: int| #![trigger open_at(r, a), open_at(r, b)] 0 <= a < b < r.opens.len() implies dep_le(open_at(r, a).dep, open_at(r, b).dep) by {
            assert(dep_le(open_at(tl, a).dep, open_at(tl, b).dep));
        }
    }
    assert(tl_ok(r, c));
    // early_ok
    assert forall|a: int| 0 <= a < r.opens.len() && (#[trigger] open_at(r, a)).early implies open_at(r, a).label is RejectVote && open_at(r, a).sets.len() == 0 by {
        if a != i { assert(open_at(tl, a).early); }
    }
    assert forall|j: int, a: int| #![trigger open_at(r, j), open_at(r, a)] 0 <= j < a < r.opens.len() && open_at(r, a).early && term_at(r, j) != term_at(r, j + 1)
        implies dep_le(open_at(r, j).dep, open_at(r, a).rel) by {
        assert(view_upto(r, j) == view_upto(tl, j));
        assert(view_upto(r, j + 1) == view_upto(tl, j + 1));
        if a == i {
            assert(dep_le(open_at(tl, j).dep, open_at(tl, i).rel));
        } else {
            assert(open_at(tl, a).early);
            assert(dep_le(open_at(tl, j).dep, open_at(tl, a).rel));
        }
    }
    // the accounting: the history and the certified log are the same, the tickets keep their sends
    assert forall|m: LRaftMessage| #[trigger] raw_recorded(r, m) implies recorded(cert(r), m) || sent_open(r, m) by {
        assert(raw_recorded(tl, m));
        if !recorded(cert(tl), m) {
            let j = choose|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(tl, j)).sent is Some && send_msgs(open_at(tl, j).sends).contains(m);
            assert(open_at(r, j).sent is Some && send_msgs(open_at(r, j).sends).contains(m));
        }
    }
    // the recorded early tickets are the old ones (the marked one's sends are still owed)
    assert forall|a: int| 0 <= a < r.opens.len() && (#[trigger] open_at(r, a)).sent is Some && open_at(r, a).early implies ahead_at(r, c, a) by {
        assert(a != i);
        assert(open_at(r, a) == open_at(tl, a));
        assert(ahead_at(tl, c, a));
        let oa = open_at(tl, a);
        assert forall|j: int| 0 <= j <= a implies segment_ok(replay(#[trigger] view_upto(r, j)), c, oa.opener, oa.sets, oa.sends, oa.label) by {
            assert(view_upto(r, j) == view_upto(tl, j));
            assert(segment_ok(replay(view_upto(tl, j)), c, oa.opener, oa.sets, oa.sends, oa.label));
        }
    }
    r
}

// ---------------------------------------------------------------
// The theorem
// ---------------------------------------------------------------

/// A vote refusal that writes nothing is the same action from any state of the same term.
pub proof fn lemma_reject_moves(s: LState, s2: LState, c: LConstants, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel)
    requires label is RejectVote, sets.len() == 0, segment_ok(s, c, opener, sets, sends, label), s2.current_term == s.current_term,
    ensures segment_ok(s2, c, opener, sets, sends, label),
{
    assert(sets =~= Seq::<(LogField, LogValue)>::empty());
    lemma_apply_sets_empty(s);
    lemma_apply_sets_empty(s2);
}

/// At a settled history, no ticket still open before a released early ticket changes the term.
proof fn lemma_term_same(tl: TLog, flushed: Option<IOId>, i: int, j: int)
    requires
        early_ok(tl), settled_now(tl, flushed), 0 <= j <= i < tl.opens.len(),
        open_at(tl, i).early, releasable(open_at(tl, i).rel, flushed),
    ensures term_at(tl, j) == term_at(tl, i),
    decreases i - j,
{
    if j < i {
        lemma_term_same(tl, flushed, i, j + 1);
        if term_at(tl, j) != term_at(tl, j + 1) {
            assert(dep_le(open_at(tl, j).dep, open_at(tl, i).rel));
            lemma_releasable_below(open_at(tl, j).dep, open_at(tl, i).rel, flushed);
            assert(!releasable(open_at(tl, j).dep, flushed));
        }
    }
}

/// A released early ticket of a settled history could be certified now, or after any prefix of the
/// tickets before it.
pub proof fn lemma_ahead(tl: TLog, c: LConstants, flushed: Option<IOId>, i: int)
    requires
        tl_ok(tl, c), early_ok(tl), settled_now(tl, flushed), 0 <= i < tl.opens.len(),
        open_at(tl, i).early, releasable(open_at(tl, i).rel, flushed),
    ensures ahead_at(tl, c, i),
{
    let o = open_at(tl, i);
    assert(group_ok_at(tl, c, i));
    assert forall|j: int| 0 <= j <= i implies segment_ok(replay(#[trigger] view_upto(tl, j)), c, o.opener, o.sets, o.sends, o.label) by {
        lemma_term_same(tl, flushed, i, j);
        lemma_reject_moves(replay(view_upto(tl, i)), replay(view_upto(tl, j)), c, o.opener, o.sets, o.sends, o.label);
    }
}

/// A settle keeps `sent_ahead`: `tl` released to `r1` (the sends of the tickets the flushed io
/// covers recorded), then the first `n` tickets of `r1` closed to `r`, which is settled. A ticket
/// recorded before keeps its property (the views past the closed prefix are the same); one
/// recorded by this settle gets it from `lemma_ahead`.
pub proof fn lemma_ahead_settle(tl: TLog, r1: TLog, r: TLog, c: LConstants, flushed: Option<IOId>, n: int)
    requires
        sent_ahead(tl, c),
        r1.opens == tl.opens, cert(r1) == cert(tl),
        forall|j: int| 0 <= j < tl.opens.len() ==> grp(#[trigger] open_at(r1, j)) == grp(open_at(tl, j)) && open_at(r1, j).dep == open_at(tl, j).dep
            && open_at(r1, j).rel == open_at(tl, j).rel && open_at(r1, j).early == open_at(tl, j).early,
        forall|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(r1, j)).sent is Some ==> open_at(tl, j).sent is Some || releasable(open_at(tl, j).rel, flushed),
        closed_front(r1, r, n),
        tl_ok(r, c), early_ok(r), settled_now(r, flushed),
    ensures sent_ahead(r, c),
{
    assert(same_front(tl, r1));
    assert forall|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).sent is Some && open_at(r, i).early implies ahead_at(r, c, i) by {
        assert(open_at(r, i) == open_at(r1, i + n));
        let o = open_at(r, i);
        assert(grp(open_at(r1, i + n)) == grp(open_at(tl, i + n)));
        if open_at(tl, i + n).sent is Some {
            assert(open_at(tl, i + n).early);
            assert(ahead_at(tl, c, i + n));
            assert forall|j: int| 0 <= j <= i implies segment_ok(replay(#[trigger] view_upto(r, j)), c, o.opener, o.sets, o.sends, o.label) by {
                lemma_closed_front_views(r1, r, n, j);
                lemma_same_front_views(tl, r1, j + n);
                assert(segment_ok(replay(view_upto(tl, j + n)), c, o.opener, o.sets, o.sends, o.label));
            }
        } else {
            assert(releasable(open_at(tl, i + n).rel, flushed));
            lemma_ahead(r, c, flushed, i);
        }
    }
}

/// The same for the whole clause.
pub proof fn lemma_ahead_ok_settle(tl: TLog, r1: TLog, r: TLog, c: LConstants, flushed: Option<IOId>, n: int)
    requires
        ahead_ok(tl, c), tl_ok2(r),
        r1.opens == tl.opens, cert(r1) == cert(tl),
        forall|j: int| 0 <= j < tl.opens.len() ==> grp(#[trigger] open_at(r1, j)) == grp(open_at(tl, j)) && open_at(r1, j).dep == open_at(tl, j).dep
            && open_at(r1, j).rel == open_at(tl, j).rel && open_at(r1, j).early == open_at(tl, j).early,
        forall|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(r1, j)).sent is Some ==> open_at(tl, j).sent is Some || releasable(open_at(tl, j).rel, flushed),
        closed_front(r1, r, n),
        tl_ok(r, c), settled_now(r, flushed),
    ensures ahead_ok(r, c),
{
    reveal(ahead_ok);
    lemma_ahead_settle(tl, r1, r, c, flushed, n);
}

/// [O12] Every message sent is certified, or it is a recorded send of a ticket that is still open;
/// if that ticket is early, its action holds from the certified state (and after any prefix of
/// the tickets before it).
pub proof fn theorem_sent_ahead(tl: TLog, c: LConstants)
    requires ahead_ok(tl, c),
    ensures
        forall|m: LRaftMessage| #[trigger] raw_recorded(tl, m) ==> recorded(cert(tl), m)
            || exists|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && send_msgs(open_at(tl, i).sends).contains(m)
                && (open_at(tl, i).early ==> ahead_at(tl, c, i)),
{
    reveal(ahead_ok);
    assert forall|m: LRaftMessage| #[trigger] raw_recorded(tl, m) implies recorded(cert(tl), m)
        || exists|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && send_msgs(open_at(tl, i).sends).contains(m)
            && (open_at(tl, i).early ==> ahead_at(tl, c, i)) by {
        if !recorded(cert(tl), m) {
            let i = choose|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && send_msgs(open_at(tl, i).sends).contains(m);
            assert(open_at(tl, i).early ==> ahead_at(tl, c, i));
        }
    }
}

/// With no open ticket the clause is the accounting alone.
pub proof fn lemma_ahead_no_opens(tl: TLog, c: LConstants)
    requires tl.opens.len() == 0, forall|m: LRaftMessage| #[trigger] raw_recorded(tl, m) ==> recorded(cert(tl), m),
    ensures ahead_ok(tl, c),
{
    reveal(ahead_ok);
}

/// [O12-2, first piece] The term never decreases across an action of the specification: a step
/// that leaves the term where it was opens no term-changing ticket.
pub proof fn lemma_action_term_mono(label: ActionLabel, s: LState, s2: LState, c: LConstants, sent: Seq<LRaftMessage>)
    requires crate::protocol::RaftOR::ghost_log::action_holds(label, s, s2, c, sent),
    ensures s2.current_term >= s.current_term,
{
}

/// [O12-2] The labels whose action the specification lets raise the term: the election timeout, the
/// step down, and the actions that take a message at a higher term in one step (a grant, the
/// follower's append family, a snapshot install). The port always steps down first, so of these
/// only `Timeout` and `StepDown` tickets change the term; for the others a site shows it.
pub open spec fn may_raise_term(label: ActionLabel) -> bool {
    label is Timeout || label is StepDown || label is GrantVote || label is FollowerAppendEntries || label is FollowerHeartbeat
        || label is FollowerStaleAppend || label is RejectAppendEntries || label is InstallSnapshot
}

/// [O12-2] Every other action of the specification leaves the term where it was.
pub proof fn lemma_label_keeps_term(label: ActionLabel, s: LState, s2: LState, c: LConstants, sent: Seq<LRaftMessage>)
    requires
        crate::protocol::RaftOR::ghost_log::action_holds(label, s, s2, c, sent),
        !may_raise_term(label),
    ensures s2.current_term == s.current_term,
{
}

} // verus!

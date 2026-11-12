//! [O12-3] What a restart may keep (`docs/ghost-log/openraft/roadmap.md` §0.5).
//!
//! The restart's certificate is the open tickets up to the first one that claims durability and is
//! not covered by the durable io. A ticket claims durability when `LRestart` keeps what it wrote:
//! the term and the vote (a step down, a grant, a campaign), the durable length (a follower's
//! append, a snapshot install). Every other ticket writes only what `LRestart` cuts or resets.
//!
//! - `claims(o)`: the label is one the specification lets raise the term (`may_raise_term`: these
//!   are the vote and the follower's actions) and the ticket writes something.
//! - (LC, `last_claim_sent`) the last open claiming ticket has its sends recorded, or the node is a
//!   follower.
//! - (PS, `plain_ok`) a *plain* open ticket (sent at its step, has sends, its label is none of the
//!   vote's and the follower's, nor `ShareCommit`): between any open claiming ticket before it and
//!   the ticket there is a claiming ticket whose sends are out.
//!
//! "Out" is `rel` none (sent at the step) or the sends recorded. The plain tickets are the leader's.
//! What is neither claiming nor plain nor early stays under the restart's assumed row: a
//! follower's action that writes nothing and is sent (an append refusal, a snapshot refusal, the
//! snapshot reply), and the pre-vote's `ShareCommit`.
//!
//! With (R1) "an open claiming ticket whose sends are recorded is covered by the durable io" (the
//! host sends the campaign's request after `SaveVote`: K row 28, read at the crash), PS puts every
//! such ticket in the certificate: the claiming ticket before it is covered, so is everything
//! before that one (the dependencies are monotone), and nothing claiming lies between.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay};
use crate::ports::openraft::coupling::tickets::{TLog, Open, open_at, view, view_upto, cert, grp, tl_ok, deps_mono, releasable, lemma_releasable_below, group_ok_at, lemma_fold_ok,
    raw_recorded, lemma_send_msgs_member, lemma_send_msgs_len};
use crate::ports::openraft::coupling::gstate::{recorded, lemma_recorded_prefix};
use crate::ports::openraft::coupling::ahead::{sends_acc, sent_open, early_ok, sent_ahead, ahead_at};
use crate::protocol::RaftOR::ghost_log::{log_inv, wf as log_wf, routed, fully_closed, RaftOrP};
use crate::protocol::ghost_log_tickets_bridge::{seq_disc, canonical};
use crate::ports::openraft::coupling::ahead::{may_raise_term, closed_front, lemma_closed_front_views};
use crate::ports::openraft::coupling::cover::{front_kept, lemma_front_views};
use crate::ports::openraft::coupling::segment::{segment, segment_ok, apply_sets, send_msgs, lemma_apply_sets_empty, lemma_segment, lemma_prefix_trans, lemma_prefix_refl};
use crate::ports::openraft::raft_state::IOId;

verus! {

/// The ticket claims durability: its label is a vote's or a follower's action, and it writes.
pub open spec fn claims(o: Open) -> bool {
    may_raise_term(o.label) && o.sets.len() > 0
}

/// [O12-3, S2] An action outside `may_raise_term` keeps a follower a follower.
pub proof fn lemma_label_keeps_follower(label: ActionLabel, s: LState, s2: LState, c: LConstants, sent: Seq<LRaftMessage>)
    requires
        crate::protocol::RaftOR::ghost_log::action_holds(label, s, s2, c, sent),
        !may_raise_term(label), s.role is Follower,
    ensures s2.role is Follower,
{
}

// ---------------------------------------------------------------
// The invariant
// ---------------------------------------------------------------

/// The ticket's sends are out: sent at the step, or recorded since.
pub open spec fn out(o: Open) -> bool { o.rel is None || o.sent is Some }

/// A claiming ticket whose sends are out.
pub open spec fn sent_claim(tl: TLog, k: int) -> bool { claims(open_at(tl, k)) && out(open_at(tl, k)) }

/// Every open claiming ticket before the `n`-th has a claiming ticket with its sends out between
/// it (included) and the `n`-th.
pub open spec fn behind_sent(tl: TLog, n: int) -> bool {
    forall|j: int| 0 <= j < n && claims(#[trigger] open_at(tl, j)) ==> exists|k: int| j <= k < n && #[trigger] sent_claim(tl, k)
}

/// Sent at its step, with sends, by an action that is none of the vote's and the follower's (and
/// not the pre-vote's commit share): a leader's ticket.
pub open spec fn plain(o: Open) -> bool {
    o.rel is None && o.sends.len() > 0 && !may_raise_term(o.label) && !(o.label is ShareCommit)
}

/// (LC)
pub open spec fn last_claim_sent(tl: TLog) -> bool {
    behind_sent(tl, tl.opens.len() as int) || replay(view(tl)).role is Follower
}

/// (PS)
pub open spec fn plain_ok(tl: TLog) -> bool {
    forall|i: int| 0 <= i < tl.opens.len() && plain(#[trigger] open_at(tl, i)) ==> behind_sent(tl, i)
}

/// [O12-3] What a restart may keep (a clause of `RaftState::log_ok`). Opaque: one atom.
#[verifier::opaque]
pub open spec fn keep_ok(tl: TLog) -> bool {
    &&& last_claim_sent(tl)
    &&& plain_ok(tl)
}

pub proof fn lemma_keep_no_opens(tl: TLog)
    requires tl.opens.len() == 0,
    ensures keep_ok(tl),
{
    reveal(keep_ok);
}

// ---------------------------------------------------------------
// The ticket operations
// ---------------------------------------------------------------

/// The old tickets keep their groups, release ios and sent sends, at their places.
pub open spec fn front_out(tl: TLog, r: TLog) -> bool {
    &&& front_kept(tl, r)
    &&& forall|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some ==> open_at(r, i).sent is Some
}

proof fn lemma_behind_front(tl: TLog, r: TLog, n: int)
    requires front_out(tl, r), 0 <= n <= tl.opens.len(), behind_sent(tl, n),
    ensures behind_sent(r, n),
{
    assert forall|j: int| 0 <= j < n && claims(#[trigger] open_at(r, j)) implies exists|k: int| j <= k < n && #[trigger] sent_claim(r, k) by {
        assert(grp(open_at(r, j)) == grp(open_at(tl, j)));
        assert(claims(open_at(tl, j)));
        let k = choose|k: int| j <= k < n && #[trigger] sent_claim(tl, k);
        assert(grp(open_at(r, k)) == grp(open_at(tl, k)) && open_at(r, k).rel == open_at(tl, k).rel);
        assert(sent_claim(r, k));
    }
}

/// A release or a mark: the same tickets, more sends out, the same view.
pub proof fn lemma_keep_front(tl: TLog, r: TLog)
    requires keep_ok(tl), front_out(tl, r), r.opens.len() == tl.opens.len(), view(r) == view(tl),
    ensures keep_ok(r),
{
    reveal(keep_ok);
    if behind_sent(tl, tl.opens.len() as int) { lemma_behind_front(tl, r, tl.opens.len() as int); }
    assert forall|i: int| 0 <= i < r.opens.len() && plain(#[trigger] open_at(r, i)) implies behind_sent(r, i) by {
        assert(grp(open_at(r, i)) == grp(open_at(tl, i)) && open_at(r, i).rel == open_at(tl, i).rel);
        assert(plain(open_at(tl, i)));
        lemma_behind_front(tl, r, i);
    }
}

proof fn lemma_behind_closed(tl: TLog, r: TLog, n: int, p: int)
    requires closed_front(tl, r, n), 0 <= p <= r.opens.len(), behind_sent(tl, p + n),
    ensures behind_sent(r, p),
{
    assert forall|i: int| 0 <= i < r.opens.len() implies #[trigger] open_at(r, i) == open_at(tl, i + n) by {}
    assert forall|j: int| 0 <= j < p && claims(#[trigger] open_at(r, j)) implies exists|k: int| j <= k < p && #[trigger] sent_claim(r, k) by {
        assert(claims(open_at(tl, j + n)));
        let k = choose|k: int| j + n <= k < p + n && #[trigger] sent_claim(tl, k);
        assert(open_at(r, k - n) == open_at(tl, k));
        assert(sent_claim(r, k - n));
    }
}

/// The first `n` open tickets closed.
pub proof fn lemma_keep_closed(tl: TLog, r: TLog, n: int)
    requires keep_ok(tl), closed_front(tl, r, n),
    ensures keep_ok(r),
{
    reveal(keep_ok);
    assert forall|i: int| 0 <= i < r.opens.len() implies #[trigger] open_at(r, i) == open_at(tl, i + n) by {}
    lemma_closed_front_views(tl, r, n, r.opens.len() as int);
    assert(tl.opens.take(tl.opens.len() as int) =~= tl.opens);
    assert(r.opens.take(r.opens.len() as int) =~= r.opens);
    assert(view(r) == view(tl));
    if behind_sent(tl, tl.opens.len() as int) { lemma_behind_closed(tl, r, n, r.opens.len() as int); }
    assert forall|i: int| 0 <= i < r.opens.len() && plain(#[trigger] open_at(r, i)) implies behind_sent(r, i) by {
        assert(plain(open_at(tl, i + n)));
        lemma_behind_closed(tl, r, n, i);
    }
}

/// A settle: a release, then the leading tickets closed.
pub proof fn lemma_keep_settle(tl: TLog, r1: TLog, r: TLog, n: int)
    requires
        keep_ok(tl),
        r1.opens == tl.opens, cert(r1) == cert(tl), view(r1) == view(tl),
        forall|j: int| 0 <= j < tl.opens.len() ==> grp(#[trigger] open_at(r1, j)) == grp(open_at(tl, j)) && open_at(r1, j).dep == open_at(tl, j).dep
            && open_at(r1, j).rel == open_at(tl, j).rel && open_at(r1, j).early == open_at(tl, j).early,
        forall|j: int| 0 <= j < tl.opens.len() && (#[trigger] open_at(tl, j)).sent is Some ==> open_at(r1, j).sent is Some,
        closed_front(r1, r, n),
    ensures keep_ok(r),
{
    assert(front_out(tl, r1));
    lemma_keep_front(tl, r1);
    lemma_keep_closed(r1, r, n);
}

/// What a recording owes: a claiming ticket held on an io leaves the node a follower; a plain
/// ticket is recorded by a node that is not a follower.
pub open spec fn rec_keep_pre(s: LState, hold: Option<IOId>, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel) -> bool {
    &&& (may_raise_term(label) && sets.len() > 0 && hold is Some ==> apply_sets(s, sets).role is Follower)
    &&& (hold is None && sends.len() > 0 && !may_raise_term(label) && !(label is ShareCommit) ==> !(s.role is Follower))
}

/// One ticket opened behind a history with the invariant.
pub proof fn lemma_keep_recorded(tl: TLog, r1: TLog, c: LConstants, hold: Option<IOId>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel)
    requires
        keep_ok(tl), rec_keep_pre(replay(view(tl)), hold, sets, sends, label),
        cert(r1) == cert(tl), r1.opens.len() == tl.opens.len() + 1,
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] r1.opens[i] == tl.opens[i] && grp(open_at(r1, i)) == grp(open_at(tl, i)) && open_at(r1, i).dep == open_at(tl, i).dep
            && open_at(r1, i).rel == open_at(tl, i).rel && open_at(r1, i).sent == open_at(tl, i).sent,
        grp(open_at(r1, tl.opens.len() as int)) == (opener, sets, sends, label), open_at(r1, tl.opens.len() as int).rel == hold,
        replay(view(r1)) == apply_sets(replay(view(tl)), sets),
        segment_ok(replay(view(tl)), c, opener, sets, sends, label),
    ensures keep_ok(r1),
{
    reveal(keep_ok);
    let t0 = tl.opens.len() as int;
    let o = open_at(r1, t0);
    let s = replay(view(tl));
    assert(front_out(tl, r1));
    // the old claims and the old plain tickets, as they were
    assert forall|i: int| 0 <= i < t0 && plain(#[trigger] open_at(r1, i)) implies behind_sent(r1, i) by {
        assert(plain(open_at(tl, i)));
        lemma_behind_front(tl, r1, i);
    }
    if behind_sent(tl, t0) {
        lemma_behind_front(tl, r1, t0);
        assert(behind_sent(r1, t0));
    }
    // the new ticket, if plain: the node is not a follower, so the last claiming ticket's sends are out
    if plain(o) { assert(behind_sent(r1, t0)); }
    // (LC)
    if claims(o) {
        if hold is None {
            assert(sent_claim(r1, t0));
            assert forall|j: int| 0 <= j < t0 + 1 && claims(#[trigger] open_at(r1, j)) implies exists|k: int| j <= k < t0 + 1 && #[trigger] sent_claim(r1, k) by {}
        }
    } else {
        if behind_sent(tl, t0) {
            assert forall|j: int| 0 <= j < t0 + 1 && claims(#[trigger] open_at(r1, j)) implies exists|k: int| j <= k < t0 + 1 && #[trigger] sent_claim(r1, k) by {
                let k = choose|k: int| j <= k < t0 && #[trigger] sent_claim(r1, k);
            }
        } else {
            // a follower stays a follower: the label is outside `may_raise_term`, or the ticket writes nothing
            if may_raise_term(label) {
                assert(sets =~= Seq::<(LogField, LogValue)>::empty());
                lemma_apply_sets_empty(s);
            } else {
                lemma_label_keeps_follower(label, s, apply_sets(s, sets), c, send_msgs(sends));
            }
        }
    }
}

/// A suffix opened as tickets (`tl_extend`), all held on the same io: sent at the step by a node
/// that is not a follower (the leader's batch, its sends), or held on an io by a node the step
/// leaves a follower (the follower's components). No label of the new tickets is needed: sent at
/// the step, a claiming one among them has its sends out.
pub proof fn lemma_keep_extended(tl: TLog, r: TLog, rel: Option<IOId>)
    requires
        keep_ok(tl), front_kept(tl, r),
        forall|i: int| 0 <= i < tl.opens.len() ==> (#[trigger] open_at(r, i)).sent == open_at(tl, i).sent,
        forall|i: int| tl.opens.len() <= i < r.opens.len() ==> (#[trigger] open_at(r, i)).rel == rel,
        rel is None ==> !(replay(view(tl)).role is Follower),
        rel is Some ==> replay(view(r)).role is Follower,
    ensures keep_ok(r),
{
    reveal(keep_ok);
    let t0 = tl.opens.len() as int;
    assert(front_out(tl, r));
    assert forall|i: int| 0 <= i < t0 && plain(#[trigger] open_at(r, i)) implies behind_sent(r, i) by {
        assert(grp(open_at(r, i)) == grp(open_at(tl, i)) && open_at(r, i).rel == open_at(tl, i).rel);
        assert(plain(open_at(tl, i)));
        lemma_behind_front(tl, r, i);
    }
    if rel is None {
        lemma_behind_front(tl, r, t0);
        assert forall|p: int| t0 <= p <= r.opens.len() implies #[trigger] behind_sent(r, p) by {
            assert forall|j: int| 0 <= j < p && claims(#[trigger] open_at(r, j)) implies exists|k: int| j <= k < p && #[trigger] sent_claim(r, k) by {
                if j < t0 {
                    let k = choose|k: int| j <= k < t0 && #[trigger] sent_claim(r, k);
                } else {
                    assert(sent_claim(r, j));
                }
            }
        }
        assert(behind_sent(r, r.opens.len() as int));
    }
}

// ---------------------------------------------------------------
// The theorem
// ---------------------------------------------------------------

/// (R1) An open claiming ticket whose sends are out is covered by the durable io: the host sends a
/// campaign's request after the vote is saved (K row 28), read at the crash.
pub open spec fn out_claims_durable(tl: TLog, io: Option<IOId>) -> bool {
    forall|k: int| 0 <= k < tl.opens.len() && #[trigger] sent_claim(tl, k) ==> releasable(open_at(tl, k).dep, io)
}

/// [O12-3] A plain open ticket has no claiming ticket before it that the durable io does not
/// cover: it lies in the prefix a restart may keep (the open tickets up to the first claiming one
/// the durable io does not cover).
pub proof fn theorem_plain_kept(tl: TLog, c: LConstants, io: Option<IOId>, i: int)
    requires
        tl_ok(tl, c), keep_ok(tl), out_claims_durable(tl, io),
        0 <= i < tl.opens.len(), plain(open_at(tl, i)),
    ensures
        forall|j: int| 0 <= j <= i && claims(#[trigger] open_at(tl, j)) ==> releasable(open_at(tl, j).dep, io),
{
    reveal(keep_ok);
    assert(behind_sent(tl, i));
    assert forall|j: int| 0 <= j <= i && claims(#[trigger] open_at(tl, j)) implies releasable(open_at(tl, j).dep, io) by {
        assert(j < i);
        let k = choose|k: int| j <= k < i && #[trigger] sent_claim(tl, k);
        assert(deps_mono(tl));
        if j < k { assert(crate::ports::openraft::coupling::tickets::dep_le(open_at(tl, j).dep, open_at(tl, k).dep)); lemma_releasable_below(open_at(tl, j).dep, open_at(tl, k).dep, io); }
    }
}

// ---------------------------------------------------------------
// The restart's certificate
// ---------------------------------------------------------------

/// The first open ticket from `i` on that claims durability and the durable io does not cover.
pub open spec fn keep_from(tl: TLog, io: Option<IOId>, i: int) -> int
    decreases tl.opens.len() - i,
{
    if i < 0 || i >= tl.opens.len() || (claims(open_at(tl, i)) && !releasable(open_at(tl, i).dep, io)) { i } else { keep_from(tl, io, i + 1) }
}

/// How many leading open tickets a restart keeps: up to the first that claims durability and is
/// not covered by the durable io.
pub open spec fn keep_count(tl: TLog, io: Option<IOId>) -> int { keep_from(tl, io, 0) }

pub proof fn lemma_keep_from(tl: TLog, io: Option<IOId>, i: int)
    requires 0 <= i <= tl.opens.len(),
    ensures
        i <= keep_from(tl, io, i) <= tl.opens.len(),
        forall|j: int| i <= j < keep_from(tl, io, i) ==> !(claims(#[trigger] open_at(tl, j)) && !releasable(open_at(tl, j).dep, io)),
        keep_from(tl, io, i) < tl.opens.len() ==> claims(open_at(tl, keep_from(tl, io, i))) && !releasable(open_at(tl, keep_from(tl, io, i)).dep, io),
    decreases tl.opens.len() - i,
{
    if i < tl.opens.len() && !(claims(open_at(tl, i)) && !releasable(open_at(tl, i).dep, io)) { lemma_keep_from(tl, io, i + 1); }
}

pub proof fn lemma_keep_count(tl: TLog, io: Option<IOId>)
    ensures
        0 <= keep_count(tl, io) <= tl.opens.len(),
        forall|j: int| 0 <= j < keep_count(tl, io) ==> !(claims(#[trigger] open_at(tl, j)) && !releasable(open_at(tl, j).dep, io)),
        keep_count(tl, io) < tl.opens.len() ==> claims(open_at(tl, keep_count(tl, io))) && !releasable(open_at(tl, keep_count(tl, io)).dep, io),
{
    lemma_keep_from(tl, io, 0);
}

/// The views of the open tickets grow by prefix.
pub proof fn lemma_view_upto_prefix(tl: TLog, c: LConstants, a: int, b: int)
    requires tl_ok(tl, c), 0 <= a <= b <= tl.opens.len(),
    ensures view_upto(tl, a).is_prefix_of(view_upto(tl, b)),
    decreases b - a,
{
    if a == b { lemma_prefix_refl(view_upto(tl, a)); } else {
        lemma_view_upto_prefix(tl, c, a, b - 1);
        let o = open_at(tl, b - 1);
        let l = view_upto(tl, b - 1);
        assert(group_ok_at(tl, c, b - 1));
        lemma_fold_ok(tl, c, b - 1);
        assert(tl.opens.take(b).drop_last() =~= tl.opens.take(b - 1));
        assert(tl.opens.take(b).last() == tl.opens[b - 1]);
        assert(view_upto(tl, b) == segment(l, o.opener, o.sets, o.sends, o.label));
        lemma_segment(l, o.opener, o.sets, o.sends, o.label, c);
        lemma_prefix_trans(view_upto(tl, a), l, view_upto(tl, b));
    }
}

/// An open ticket's sends are in the view of the tickets up to it and of any longer prefix.
pub proof fn lemma_group_in_view(tl: TLog, c: LConstants, i: int, n: int, k: int)
    requires tl_ok(tl, c), 0 <= i < n <= tl.opens.len(), 0 <= k < open_at(tl, i).sends.len(),
    ensures recorded(view_upto(tl, n), open_at(tl, i).sends[k].1),
{
    let o = open_at(tl, i);
    let l = view_upto(tl, i);
    assert(group_ok_at(tl, c, i));
    lemma_fold_ok(tl, c, i);
    assert(tl.opens.take(i + 1).drop_last() =~= tl.opens.take(i));
    assert(tl.opens.take(i + 1).last() == tl.opens[i]);
    assert(view_upto(tl, i + 1) == segment(l, o.opener, o.sets, o.sends, o.label));
    lemma_segment(l, o.opener, o.sets, o.sends, o.label, c);
    assert(recorded(view_upto(tl, i + 1), o.sends[k].1));
    lemma_view_upto_prefix(tl, c, i + 1, n);
    lemma_recorded_prefix(view_upto(tl, i + 1), view_upto(tl, n), o.sends[k].1);
}

/// An early ticket whose sends are recorded (`ahead.rs`): its action holds from the certified
/// state and after any prefix of the tickets before it.
pub open spec fn early_out(o: Open) -> bool { o.early && o.sent is Some }

/// `l` with the groups of the released early tickets among the open tickets `[a, b)` appended.
pub open spec fn with_early(tl: TLog, l: Seq<Entry>, a: int, b: int) -> Seq<Entry>
    decreases b - a,
{
    if b <= a { l } else {
        let p = with_early(tl, l, a, b - 1);
        let o = open_at(tl, b - 1);
        if early_out(o) { segment(p, o.opener, o.sets, o.sends, o.label) } else { p }
    }
}

/// [O12-3] The restart's certificate: the open tickets up to the first that claims durability and
/// is not covered by the durable io, then the released early tickets after it.
pub open spec fn keep_log(tl: TLog, io: Option<IOId>) -> Seq<Entry> {
    with_early(tl, view_upto(tl, keep_count(tl, io)), keep_count(tl, io), tl.opens.len() as int)
}

/// The kept prefix with the early tickets appended is a legal closed log with the prefix's state
/// (an early ticket writes nothing), and it holds every appended ticket's sends.
pub proof fn lemma_with_early(tl: TLog, c: LConstants, n: int, b: int)
    requires tl_ok(tl, c), early_ok(tl), sent_ahead(tl, c), 0 <= n <= b <= tl.opens.len(),
    ensures ({
        let l = with_early(tl, view_upto(tl, n), n, b);
        &&& log_inv(l, c) && log_wf(l) && routed(l) && fully_closed(l)
        &&& seq_disc::<RaftOrP>(l) && canonical::<RaftOrP>(l)
        &&& replay(l) == replay(view_upto(tl, n))
        &&& view_upto(tl, n).is_prefix_of(l)
        &&& forall|i: int, k: int| #![trigger open_at(tl, i).sends[k]] n <= i < b && early_out(open_at(tl, i)) && 0 <= k < open_at(tl, i).sends.len()
            ==> recorded(l, open_at(tl, i).sends[k].1)
    }),
    decreases b - n,
{
    let base = view_upto(tl, n);
    if b == n {
        lemma_fold_ok(tl, c, n);
        lemma_prefix_refl(base);
    } else {
        lemma_with_early(tl, c, n, b - 1);
        let p = with_early(tl, base, n, b - 1);
        let o = open_at(tl, b - 1);
        let l = with_early(tl, base, n, b);
        if early_out(o) {
            assert(ahead_at(tl, c, b - 1));
            assert(segment_ok(replay(view_upto(tl, n)), c, o.opener, o.sets, o.sends, o.label));
            lemma_segment(p, o.opener, o.sets, o.sends, o.label, c);
            assert(o.sets =~= Seq::<(LogField, LogValue)>::empty());
            lemma_apply_sets_empty(replay(p));
            lemma_prefix_trans(base, p, l);
            assert forall|i: int, k: int| #![trigger open_at(tl, i).sends[k]] n <= i < b && early_out(open_at(tl, i)) && 0 <= k < open_at(tl, i).sends.len()
                implies recorded(l, open_at(tl, i).sends[k].1) by {
                if i < b - 1 { lemma_recorded_prefix(p, l, open_at(tl, i).sends[k].1); }
            }
        }
    }
}

/// The residue: an open ticket beyond what the restart keeps whose sends are recorded and that is
/// neither claiming nor plain nor early has its messages in the certificate. These are the
/// snapshot refusal (released ahead on the vote's io) and a follower's sends at the step that
/// write nothing (an append refusal, the snapshot reply, the pre-vote's commit share).
pub open spec fn residue_ok(tl: TLog, io: Option<IOId>) -> bool {
    forall|i: int, k: int| #![trigger open_at(tl, i).sends[k]]
        keep_count(tl, io) <= i < tl.opens.len() && open_at(tl, i).sent is Some && !plain(open_at(tl, i)) && !claims(open_at(tl, i)) && !open_at(tl, i).early
            && 0 <= k < open_at(tl, i).sends.len()
        ==> recorded(keep_log(tl, io), open_at(tl, i).sends[k].1)
}

/// [O12-3] Every message sent is in the restart's certificate, given R1 and the residue: a claiming
/// ticket whose sends are out is covered (R1), so it and everything before it are kept; a plain
/// ticket has only covered claiming tickets before it (`theorem_plain_kept`), so it is kept; a
/// released early ticket is appended.
pub proof fn theorem_restart_sends(tl: TLog, c: LConstants, io: Option<IOId>)
    requires tl_ok(tl, c), sends_acc(tl), early_ok(tl), sent_ahead(tl, c), keep_ok(tl), out_claims_durable(tl, io), residue_ok(tl, io),
    ensures forall|m: LRaftMessage| #[trigger] raw_recorded(tl, m) ==> recorded(keep_log(tl, io), m),
{
    let n = keep_count(tl, io);
    let kl = keep_log(tl, io);
    lemma_keep_count(tl, io);
    lemma_with_early(tl, c, n, tl.opens.len() as int);
    assert forall|m: LRaftMessage| #[trigger] raw_recorded(tl, m) implies recorded(kl, m) by {
        if recorded(cert(tl), m) {
            lemma_fold_ok(tl, c, n);
            lemma_recorded_prefix(cert(tl), view_upto(tl, n), m);
            lemma_recorded_prefix(view_upto(tl, n), kl, m);
        } else {
            assert(sent_open(tl, m));
            let i = choose|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && send_msgs(open_at(tl, i).sends).contains(m);
            let o = open_at(tl, i);
            lemma_send_msgs_len(o.sends);
            let k = choose|k: int| 0 <= k < send_msgs(o.sends).len() && send_msgs(o.sends)[k] == m;
            lemma_send_msgs_member(o.sends, k);
            if i < n {
                lemma_group_in_view(tl, c, i, n, k);
                lemma_recorded_prefix(view_upto(tl, n), kl, m);
            } else {
                // beyond the kept prefix: not claiming-and-out (R1 would cover the first uncovered claiming ticket), not plain
                if claims(o) {
                    assert(sent_claim(tl, i));
                    assert(releasable(o.dep, io));
                    assert(deps_mono(tl));
                    if n < i { assert(crate::ports::openraft::coupling::tickets::dep_le(open_at(tl, n).dep, open_at(tl, i).dep)); lemma_releasable_below(open_at(tl, n).dep, o.dep, io); }
                    assert(false);
                }
                if plain(o) {
                    theorem_plain_kept(tl, c, io, i);
                    assert(claims(open_at(tl, n)));
                    assert(false);
                }
                assert(recorded(kl, o.sends[k].1));
            }
        }
    }
}

} // verus!

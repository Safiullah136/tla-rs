//! [O12-2] Coverage of the early sends (`docs/ghost-log/openraft/roadmap.md` §0.5): a vote refusal's
//! ticket is always one `ahead.rs` may mark early.
//!
//! `can_mark` asks that every earlier open ticket that changes the term has a dependency the
//! refusal's release io (`IOId::new(vote)`) covers. That holds because a term change is a vote
//! change, a vote change resets the accepted io to the new vote's io, and the vote only grows.
//! As an invariant over the ticket history, the current vote `v` and the accepted io:
//!
//! - the accepted io's vote part is at most `v`, or it is the io of the vote demoted at a restart
//!   (`RaftState::wf`'s clause, restated here so that a recording has it);
//! - (J1, `deps_below`) the same for every open ticket's dependency;
//! - (J2, `raises_below`) every open ticket that changes the term has `dep ⪯ IOId::new(v)`;
//! - (`rejects_early`) every open `RejectVote` ticket is marked early.
//!
//! J1 is what a term-changing recording needs of the tickets before it: the vote has just grown
//! strictly, so every earlier dependency is below the new vote's io in the full order
//! (`lemma_cover_raise`, `all_below`). The full-order statement "every dependency is at most the
//! accepted io" is not available: `accept_log_io` checks the vote part only.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay};
use crate::ports::openraft::coupling::tickets::{TLog, open_at, view, view_upto, cert, grp, dep_le, io_le, lemma_fold_opens_same, lemma_io_le_refl};
use crate::ports::openraft::coupling::ahead::{term_at, can_mark, closed_front, lemma_closed_front_views, may_raise_term, lemma_label_keeps_term};
use crate::ports::openraft::coupling::segment::{segment, segment_ok, apply_sets, send_msgs};
use crate::ports::openraft::coupling::gstate::next_dep;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::type_config::alias::VoteOf;
use crate::ports::openraft::shims::verus_glue::{io_vote_le, io_demoted, is_le};
use crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec;

verus! {

// ---------------------------------------------------------------
// The invariant
// ---------------------------------------------------------------

/// The io's vote part is at most the vote, or the io is the stored vote's of a demoted vote.
pub open spec fn dvl(d: Option<IOId>, v: VoteOf) -> bool {
    io_vote_le(d, IOId::of_vote_spec(v)) || io_demoted(d, v)
}

/// (J1) Every open ticket's dependency has a vote part at most the vote.
pub open spec fn deps_below(tl: TLog, v: VoteOf) -> bool {
    forall|i: int| 0 <= i < tl.opens.len() ==> dvl((#[trigger] open_at(tl, i)).dep, v)
}

/// (J2) Every open ticket that changes the term has a dependency the vote's io covers.
pub open spec fn raises_below(tl: TLog, v: VoteOf) -> bool {
    forall|i: int| 0 <= i < tl.opens.len() && term_at(tl, i) != term_at(tl, i + 1) ==> dep_le((#[trigger] open_at(tl, i)).dep, Some(IOId::of_vote_spec(v)))
}

/// Every open vote refusal is marked early.
pub open spec fn rejects_early(tl: TLog) -> bool {
    forall|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).label is RejectVote ==> open_at(tl, i).early
}

/// [O12-2] The coverage invariant (a clause of `RaftState::log_ok`, at the state's vote and accepted io).
/// Opaque: one atom for the steps that only carry it.
#[verifier::opaque]
pub open spec fn cover_ok(tl: TLog, v: VoteOf, acc: Option<IOId>) -> bool {
    &&& dvl(acc, v)
    &&& deps_below(tl, v)
    &&& raises_below(tl, v)
    &&& rejects_early(tl)
}

/// Every open ticket's dependency is covered by the vote's io, in the full order: what holds right
/// after the vote grew strictly, and what a term-changing recording needs.
#[verifier::opaque]
pub open spec fn all_below(tl: TLog, v: VoteOf) -> bool {
    forall|i: int| 0 <= i < tl.opens.len() ==> dep_le((#[trigger] open_at(tl, i)).dep, Some(IOId::of_vote_spec(v)))
}

// ---------------------------------------------------------------
// The vote grows
// ---------------------------------------------------------------

/// An io bounded by a vote is below the io of a strictly greater vote, in the full order.
pub proof fn lemma_dvl_raise(d: Option<IOId>, v: VoteOf, nv: VoteOf)
    requires
        dvl(d, v),
        ref_vote_cmp_spec(nv.leader_id, nv.committed, v.leader_id, v.committed) == Some(core::cmp::Ordering::Greater),
    ensures
        dep_le(d, Some(IOId::of_vote_spec(nv))),
        dvl(d, nv),
{
    let onv = IOId::of_vote_spec(nv);
    assert(onv.io_vote_parts() == (nv.leader_id, nv.committed));
    assert(onv.last_log_id_spec() is None);
    if let Some(x) = d {
        let (a, ac) = x.io_vote_parts();
        if io_vote_le(d, IOId::of_vote_spec(v)) {
            assert(IOId::of_vote_spec(v).io_vote_parts() == (v.leader_id, v.committed));
            assert(is_le(ref_vote_cmp_spec(a, ac, v.leader_id, v.committed)));
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_gt_trans(nv.leader_id, nv.committed, v.leader_id, v.committed, a, ac);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(a, ac, nv.leader_id, nv.committed);
            assert(ref_vote_cmp_spec(a, ac, nv.leader_id, nv.committed) == Some(core::cmp::Ordering::Less));
            assert(io_le(x, onv));
        } else {
            assert(!v.committed) by { reveal(io_demoted); }
            crate::ports::openraft::shims::verus_glue::lemma_io_demoted_accept(d, v, nv);
            crate::ports::openraft::shims::verus_glue::lemma_io_id_order(onv, x);
            if d == Some(onv) { lemma_io_le_refl(x); }
            assert(io_le(x, onv));
        }
        crate::ports::openraft::shims::verus_glue::lemma_io_id_order(x, onv);
        assert(io_vote_le(d, onv));
    }
}

/// The vote grew strictly: the invariant holds at the new vote (and whatever accepted io that vote
/// bounds), and every open dependency is below the new vote's io.
pub proof fn lemma_cover_raise(tl: TLog, v: VoteOf, acc: Option<IOId>, nv: VoteOf, nacc: Option<IOId>)
    requires
        cover_ok(tl, v, acc),
        ref_vote_cmp_spec(nv.leader_id, nv.committed, v.leader_id, v.committed) == Some(core::cmp::Ordering::Greater),
        dvl(nacc, nv),
    ensures
        cover_ok(tl, nv, nacc),
        all_below(tl, nv),
{
    reveal(cover_ok);
    reveal(all_below);
    assert forall|i: int| 0 <= i < tl.opens.len() implies dvl((#[trigger] open_at(tl, i)).dep, nv) && dep_le(open_at(tl, i).dep, Some(IOId::of_vote_spec(nv))) by {
        lemma_dvl_raise(open_at(tl, i).dep, v, nv);
    }
}

/// The accepted io moved under the same vote.
pub proof fn lemma_cover_acc(tl: TLog, v: VoteOf, acc: Option<IOId>, nacc: Option<IOId>)
    requires cover_ok(tl, v, acc), dvl(nacc, v),
    ensures cover_ok(tl, v, nacc),
{
    reveal(cover_ok);
}

pub proof fn lemma_cover_parts(tl: TLog, v: VoteOf, acc: Option<IOId>)
    requires cover_ok(tl, v, acc),
    ensures dvl(acc, v), deps_below(tl, v), raises_below(tl, v), rejects_early(tl),
{
    reveal(cover_ok);
}

/// No open ticket: the invariant is the accepted io's bound.
pub proof fn lemma_cover_no_opens(tl: TLog, v: VoteOf, acc: Option<IOId>)
    requires tl.opens.len() == 0, dvl(acc, v),
    ensures cover_ok(tl, v, acc),
{
    reveal(cover_ok);
}

// ---------------------------------------------------------------
// The ticket operations
// ---------------------------------------------------------------

/// The old tickets keep their groups and dependencies at their places.
pub open spec fn front_kept(tl: TLog, r: TLog) -> bool {
    &&& cert(r) == cert(tl)
    &&& tl.opens.len() <= r.opens.len()
    &&& forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] r.opens[i] == tl.opens[i]
    &&& forall|i: int| 0 <= i < tl.opens.len() ==> grp(#[trigger] open_at(r, i)) == grp(open_at(tl, i)) && open_at(r, i).dep == open_at(tl, i).dep
}

pub proof fn lemma_front_views(tl: TLog, r: TLog, j: int)
    requires front_kept(tl, r), 0 <= j <= tl.opens.len(),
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

/// An operation that keeps the old tickets in front (a release, a mark, an opening): the invariant
/// survives when no old mark is lost and each new ticket is bounded, keeps the term or is covered,
/// and is early if it is a refusal.
pub proof fn lemma_cover_front(tl: TLog, r: TLog, v: VoteOf, acc: Option<IOId>)
    requires
        cover_ok(tl, v, acc), front_kept(tl, r),
        forall|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).early ==> open_at(r, i).early,
        forall|i: int| tl.opens.len() <= i < r.opens.len() ==> dvl((#[trigger] open_at(r, i)).dep, v),
        forall|i: int| tl.opens.len() <= i < r.opens.len() && term_at(r, i) != term_at(r, i + 1) ==> dep_le((#[trigger] open_at(r, i)).dep, Some(IOId::of_vote_spec(v))),
        forall|i: int| tl.opens.len() <= i < r.opens.len() && (#[trigger] open_at(r, i)).label is RejectVote ==> open_at(r, i).early,
    ensures cover_ok(r, v, acc),
{
    reveal(cover_ok);
    assert forall|i: int| 0 <= i < r.opens.len() implies dvl((#[trigger] open_at(r, i)).dep, v) by {
        if i < tl.opens.len() { assert(grp(open_at(r, i)) == grp(open_at(tl, i)) && open_at(r, i).dep == open_at(tl, i).dep); assert(dvl(open_at(tl, i).dep, v)); }
    }
    assert forall|i: int| 0 <= i < r.opens.len() && term_at(r, i) != term_at(r, i + 1) implies dep_le((#[trigger] open_at(r, i)).dep, Some(IOId::of_vote_spec(v))) by {
        if i < tl.opens.len() {
            lemma_front_views(tl, r, i);
            lemma_front_views(tl, r, i + 1);
            assert(grp(open_at(r, i)) == grp(open_at(tl, i)) && open_at(r, i).dep == open_at(tl, i).dep);
            assert(dep_le(open_at(tl, i).dep, Some(IOId::of_vote_spec(v))));
        }
    }
    assert forall|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).label is RejectVote implies open_at(r, i).early by {
        if i < tl.opens.len() { assert(grp(open_at(r, i)) == grp(open_at(tl, i))); assert(open_at(tl, i).label is RejectVote); assert(open_at(tl, i).early); }
    }
}

/// The first `n` open tickets closed.
pub proof fn lemma_cover_closed(tl: TLog, r: TLog, n: int, v: VoteOf, acc: Option<IOId>)
    requires cover_ok(tl, v, acc), closed_front(tl, r, n),
    ensures cover_ok(r, v, acc),
{
    reveal(cover_ok);
    assert forall|i: int| 0 <= i < r.opens.len() implies #[trigger] open_at(r, i) == open_at(tl, i + n) by {}
    assert forall|i: int| 0 <= i < r.opens.len() implies dvl((#[trigger] open_at(r, i)).dep, v) by {
        assert(dvl(open_at(tl, i + n).dep, v));
    }
    assert forall|i: int| 0 <= i < r.opens.len() && term_at(r, i) != term_at(r, i + 1) implies dep_le((#[trigger] open_at(r, i)).dep, Some(IOId::of_vote_spec(v))) by {
        lemma_closed_front_views(tl, r, n, i);
        lemma_closed_front_views(tl, r, n, i + 1);
        assert(dep_le(open_at(tl, i + n).dep, Some(IOId::of_vote_spec(v))));
    }
    assert forall|i: int| 0 <= i < r.opens.len() && (#[trigger] open_at(r, i)).label is RejectVote implies open_at(r, i).early by {
        assert(open_at(tl, i + n).early);
    }
}

/// A settle: a release that keeps every ticket's group, dependency and mark, then the leading
/// tickets closed.
pub proof fn lemma_cover_settle(tl: TLog, r1: TLog, r: TLog, n: int, v: VoteOf, acc: Option<IOId>)
    requires
        cover_ok(tl, v, acc),
        r1.opens == tl.opens, cert(r1) == cert(tl),
        forall|j: int| 0 <= j < tl.opens.len() ==> grp(#[trigger] open_at(r1, j)) == grp(open_at(tl, j)) && open_at(r1, j).dep == open_at(tl, j).dep
            && open_at(r1, j).early == open_at(tl, j).early,
        closed_front(r1, r, n),
    ensures cover_ok(r, v, acc),
{
    assert(front_kept(tl, r1));
    assert forall|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).early implies open_at(r1, i).early by {
        assert(grp(open_at(r1, i)) == grp(open_at(tl, i)) && open_at(r1, i).early == open_at(tl, i).early);
    }
    lemma_cover_front(tl, r1, v, acc);
    lemma_cover_closed(r1, r, n, v, acc);
}

// ---------------------------------------------------------------
// A new ticket's dependency
// ---------------------------------------------------------------

/// The new ticket's dependency (the accepted io, or the last open ticket's) is bounded by the vote.
pub proof fn lemma_next_dep_dvl(tl: TLog, v: VoteOf, acc: Option<IOId>)
    requires cover_ok(tl, v, acc),
    ensures dvl(next_dep(tl, acc), v),
{
    reveal(cover_ok);
    if tl.opens.len() > 0 { assert(dvl(open_at(tl, tl.opens.len() - 1).dep, v)); }
}

/// With every open dependency below the vote's io and the accepted io being that io, so is the
/// new ticket's dependency: a term-changing recording is covered.
pub proof fn lemma_next_dep_below(tl: TLog, v: VoteOf)
    requires all_below(tl, v),
    ensures dep_le(next_dep(tl, Some(IOId::of_vote_spec(v))), Some(IOId::of_vote_spec(v))),
{
    reveal(all_below);
    lemma_io_le_refl(IOId::of_vote_spec(v));
    if tl.opens.len() > 0 { assert(dep_le(open_at(tl, tl.opens.len() - 1).dep, Some(IOId::of_vote_spec(v)))); }
}

// ---------------------------------------------------------------
// A recording, and coverage
// ---------------------------------------------------------------

/// What a recording owes the invariant, beside the invariant itself: the new ticket's dependency is
/// bounded by the vote; if its label is one the specification lets raise the term, it keeps the
/// term or its dependency is covered by the vote's io; a refusal writes nothing and is held on
/// the vote's io.
pub open spec fn rec_cover_pre(tl: TLog, v: VoteOf, dep: Option<IOId>, hold: Option<IOId>, sets: Seq<(LogField, LogValue)>, label: ActionLabel) -> bool {
    &&& dvl(dep, v)
    &&& (!may_raise_term(label) || apply_sets(replay(view(tl)), sets).current_term == replay(view(tl)).current_term || dep_le(dep, Some(IOId::of_vote_spec(v))))
    &&& (label is RejectVote ==> sets.len() == 0 && hold == Some(IOId::of_vote_spec(v)))
}

/// [O12-2] Coverage. A vote refusal that writes nothing and is held on the current vote's io, just
/// opened behind the tickets of a history with the invariant, can be marked early: every earlier
/// open ticket that changes the term has a dependency that io covers.
pub proof fn lemma_cover_can_mark(tl: TLog, r0: TLog, v: VoteOf, acc: Option<IOId>)
    requires
        cover_ok(tl, v, acc),
        cert(r0) == cert(tl), r0.opens.len() == tl.opens.len() + 1,
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] r0.opens[i] == tl.opens[i] && open_at(r0, i) == open_at(tl, i),
        open_at(r0, tl.opens.len() as int).label is RejectVote, open_at(r0, tl.opens.len() as int).sets.len() == 0, open_at(r0, tl.opens.len() as int).sent is None,
        open_at(r0, tl.opens.len() as int).rel == Some(IOId::of_vote_spec(v)),
    ensures can_mark(r0, tl.opens.len() as int),
{
    reveal(cover_ok);
    let t0 = tl.opens.len() as int;
    assert(front_kept(tl, r0)) by {
        assert forall|i: int| 0 <= i < tl.opens.len() implies grp(#[trigger] open_at(r0, i)) == grp(open_at(tl, i)) && open_at(r0, i).dep == open_at(tl, i).dep by { assert(r0.opens[i] == tl.opens[i]); }
    }
    assert forall|j: int| 0 <= j < t0 && term_at(r0, j) != term_at(r0, j + 1) implies dep_le((#[trigger] open_at(r0, j)).dep, open_at(r0, t0).rel) by {
        lemma_front_views(tl, r0, j);
        lemma_front_views(tl, r0, j + 1);
        assert(r0.opens[j] == tl.opens[j]);
        assert(dep_le(open_at(tl, j).dep, Some(IOId::of_vote_spec(v))));
    }
}

/// One ticket opened (and marked early if it is a refusal) behind a history with the invariant.
pub proof fn lemma_cover_recorded(tl: TLog, r1: TLog, c: LConstants, v: VoteOf, acc: Option<IOId>, dep: Option<IOId>, hold: Option<IOId>, opener: Entry,
    sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel)
    requires
        cover_ok(tl, v, acc), rec_cover_pre(tl, v, dep, hold, sets, label),
        cert(r1) == cert(tl), r1.opens.len() == tl.opens.len() + 1,
        forall|i: int| 0 <= i < tl.opens.len() ==> #[trigger] r1.opens[i] == tl.opens[i] && open_at(r1, i) == open_at(tl, i),
        grp(open_at(r1, tl.opens.len() as int)) == (opener, sets, sends, label), open_at(r1, tl.opens.len() as int).dep == dep,
        view(r1) == segment(view(tl), opener, sets, sends, label),
        replay(view(r1)) == apply_sets(replay(view(tl)), sets),
        segment_ok(replay(view(tl)), c, opener, sets, sends, label),
        label is RejectVote ==> open_at(r1, tl.opens.len() as int).early,
    ensures cover_ok(r1, v, acc),
{
    let t0 = tl.opens.len() as int;
    assert(front_kept(tl, r1)) by {
        assert forall|i: int| 0 <= i < tl.opens.len() implies grp(#[trigger] open_at(r1, i)) == grp(open_at(tl, i)) && open_at(r1, i).dep == open_at(tl, i).dep by { assert(r1.opens[i] == tl.opens[i]); }
    }
    assert forall|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).early implies open_at(r1, i).early by { assert(r1.opens[i] == tl.opens[i]); }
    lemma_front_views(tl, r1, t0);
    assert(tl.opens.take(t0) =~= tl.opens);
    assert(r1.opens.take(t0 + 1) =~= r1.opens);
    assert(view_upto(r1, t0) == view(tl));
    assert(view_upto(r1, t0 + 1) == view(r1));
    let s = replay(view(tl));
    if !may_raise_term(label) {
        lemma_label_keeps_term(label, s, apply_sets(s, sets), c, send_msgs(sends));
    }
    assert(term_at(r1, t0) != term_at(r1, t0 + 1) ==> dep_le(open_at(r1, t0).dep, Some(IOId::of_vote_spec(v))));
    lemma_cover_front(tl, r1, v, acc);
}

} // verus!

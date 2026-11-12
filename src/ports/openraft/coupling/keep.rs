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
use crate::ports::openraft::coupling::tickets::{TLog, Open, open_at, view, view_upto, cert, grp, tl_ok, deps_mono, releasable, lemma_releasable_below};
use crate::ports::openraft::coupling::ahead::{may_raise_term, closed_front, lemma_closed_front_views};
use crate::ports::openraft::coupling::cover::{front_kept, lemma_front_views};
use crate::ports::openraft::coupling::segment::{segment, segment_ok, apply_sets, send_msgs, lemma_apply_sets_empty};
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

} // verus!

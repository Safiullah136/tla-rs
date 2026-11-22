//! [TIO-5] The run theorem's spec-level core (docs/ghost-log/tikv/coupling.md §4.43). A store action's evidence names
//! facts of the world outside the store (`Ev`); the composition admits the action when those facts hold in the composed
//! state (`compose::ev_ok`). For the facts of the first slice (the classic commit path) the run theorem's argument is
//! one shape: each fact was made by an earlier segment and nothing in the run undoes it. This module states the facts,
//! what the slice's labels claim of them, and that the spec's steps keep them.
use vstd::prelude::*;
use super::model::*;
use super::safety::step_monotone;
use super::ghost_log::*;
use super::compose::ev_ok;

verus! {

/// [TIO-5] A fact outside the acting store that a label's evidence claims, of the kinds the first slice reads: the
/// transaction began, a snapshot timestamp was taken, a commit timestamp was issued for the transaction, the primary
/// authorized the transaction's commit at a timestamp, a timestamp is above the safe point.
pub enum Fact {
    Begun(int),
    Snap(int),
    Ticket(int, int),
    Commit(int, int),
    AboveSp(int),
}

/// [TIO-5] The fact holds in the spec's state.
pub open spec fn holds(s: State, f: Fact) -> bool {
    match f {
        Fact::Begun(t) => s.lower.dom().contains(t),
        Fact::Snap(ts) => s.snapshots.contains(ts),
        Fact::Ticket(t, ts) => s.tickets.dom().contains(t) && s.tickets[t] == ts,
        Fact::Commit(t, c) => s.commit_auth.dom().contains(t) && s.commit_auth[t] == c,
        Fact::AboveSp(t) => t > s.safe_point,
    }
}

/// [TIO-5] The only steps that can undo a fact of the slice: another ticket or an async decision for the transaction
/// (a ticket), an advance of the safe point (above it). The run theorem's run conditions exclude them where it matters.
pub open spec fn undoes(a: Action, f: Fact) -> bool {
    match f {
        Fact::Ticket(t, _) => (a matches Action::IssueCommit { txn, .. } && txn == t)
            || (a matches Action::DecideAsync { txn, .. } && txn == t),
        Fact::AboveSp(_) => a is AdvanceSafePoint,
        _ => false,
    }
}

/// [TIO-5] A spec step keeps every fact it does not undo: the transactions begun and the snapshots only grow, a commit
/// authority is the transaction's commit (`authority_sound`), which never changes (`step_monotone`).
pub proof fn lemma_step_keeps_fact(c: Config, s: State, a: Action, f: Fact)
    requires config_ok(c), inv(c, s), enabled(c, s, a), holds(s, f), !undoes(a, f),
    ensures holds(apply(c, s, a), f),
{
    step_monotone(c, s, a);
    let n = apply(c, s, a);
    match f {
        Fact::Commit(t, v) => {
            assert(s.commits.dom().contains(t) && s.commits[t] == v);
            assert(n.commits.dom().contains(t) && n.commits[t] == v);
        },
        _ => {},
    }
}

/// [TIO-5] The labels of the first slice: the classic commit path's store actions, with no evidence of the other kinds.
pub open spec fn slice_label(l: TLabel) -> bool {
    match l.action {
        Action::Prewrite { .. } => !l.ev.decided_against,
        Action::CommitPrimary { .. } => true,
        Action::ResolveCommit { .. } => true,
        Action::ObserveStatus { .. } => true,
        Action::ReadKey { .. } => true,
        _ => false,
    }
}

/// [TIO-5] The facts a slice label's evidence claims.
pub open spec fn claimed(l: TLabel, f: Fact) -> bool {
    match l.action {
        Action::Prewrite { txn: t, .. } => (l.ev.begun && f == Fact::Begun(t)) || (l.ev.above_sp && f == Fact::AboveSp(t)),
        Action::CommitPrimary { txn: t } => (l.ev.begun && f == Fact::Begun(t))
            || (l.ev.ticket is Some && f == Fact::Ticket(t, l.ev.ticket->Some_0)),
        Action::ResolveCommit { txn: t, .. } => l.ev.commit is Some && f == Fact::Commit(t, l.ev.commit->Some_0),
        Action::ObserveStatus { txn: t } => l.ev.begun && f == Fact::Begun(t),
        Action::ReadKey { read: r } => (l.ev.snapshot && f == Fact::Snap(r.ts)) || (l.ev.above_sp && f == Fact::AboveSp(r.ts)),
        _ => false,
    }
}

/// [TIO-5] A slice label is admitted wherever the facts it claims hold.
pub proof fn lemma_ev_ok_of_claims(cfg: TCfg, g: State, l: TLabel)
    requires slice_label(l), forall|f: Fact| #[trigger] claimed(l, f) ==> holds(g, f),
    ensures ev_ok(cfg, g, l),
{
    match l.action {
        Action::Prewrite { txn: t, .. } => {
            assert(claimed(l, Fact::Begun(t)) ==> holds(g, Fact::Begun(t)));
            assert(claimed(l, Fact::AboveSp(t)) ==> holds(g, Fact::AboveSp(t)));
        },
        Action::CommitPrimary { txn: t } => {
            assert(claimed(l, Fact::Begun(t)) ==> holds(g, Fact::Begun(t)));
            if l.ev.ticket is Some {
                assert(claimed(l, Fact::Ticket(t, l.ev.ticket->Some_0)));
            }
        },
        Action::ResolveCommit { txn: t, .. } => {
            if l.ev.commit is Some {
                assert(claimed(l, Fact::Commit(t, l.ev.commit->Some_0)));
            }
        },
        Action::ObserveStatus { txn: t } => {
            assert(claimed(l, Fact::Begun(t)) ==> holds(g, Fact::Begun(t)));
        },
        Action::ReadKey { read: r } => {
            assert(claimed(l, Fact::Snap(r.ts)) ==> holds(g, Fact::Snap(r.ts)));
            assert(claimed(l, Fact::AboveSp(r.ts)) ==> holds(g, Fact::AboveSp(r.ts)));
        },
        _ => {},
    }
}

} // verus!

//! [DS-M5] What the prewrite replies and the issued commit timestamps say of the system, in the form that stays true
//! (docs/ghost-log/tikv/dist-spec.md §7.8). Stated on the transaction model's state and the network's two records;
//! `msg_spec.rs` carries them in its invariant.
//!
//! The model's `IssueCommit` reads, at the moment the timestamp is issued, that every key of the transaction is locked
//! by it. No single reply says so: a store knows its own keys, and a lock that stood when its store replied can be
//! gone later. What the replies do say, together, is `locks_kept`: of the keys whose prewrite was acknowledged, all
//! are still held as they were acknowledged, unless the transaction is settled (aborted, committed, cancelled, or
//! below the safe point) or a key not yet acknowledged carries a fence. With every key acknowledged the fence case is
//! empty, so a client holding all the acknowledgements knows: the locks all stand, or the transaction is settled.
//! A timestamp issued to a settled transaction is useless for good (`ticket_good`'s escapes), and the primary store
//! refutes each escape on its own state before it commits.
use vstd::prelude::*;
use super::model::*;
use super::msgs::{Rep, Req};

verus! {

/// The transaction can no longer be committed by a timestamp issued now: decided, cancelled, or collected past.
pub open spec fn settled(s: State, t: int) -> bool {
    s.aborted.contains(t) || s.commits.dom().contains(t) || s.cancelled.contains(t) || t <= s.safe_point
}

/// The lock a classic prewrite leaves, as it left it: the transaction's, not pessimistic, no async minimum, no
/// conflict point of its own (an optimistic write's conflict point is the start).
pub open spec fn held(s: State, t: int, k: int) -> bool {
    owns(s, t, k) && !s.pess.dom().contains(k) && !s.mins.dom().contains(k) && !s.cp.dom().contains((t, k))
}

/// A key of `t` whose prewrite no reply acknowledged carries a fence.
pub open spec fn fenced_unlocked(s: State, reps: Set<Rep>, t: int) -> bool {
    exists|k: int| #[trigger] s.fence.contains((t, k)) && !reps.contains(Rep::Prewritten { txn: t, key: k })
}

/// WHAT THE PREWRITE REPLIES SAY, TOGETHER.
pub open spec fn locks_kept(s: State, reps: Set<Rep>, t: int) -> bool {
    settled(s, t) || fenced_unlocked(s, reps, t)
        || forall|k: int| #[trigger] reps.contains(Rep::Prewritten { txn: t, key: k }) ==> held(s, t, k)
}

/// Every action of the transaction model keeps it.
pub proof fn lemma_locks_kept_stable(c: Config, s: State, a: Action, reps: Set<Rep>, t: int)
    requires config_ok(c), inv(c, s), enabled(c, s, a), locks_kept(s, reps, t),
    ensures locks_kept(apply(c, s, a), reps, t),
{
    let n = apply(c, s, a);
    if settled(s, t) {
        super::safety::step_monotone(c, s, a);
        assert(n.safe_point >= s.safe_point);
        if s.commits.dom().contains(t) { assert(n.commits.dom().contains(t)); }
        assert(settled(n, t));
    } else if fenced_unlocked(s, reps, t) {
        let k2 = choose|k: int| #[trigger] s.fence.contains((t, k)) && !reps.contains(Rep::Prewritten { txn: t, key: k });
        // a fence goes only by its collection, below the safe point
        assert(n.fence.contains((t, k2)));
    } else {
        // every acknowledged key held; no fence on a key of `t` at all (a fenced key is not owned)
        assert forall|k: int| #[trigger] reps.contains(Rep::Prewritten { txn: t, key: k }) implies held(s, t, k) by {}
        if !settled(n, t) {
            assert forall|k: int| #[trigger] reps.contains(Rep::Prewritten { txn: t, key: k }) implies held(n, t, k) by {
                assert(held(s, t, k));
                assert(s.locks.dom().contains(k) && s.locks[k] == t);
                match a {
                    Action::ResolveAbort { txn: u, key: k2 } => {
                        if u == t && k2 == k {
                            // the rollback's ground is a fence: on a key not acknowledged
                            assert(!s.abort_auth.contains(t));
                            assert(fenced(c, s, t));
                            let kf = choose|kf: int| #[trigger] s.fence.contains((t, kf));
                            assert(!owns(s, t, kf));
                            assert(!reps.contains(Rep::Prewritten { txn: t, key: kf }));
                            assert(fenced_unlocked(s, reps, t));
                        }
                    },
                    Action::ResolveCommit { txn: u, key: k2 } => {
                        if k2 == k { assert(u == t); assert(s.commits.dom().contains(t)); }
                    },
                    Action::CommitPrimary { txn: u } => {
                        if c[u].primary == k { assert(u == t); }
                    },
                    Action::AbortPrimary { txn: u } => {
                        if c[u].primary == k && owns(s, u, k) { assert(u == t); }
                    },
                    _ => {},
                }
            }
        }
    }
}

/// A classic prewrite's reply joins the acknowledgements: the lock it left is held, and a fence that stood stands on
/// another key (a prewrite never writes over a fence).
pub proof fn lemma_locks_kept_reply(c: Config, s: State, reps: Set<Rep>, t: int, k: int)
    requires config_ok(c), inv(c, s), enabled(c, s, Action::Prewrite { txn: t, key: k }), locks_kept(s, reps, t),
    ensures locks_kept(apply(c, s, Action::Prewrite { txn: t, key: k }), reps.insert(Rep::Prewritten { txn: t, key: k }), t),
{
    let a = Action::Prewrite { txn: t, key: k };
    let n = apply(c, s, a);
    let reps2 = reps.insert(Rep::Prewritten { txn: t, key: k });
    lemma_locks_kept_stable(c, s, a, reps, t);
    assert(!s.fence.contains((t, k)));
    if settled(n, t) {
    } else if fenced_unlocked(n, reps, t) {
        let k2 = choose|k2: int| #[trigger] n.fence.contains((t, k2)) && !reps.contains(Rep::Prewritten { txn: t, key: k2 });
        assert(k2 != k);
        assert(n.fence.contains((t, k2)) && !reps2.contains(Rep::Prewritten { txn: t, key: k2 }));
    } else {
        assert forall|k2: int| #[trigger] reps2.contains(Rep::Prewritten { txn: t, key: k2 }) implies held(n, t, k2) by {
            if k2 == k {
                assert(!s.locks.dom().contains(k));
                assert(!s.pess.dom().contains(k));
                assert(!s.mins.dom().contains(k));
            } else {
                assert(reps.contains(Rep::Prewritten { txn: t, key: k2 }));
            }
        }
    }
}

/// A reply that is not an acknowledgement of `t`'s prewrite changes nothing for `t`.
pub proof fn lemma_locks_kept_other(s: State, reps: Set<Rep>, r: Rep, t: int)
    requires locks_kept(s, reps, t), !(r matches Rep::Prewritten { txn, .. } && txn == t),
    ensures locks_kept(s, reps.insert(r), t),
{
    let reps2 = reps.insert(r);
    if settled(s, t) {
    } else if fenced_unlocked(s, reps, t) {
        let k2 = choose|k2: int| #[trigger] s.fence.contains((t, k2)) && !reps.contains(Rep::Prewritten { txn: t, key: k2 });
        assert(s.fence.contains((t, k2)) && !reps2.contains(Rep::Prewritten { txn: t, key: k2 }));
    } else {
        assert forall|k2: int| #[trigger] reps2.contains(Rep::Prewritten { txn: t, key: k2 }) implies held(s, t, k2) by {
            assert(reps.contains(Rep::Prewritten { txn: t, key: k2 }));
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The commit timestamps a client was issued
// ---------------------------------------------------------------------------------------------------

/// WHAT AN ISSUED COMMIT TIMESTAMP SAYS, in the form that stays true: it is the transaction's ticket, or it can never
/// commit the transaction — it is below the transaction's floor (the floor never comes back), or the transaction is
/// aborted, committed already, or below the safe point. The primary store refutes each of the four on its own state
/// before it commits (its lock carries the floor and stands above the safe point; the status is its own).
pub open spec fn ticket_good(s: State, t: int, ts: int) -> bool {
    &&& s.lower.dom().contains(t)
    &&& ((s.tickets.dom().contains(t) && s.tickets[t] == ts) || ts < s.lower[t]
        || s.aborted.contains(t) || s.commits.dom().contains(t) || t <= s.safe_point)
}

pub proof fn lemma_ticket_good_stable(c: Config, s: State, a: Action, t: int, ts: int)
    requires config_ok(c), inv(c, s), enabled(c, s, a), ticket_good(s, t, ts),
    ensures ticket_good(apply(c, s, a), t, ts),
{
    let n = apply(c, s, a);
    super::safety::step_monotone(c, s, a);
    assert(n.safe_point >= s.safe_point);
    assert(s.lower.dom().contains(t) ==> t <= s.clock);
    match a {
        Action::Begin { txn } => { assert(txn != t); },
        Action::PrewriteAsync { txn, key, min } => {
            if key == c[txn].primary && txn == t { assert(n.lower[t] == raise(s.lower[t], min)); }
        },
        Action::PrewritePessimisticAsync { txn, key, min } => {
            if key == c[txn].primary && txn == t { assert(n.lower[t] == raise(s.lower[t], min)); }
        },
        _ => {},
    }
    assert(n.lower.dom().contains(t) && n.lower[t] >= s.lower[t]);
    if s.commits.dom().contains(t) { assert(n.commits.dom().contains(t)); }
}

/// The tickets the TSO issued (not the async decisions) are among the timestamps the clients were issued.
pub open spec fn tickets_issued(s: State, issued: Set<(int, int)>) -> bool {
    forall|t: int| #[trigger] s.tickets.dom().contains(t) && !s.async_decided.contains(t) ==> issued.contains((t, s.tickets[t]))
}

/// Kept by every action; `IssueCommit` adds its pair.
pub proof fn lemma_tickets_issued_stable(c: Config, s: State, a: Action, issued: Set<(int, int)>)
    requires config_ok(c), inv(c, s), enabled(c, s, a), tickets_issued(s, issued),
    ensures tickets_issued(apply(c, s, a), match a { Action::IssueCommit { txn, ts } => issued.insert((txn, ts)), _ => issued }),
{
    let n = apply(c, s, a);
    let issued2 = match a { Action::IssueCommit { txn, ts } => issued.insert((txn, ts)), _ => issued };
    assert forall|t: int| #[trigger] n.tickets.dom().contains(t) && !n.async_decided.contains(t) implies issued2.contains((t, n.tickets[t])) by {
        match a {
            Action::IssueCommit { txn, ts } => { if txn != t { assert(s.tickets.dom().contains(t)); } },
            Action::DecideAsync { txn, ts } => { assert(txn != t); assert(s.tickets.dom().contains(t)); },
            _ => { assert(s.tickets.dom().contains(t)); },
        }
    }
}

/// What the client reads before it asks for a commit timestamp, on the model's state: the transaction begun and not
/// cancelled by it, no timestamp issued to it for the transaction yet, every key's prewrite acknowledged.
pub open spec fn issue_ready(c: Config, s: State, reps: Set<Rep>, issued: Set<(int, int)>, t: int, ts: int) -> bool {
    &&& c.dom().contains(t)
    &&& s.lower.dom().contains(t)
    &&& ts > s.clock
    &&& !s.cancelled.contains(t)
    &&& forall|ts0: int| !#[trigger] issued.contains((t, ts0))
    &&& forall|k: int| #[trigger] c[t].keys.contains(k) ==> reps.contains(Rep::Prewritten { txn: t, key: k })
}

/// THE CLIENT'S COMMIT TIMESTAMP IS GOOD EITHER WAY: a client that holds every key's acknowledgement and asks once
/// either meets the model's guard (`IssueCommit` is enabled: the timestamp becomes the ticket), or the timestamp can
/// never commit the transaction. There is no third case: a transaction that could still commit has all its locks.
pub proof fn lemma_issue_void(c: Config, s: State, reps: Set<Rep>, issued: Set<(int, int)>, t: int, ts: int)
    requires
        config_ok(c), inv(c, s), locks_kept(s, reps, t), tickets_issued(s, issued),
        issue_ready(c, s, reps, issued, t, ts),
        !enabled(c, s, Action::IssueCommit { txn: t, ts }),
    ensures ticket_good(s, t, ts),
{
    if !ticket_good(s, t, ts) {
        assert(pending(s, t));
        assert(!settled(s, t));
        // no ticket: a TSO ticket would be one the client was issued, an async decision is a commit
        if s.tickets.dom().contains(t) {
            if s.async_decided.contains(t) { assert(s.commits.dom().contains(t)); }
            else { assert(issued.contains((t, s.tickets[t]))); }
            assert(false);
        }
        // no fence on an unacknowledged key: every key is acknowledged
        if fenced_unlocked(s, reps, t) {
            let k2 = choose|k: int| #[trigger] s.fence.contains((t, k)) && !reps.contains(Rep::Prewritten { txn: t, key: k });
            assert(c[t].keys.contains(k2));
            assert(false);
        }
        assert forall|k: int| #[trigger] c[t].keys.contains(k) implies held(s, t, k) by {
            assert(reps.contains(Rep::Prewritten { txn: t, key: k }));
        }
        assert(all_locked(c, s, t));
        assert(held(s, t, c[t].primary));
        assert(!all_mins(c, s, t)) by { assert(c[t].keys.contains(c[t].primary)); }
        assert forall|k: int| #![trigger s.mins.dom().contains(k)] owns(s, t, k) && s.mins.dom().contains(k) implies ts >= s.mins[k] by {
            assert(s.locks.dom().contains(k));
            if c[t].keys.contains(k) { assert(held(s, t, k)); } else { assert(s.pess.dom().contains(k)); }
            assert(false);
        }
        assert forall|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k) implies !s.pess.dom().contains(k) && ts > cpt(s, t, k) by {
            assert(held(s, t, k));
            assert(t <= s.clock);
        }
        assert(enabled(c, s, Action::IssueCommit { txn: t, ts }));
        assert(false);
    }
}

// ---------------------------------------------------------------------------------------------------
// [M5-b] A transaction with nothing async, and the client's cancellation
// ---------------------------------------------------------------------------------------------------

/// Nothing async of `t` in the system: no lock of it carries a minimum, no decision was made from minima.
pub open spec fn async_free(s: State, t: int) -> bool {
    !s.async_decided.contains(t) && forall|k: int| !(owns(s, t, k) && #[trigger] s.mins.dom().contains(k))
}

/// It stays so until a store prewrites a key of `t` as an async commit.
pub proof fn lemma_async_free_stable(c: Config, s: State, a: Action, t: int)
    requires
        config_ok(c), inv(c, s), enabled(c, s, a), async_free(s, t),
        !(a matches Action::PrewriteAsync { txn, .. } && txn == t),
        !(a matches Action::PrewritePessimisticAsync { txn, .. } && txn == t),
    ensures async_free(apply(c, s, a), t),
{
    let n = apply(c, s, a);
    match a {
        Action::DecideAsync { txn, .. } => {
            if txn == t {
                assert(c[t].keys.contains(c[t].primary));
                assert(owns(s, t, c[t].primary) && s.mins.dom().contains(c[t].primary));
                assert(false);
            }
        },
        _ => {},
    }
    assert forall|k: int| !(owns(n, t, k) && #[trigger] n.mins.dom().contains(k)) by {
        if owns(n, t, k) && n.mins.dom().contains(k) {
            if owns(s, t, k) { assert(!s.mins.dom().contains(k)); } else { assert(!s.locks.dom().contains(k) || s.pess.dom().contains(k)); }
        }
    }
}

/// A request for an async prewrite of a key of `t` was sent.
pub open spec fn async_req(reqs: Set<Req>, t: int) -> bool {
    exists|k: int| #[trigger] reqs.contains(Req::PrewriteAsync { txn: t, key: k })
}

/// A request sent keeps it; a request that is not an async prewrite of `t` adds nothing to it.
pub proof fn lemma_async_req_sent(reqs: Set<Req>, m: Req, t: int)
    ensures
        async_req(reqs, t) ==> async_req(reqs.insert(m), t),
        async_req(reqs.insert(m), t) && !(m matches Req::PrewriteAsync { txn, .. } && txn == t) ==> async_req(reqs, t),
{
    let reqs2 = reqs.insert(m);
    if async_req(reqs, t) {
        let k = choose|k: int| #[trigger] reqs.contains(Req::PrewriteAsync { txn: t, key: k });
        assert(reqs2.contains(Req::PrewriteAsync { txn: t, key: k }));
    }
    if async_req(reqs2, t) && !(m matches Req::PrewriteAsync { txn, .. } && txn == t) {
        let k = choose|k: int| #[trigger] reqs2.contains(Req::PrewriteAsync { txn: t, key: k });
        assert(reqs.contains(Req::PrewriteAsync { txn: t, key: k }));
    }
}

/// What the client reads before it gives a transaction up, on the model's state: begun, no commit timestamp issued
/// to it, nothing async of it (which the client knows from its own sends, `msg_spec::async_ok`).
pub open spec fn abandon_ready(c: Config, s: State, issued: Set<(int, int)>, t: int) -> bool {
    &&& c.dom().contains(t)
    &&& s.lower.dom().contains(t)
    &&& forall|ts0: int| !#[trigger] issued.contains((t, ts0))
    &&& async_free(s, t)
}

/// THE CLIENT'S CANCELLATION IS ALWAYS THE MODEL'S: no ticket (it would be one the client was issued), so no commit.
pub proof fn lemma_abandon_enabled(c: Config, s: State, issued: Set<(int, int)>, t: int)
    requires config_ok(c), inv(c, s), tickets_issued(s, issued), abandon_ready(c, s, issued, t),
    ensures enabled(c, s, Action::Cancel { txn: t }),
{
    if s.tickets.dom().contains(t) { assert(issued.contains((t, s.tickets[t]))); }
}

// ---------------------------------------------------------------------------------------------------
// [M3] The async prewrite replies and the async decision
// ---------------------------------------------------------------------------------------------------

/// The lock an async prewrite leaves, as it was acknowledged: the transaction's, with that minimum.
pub open spec fn held_async(s: State, t: int, k: int, m: int) -> bool {
    owns(s, t, k) && s.mins.dom().contains(k) && s.mins[k] == m
}

/// Some reply acknowledged the async prewrite of `k` for `t`.
pub open spec fn acked_async(reps: Set<Rep>, t: int, k: int) -> bool {
    exists|m: int| #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m })
}

/// A key of `t` whose async prewrite no reply acknowledged carries a fence.
pub open spec fn fenced_unacked(s: State, reps: Set<Rep>, t: int) -> bool {
    exists|k: int| #[trigger] s.fence.contains((t, k)) && !acked_async(reps, t, k)
}

/// WHAT THE ASYNC PREWRITE REPLIES SAY, TOGETHER: the acknowledged locks all stand with the minima acknowledged,
/// unless the transaction is settled or a key not acknowledged carries a fence.
pub open spec fn mins_kept(s: State, reps: Set<Rep>, t: int) -> bool {
    settled(s, t) || fenced_unacked(s, reps, t)
        || forall|k: int, m: int| #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m }) ==> held_async(s, t, k, m)
}

/// Every action of the transaction model keeps it.
pub proof fn lemma_mins_kept_stable(c: Config, s: State, a: Action, reps: Set<Rep>, t: int)
    requires config_ok(c), inv(c, s), enabled(c, s, a), mins_kept(s, reps, t),
    ensures mins_kept(apply(c, s, a), reps, t),
{
    let n = apply(c, s, a);
    if settled(s, t) {
        super::safety::step_monotone(c, s, a);
        assert(n.safe_point >= s.safe_point);
        if s.commits.dom().contains(t) { assert(n.commits.dom().contains(t)); }
        assert(settled(n, t));
    } else if fenced_unacked(s, reps, t) {
        let k2 = choose|k: int| #[trigger] s.fence.contains((t, k)) && !acked_async(reps, t, k);
        assert(n.fence.contains((t, k2)));
    } else {
        if !settled(n, t) {
            assert forall|k: int, m: int| #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m }) implies held_async(n, t, k, m) by {
                assert(held_async(s, t, k, m));
                assert(s.locks.dom().contains(k) && s.locks[k] == t);
                assert(!s.pess.dom().contains(k));
                match a {
                    Action::ResolveAbort { txn: u, key: k2 } => {
                        if u == t && k2 == k {
                            // the rollback's ground is a fence: on a key not acknowledged
                            assert(!s.abort_auth.contains(t));
                            assert(fenced(c, s, t));
                            let kf = choose|kf: int| #[trigger] s.fence.contains((t, kf));
                            assert(!owns(s, t, kf));
                            if acked_async(reps, t, kf) {
                                let mf = choose|mf: int| #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: kf, min: mf });
                                assert(held_async(s, t, kf, mf));
                            }
                            assert(fenced_unacked(s, reps, t));
                        }
                    },
                    Action::ResolveCommit { txn: u, key: k2 } => {
                        if k2 == k { assert(u == t); assert(s.commits.dom().contains(t)); }
                    },
                    Action::CommitPrimary { txn: u } => {
                        if c[u].primary == k { assert(u == t); }
                    },
                    Action::AbortPrimary { txn: u } => {
                        if c[u].primary == k && owns(s, u, k) { assert(u == t); }
                    },
                    _ => {},
                }
            }
        }
    }
}

/// An async prewrite's reply joins the acknowledgements.
pub proof fn lemma_mins_kept_reply(c: Config, s: State, reps: Set<Rep>, t: int, k: int, min: int)
    requires config_ok(c), inv(c, s), enabled(c, s, Action::PrewriteAsync { txn: t, key: k, min }), mins_kept(s, reps, t),
    ensures mins_kept(apply(c, s, Action::PrewriteAsync { txn: t, key: k, min }), reps.insert(Rep::PrewrittenAsync { txn: t, key: k, min }), t),
{
    let a = Action::PrewriteAsync { txn: t, key: k, min };
    let n = apply(c, s, a);
    let reps2 = reps.insert(Rep::PrewrittenAsync { txn: t, key: k, min });
    lemma_mins_kept_stable(c, s, a, reps, t);
    assert(!s.fence.contains((t, k)));
    if settled(n, t) {
    } else if fenced_unacked(n, reps, t) {
        let k2 = choose|k2: int| #[trigger] n.fence.contains((t, k2)) && !acked_async(reps, t, k2);
        assert(k2 != k);
        if acked_async(reps2, t, k2) {
            let m2 = choose|m2: int| #[trigger] reps2.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 });
            assert(reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }));
        }
        assert(n.fence.contains((t, k2)) && !acked_async(reps2, t, k2));
    } else {
        assert forall|k2: int, m2: int| #[trigger] reps2.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }) implies held_async(n, t, k2, m2) by {
            if reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }) {
                assert(held_async(n, t, k2, m2));
            } else {
                assert(k2 == k && m2 == min);
            }
        }
    }
}

/// A reply that is not an acknowledgement of `t`'s async prewrite changes nothing for `t`.
pub proof fn lemma_mins_kept_other(s: State, reps: Set<Rep>, r: Rep, t: int)
    requires mins_kept(s, reps, t), !(r matches Rep::PrewrittenAsync { txn, .. } && txn == t),
    ensures mins_kept(s, reps.insert(r), t),
{
    let reps2 = reps.insert(r);
    if settled(s, t) {
    } else if fenced_unacked(s, reps, t) {
        let k2 = choose|k2: int| #[trigger] s.fence.contains((t, k2)) && !acked_async(reps, t, k2);
        if acked_async(reps2, t, k2) {
            let m2 = choose|m2: int| #[trigger] reps2.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 });
            assert(reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }));
        }
        assert(s.fence.contains((t, k2)) && !acked_async(reps2, t, k2));
    } else {
        assert forall|k2: int, m2: int| #[trigger] reps2.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }) implies held_async(s, t, k2, m2) by {
            assert(reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }));
        }
    }
}

/// WHAT A DECISION REQUEST SAYS, in the form that stays true: every key of `t` is locked by `t` with a minimum and
/// `ts` is their maximum, or no decision can be made for `t` any more — it is aborted, committed, cancelled, or below
/// the safe point. The primary store refutes three of the four on its own state (the status is its own; its lock
/// stands above the safe point); the fourth is the client's own discipline (`msg_spec::msg_inv`).
pub open spec fn async_ready(c: Config, s: State, t: int, ts: int) -> bool {
    &&& s.lower.dom().contains(t)
    &&& (settled(s, t) || (all_locked(c, s, t) && all_mins(c, s, t) && max_min(c, s, t, ts)))
}

pub proof fn lemma_async_ready_stable(c: Config, s: State, a: Action, t: int, ts: int)
    requires config_ok(c), inv(c, s), enabled(c, s, a), async_ready(c, s, t, ts),
    ensures async_ready(c, apply(c, s, a), t, ts),
{
    let n = apply(c, s, a);
    super::safety::step_monotone(c, s, a);
    assert(n.safe_point >= s.safe_point);
    assert(n.lower.dom().contains(t));
    if settled(s, t) {
        if s.commits.dom().contains(t) { assert(n.commits.dom().contains(t)); }
        assert(settled(n, t));
    } else if !settled(n, t) {
        assert forall|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k)
            implies owns(n, t, k) && n.mins.dom().contains(k) && n.mins[k] == s.mins[k] by {
            assert(owns(s, t, k) && s.mins.dom().contains(k));
            assert(s.locks.dom().contains(k) && s.locks[k] == t);
            assert(!s.pess.dom().contains(k));
            match a {
                Action::ResolveAbort { txn: u, key: k2 } => {
                    if u == t && k2 == k {
                        assert(!s.abort_auth.contains(t));
                        assert(fenced(c, s, t));
                        let kf = choose|kf: int| #[trigger] s.fence.contains((t, kf));
                        assert(c[t].keys.contains(kf) && !owns(s, t, kf));
                        assert(false);
                    }
                },
                Action::ResolveCommit { txn: u, key: k2 } => {
                    if k2 == k { assert(u == t); assert(s.commits.dom().contains(t)); }
                },
                Action::CommitPrimary { txn: u } => {
                    if c[u].primary == k { assert(u == t); }
                },
                Action::AbortPrimary { txn: u } => {
                    if c[u].primary == k && owns(s, u, k) { assert(u == t); }
                },
                _ => {},
            }
        }
        assert(all_locked(c, n, t));
        assert(all_mins(c, n, t));
        let kx = choose|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k) && s.mins[k] == ts;
        assert(c[t].keys.contains(kx) && n.mins[kx] == ts);
        assert(max_min(c, n, t, ts));
    }
}

/// Every key's async prewrite acknowledged with a minimum at most `ts`.
pub open spec fn acked_le(reps: Set<Rep>, t: int, k: int, ts: int) -> bool {
    exists|m: int| m <= ts && #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m })
}

/// What the client reads before it decides: every key's async prewrite acknowledged, `ts` the largest minimum.
pub open spec fn decide_ready(c: Config, reps: Set<Rep>, t: int, ts: int) -> bool {
    &&& c.dom().contains(t)
    &&& forall|k: int| #[trigger] c[t].keys.contains(k) ==> acked_le(reps, t, k, ts)
    &&& exists|k: int| #[trigger] c[t].keys.contains(k) && reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: ts })
}

/// THE CLIENT'S DECISION IS GOOD: with every key acknowledged, the fence case of `mins_kept` is empty.
pub proof fn lemma_decide_ready(c: Config, s: State, reps: Set<Rep>, t: int, ts: int)
    requires config_ok(c), inv(c, s), mins_kept(s, reps, t), decide_ready(c, reps, t, ts), s.lower.dom().contains(t),
    ensures async_ready(c, s, t, ts),
{
    if !settled(s, t) {
        if fenced_unacked(s, reps, t) {
            let k2 = choose|k: int| #[trigger] s.fence.contains((t, k)) && !acked_async(reps, t, k);
            assert(c[t].keys.contains(k2));
            assert(acked_le(reps, t, k2, ts));
            let m2 = choose|m: int| m <= ts && #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m });
            assert(reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }));
            assert(false);
        }
        assert forall|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k)
            implies owns(s, t, k) && s.mins.dom().contains(k) && s.mins[k] <= ts by {
            assert(acked_le(reps, t, k, ts));
            let m = choose|m: int| m <= ts && #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m });
            assert(held_async(s, t, k, m));
        }
        let kx = choose|k: int| #[trigger] c[t].keys.contains(k) && reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: ts });
        assert(held_async(s, t, kx, ts));
        assert(c[t].keys.contains(kx) && s.mins[kx] == ts);
        assert(all_locked(c, s, t));
        assert(all_mins(c, s, t));
        assert(max_min(c, s, t, ts));
    }
}

} // verus!

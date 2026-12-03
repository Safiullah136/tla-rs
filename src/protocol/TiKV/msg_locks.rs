//! [DS-M5] What the prewrite replies and the issued commit timestamps say of the system, in the form that stays true
//! (docs/ghost-log/tikv/dist-spec.md §7.8). Stated on the transaction model's state and the network's two records;
//! `msg_spec.rs` carries them in its invariant.
//!
//! The model's `IssueCommit` reads, at the moment the timestamp is issued, that every key of the transaction is locked
//! by it. No single reply says so: a store knows its own keys, and a lock that stood when its store replied can be
//! gone later. What the replies do say, together, is `acks_kept`: of the keys whose prewrite was acknowledged, all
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

/// The lock an async prewrite leaves, as it was acknowledged: the transaction's, with that minimum (which is above
/// the conflict point, if the lock was a pessimistic one: `pess_wf`).
pub open spec fn held_async(s: State, t: int, k: int, m: int) -> bool {
    owns(s, t, k) && s.mins.dom().contains(k) && s.mins[k] == m
}

/// [M3-f] The lock the classic prewrite of a pessimistic lock leaves, as it was acknowledged: the transaction's, not
/// pessimistic any more, no minimum, with the conflict point the pessimistic lock had.
pub open spec fn held_at(s: State, t: int, k: int, p: int) -> bool {
    owns(s, t, k) && !s.pess.dom().contains(k) && !s.mins.dom().contains(k) && s.cp.dom().contains((t, k)) && s.cp[(t, k)] == p
}

/// Some reply acknowledged the classic prewrite of `t`'s pessimistic lock on `k`.
pub open spec fn acked_at(reps: Set<Rep>, t: int, k: int) -> bool {
    exists|p: int| #[trigger] reps.contains(Rep::PrewrittenAt { txn: t, key: k, cp: p })
}

/// Some reply acknowledged a classic prewrite of `k` for `t`, of an unlocked key or of a pessimistic lock.
pub open spec fn acked_classic(reps: Set<Rep>, t: int, k: int) -> bool {
    reps.contains(Rep::Prewritten { txn: t, key: k }) || acked_at(reps, t, k)
}

/// Some reply acknowledged the async prewrite of `k` for `t`.
pub open spec fn acked_async(reps: Set<Rep>, t: int, k: int) -> bool {
    exists|m: int| #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m })
}

/// Some reply acknowledged a prewrite of `k` for `t`, classic or async.
pub open spec fn acked(reps: Set<Rep>, t: int, k: int) -> bool {
    acked_classic(reps, t, k) || acked_async(reps, t, k)
}

/// A key of `t` whose prewrite no reply acknowledged carries a fence.
pub open spec fn fenced_unacked(s: State, reps: Set<Rep>, t: int) -> bool {
    exists|k: int| #[trigger] s.fence.contains((t, k)) && !acked(reps, t, k)
}

/// Every acknowledged lock stands as it was acknowledged.
pub open spec fn all_held(s: State, reps: Set<Rep>, t: int) -> bool {
    &&& forall|k: int| #[trigger] reps.contains(Rep::Prewritten { txn: t, key: k }) ==> held(s, t, k)
    &&& forall|k: int, m: int| #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m }) ==> held_async(s, t, k, m)
    &&& forall|k: int, p: int| #[trigger] reps.contains(Rep::PrewrittenAt { txn: t, key: k, cp: p }) ==> held_at(s, t, k, p)
}

/// WHAT THE PREWRITE REPLIES SAY, TOGETHER: the acknowledged locks all stand as acknowledged (a classic one without a
/// minimum, an async one with the minimum acknowledged), unless the transaction is settled or a key not acknowledged
/// carries a fence.
pub open spec fn acks_kept(s: State, reps: Set<Rep>, t: int) -> bool {
    settled(s, t) || fenced_unacked(s, reps, t) || all_held(s, reps, t)
}

/// An acknowledged lock of an unsettled transaction goes only on the ground of a fence, and the fence is on a key not
/// acknowledged.
proof fn lemma_held_step(c: Config, s: State, a: Action, reps: Set<Rep>, t: int, k: int)
    requires
        config_ok(c), inv(c, s), enabled(c, s, a), all_held(s, reps, t), !settled(s, t), !fenced_unacked(s, reps, t),
        !settled(apply(c, s, a), t), owns(s, t, k), !s.pess.dom().contains(k),
    ensures
        owns(apply(c, s, a), t, k), !apply(c, s, a).pess.dom().contains(k),
        apply(c, s, a).mins.dom().contains(k) == s.mins.dom().contains(k),
        s.mins.dom().contains(k) ==> apply(c, s, a).mins[k] == s.mins[k],
        apply(c, s, a).cp.dom().contains((t, k)) == s.cp.dom().contains((t, k)),
        s.cp.dom().contains((t, k)) ==> apply(c, s, a).cp[(t, k)] == s.cp[(t, k)],
{
    assert(s.locks.dom().contains(k) && s.locks[k] == t);
    match a {
        Action::ResolveAbort { txn: u, key: k2 } => {
            if u == t && k2 == k {
                assert(!s.abort_auth.contains(t));
                assert(fenced(c, s, t));
                let kf = choose|kf: int| #[trigger] s.fence.contains((t, kf));
                assert(!owns(s, t, kf));
                if reps.contains(Rep::Prewritten { txn: t, key: kf }) { assert(held(s, t, kf)); }
                if acked_at(reps, t, kf) {
                    let pf = choose|pf: int| #[trigger] reps.contains(Rep::PrewrittenAt { txn: t, key: kf, cp: pf });
                    assert(held_at(s, t, kf, pf));
                }
                if acked_async(reps, t, kf) {
                    let mf = choose|mf: int| #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: kf, min: mf });
                    assert(held_async(s, t, kf, mf));
                }
                assert(!acked(reps, t, kf));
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

/// Every action of the transaction model keeps it.
pub proof fn lemma_acks_kept_stable(c: Config, s: State, a: Action, reps: Set<Rep>, t: int)
    requires config_ok(c), inv(c, s), enabled(c, s, a), acks_kept(s, reps, t),
    ensures acks_kept(apply(c, s, a), reps, t),
{
    let n = apply(c, s, a);
    if settled(s, t) {
        super::safety::step_monotone(c, s, a);
        assert(n.safe_point >= s.safe_point);
        if s.commits.dom().contains(t) { assert(n.commits.dom().contains(t)); }
        assert(settled(n, t));
    } else if fenced_unacked(s, reps, t) {
        let k2 = choose|k: int| #[trigger] s.fence.contains((t, k)) && !acked(reps, t, k);
        // a fence goes only by its collection, below the safe point
        assert(n.fence.contains((t, k2)));
    } else if !settled(n, t) {
        assert forall|k: int| #[trigger] reps.contains(Rep::Prewritten { txn: t, key: k }) implies held(n, t, k) by {
            assert(held(s, t, k));
            lemma_held_step(c, s, a, reps, t, k);
        }
        assert forall|k: int, m: int| #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m }) implies held_async(n, t, k, m) by {
            assert(held_async(s, t, k, m));
            assert(!s.pess.dom().contains(k));
            lemma_held_step(c, s, a, reps, t, k);
        }
        assert forall|k: int, p: int| #[trigger] reps.contains(Rep::PrewrittenAt { txn: t, key: k, cp: p }) implies held_at(n, t, k, p) by {
            assert(held_at(s, t, k, p));
            lemma_held_step(c, s, a, reps, t, k);
        }
    }
}

/// A fence that stands on an unacknowledged key stands on one after another reply, unless the reply acknowledges it.
proof fn lemma_fence_other(s: State, reps: Set<Rep>, r: Rep, t: int)
    requires fenced_unacked(s, reps, t),
        forall|k: int| #[trigger] s.fence.contains((t, k)) ==> !(r == Rep::Prewritten { txn: t, key: k })
            && !(r matches Rep::PrewrittenAsync { txn, key, .. } && txn == t && key == k)
            && !(r matches Rep::PrewrittenAt { txn, key, .. } && txn == t && key == k),
    ensures fenced_unacked(s, reps.insert(r), t),
{
    let reps2 = reps.insert(r);
    let k2 = choose|k2: int| #[trigger] s.fence.contains((t, k2)) && !acked(reps, t, k2);
    if acked_async(reps2, t, k2) {
        let m2 = choose|m2: int| #[trigger] reps2.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 });
        assert(reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }));
    }
    if acked_at(reps2, t, k2) {
        let p2 = choose|p2: int| #[trigger] reps2.contains(Rep::PrewrittenAt { txn: t, key: k2, cp: p2 });
        assert(reps.contains(Rep::PrewrittenAt { txn: t, key: k2, cp: p2 }));
    }
    assert(s.fence.contains((t, k2)) && !acked(reps2, t, k2));
}

/// A classic prewrite's reply joins the acknowledgements: the lock it left is held, and a fence that stood stands on
/// another key (a prewrite never writes over a fence).
pub proof fn lemma_acks_kept_reply(c: Config, s: State, reps: Set<Rep>, t: int, k: int)
    requires config_ok(c), inv(c, s), enabled(c, s, Action::Prewrite { txn: t, key: k }), acks_kept(s, reps, t),
    ensures acks_kept(apply(c, s, Action::Prewrite { txn: t, key: k }), reps.insert(Rep::Prewritten { txn: t, key: k }), t),
{
    let a = Action::Prewrite { txn: t, key: k };
    let n = apply(c, s, a);
    let r = Rep::Prewritten { txn: t, key: k };
    let reps2 = reps.insert(r);
    lemma_acks_kept_stable(c, s, a, reps, t);
    assert(!s.fence.contains((t, k)));
    if settled(n, t) {
    } else if fenced_unacked(n, reps, t) {
        lemma_fence_other(n, reps, r, t);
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
        assert forall|k2: int, m2: int| #[trigger] reps2.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }) implies held_async(n, t, k2, m2) by {
            assert(reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }));
        }
        assert forall|k2: int, p2: int| #[trigger] reps2.contains(Rep::PrewrittenAt { txn: t, key: k2, cp: p2 }) implies held_at(n, t, k2, p2) by {
            assert(reps.contains(Rep::PrewrittenAt { txn: t, key: k2, cp: p2 }));
        }
    }
}

/// An async prewrite's reply joins them the same way; [M3-f] so does the async prewrite of a pessimistic lock.
pub proof fn lemma_acks_kept_reply_async(c: Config, s: State, a: Action, reps: Set<Rep>, t: int, k: int, min: int)
    requires config_ok(c), inv(c, s), enabled(c, s, a), acks_kept(s, reps, t),
        a == (Action::PrewriteAsync { txn: t, key: k, min }) || a == (Action::PrewritePessimisticAsync { txn: t, key: k, min }),
    ensures acks_kept(apply(c, s, a), reps.insert(Rep::PrewrittenAsync { txn: t, key: k, min }), t),
{
    let n = apply(c, s, a);
    let r = Rep::PrewrittenAsync { txn: t, key: k, min };
    let reps2 = reps.insert(r);
    lemma_acks_kept_stable(c, s, a, reps, t);
    // not over a fence: an unlocked key's prewrite refuses one, a locked key carries none
    assert(!s.fence.contains((t, k)));
    if settled(n, t) {
    } else if fenced_unacked(n, reps, t) {
        lemma_fence_other(n, reps, r, t);
    } else {
        assert forall|k2: int| #[trigger] reps2.contains(Rep::Prewritten { txn: t, key: k2 }) implies held(n, t, k2) by {
            assert(reps.contains(Rep::Prewritten { txn: t, key: k2 }));
        }
        assert forall|k2: int, p2: int| #[trigger] reps2.contains(Rep::PrewrittenAt { txn: t, key: k2, cp: p2 }) implies held_at(n, t, k2, p2) by {
            assert(reps.contains(Rep::PrewrittenAt { txn: t, key: k2, cp: p2 }));
        }
        assert forall|k2: int, m2: int| #[trigger] reps2.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }) implies held_async(n, t, k2, m2) by {
            if reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }) {
                assert(held_async(n, t, k2, m2));
            } else {
                assert(k2 == k && m2 == min);
            }
        }
    }
}

/// [M3-f] The classic prewrite of a pessimistic lock is acknowledged with the lock's conflict point.
pub proof fn lemma_acks_kept_reply_at(c: Config, s: State, reps: Set<Rep>, t: int, k: int)
    requires config_ok(c), inv(c, s), enabled(c, s, Action::PrewritePessimistic { txn: t, key: k }), acks_kept(s, reps, t),
    ensures ({
        let n = apply(c, s, Action::PrewritePessimistic { txn: t, key: k });
        n.cp.dom().contains((t, k)) && acks_kept(n, reps.insert(Rep::PrewrittenAt { txn: t, key: k, cp: n.cp[(t, k)] }), t)
    }),
{
    let a = Action::PrewritePessimistic { txn: t, key: k };
    let n = apply(c, s, a);
    assert(s.pess.dom().contains(k) && s.locks[k] == t);
    assert(s.cp.dom().contains((t, k)) && !s.mins.dom().contains(k));
    let r = Rep::PrewrittenAt { txn: t, key: k, cp: n.cp[(t, k)] };
    let reps2 = reps.insert(r);
    lemma_acks_kept_stable(c, s, a, reps, t);
    assert(!s.fence.contains((t, k)));
    if settled(n, t) {
    } else if fenced_unacked(n, reps, t) {
        lemma_fence_other(n, reps, r, t);
    } else {
        assert forall|k2: int| #[trigger] reps2.contains(Rep::Prewritten { txn: t, key: k2 }) implies held(n, t, k2) by {
            assert(reps.contains(Rep::Prewritten { txn: t, key: k2 }));
        }
        assert forall|k2: int, m2: int| #[trigger] reps2.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }) implies held_async(n, t, k2, m2) by {
            assert(reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }));
        }
        assert forall|k2: int, p2: int| #[trigger] reps2.contains(Rep::PrewrittenAt { txn: t, key: k2, cp: p2 }) implies held_at(n, t, k2, p2) by {
            if reps.contains(Rep::PrewrittenAt { txn: t, key: k2, cp: p2 }) {
                assert(held_at(n, t, k2, p2));
            } else {
                assert(k2 == k && p2 == n.cp[(t, k)]);
            }
        }
    }
}

/// A reply that is not an acknowledgement of `t`'s prewrite changes nothing for `t`.
pub proof fn lemma_acks_kept_other(s: State, reps: Set<Rep>, r: Rep, t: int)
    requires acks_kept(s, reps, t),
        !(r matches Rep::Prewritten { txn, .. } && txn == t), !(r matches Rep::PrewrittenAsync { txn, .. } && txn == t),
        !(r matches Rep::PrewrittenAt { txn, .. } && txn == t),
    ensures acks_kept(s, reps.insert(r), t),
{
    let reps2 = reps.insert(r);
    if settled(s, t) {
    } else if fenced_unacked(s, reps, t) {
        lemma_fence_other(s, reps, r, t);
    } else {
        assert forall|k2: int| #[trigger] reps2.contains(Rep::Prewritten { txn: t, key: k2 }) implies held(s, t, k2) by {
            assert(reps.contains(Rep::Prewritten { txn: t, key: k2 }));
        }
        assert forall|k2: int, m2: int| #[trigger] reps2.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }) implies held_async(s, t, k2, m2) by {
            assert(reps.contains(Rep::PrewrittenAsync { txn: t, key: k2, min: m2 }));
        }
        assert forall|k2: int, p2: int| #[trigger] reps2.contains(Rep::PrewrittenAt { txn: t, key: k2, cp: p2 }) implies held_at(s, t, k2, p2) by {
            assert(reps.contains(Rep::PrewrittenAt { txn: t, key: k2, cp: p2 }));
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

/// [M3-f] Acknowledged as the classic prewrite of a pessimistic lock, with a conflict point below `ts`.
pub open spec fn acked_at_lt(reps: Set<Rep>, t: int, k: int, ts: int) -> bool {
    exists|p: int| p < ts && #[trigger] reps.contains(Rep::PrewrittenAt { txn: t, key: k, cp: p })
}

/// What the client reads before it asks for a commit timestamp, on the model's state: the transaction begun and not
/// cancelled by it, no timestamp issued to it for the transaction yet, every key's prewrite acknowledged — classic,
/// or [M3-b] async with a minimum the timestamp covers, or [M3-f] the classic prewrite of a pessimistic lock with its
/// conflict point below the timestamp — and one of them classic (all async: the decision is from the minima, no
/// timestamp is asked for).
pub open spec fn issue_ready(c: Config, s: State, reps: Set<Rep>, issued: Set<(int, int)>, t: int, ts: int) -> bool {
    &&& c.dom().contains(t)
    &&& s.lower.dom().contains(t)
    &&& ts > s.clock
    &&& !s.cancelled.contains(t)
    &&& forall|ts0: int| !#[trigger] issued.contains((t, ts0))
    &&& forall|k: int| #[trigger] c[t].keys.contains(k) ==> reps.contains(Rep::Prewritten { txn: t, key: k }) || acked_le(reps, t, k, ts) || acked_at_lt(reps, t, k, ts)
    &&& exists|k: int| #[trigger] c[t].keys.contains(k) && acked_classic(reps, t, k)
}

/// With every key acknowledged, an unsettled transaction's locks all stand as acknowledged.
proof fn lemma_all_acked(c: Config, s: State, reps: Set<Rep>, t: int)
    requires
        config_ok(c), inv(c, s), acks_kept(s, reps, t), !settled(s, t), s.lower.dom().contains(t),
        forall|k: int| #[trigger] c[t].keys.contains(k) ==> acked(reps, t, k),
    ensures all_held(s, reps, t),
{
    if fenced_unacked(s, reps, t) {
        let k2 = choose|k: int| #[trigger] s.fence.contains((t, k)) && !acked(reps, t, k);
        assert(c[t].keys.contains(k2));
        assert(false);
    }
}

/// THE CLIENT'S COMMIT TIMESTAMP IS GOOD EITHER WAY: a client that holds every key's acknowledgement and asks once
/// either meets the model's guard (`IssueCommit` is enabled: the timestamp becomes the ticket), or the timestamp can
/// never commit the transaction. There is no third case: a transaction that could still commit has all its locks.
pub proof fn lemma_issue_void(c: Config, s: State, reps: Set<Rep>, issued: Set<(int, int)>, t: int, ts: int)
    requires
        config_ok(c), inv(c, s), acks_kept(s, reps, t), tickets_issued(s, issued),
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
        assert forall|k: int| #[trigger] c[t].keys.contains(k) implies acked(reps, t, k) by {
            if reps.contains(Rep::Prewritten { txn: t, key: k }) {
            } else if acked_le(reps, t, k, ts) {
                let m = choose|m: int| m <= ts && #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m });
                assert(reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m }));
            } else {
                assert(acked_at_lt(reps, t, k, ts));
                let p = choose|p: int| p < ts && #[trigger] reps.contains(Rep::PrewrittenAt { txn: t, key: k, cp: p });
                assert(reps.contains(Rep::PrewrittenAt { txn: t, key: k, cp: p }));
            }
        }
        lemma_all_acked(c, s, reps, t);
        assert(t <= s.clock);
        // every key: held, not pessimistic, a minimum covered, the conflict point below the timestamp
        assert forall|k: int| #[trigger] c[t].keys.contains(k) implies owns(s, t, k) && !s.pess.dom().contains(k)
            && ts > cpt(s, t, k) && (s.mins.dom().contains(k) ==> s.mins[k] <= ts) by {
            if reps.contains(Rep::Prewritten { txn: t, key: k }) {
                assert(held(s, t, k));
            } else if acked_le(reps, t, k, ts) {
                let m = choose|m: int| m <= ts && #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m });
                assert(held_async(s, t, k, m));
                assert(!s.pess.dom().contains(k));
                // a minimum is above the conflict point
                assert(s.locks[k] == t);
                if s.cp.dom().contains((t, k)) { assert(s.mins[k] > s.cp[(s.locks[k], k)]); }
            } else {
                let p = choose|p: int| p < ts && #[trigger] reps.contains(Rep::PrewrittenAt { txn: t, key: k, cp: p });
                assert(held_at(s, t, k, p));
            }
        }
        assert(all_locked(c, s, t));
        let kc = choose|k: int| #[trigger] c[t].keys.contains(k) && acked_classic(reps, t, k);
        assert(!s.mins.dom().contains(kc)) by {
            if reps.contains(Rep::Prewritten { txn: t, key: kc }) { assert(held(s, t, kc)); }
            else {
                let p = choose|p: int| #[trigger] reps.contains(Rep::PrewrittenAt { txn: t, key: kc, cp: p });
                assert(held_at(s, t, kc, p));
            }
        }
        assert(!all_mins(c, s, t)) by { assert(c[t].keys.contains(kc)); }
        assert forall|k: int| #![trigger s.mins.dom().contains(k)] owns(s, t, k) && s.mins.dom().contains(k) implies ts >= s.mins[k] by {
            assert(s.locks.dom().contains(k));
            assert(!s.pess.dom().contains(k));
            assert(c[t].keys.contains(k));
        }
        assert forall|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k) implies !s.pess.dom().contains(k) && ts > cpt(s, t, k) by {}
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

/// THE CLIENT'S DECISION IS GOOD: with every key acknowledged, the fence case of `acks_kept` is empty.
pub proof fn lemma_decide_ready(c: Config, s: State, reps: Set<Rep>, t: int, ts: int)
    requires config_ok(c), inv(c, s), acks_kept(s, reps, t), decide_ready(c, reps, t, ts), s.lower.dom().contains(t),
    ensures async_ready(c, s, t, ts),
{
    if !settled(s, t) {
        assert forall|k: int| #[trigger] c[t].keys.contains(k) implies acked(reps, t, k) by {
            assert(acked_le(reps, t, k, ts));
            let m = choose|m: int| m <= ts && #[trigger] reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m });
            assert(reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: m }));
        }
        lemma_all_acked(c, s, reps, t);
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

// ---------------------------------------------------------------------------------------------------
// [M3-b] The fence
// ---------------------------------------------------------------------------------------------------

/// WHAT A FENCE'S REPLY SAYS, in the form that stays true: `t` is not committed, and a secondary of `t` carries a
/// fence or `t` is below the safe point (a fence goes only by its collection there; a fenced transaction never
/// commits, nor one below the safe point: no lock of it stands). Either is a ground to roll a secondary back
/// (`ResolveAbort`); the primary store is asked only above the safe point (the clients' promise), where it is the fence.
pub open spec fn fence_told(c: Config, s: State, t: int) -> bool {
    s.lower.dom().contains(t) && !s.commits.dom().contains(t) && (fenced(c, s, t) || t <= s.safe_point)
}

pub proof fn lemma_fence_told_stable(c: Config, s: State, a: Action, t: int)
    requires config_ok(c), inv(c, s), enabled(c, s, a), fence_told(c, s, t),
    ensures fence_told(c, apply(c, s, a), t),
{
    let n = apply(c, s, a);
    super::safety::step_monotone(c, s, a);
    assert(n.safe_point >= s.safe_point);
    assert(n.lower.dom().contains(t));
    // no commit: it needs the primary's lock (above the safe point), and every lock while a ticket stands (a fenced
    // key is not locked)
    assert(c[t].keys.contains(c[t].primary));
    match a {
        Action::CommitPrimary { txn } => {
            if txn == t {
                assert(s.locks.dom().contains(c[t].primary));
                if fenced(c, s, t) {
                    let k = choose|k: int| #[trigger] s.fence.contains((t, k));
                    assert(all_locked(c, s, t));
                    assert(c[t].keys.contains(k) && !owns(s, t, k));
                }
                assert(false);
            }
        },
        Action::DecideAsync { txn, .. } => {
            if txn == t {
                assert(s.locks.dom().contains(c[t].primary));
                if fenced(c, s, t) {
                    let k = choose|k: int| #[trigger] s.fence.contains((t, k));
                    assert(c[t].keys.contains(k) && !owns(s, t, k));
                }
                assert(false);
            }
        },
        _ => {},
    }
    assert(!n.commits.dom().contains(t));
    if t > n.safe_point {
        let k = choose|k: int| #[trigger] s.fence.contains((t, k));
        assert(n.fence.contains((t, k)));
    }
}

// ---------------------------------------------------------------------------------------------------
// [M3-e] The fallback
// ---------------------------------------------------------------------------------------------------

/// WHAT A CLASSIC ACKNOWLEDGEMENT SAYS OF THE ASYNC COMMIT, in the form that stays true: a key of `t` is held by a
/// classic lock, or a fence stands on one — either way not every key carries a minimum — or `t` is settled.
pub open spec fn fell_back_told(c: Config, s: State, t: int) -> bool {
    s.lower.dom().contains(t)
        && (settled(s, t) || fenced(c, s, t) || exists|k: int| c[t].keys.contains(k) && #[trigger] plain(s, t, k))
}

/// A lock of `t` that is neither pessimistic nor async.
pub open spec fn plain(s: State, t: int, k: int) -> bool {
    owns(s, t, k) && !s.pess.dom().contains(k) && !s.mins.dom().contains(k)
}

pub proof fn lemma_fell_back_told_stable(c: Config, s: State, a: Action, t: int)
    requires config_ok(c), inv(c, s), enabled(c, s, a), fell_back_told(c, s, t),
    ensures fell_back_told(c, apply(c, s, a), t),
{
    let n = apply(c, s, a);
    super::safety::step_monotone(c, s, a);
    assert(n.safe_point >= s.safe_point);
    assert(n.lower.dom().contains(t));
    if settled(s, t) {
        if s.commits.dom().contains(t) { assert(n.commits.dom().contains(t)); }
        assert(settled(n, t));
    } else if !settled(n, t) {
        if fenced(c, s, t) {
            let kf = choose|kf: int| #[trigger] s.fence.contains((t, kf));
            assert(n.fence.contains((t, kf)));
        } else {
            let k = choose|k: int| c[t].keys.contains(k) && #[trigger] plain(s, t, k);
            assert(s.locks.dom().contains(k) && s.locks[k] == t);
            match a {
                Action::ResolveAbort { txn: u, key: k2 } => {
                    if u == t && k2 == k { assert(!s.abort_auth.contains(t)); assert(false); }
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
            assert(plain(n, t, k));
        }
    }
}

/// A client that holds a classic acknowledgement of `t` knows it.
pub proof fn lemma_fell_back(c: Config, s: State, reps: Set<Rep>, t: int, k: int)
    requires config_ok(c), inv(c, s), acks_kept(s, reps, t), acked_classic(reps, t, k), s.lower.dom().contains(t),
    ensures fell_back_told(c, s, t),
{
    if !settled(s, t) {
        if fenced_unacked(s, reps, t) {
            let kf = choose|kf: int| #[trigger] s.fence.contains((t, kf)) && !acked(reps, t, kf);
            assert(fenced(c, s, t));
        } else {
            if reps.contains(Rep::Prewritten { txn: t, key: k }) { assert(held(s, t, k)); }
            else {
                let p = choose|p: int| #[trigger] reps.contains(Rep::PrewrittenAt { txn: t, key: k, cp: p });
                assert(held_at(s, t, k, p));
            }
            assert(plain(s, t, k));
            assert(s.locks.dom().contains(k));
            assert(c[t].keys.contains(k));
        }
    }
}

/// It rules the async decision out, unless the transaction is settled.
pub proof fn lemma_fell_back_no_mins(c: Config, s: State, t: int)
    requires config_ok(c), inv(c, s), fell_back_told(c, s, t), !settled(s, t),
    ensures !all_mins(c, s, t),
{
    if fenced(c, s, t) {
        let kf = choose|kf: int| #[trigger] s.fence.contains((t, kf));
        assert(c[t].keys.contains(kf) && !owns(s, t, kf));
    } else {
        let k = choose|k: int| c[t].keys.contains(k) && #[trigger] plain(s, t, k);
        assert(c[t].keys.contains(k) && !s.mins.dom().contains(k));
    }
}

} // verus!

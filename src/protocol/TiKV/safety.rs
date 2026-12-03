//! Parameterized safety of the independent model; no implementation hypotheses.
use vstd::prelude::*;
use super::model::*;

verus! {

pub proof fn init_safe(c: Config)
    requires config_ok(c),
    ensures inv(c, initial()),
{}

/// [GC] A committed transaction above the safe point has every key installed or still owned: its records are
/// not collected (`commit_ready`'s third disjunct needs the commit at or below the safe point, and a commit is
/// above its start).
pub proof fn lemma_committed_key(c: Config, s: State, t: int, k: int)
    requires config_ok(c), inv(c, s), s.commits.dom().contains(t), c[t].keys.contains(k), t > s.safe_point,
    ensures s.installed.contains((t, k)) || owns(s, t, k),
{
    assert(s.commits[t] == s.tickets[t]);
    assert(t < s.tickets[t]);
}

/// [GC] A committed transaction with a standing lock is above the safe point (every lock is).
pub proof fn lemma_owner_above(c: Config, s: State, t: int, k: int)
    requires config_ok(c), inv(c, s), owns(s, t, k),
    ensures t > s.safe_point,
{
}

/// [T4] A ticketed, unaborted transaction (a committed one among them) holds no pessimistic lock on its keys.
pub proof fn lemma_no_pess(c: Config, s: State, t: int, k: int)
    requires config_ok(c), inv(c, s), s.tickets.dom().contains(t), !s.aborted.contains(t), c[t].keys.contains(k),
    ensures !(owns(s, t, k) && s.pess.dom().contains(k)),
{
    assert(pess_wf(c, s));
}

/// [T4] A conflict point is at or above the start.
pub proof fn lemma_cpt_above(c: Config, s: State, t: int, k: int)
    requires inv(c, s),
    ensures cpt(s, t, k) >= t,
{
    assert(pess_wf(c, s));
    if s.cp.dom().contains((t, k)) { assert(s.cp[(t, k)] >= t); }
}

/// [T4] A ticket of an unaborted transaction (a commit among them) is above its conflict points on its keys.
pub proof fn lemma_ticket_above_cpt(c: Config, s: State, t: int, k: int)
    requires config_ok(c), inv(c, s), s.tickets.dom().contains(t), !s.aborted.contains(t), c[t].keys.contains(k),
    ensures s.tickets[t] > cpt(s, t, k),
{
    assert(pess_wf(c, s));
    assert(wf(c, s));
    if s.cp.dom().contains((t, k)) { assert(s.tickets[t] > s.cp[(t, k)]); } else { assert(t < s.tickets[t]); }
}

/// All logical versions eligible for a successful read are physically installed, or collected below the read
/// ([GC]: shadowed by an installed version or a collected `Delete`, `gc_sound`).
pub proof fn read_correspondence(c: Config, s: State, r: Read)
    requires config_ok(c), inv(c, s), r.ts > s.safe_point, readable(c, s, r), local_latest(c, s, r),
    ensures latest(c, s, r),
{
    // a visible version is installed, or collected (not owned: the lock would block the read)
    assert forall|t: int| #![auto] visible(c, s, r.ts, r.key, t)
        implies s.installed.contains((t, r.key)) || (!owns(s, t, r.key) && s.commits[t] <= s.safe_point) by {
        assert(c.dom().contains(t));
        assert(c[t].keys.contains(r.key));
        if !s.installed.contains((t, r.key)) {
            if owns(s, t, r.key) {
                assert(s.lower[t] <= s.commits[t]);
                assert(t < s.commits[t]);
                lemma_no_pess(c, s, t, r.key); // [T4] a committed transaction's lock is not a pessimistic one
                // [T3a] the lock's own minimum is below the commit, so it does not let the read through
                if s.mins.dom().contains(r.key) {
                    assert(s.locks[r.key] == t);
                    assert(s.tickets[t] >= s.mins[r.key]);
                }
                assert(false);
            }
            assert(s.commits[t] <= s.safe_point);
        }
    }
    if r.writer == 0 {
        assert forall|t: int| #[trigger] visible(c, s, r.ts, r.key, t) implies
            exists|d: int| #[trigger] visible(c, s, r.ts, r.key, d) && c[d].deletes.contains(r.key) && s.commits[t] <= s.commits[d] by {
            if s.installed.contains((t, r.key)) {
                let d = choose|d: int| #![auto] s.installed.contains((d, r.key)) && c[d].deletes.contains(r.key)
                    && s.commits[d] <= r.ts && s.commits[t] <= s.commits[d];
                assert(s.commits.dom().contains(d));
                assert(visible(c, s, r.ts, r.key, d));
            } else {
                // collected: shadowed by an installed version at or below the safe point (itself at or below an
                // installed `Delete`, by the local answer), or by a collected `Delete`
                assert(s.commits.dom().contains(t) && c[t].data_keys.contains(r.key));
                if exists|u: int| #[trigger] s.installed.contains((u, r.key)) && c[u].data_keys.contains(r.key)
                    && s.commits[t] < s.commits[u] && s.commits[u] <= s.safe_point {
                    let u = choose|u: int| #[trigger] s.installed.contains((u, r.key)) && c[u].data_keys.contains(r.key)
                        && s.commits[t] < s.commits[u] && s.commits[u] <= s.safe_point;
                    assert(s.commits[u] <= r.ts);
                    let d = choose|d: int| #![auto] s.installed.contains((d, r.key)) && c[d].deletes.contains(r.key)
                        && s.commits[d] <= r.ts && s.commits[u] <= s.commits[d];
                    assert(s.commits.dom().contains(d));
                    assert(visible(c, s, r.ts, r.key, d));
                } else {
                    let d = choose|d: int| #[trigger] s.commits.dom().contains(d) && c[d].deletes.contains(r.key)
                        && s.commits[t] <= s.commits[d] && s.commits[d] <= s.safe_point && !s.installed.contains((d, r.key))
                        && (forall|u: int| #[trigger] s.installed.contains((u, r.key)) && c[u].data_keys.contains(r.key) ==> s.commits[u] > s.commits[d]);
                    assert(c[d].data_keys.contains(r.key));
                    assert(visible(c, s, r.ts, r.key, d));
                }
            }
        }
    } else {
        assert(visible(c, s, r.ts, r.key, r.writer));
        assert forall|t: int| #[trigger] visible(c, s, r.ts, r.key, t) implies s.commits[t] <= s.commits[r.writer] by {
            if s.installed.contains((t, r.key)) {
            } else {
                assert(s.commits.dom().contains(t) && c[t].data_keys.contains(r.key));
                if exists|u: int| #[trigger] s.installed.contains((u, r.key)) && c[u].data_keys.contains(r.key)
                    && s.commits[t] < s.commits[u] && s.commits[u] <= s.safe_point {
                    let u = choose|u: int| #[trigger] s.installed.contains((u, r.key)) && c[u].data_keys.contains(r.key)
                        && s.commits[t] < s.commits[u] && s.commits[u] <= s.safe_point;
                    assert(s.commits[u] <= r.ts);
                    assert(s.commits[u] <= s.commits[r.writer]);
                } else {
                    let d = choose|d: int| #[trigger] s.commits.dom().contains(d) && c[d].deletes.contains(r.key)
                        && s.commits[t] <= s.commits[d] && s.commits[d] <= s.safe_point && !s.installed.contains((d, r.key))
                        && (forall|u: int| #[trigger] s.installed.contains((u, r.key)) && c[u].data_keys.contains(r.key) ==> s.commits[u] > s.commits[d]);
                    assert(s.commits[r.writer] > s.commits[d]);
                }
            }
        }
    }
}

/// A retained committed lock is newer than every other logical version on the
/// key: other committed participants must already be installed, and lock_order
/// places their commit before this owner's start. No physical installation of
/// the selected writer and no latest-version guard are needed.
pub proof fn read_through_correspondence(c: Config, s: State, r: Read)
    requires config_ok(c), inv(c, s), enabled(c, s, Action::ReadThrough { read: r }),
    ensures latest(c, s, r),
{
    assert(s.commits.dom().contains(r.writer));
    assert(s.commit_auth[r.writer] == s.commits[r.writer]);
    assert(s.lower.dom().contains(r.writer));
    assert(0 < r.writer < s.commits[r.writer]);
    assert(visible(c, s, r.ts, r.key, r.writer));
    assert forall|t: int| #[trigger] visible(c, s, r.ts, r.key, t)
        implies r.writer != 0 && s.commits[t] <= s.commits[r.writer] by {
        if t != r.writer {
            assert(c.dom().contains(t));
            assert(c[t].keys.contains(r.key));
            assert(!owns(s, t, r.key));
            if s.installed.contains((t, r.key)) {
                // [T4] at or below the owner's conflict point, which its commit is above
                assert(s.commits[t] <= cpt(s, r.writer, r.key));
                lemma_ticket_above_cpt(c, s, r.writer, r.key);
            } else {
                // [GC] collected: at or below the safe point, below the owner's start
                assert(s.commits[t] <= s.safe_point);
                assert(r.writer > s.safe_point);
            }
        }
    }
}

/// [T3a] `<=`, and from `all_locked` alone (the classic commit and the async decision share it). [T4] At or below
/// the conflict point.
pub proof fn commit_predecessor(c: Config, s: State, t: int, u: int, k: int)
    requires config_ok(c), inv(c, s), all_locked(c, s, t),
        s.commits.dom().contains(u), t != u, c[t].keys.contains(k), c[u].keys.contains(k),
    ensures s.commits[u] <= cpt(s, t, k),
{
    assert(owns(s, t, k));
    assert(!owns(s, u, k));
    if s.installed.contains((u, k)) {
        assert(s.commits[u] <= cpt(s, s.locks[k], k));
    } else {
        // [GC] collected: at or below the safe point, below the owner's start
        assert(s.commits[u] <= s.safe_point);
        assert(t > s.safe_point);
        lemma_cpt_above(c, s, t, k);
    }
}

/// [T3a] `wf`'s async-decision clause is kept (split out of `step_wf` for the resource limit).
#[verifier::rlimit(40)]
pub proof fn lemma_wf_async_decided(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures ({
        let n = apply(c, s, a);
        forall|t: int| #[trigger] n.async_decided.contains(t) ==>
            n.commits.dom().contains(t) && (all_locked(c, n, t) ==> all_mins(c, n, t) && max_min(c, n, t, n.commits[t]))
    }),
{
    let n = apply(c, s, a);
    assert(wf(c, s));
    assert(commit_ready(c, s));
    // [T3a] an async decision: of a committed transaction; while all its locks stand, the minima are as decided
    assert forall|t: int| #![trigger n.async_decided.contains(t)] n.async_decided.contains(t) implies
        n.commits.dom().contains(t) && (all_locked(c, n, t) ==> all_mins(c, n, t) && max_min(c, n, t, n.commits[t])) by {
        if s.async_decided.contains(t) {
            assert(s.commits.dom().contains(t));
            if all_locked(c, n, t) {
                // a committed transaction prewrites nothing (every key installed or owned)
                match a {
                    Action::PrewriteAsync { txn, key, min } if txn == t => {
                        lemma_committed_key(c, s, t, key);
                        assert(false);
                    },
                    Action::Prewrite { txn, key } if txn == t => {
                        lemma_committed_key(c, s, t, key);
                        assert(false);
                    },
                    // [T4] nor locks one of its keys pessimistically, and holds no pessimistic lock on one
                    Action::AcquirePessimistic { txn, key, fut } if txn == t => {
                        if c[t].keys.contains(key) {
                            lemma_committed_key(c, s, t, key);
                            lemma_no_pess(c, s, t, key);
                            assert(false);
                        }
                    },
                    Action::PrewritePessimisticAsync { txn, key, min } if txn == t => {
                        lemma_no_pess(c, s, t, key);
                        assert(false);
                    },
                    _ => {},
                }
                lemma_locks_kept(c, s, a, t);
                assert forall|k: int| #![auto] c[t].keys.contains(k) implies owns(s, t, k) by {
                    assert(owns(n, t, k));
                }
                assert(all_locked(c, s, t));
                assert(all_mins(c, s, t) && max_min(c, s, t, s.commits[t]));
                assert(n.commits[t] == s.commits[t]);
                assert forall|k: int| #![auto] c[t].keys.contains(k) implies
                    owns(n, t, k) && n.mins.dom().contains(k) && n.mins[k] == s.mins[k] by {
                    assert(owns(s, t, k) && s.mins.dom().contains(k));
                    assert(owns(n, t, k));
                }
                let k = choose|k: int| #![auto] c[t].keys.contains(k) && s.mins[k] == s.commits[t];
                assert(n.mins[k] == n.commits[t]);
            }
        } else {
            assert(a is DecideAsync);
        }
    }
}

/// [T3b-4 step 2b] A decided transaction's authority: set by the decision, and no action removes an authority entry.
pub proof fn lemma_wf_decided_auth(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures forall|t: int| #[trigger] apply(c, s, a).async_decided.contains(t) ==> apply(c, s, a).commit_auth.dom().contains(t),
{
    let n = apply(c, s, a);
    assert(wf(c, s));
    assert forall|t: int| #[trigger] n.async_decided.contains(t) implies n.commit_auth.dom().contains(t) by {
        if s.async_decided.contains(t) {
            assert(s.commit_auth.dom().contains(t));
            match a {
                Action::ObserveStatus { txn } => {},
                Action::DecideAsync { txn, ts } => {},
                _ => {},
            }
        } else {
            assert(a is DecideAsync);
        }
    }
}

/// [T3b-4 step 2] A decided transaction's primary carries its minimum while held: set with the lock
/// (`PrewriteAsync`), removed only with it; a decided transaction prewrites nothing (its primary is installed or
/// owned, `commit_ready`).
pub proof fn lemma_wf_decided_min(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures ({
        let n = apply(c, s, a);
        forall|t: int| #[trigger] n.async_decided.contains(t) && owns(n, t, c[t].primary) ==> n.mins.dom().contains(c[t].primary)
    }),
{
    let n = apply(c, s, a);
    assert(wf(c, s));
    assert(commit_ready(c, s));
    assert forall|t: int| #[trigger] n.async_decided.contains(t) && owns(n, t, c[t].primary) implies n.mins.dom().contains(c[t].primary) by {
        let p = c[t].primary;
        if s.async_decided.contains(t) {
            assert(s.commits.dom().contains(t));
            match a {
                Action::PrewriteAsync { txn, key, min } => {
                    if txn == t { lemma_committed_key(c, s, t, key); assert(false); }
                    else {
                        if key == p { assert(owns(n, txn, p)); assert(false); }
                        assert(owns(s, t, p) && s.mins.dom().contains(p));
                    }
                },
                Action::Prewrite { txn, key } => {
                    if txn == t { lemma_committed_key(c, s, t, key); assert(false); }
                    else {
                        if key == p { assert(owns(n, txn, p)); assert(false); }
                        assert(owns(s, t, p) && s.mins.dom().contains(p));
                    }
                },
                // [T4] a committed transaction's primary is not locked pessimistically
                Action::AcquirePessimistic { txn, key, fut } => {
                    if txn == t && key == p { lemma_committed_key(c, s, t, p); lemma_no_pess(c, s, t, p); assert(false); }
                    lemma_locks_kept(c, s, a, t);
                    assert(owns(s, t, p) && s.mins.dom().contains(p));
                },
                Action::PrewritePessimisticAsync { txn, key, min } => {
                    if txn == t && key == p { lemma_no_pess(c, s, t, p); assert(false); }
                    lemma_locks_kept(c, s, a, t);
                    assert(owns(s, t, p) && s.mins.dom().contains(p));
                },
                _ => {
                    lemma_locks_kept(c, s, a, t);
                    assert(owns(s, t, p) && s.mins.dom().contains(p));
                },
            }
        } else {
            assert(a is DecideAsync);
            assert(all_mins(c, s, t));
            assert(c[t].keys.contains(p));
        }
    }
}

/// [T3a] A key witnessing `!all_mins`.
pub proof fn lemma_not_all_mins_witness(c: Config, s: State, t: int)
    requires !all_mins(c, s, t),
    ensures exists|k: int| #[trigger] c[t].keys.contains(k) && !(owns(s, t, k) && s.mins.dom().contains(k)),
{
    if !(exists|k: int| #[trigger] c[t].keys.contains(k) && !(owns(s, t, k) && s.mins.dom().contains(k))) {
        assert forall|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k) implies owns(s, t, k) && s.mins.dom().contains(k) by {}
        assert(all_mins(c, s, t));
    }
}

/// [T3a] `wf`'s fallen-back clause is kept (split out of `step_wf` for the resource limit).
#[verifier::rlimit(40)]
pub proof fn lemma_wf_fell_back(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures ({
        let n = apply(c, s, a);
        forall|t: int| #![auto] n.tickets.dom().contains(t) && !n.async_decided.contains(t)
            && !n.aborted.contains(t) ==> !all_mins(c, n, t)
    }),
{
    let n = apply(c, s, a);
    assert(wf(c, s));
    assert(commit_ready(c, s));
    // [T3a] a TSO ticket's transaction fell back: a key not async-locked by it, kept while unaborted
    assert forall|t: int| #![auto] n.tickets.dom().contains(t) && !n.async_decided.contains(t)
        && !n.aborted.contains(t) implies !all_mins(c, n, t) by {
        match a {
            Action::IssueCommit { txn, ts } if txn == t => {
                assert(!all_mins(c, s, t));
                lemma_not_all_mins_witness(c, s, t);
                let k = choose|k: int| #[trigger] c[t].keys.contains(k) && !(owns(s, t, k) && s.mins.dom().contains(k));
                assert(c[t].keys.contains(k) && !(owns(s, t, k) && s.mins.dom().contains(k)));
                assert(n.locks == s.locks && n.mins == s.mins);
                assert(!(owns(n, t, k) && n.mins.dom().contains(k)));
                assert(!all_mins(c, n, t));
            },
            _ => {
                assert(s.tickets.dom().contains(t) && !s.async_decided.contains(t) && !s.aborted.contains(t));
                assert(!all_mins(c, s, t));
                if !(a is PrewriteAsync && a->PrewriteAsync_txn == t) { lemma_locks_kept(c, s, a, t); }
                lemma_not_all_mins_witness(c, s, t);
                let k = choose|k: int| #[trigger] c[t].keys.contains(k) && !(owns(s, t, k) && s.mins.dom().contains(k));
                assert(c[t].keys.contains(k) && !(owns(s, t, k) && s.mins.dom().contains(k)));
                if owns(n, t, k) && n.mins.dom().contains(k) {
                    // `t` gained an async lock on `k`: only `PrewriteAsync{t, k}`, which `t` (ticketed and unaborted:
                    // pending with every key locked, or committed with every key installed or owned) cannot run
                    match a {
                        Action::PrewriteAsync { txn, key, min } => {
                            if !(txn == t && key == k) {
                                if key == k { assert(txn == t); }
                                assert(owns(s, t, k));
                                assert(s.mins.dom().contains(k));
                            } else if pending(s, t) {
                                assert(all_locked(c, s, t));
                                assert(owns(s, t, k));
                                assert(!s.locks.dom().contains(key));
                            } else {
                                assert(s.commits.dom().contains(t));
                                lemma_committed_key(c, s, t, k);
                                assert(!s.installed.contains((t, key)) && !s.locks.dom().contains(key));
                            }
                        },
                        // [T4] a ticketed unaborted transaction holds no pessimistic lock on its keys
                        Action::PrewritePessimisticAsync { txn, key, min } if txn == t && key == k => {
                            lemma_no_pess(c, s, t, k);
                        },
                        _ => { assert(owns(s, t, k) && s.mins.dom().contains(k)); },
                    }
                    assert(false);
                }
                assert(!all_mins(c, n, t));
            },
        }
    }
}

#[verifier::rlimit(40)]
pub proof fn step_wf(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures wf(c, apply(c, s, a)),
{
    assert(wf(c, s));
    let n = apply(c, s, a);
    assert(n.clock >= 0);
    assert(n.lower.dom().subset_of(c.dom()));
    assert forall|r: int| #[trigger] n.snapshots.contains(r) implies 0 < r <= n.clock by {
        if s.snapshots.contains(r) { assert(0 < r <= s.clock); }
    }
    assert forall|t: int| #![auto] n.lower.dom().contains(t)
        implies 0 < t <= n.clock && n.lower[t] >= c[t].initial_floor && n.lower[t] > t by {
        if s.lower.dom().contains(t) {
            assert(0 < t <= s.clock && s.lower[t] >= c[t].initial_floor && s.lower[t] > t);
        }
    }
    // [T3a] a ticket is above its start: a TSO ticket by the clock, an async decision by its minima
    assert forall|t: int| #![auto] n.tickets.dom().contains(t) implies n.lower.dom().contains(t) && t < n.tickets[t] by {
        match a {
            Action::DecideAsync { txn, ts } if txn == t => {
                let k = choose|k: int| #![auto] c[t].keys.contains(k) && s.mins[k] == ts;
                assert(owns(s, t, k) && s.mins.dom().contains(k));
                assert(s.mins[k] > s.locks[k]);
            },
            _ => {},
        }
    }
    assert forall|t: int| #![auto] n.tickets.dom().contains(t) && !n.async_decided.contains(t)
        implies n.tickets[t] <= n.clock by {
        if s.tickets.dom().contains(t) { assert(s.tickets[t] <= s.clock); }
    }
    assert forall|t: int, u: int| #![auto] n.tickets.dom().contains(t) && !n.async_decided.contains(t)
        && n.lower.dom().contains(u) implies n.tickets[t] != u by {
        match a {
            Action::IssueCommit { txn, ts } if txn == t => {
                assert(s.lower.dom().contains(u));
                assert(u <= s.clock < ts);
            },
            Action::Begin { txn } if txn == u => {
                assert(s.tickets.dom().contains(t));
                assert(s.tickets[t] <= s.clock < txn);
            },
            _ => {
                assert(s.tickets.dom().contains(t) && s.lower.dom().contains(u));
                assert(s.tickets[t] != u);
            },
        }
    }
    assert forall|t: int, u: int| #![auto] n.tickets.dom().contains(t) && !n.async_decided.contains(t)
        && n.tickets.dom().contains(u) && !n.async_decided.contains(u)
        && t != u implies n.tickets[t] != n.tickets[u] by {
        match a {
            Action::IssueCommit { txn, ts } if txn == t => {
                assert(s.tickets.dom().contains(u));
                assert(s.tickets[u] <= s.clock < ts);
            },
            Action::IssueCommit { txn, ts } if txn == u => {
                assert(s.tickets.dom().contains(t));
                assert(s.tickets[t] <= s.clock < ts);
            },
            _ => {
                assert(s.tickets.dom().contains(t) && s.tickets.dom().contains(u));
                assert(s.tickets[t] != s.tickets[u]);
            },
        }
    }
    assert forall|t: int| #![auto] n.commits.dom().contains(t) implies
        n.tickets.dom().contains(t) && n.commits[t] == n.tickets[t]
            && n.commits[t] >= n.lower[t] && !n.aborted.contains(t) by {
        if s.commits.dom().contains(t) {
            assert(s.tickets.dom().contains(t));
            assert(s.lower.dom().contains(t));
            assert(t <= s.clock);
            match a {
                // [T3a] a committed transaction's primary is installed or owned: no async prewrite of it
                Action::PrewriteAsync { txn, key, min } if txn == t => {
                    lemma_committed_key(c, s, t, key);
                    assert(false);
                },
                // [T4] nor a pessimistic lock of it prewritten async
                Action::PrewritePessimisticAsync { txn, key, min } if txn == t => {
                    lemma_no_pess(c, s, t, key);
                    assert(false);
                },
                _ => {},
            }
        } else {
            assert(a is CommitPrimary || a is DecideAsync);
        }
    }
    // [GC] the safe point is a timestamp; every standing lock is above it
    assert(n.safe_point >= 0);
    assert forall|k: int| #[trigger] n.locks.dom().contains(k) implies n.locks[k] > n.safe_point by {
        match a {
            Action::Prewrite { txn, key } if key == k => {},
            Action::PrewriteAsync { txn, key, min } if key == k => {},
            Action::AcquirePessimistic { txn, key, fut } if key == k => {}, // [T4]
            Action::AdvanceSafePoint { sp } => { assert(s.locks.dom().contains(k)); },
            _ => { assert(s.locks.dom().contains(k) && n.locks[k] == s.locks[k]); },
        }
    }
    lemma_wf_async_decided(c, s, a);
    lemma_wf_decided_min(c, s, a); // [T3b-4 step 2]
    lemma_wf_decided_auth(c, s, a); // [T3b-4 step 2b]
    lemma_wf_fell_back(c, s, a);
    // [T3a] a minimum: an async lock's, above its transaction's start
    assert forall|k: int| #[trigger] n.mins.dom().contains(k) implies n.locks.dom().contains(k) && n.mins[k] > n.locks[k] by {
        match a {
            Action::PrewriteAsync { txn, key, min } if key == k => {},
            Action::PrewritePessimisticAsync { txn, key, min } if key == k => { assert(s.locks.dom().contains(k)); }, // [T4]
            _ => {
                assert(s.mins.dom().contains(k));
                assert(s.locks.dom().contains(k) && s.mins[k] > s.locks[k]);
            },
        }
    }
    assert forall|k: int| #![auto] n.locks.dom().contains(k) implies
        n.lower.dom().contains(n.locks[k])
            && (n.pess.dom().contains(k) || c[n.locks[k]].keys.contains(k)) && c[n.locks[k]].lockable.contains(k)
            && !n.installed.contains((n.locks[k], k))
            && (!n.rollback.contains((n.locks[k], k))
                || ((n.aborted.contains(n.locks[k]) || n.cancelled.contains(n.locks[k]) || fenced(c, n, n.locks[k]))
                    && k != c[n.locks[k]].primary)) by {
        // [DS-M3] a fence of a transaction above the safe point stands after the step
        let tk = n.locks[k];
        if fenced(c, s, tk) {
            let kf = choose|kf: int| #[trigger] s.fence.contains((tk, kf));
            if s.locks.dom().contains(k) && s.locks[k] == tk { assert(tk > s.safe_point); }
            assert(tk > s.safe_point);
            assert(n.fence.contains((tk, kf)));
        }
        match a {
            Action::Prewrite { txn, key } if key == k => { assert(c[txn].lockable.contains(k)); },
            Action::PrewriteAsync { txn, key, min } if key == k => { assert(c[txn].lockable.contains(k)); },
            Action::AcquirePessimistic { txn, key, fut } if key == k => {},
            _ => {
                if s.locks.dom().contains(k) && n.locks[k] == s.locks[k] {
                    assert(s.lower.dom().contains(s.locks[k]) && (s.pess.dom().contains(k) || c[s.locks[k]].keys.contains(k))
                        && c[s.locks[k]].lockable.contains(k));
                }
            },
        }
    }
    assert forall|p: (int, int)| #![auto] n.installed.contains(p) implies
        n.commits.dom().contains(p.0) && c[p.0].keys.contains(p.1) by {
        if s.installed.contains(p) { assert(s.commits.dom().contains(p.0)); }
    }
    assert forall|p: (int, int)| #![auto] n.rollback.contains(p) implies c[p.0].keys.contains(p.1) && n.lower.dom().contains(p.0) by {
        if s.rollback.contains(p) { assert(c[p.0].keys.contains(p.1)); assert(s.lower.dom().contains(p.0)); step_lower_bound(c, s, a, p.0); }
        else {
            // [GC] a new rollback record: `AbortPrimary` (begun) or `ResolveAbort` (decided against, cancelled or fenced: each began)
            match a {
                Action::AbortPrimary { txn } => { assert(p.0 == txn); },
                Action::ResolveAbort { txn, key } => {
                    assert(p.0 == txn);
                    if s.abort_auth.contains(txn) { assert(s.aborted.contains(txn)); }
                    else if s.cancelled.contains(txn) {}
                    else if fenced(c, s, txn) { let k2 = choose|k2: int| #[trigger] s.fence.contains((txn, k2)); }
                    else {} // [DS-M3] below the safe point, uncommitted
                },
                _ => { assert(false); },
            }
        }
    }
    // [T3a] a fenced key: never owned or installed by its transaction, which never commits
    assert forall|p: (int, int)| #![auto] n.fence.contains(p) implies
        n.lower.dom().contains(p.0) && c[p.0].keys.contains(p.1) && p.1 != c[p.0].primary
            && !owns(n, p.0, p.1) && !n.installed.contains(p) && !n.commits.dom().contains(p.0) by {
        if s.fence.contains(p) {
            match a {
                Action::CommitPrimary { txn } if txn == p.0 => {
                    assert(all_locked(c, s, p.0));
                    assert(owns(s, p.0, p.1));
                },
                Action::DecideAsync { txn, ts } if txn == p.0 => {
                    assert(owns(s, p.0, p.1));
                },
                _ => {},
            }
        } else {
            match a {
                Action::FenceSecondary { txn, key } => {
                    if s.commits.dom().contains(txn) {
                        lemma_committed_key(c, s, txn, key);
                        lemma_no_pess(c, s, txn, key); // [T4]
                    }
                },
                _ => { assert(false); },
            }
        }
    }
    // [T3a] a rollback record's transaction decided against, cancelled, or fenced; [GC] or, its fence collected, at
    // or below the safe point and uncommitted (a fenced transaction never commits, and a transaction at or below
    // the safe point holds no lock, so it never commits later either)
    assert forall|p: (int, int)| #![auto] n.rollback.contains(p) implies
        n.aborted.contains(p.0) || n.cancelled.contains(p.0) || fenced(c, n, p.0)
        || (p.0 <= n.safe_point && !n.commits.dom().contains(p.0)) by {
        if s.rollback.contains(p) {
            if fenced(c, s, p.0) {
                let k = choose|k: int| #[trigger] s.fence.contains((p.0, k));
                if n.fence.contains((p.0, k)) {
                } else {
                    match a {
                        Action::GcFence { txn, key } => { assert(txn == p.0 && key == k); },
                        _ => { assert(n.fence.contains((p.0, k))); },
                    }
                    assert(!s.commits.dom().contains(p.0));
                }
            } else if !(s.aborted.contains(p.0) || s.cancelled.contains(p.0)) {
                assert(p.0 <= s.safe_point && !s.commits.dom().contains(p.0));
                // a commit now would be of a transaction with a lock, which is above the safe point
                match a {
                    Action::CommitPrimary { txn } if txn == p.0 => { assert(owns(s, p.0, c[p.0].primary)); },
                    Action::DecideAsync { txn, ts } if txn == p.0 => { assert(owns(s, p.0, c[p.0].primary)); },
                    _ => {},
                }
            }
        } else {
            match a {
                Action::ResolveAbort { txn, key } => {
                    if fenced(c, s, txn) {
                        let k = choose|k: int| #[trigger] s.fence.contains((txn, k));
                        assert(n.fence.contains((txn, k)));
                    }
                },
                _ => {},
            }
        }
    }
    assert forall|t: int| #![auto] n.cancelled.contains(t) implies n.lower.dom().contains(t)
        && !n.tickets.dom().contains(t) && !n.commits.dom().contains(t) by {
        match a {
            Action::Cancel { txn } if txn == t => {
                assert(s.lower.dom().contains(t) && !s.commits.dom().contains(t));
                assert(!s.tickets.dom().contains(t));
            },
            _ => {
                assert(s.cancelled.contains(t));
                assert(s.lower.dom().contains(t));
                assert(!s.tickets.dom().contains(t) && !s.commits.dom().contains(t));
            },
        }
    }
    assert forall|t: int| #![auto] n.commits.dom().contains(t)
        implies n.installed.contains((t, c[t].primary)) || n.async_decided.contains(t) || n.commits[t] <= n.safe_point by {
        if s.commits.dom().contains(t) {
            assert(s.installed.contains((t, c[t].primary)) || s.async_decided.contains(t) || s.commits[t] <= s.safe_point);
            // [GC] a collection of the primary's record says the commit is at or below the safe point
            match a {
                Action::GcVersion { txn, key } if txn == t && key == c[t].primary => {},
                Action::GcDelete { txn, key } if txn == t && key == c[t].primary => {},
                Action::GcNeutral { txn, key } if txn == t && key == c[t].primary => {},
                _ => {},
            }
        } else {
            assert(a == Action::CommitPrimary { txn: t } || a is DecideAsync);
        }
    }
    assert forall|p: (int, int)| #![auto] n.rollback.contains(p) && p.1 == c[p.0].primary
        implies n.aborted.contains(p.0) by {
        if s.rollback.contains(p) {
            assert(s.aborted.contains(p.0));
        } else {
            match a {
                Action::AbortPrimary { txn } => {
                    assert(p == (txn, c[txn].primary));
                },
                Action::ResolveAbort { txn, key } => {
                    assert(p == (txn, key));
                    assert(key == c[txn].primary);
                    assert(s.aborted.contains(txn));
                },
                _ => { assert(false); },
            }
        }
    }
    match a {
        Action::Begin { txn } => {},
        Action::Snapshot { ts } => {},
        Action::Prewrite { txn, key } => {},
        Action::IssueCommit { txn, ts } => {},
        Action::CommitPrimary { txn } => {
            assert(all_locked(c, s, txn));
        },
        Action::AbortPrimary { txn } => {},
        Action::Cancel { txn } => {},
        Action::ResolveCommit { txn, key } => {},
        Action::ResolveAbort { txn, key } => {},
        Action::PushMin { txn, lower } => {},
        Action::ObserveStatus { txn } => {},
        Action::AuthorizeBypass { txn, snapshot } => {},
        Action::ReadKey { read } => {},
        Action::ReadThrough { read } => {},
        Action::Collapse { txn, key } => {},
        Action::PrewriteAsync { txn, key, min } => {},
        Action::DecideAsync { txn, ts } => {},
        Action::FenceSecondary { txn, key } => {},
        // [GC]
        Action::AdvanceSafePoint { sp } => {},
        Action::GcVersion { txn, key } => {},
        Action::GcDelete { txn, key } => {},
        Action::GcNeutral { txn, key } => {},
        Action::GcFence { txn, key } => {},
        // [T4a]
        Action::AcquirePessimistic { txn, key, fut } => {},
        Action::PrewritePessimistic { txn, key } => {},
        Action::PrewritePessimisticAsync { txn, key, min } => {},
        Action::PessimisticRollback { txn, key } => {},
        Action::Stutter => {},
    }
}

#[verifier::rlimit(40)]
pub proof fn step_ready(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures commit_ready(c, apply(c, s, a)), lock_order(apply(c, s, a)),
{
    let n = apply(c, s, a);
    assert(wf(c, s));
    assert(commit_ready(c, s));
    reveal(all_locked);
    assert forall|t: int| #![auto] n.tickets.dom().contains(t) && pending(n, t)
        implies all_locked(c, n, t) by {
        match a {
            Action::IssueCommit { txn, ts } if txn == t => {
                assert(all_locked(c, s, t));
                assert forall|k: int| #![auto] c[t].keys.contains(k) implies owns(n, t, k) by {
                    assert(owns(s, t, k));
                }
            },
            _ => {
                assert(s.tickets.dom().contains(t));
                assert(pending(s, t));
                assert(all_locked(c, s, t));
                assert forall|k: int| #![auto] c[t].keys.contains(k) implies owns(n, t, k) by {
                    assert(owns(s, t, k));
                    lemma_no_pess(c, s, t, k); // [T4] no pessimistic lock of `t`'s goes
                }
            },
        }
    }
    assert forall|t: int, k: int| #![auto] n.commits.dom().contains(t) && c[t].keys.contains(k)
        implies n.installed.contains((t, k)) || owns(n, t, k) || n.commits[t] <= n.safe_point by {
        match a {
            Action::CommitPrimary { txn } if txn == t => {
                assert(all_locked(c, s, t));
                assert(owns(s, t, k));
            },
            Action::DecideAsync { txn, ts } if txn == t => {
                assert(owns(s, t, k));
            },
            _ => {
                assert(s.commits.dom().contains(t));
                assert(s.installed.contains((t, k)) || owns(s, t, k) || s.commits[t] <= s.safe_point);
                if owns(s, t, k) { lemma_no_pess(c, s, t, k); } // [T4]
                // [GC] a collection says the commit is at or below the safe point
                match a {
                    Action::GcVersion { txn, key } if txn == t && key == k => {},
                    Action::GcDelete { txn, key } if txn == t && key == k => {},
                    Action::GcNeutral { txn, key } if txn == t && key == k => {},
                    _ => {},
                }
            },
        }
    }
    assert forall|k: int, u: int| n.locks.dom().contains(k) && n.installed.contains((u, k))
        implies n.commits[u] <= cpt(n, n.locks[k], k) by {
        match a {
            Action::Prewrite { txn, key } if key == k => {},
            Action::PrewriteAsync { txn, key, min } if key == k => {},
            Action::AcquirePessimistic { txn, key, fut } if key == k => {}, // [T4]
            _ => {
                assert(s.locks.dom().contains(k));
                assert(s.installed.contains((u, k)));
                assert(cpt(n, n.locks[k], k) == cpt(s, s.locks[k], k));
            },
        }
    }
}

pub proof fn step_conflicts(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures write_conflict_free(c, apply(c, s, a)),
{
    let n = apply(c, s, a);
    // [T4] a committed transaction's conflict points on its keys stay: it locks and prewrites none of them again
    assert forall|t: int, k: int| #![trigger cpt(n, t, k)] s.commits.dom().contains(t) && c[t].keys.contains(k)
        implies cpt(n, t, k) == cpt(s, t, k) by {
        match a {
            Action::Prewrite { txn, key } if txn == t && key == k => { lemma_committed_key(c, s, t, k); },
            Action::PrewriteAsync { txn, key, min } if txn == t && key == k => { lemma_committed_key(c, s, t, k); },
            Action::AcquirePessimistic { txn, key, fut } if txn == t && key == k => {
                lemma_committed_key(c, s, t, k);
                lemma_no_pess(c, s, t, k);
            },
            _ => {},
        }
    }
    assert forall|t: int, u: int, k: int| #![auto] n.commits.dom().contains(t) && n.commits.dom().contains(u)
        && t != u && c[t].keys.contains(k) && c[u].keys.contains(k)
        implies n.commits[t] <= cpt(n, u, k) || n.commits[u] <= cpt(n, t, k) by {
        match a {
            Action::CommitPrimary { txn } if txn == t => {
                assert(all_locked(c, s, t));
                commit_predecessor(c, s, t, u, k);
            },
            Action::CommitPrimary { txn } if txn == u => {
                assert(all_locked(c, s, u));
                commit_predecessor(c, s, u, t, k);
            },
            Action::DecideAsync { txn, ts } if txn == t => {
                commit_predecessor(c, s, t, u, k);
            },
            Action::DecideAsync { txn, ts } if txn == u => {
                commit_predecessor(c, s, u, t, k);
            },
            _ => {},
        }
    }
}

/// [GC] A recorded read's logical answer is kept by a step that adds no visible version at its key (the commits
/// are a submap; `latest` reads the commits alone).
pub proof fn lemma_latest_kept(c: Config, s: State, n: State, r: Read)
    requires
        latest(c, s, r),
        forall|u: int| #[trigger] s.commits.dom().contains(u) ==> n.commits.dom().contains(u) && n.commits[u] == s.commits[u],
        forall|u: int| #[trigger] visible(c, n, r.ts, r.key, u) ==> visible(c, s, r.ts, r.key, u),
    ensures latest(c, n, r),
{
    if r.writer == 0 {
        assert forall|t: int| #[trigger] visible(c, n, r.ts, r.key, t) implies
            exists|d: int| #[trigger] visible(c, n, r.ts, r.key, d) && c[d].deletes.contains(r.key) && n.commits[t] <= n.commits[d] by {
            assert(visible(c, s, r.ts, r.key, t));
            let d = choose|d: int| #[trigger] visible(c, s, r.ts, r.key, d) && c[d].deletes.contains(r.key) && s.commits[t] <= s.commits[d];
            assert(visible(c, n, r.ts, r.key, d));
        }
    } else {
        assert(visible(c, n, r.ts, r.key, r.writer));
        assert forall|t: int| #[trigger] visible(c, n, r.ts, r.key, t) implies n.commits[t] <= n.commits[r.writer] by {
            assert(visible(c, s, r.ts, r.key, t));
        }
    }
}

#[verifier::rlimit(60)]
pub proof fn step_reads(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures snapshot_safe(c, apply(c, s, a)), read_fences(c, apply(c, s, a)),
{
    let n = apply(c, s, a);
    assert(wf(c, s));
    assert(snapshot_safe(c, s));
    assert(read_fences(c, s));
    assert(commit_ready(c, s));
    assert forall|r: Read| #![auto] n.reads.contains(r)
        implies n.snapshots.contains(r.ts) && latest(c, n, r) by {
        match a {
            Action::ReadKey { read } if read == r => {
                read_correspondence(c, s, r);
                assert(n.commits == s.commits);
                lemma_latest_kept(c, s, n, r);
            },
            Action::ReadThrough { read } if read == r => {
                read_through_correspondence(c, s, r);
                assert(n.commits == s.commits);
                lemma_latest_kept(c, s, n, r);
            },
            _ => {
                assert(s.reads.contains(r));
                assert(latest(c, s, r));
                match a {
                    Action::CommitPrimary { txn: t } => {
                        assert(!s.commits.dom().contains(t));
                        if c[t].data_keys.contains(r.key) && s.tickets[t] <= r.ts {
                            assert(s.lower[t] > r.ts);
                            assert(false);
                        }
                        assert forall|u: int| visible(c, n, r.ts, r.key, u)
                            implies visible(c, s, r.ts, r.key, u) by {}
                    },
                    // [T3a] the decision is above every read at a data key: the key's minimum is above the
                    // read, or the read found the lock and was let through by the floor, which the decision covers
                    Action::DecideAsync { txn: t, ts } => {
                        assert(!s.commits.dom().contains(t));
                        if c[t].data_keys.contains(r.key) && ts <= r.ts {
                            assert(c[t].keys.contains(r.key));
                            assert(enabled(c, s, Action::DecideAsync { txn: t, ts }));
                            assert(all_mins(c, s, t) && max_min(c, s, t, ts));
                            assert(owns(s, t, r.key) && s.mins.dom().contains(r.key));
                            assert(s.mins[r.key] <= ts);
                            if fenced(c, s, t) {
                                let k = choose|k: int| #[trigger] s.fence.contains((t, k));
                                assert(!owns(s, t, k));
                                assert(owns(s, t, k));
                            }
                            if fallen_back(c, s, t) {
                                let k = choose|k: int| c[t].keys.contains(k) && #[trigger] owns(s, t, k) && !s.mins.dom().contains(k)
                                    && !s.pess.dom().contains(k);
                                assert(s.mins.dom().contains(k));
                            }
                            assert(s.lower[t] > r.ts);
                            assert(false);
                        }
                        assert forall|u: int| visible(c, n, r.ts, r.key, u)
                            implies visible(c, s, r.ts, r.key, u) by {}
                    },
                    _ => {},
                }
                assert forall|u: int| visible(c, n, r.ts, r.key, u)
                    implies visible(c, s, r.ts, r.key, u) by {}
                assert forall|u: int| #[trigger] s.commits.dom().contains(u) implies n.commits.dom().contains(u) && n.commits[u] == s.commits[u] by {}
                lemma_latest_kept(c, s, n, r);
            },
        }
    }
    assert forall|r: Read, t: int| n.reads.contains(r) && n.tickets.dom().contains(t)
        && pending(n, t) && c[t].data_keys.contains(r.key) && n.tickets[t] <= r.ts
        implies n.lower[t] > r.ts by {
        match a {
            Action::ReadKey { read } if read == r => {
                assert(pending(s, t));
                assert(c.dom().contains(t));
                assert(c[t].keys.contains(r.key));
                assert(all_locked(c, s, t));
                assert(owns(s, t, r.key));
                lemma_no_pess(c, s, t, r.key); // [T4] its lock is not a pessimistic one
                assert(t < s.tickets[t]);
                // [T3a] the lock's minimum is at most the ticket: it did not let the read through either
                if s.mins.dom().contains(r.key) {
                    assert(s.locks[r.key] == t);
                    assert(s.tickets[t] >= s.mins[r.key]);
                }
            },
            Action::ReadThrough { read } if read == r => {
                assert(pending(s, t));
                assert(c.dom().contains(t));
                assert(c[t].keys.contains(r.key));
                assert(all_locked(c, s, t));
                assert(owns(s, t, r.key));
                assert(owns(s, r.writer, r.key));
                assert(t == r.writer);
                assert(s.commits.dom().contains(r.writer));
                assert(false);
            },
            Action::IssueCommit { txn, ts } if txn == t => {
                assert(s.reads.contains(r));
                assert(s.snapshots.contains(r.ts));
                assert(r.ts <= s.clock);
            },
            _ => {
                assert(s.reads.contains(r));
                assert(s.tickets.dom().contains(t));
                assert(pending(s, t));
                assert(s.lower[t] > r.ts);
            },
        }
    }
}

/// Begin cannot reuse a started transaction, and PushMin only raises its bound.
/// Every other action (including decision, reticketing and rollback-history
/// collapse represented by late secondary prewrite) retains the bound verbatim.
pub proof fn step_lower_bound(c: Config, s: State, a: Action, t: int)
    requires config_ok(c), inv(c, s), enabled(c, s, a), s.lower.dom().contains(t),
    ensures apply(c, s, a).lower.dom().contains(t),
        apply(c, s, a).lower[t] >= s.lower[t],
{
    match a {
        Action::Begin { txn } => {
            assert(t <= s.clock < txn);
            assert(t != txn);
        },
        Action::PushMin { txn, lower } => {
            if txn == t { assert(lower >= s.lower[t]); }
        },
        Action::PrewriteAsync { txn, key, min } => {},
        _ => {},
    }
}

/// A durable floor excludes a visible commit even after the primary disappears.
pub proof fn lower_bound_excludes(c: Config, s: State, t: int, snapshot: int)
    requires config_ok(c), inv(c, s), s.lower.dom().contains(t), s.lower[t] > snapshot,
    ensures s.commits.dom().contains(t) ==> s.commits[t] > snapshot,
        forall|key: int| !visible(c, s, snapshot, key, t),
{}

pub proof fn step_authority(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures authority_sound(apply(c, s, a)),
{
    let n = apply(c, s, a);
    // [T3b-4 step 2b] the decision's authority is its commit
    assert forall|t: int| #[trigger] n.commit_auth.dom().contains(t) implies n.commits.dom().contains(t) && n.commit_auth[t] == n.commits[t] by {
        match a {
            Action::DecideAsync { txn, ts } => {},
            Action::ObserveStatus { txn } => {},
            _ => {},
        }
    }
    assert forall|p: (int, int)| #![auto] n.bypass.contains(p) implies
        n.lower.dom().contains(p.0) && (n.aborted.contains(p.0) || n.lower[p.0] > p.1
            || (n.commits.dom().contains(p.0) && n.commits[p.0] > p.1)) by {
        if s.bypass.contains(p) {
            assert(s.lower.dom().contains(p.0));
            assert(p.0 <= s.clock);
            step_lower_bound(c, s, a, p.0);
        }
    }
}

/// [T3a] A fenced transaction owns none of its fenced keys, so it is never all-locked.
pub proof fn fenced_not_locked(c: Config, s: State, t: int)
    requires config_ok(c), inv(c, s), fenced(c, s, t),
    ensures !all_locked(c, s, t),
{
    let k = choose|k: int| #[trigger] s.fence.contains((t, k));
    assert(!owns(s, t, k));
}

/// [T3a] A transaction's locks after a step that is not its own async prewrite: every key it owns afterwards it
/// owned before, with the same minimum status.
pub proof fn lemma_locks_kept(c: Config, s: State, a: Action, t: int)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
        !(a is PrewriteAsync && a->PrewriteAsync_txn == t),
    ensures forall|k: int| #[trigger] owns(apply(c, s, a), t, k) ==>
        (owns(s, t, k)
            && (apply(c, s, a).mins.dom().contains(k) == s.mins.dom().contains(k))
            && (s.mins.dom().contains(k) ==> apply(c, s, a).mins[k] == s.mins[k]))
        || (a == Action::Prewrite { txn: t, key: k } && !apply(c, s, a).mins.dom().contains(k))
        // [T4] a new pessimistic lock (no minimum), or the transaction's pessimistic lock prewritten async
        || (a is AcquirePessimistic && a->AcquirePessimistic_txn == t && a->AcquirePessimistic_key == k
            && !apply(c, s, a).mins.dom().contains(k))
        || (a is PrewritePessimisticAsync && a->PrewritePessimisticAsync_txn == t && a->PrewritePessimisticAsync_key == k
            && owns(s, t, k) && s.pess.dom().contains(k)),
{
    let n = apply(c, s, a);
    assert(pess_wf(c, s));
    assert forall|k: int| #[trigger] owns(n, t, k) implies
        (owns(s, t, k)
            && (n.mins.dom().contains(k) == s.mins.dom().contains(k))
            && (s.mins.dom().contains(k) ==> n.mins[k] == s.mins[k]))
        || (a == Action::Prewrite { txn: t, key: k } && !n.mins.dom().contains(k))
        || (a is AcquirePessimistic && a->AcquirePessimistic_txn == t && a->AcquirePessimistic_key == k
            && !n.mins.dom().contains(k))
        || (a is PrewritePessimisticAsync && a->PrewritePessimisticAsync_txn == t && a->PrewritePessimisticAsync_key == k
            && owns(s, t, k) && s.pess.dom().contains(k)) by {
        match a {
            Action::Prewrite { txn, key } => {
                if key == k { assert(txn == t); assert(!s.mins.dom().contains(k)); assert(!n.mins.dom().contains(k)); }
            },
            Action::PrewriteAsync { txn, key, min } => {
                if key == k { assert(txn == t); assert(false); }
            },
            Action::AcquirePessimistic { txn, key, fut } => {
                // an unlocked key, or the transaction's pessimistic lock: no minimum either way
                if key == k { assert(txn == t); assert(!s.mins.dom().contains(k)); }
            },
            _ => {},
        }
    }
}

/// [T3a] The async invariants: a minimum at or below a completed read is fenced by the floor, and a ticket is at
/// or above each of the transaction's minima.
#[verifier::rlimit(40)]
pub proof fn step_async(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures async_fences(c, apply(c, s, a)), min_sound(apply(c, s, a)),
{
    let n = apply(c, s, a);
    assert(wf(c, s));
    assert(commit_ready(c, s));
    assert(async_fences(c, s));
    assert(min_sound(s));
    // fences only grow, [GC] except a collected one: its transaction is at or below the safe point, so it holds no lock
    assert forall|t: int| fenced(c, s, t) && !fenced(c, n, t) implies t <= s.safe_point by {
        let k = choose|k: int| #[trigger] s.fence.contains((t, k));
        assert(!n.fence.contains((t, k)));
        match a {
            Action::GcFence { txn, key } => { assert(txn == t && key == k); },
            _ => { assert(n.fence.contains((t, k))); },
        }
    }
    // a fallen-back transaction stays fallen back while pending, uncancelled and unfenced: its classic lock stays
    assert forall|t: int| #![trigger fallen_back(c, s, t)] fallen_back(c, s, t) && pending(n, t) && !n.cancelled.contains(t) && !fenced(c, n, t)
        implies fallen_back(c, n, t) by {
        let k = choose|k: int| c[t].keys.contains(k) && #[trigger] owns(s, t, k) && !s.mins.dom().contains(k)
            && !s.pess.dom().contains(k);
        if fenced(c, s, t) { assert(t <= s.safe_point); assert(s.locks[k] > s.safe_point); assert(false); }
        match a {
            Action::PrewriteAsync { txn, key, min } => {
                assert(key != k);
                assert(owns(n, t, k) && !n.mins.dom().contains(k) && !n.pess.dom().contains(k));
            },
            Action::ResolveAbort { txn, key } => {
                if txn == t && key == k {
                    assert(!s.abort_auth.contains(t));
                    assert(false);
                }
                assert(owns(n, t, k) && !n.mins.dom().contains(k) && !n.pess.dom().contains(k));
            },
            Action::ResolveCommit { txn, key } => {
                if key == k { assert(txn == t); assert(false); }
                assert(owns(n, t, k) && !n.mins.dom().contains(k) && !n.pess.dom().contains(k));
            },
            Action::CommitPrimary { txn } => {
                if c[txn].primary == k { assert(txn == t); assert(false); }
                assert(owns(n, t, k) && !n.mins.dom().contains(k) && !n.pess.dom().contains(k));
            },
            // [T4] the key's lock is not a pessimistic one: none of these touches it
            Action::AcquirePessimistic { txn, key, fut } => {
                assert(key != k);
                assert(owns(n, t, k) && !n.mins.dom().contains(k) && !n.pess.dom().contains(k));
            },
            Action::PrewritePessimisticAsync { txn, key, min } => {
                assert(key != k);
                assert(owns(n, t, k) && !n.mins.dom().contains(k) && !n.pess.dom().contains(k));
            },
            Action::PessimisticRollback { txn, key } => {
                assert(key != k);
                assert(owns(n, t, k) && !n.mins.dom().contains(k) && !n.pess.dom().contains(k));
            },
            Action::FenceSecondary { txn, key } => {
                if key == k && txn == t { assert(false); }
                assert(owns(n, t, k) && !n.mins.dom().contains(k) && !n.pess.dom().contains(k));
            },
            _ => {
                assert(owns(n, t, k) && !n.mins.dom().contains(k) && !n.pess.dom().contains(k));
            },
        }
    }
    assert forall|r: Read, t: int| #![trigger n.reads.contains(r), owns(n, t, r.key)]
        n.reads.contains(r) && pending(n, t) && !n.cancelled.contains(t)
        && !fenced(c, n, t) && !fallen_back(c, n, t) && c[t].data_keys.contains(r.key) && owns(n, t, r.key)
        && n.mins.dom().contains(r.key) && n.mins[r.key] <= r.ts implies n.lower[t] > r.ts by {
        if fenced(c, s, t) {
            // [GC] its fence collected: `t` at or below the safe point holds no lock in `s`, and gains none but by its
            // own prewrite, which is above the safe point
            assert(t <= s.safe_point);
            assert(a is GcFence);
            assert(owns(s, t, r.key));
            assert(s.locks[r.key] > s.safe_point);
            assert(false);
        }
        assert(!fenced(c, s, t));
        assert(!fallen_back(c, s, t));
        match a {
            Action::ReadKey { read } if read == r => {
                assert(pending(s, t) && !s.cancelled.contains(t));
                assert(owns(s, t, r.key));
                assert(s.locks[r.key] == t);
                assert(s.mins[r.key] > t);
                assert(readable(c, s, r));
                assert(!s.abort_auth.contains(t));
                if s.bypass.contains((t, r.ts)) {
                    assert(s.lower[t] > r.ts || (s.commits.dom().contains(t) && s.commits[t] > r.ts));
                }
            },
            Action::ReadThrough { read } if read == r => {
                assert(owns(s, t, r.key));
                assert(owns(s, r.writer, r.key));
                assert(t == r.writer);
                assert(s.commits.dom().contains(r.writer));
                assert(false);
            },
            Action::Begin { txn } if txn == t => {
                // a lock is a begun transaction's; `t` begins only now
                assert(s.locks.dom().contains(r.key) && s.locks[r.key] == t);
                assert(s.lower.dom().contains(t));
                assert(t <= s.clock);
                assert(false);
            },
            Action::PrewriteAsync { txn, key, min } if txn == t && key == r.key => {
                assert(s.reads.contains(r));
                if !(min > r.ts) { assert(fallen_back(c, s, t)); }
                assert(false);
            },
            // [T4] the same for a pessimistic lock prewritten async
            Action::PrewritePessimisticAsync { txn, key, min } if txn == t && key == r.key => {
                assert(s.reads.contains(r));
                if !(min > r.ts) { assert(fallen_back(c, s, t)); }
                assert(false);
            },
            _ => {
                match a {
                    Action::PrewriteAsync { txn, key, min } if txn == t => {
                        assert(key != r.key);
                        assert(owns(s, t, r.key) && s.mins.dom().contains(r.key) && s.mins[r.key] == n.mins[r.key]);
                    },
                    Action::PrewritePessimisticAsync { txn, key, min } if txn == t => {
                        assert(key != r.key);
                        assert(owns(s, t, r.key) && s.mins.dom().contains(r.key) && s.mins[r.key] == n.mins[r.key]);
                    },
                    _ => {
                        lemma_locks_kept(c, s, a, t);
                        assert(owns(s, t, r.key) && s.mins.dom().contains(r.key) && s.mins[r.key] == n.mins[r.key]);
                    },
                }
                assert(s.reads.contains(r) && pending(s, t));
                assert(s.lower[t] > r.ts);
                step_lower_bound(c, s, a, t);
            },
        }
    }
    assert forall|k: int| #[trigger] n.mins.dom().contains(k) && n.tickets.dom().contains(n.locks[k])
        && !n.aborted.contains(n.locks[k]) implies n.tickets[n.locks[k]] >= n.mins[k] by {
        let t = n.locks[k];
        match a {
            Action::IssueCommit { txn, ts } if txn == t => {
                assert(s.mins.dom().contains(k) && owns(s, t, k));
            },
            Action::DecideAsync { txn, ts } if txn == t => {
                assert(s.mins.dom().contains(k) && s.locks[k] == t);
                assert(c[t].keys.contains(k));
            },
            Action::PrewriteAsync { txn, key, min } if txn == t && key == k => {
                // ticketed and unaborted: pending (every key locked) or committed (installed or owned)
                assert(s.tickets.dom().contains(t) && !s.aborted.contains(t));
                if pending(s, t) {
                    assert(all_locked(c, s, t));
                    assert(owns(s, t, key));
                } else {
                    assert(s.commits.dom().contains(t));
                    assert(s.installed.contains((t, key)) || owns(s, t, key));
                }
                assert(false);
            },
            // [T4] ticketed and unaborted: no pessimistic lock on its keys
            Action::PrewritePessimisticAsync { txn, key, min } if txn == t && key == k => {
                lemma_no_pess(c, s, t, k);
                assert(false);
            },
            _ => {
                match a {
                    Action::PrewriteAsync { txn, key, min } if txn == t => {
                        assert(key != k);
                        assert(owns(s, t, k) && s.mins.dom().contains(k) && s.mins[k] == n.mins[k]);
                    },
                    Action::PrewritePessimisticAsync { txn, key, min } if txn == t => {
                        assert(key != k);
                        assert(owns(s, t, k) && s.mins.dom().contains(k) && s.mins[k] == n.mins[k]);
                    },
                    _ => {
                        lemma_locks_kept(c, s, a, t);
                        assert(owns(s, t, k) && s.mins.dom().contains(k) && s.mins[k] == n.mins[k]);
                    },
                }
                assert(s.tickets.dom().contains(t) && s.tickets[t] == n.tickets[t]);
            },
        }
    }
}

/// [GC] `gc_sound` is kept: a collection leaves the collected version shadowed (by the newer version its guard
/// names, or by itself as the `Delete`), the versions it shadowed re-shadowed; an install is above the safe point
/// (its transaction holds the lock); the other steps touch no commit, record or lock of a committed transaction.
#[verifier::rlimit(80)]
pub proof fn step_gc(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures gc_sound(c, apply(c, s, a)),
{
    let n = apply(c, s, a);
    assert(wf(c, s));
    assert(commit_ready(c, s));
    assert(gc_sound(c, s));
    assert(authority_sound(s));
    assert forall|t: int, k: int| #![trigger n.commits.dom().contains(t), c[t].data_keys.contains(k)]
        n.commits.dom().contains(t) && c[t].data_keys.contains(k) && !n.installed.contains((t, k)) && !owns(n, t, k) implies
        n.commits[t] <= n.safe_point
        && ((exists|u: int| #[trigger] n.installed.contains((u, k)) && c[u].data_keys.contains(k)
                && n.commits[t] < n.commits[u] && n.commits[u] <= n.safe_point)
            || (exists|d: int| #[trigger] n.commits.dom().contains(d) && c[d].deletes.contains(k)
                && n.commits[t] <= n.commits[d] && n.commits[d] <= n.safe_point && !n.installed.contains((d, k))
                && (forall|u: int| #[trigger] n.installed.contains((u, k)) && c[u].data_keys.contains(k) ==> n.commits[u] > n.commits[d]))) by {
        assert(c[t].keys.contains(k));
        match a {
            Action::GcVersion { txn, key } if txn == t && key == k => {
                let u = choose|u: int| #[trigger] s.installed.contains((u, k)) && c[u].data_keys.contains(k)
                    && s.commits[t] < s.commits[u] && s.commits[u] <= s.safe_point;
                assert(u != t);
                assert(n.installed.contains((u, k)) && c[u].data_keys.contains(k) && n.commits[t] < n.commits[u] && n.commits[u] <= n.safe_point);
            },
            Action::GcDelete { txn, key } if txn == t && key == k => {
                assert(n.commits.dom().contains(t) && c[t].deletes.contains(k) && n.commits[t] <= n.commits[t] && n.commits[t] <= n.safe_point && !n.installed.contains((t, k)));
                assert forall|u: int| #[trigger] n.installed.contains((u, k)) && c[u].data_keys.contains(k) implies n.commits[u] > n.commits[t] by {
                    assert(u != t);
                    assert(s.installed.contains((u, k)));
                    assert(s.commits[u] > s.safe_point);
                }
            },
            // a commit of `t` itself: every key installed or still owned afterwards
            Action::CommitPrimary { txn } if txn == t => {
                assert(all_locked(c, s, t));
                assert(owns(s, t, k));
                if k == c[t].primary { assert(n.installed.contains((t, k))); } else { assert(owns(n, t, k)); }
                assert(false);
            },
            Action::DecideAsync { txn, ts } if txn == t => {
                assert(all_locked(c, s, t));
                assert(owns(n, t, k));
                assert(false);
            },
            _ => {
                // the version was collected before: `s`'s witness, carried or replaced
                assert(s.commits.dom().contains(t));
                if owns(s, t, k) {
                    // the lock went: a commit (installs), an abort (not committed), a collection (no lock)
                    match a {
                        Action::CommitPrimary { txn } => { assert(txn == t); assert(k == c[t].primary); assert(n.installed.contains((t, k))); },
                        Action::ResolveCommit { txn, key } => { assert(txn == t && key == k); assert(n.installed.contains((t, k))); },
                        Action::AbortPrimary { txn } => { assert(txn == t); },
                        Action::ResolveAbort { txn, key } => { assert(txn == t); assert(s.abort_auth.contains(t) || s.cancelled.contains(t) || fenced(c, s, t) || !s.commits.dom().contains(t));
                            if fenced(c, s, t) { let k2 = choose|k2: int| #[trigger] s.fence.contains((t, k2)); } },
                        // [T4] a committed transaction's lock is not a pessimistic one
                        Action::PessimisticRollback { txn, key } => { lemma_no_pess(c, s, t, k); },
                        Action::FenceSecondary { txn, key } => { lemma_no_pess(c, s, t, k); },
                        _ => {},
                    }
                    assert(false);
                }
                if s.installed.contains((t, k)) {
                    // the record went by a collection of `(t, k)`
                    match a {
                        Action::GcNeutral { txn, key } => { assert(txn == t && key == k); },
                        _ => { assert(false); },
                    }
                    assert(false);
                }
                assert(s.commits[t] <= s.safe_point);
                assert(n.commits[t] == s.commits[t]);
                assert(s.safe_point <= n.safe_point);
                if exists|u: int| #[trigger] s.installed.contains((u, k)) && c[u].data_keys.contains(k)
                    && s.commits[t] < s.commits[u] && s.commits[u] <= s.safe_point {
                    let u = choose|u: int| #[trigger] s.installed.contains((u, k)) && c[u].data_keys.contains(k)
                        && s.commits[t] < s.commits[u] && s.commits[u] <= s.safe_point;
                    assert(n.commits[u] == s.commits[u]);
                    match a {
                        Action::GcVersion { txn, key } if txn == u && key == k => {
                            let u2 = choose|u2: int| #[trigger] s.installed.contains((u2, k)) && c[u2].data_keys.contains(k)
                                && s.commits[u] < s.commits[u2] && s.commits[u2] <= s.safe_point;
                            assert(u2 != u);
                            assert(n.installed.contains((u2, k)) && c[u2].data_keys.contains(k) && n.commits[t] < n.commits[u2] && n.commits[u2] <= n.safe_point);
                        },
                        Action::GcDelete { txn, key } if key == k => {
                            // the only installed data version at or below the safe point is the `Delete`: the witness is it
                            assert(u == txn);
                            assert(n.commits.dom().contains(u) && c[u].deletes.contains(k) && n.commits[t] <= n.commits[u] && n.commits[u] <= n.safe_point && !n.installed.contains((u, k)));
                            assert forall|u3: int| #[trigger] n.installed.contains((u3, k)) && c[u3].data_keys.contains(k) implies n.commits[u3] > n.commits[u] by {
                                assert(u3 != u);
                                assert(s.installed.contains((u3, k)));
                                assert(s.commits[u3] > s.safe_point);
                            }
                        },
                        _ => {
                            assert(n.installed.contains((u, k)) && c[u].data_keys.contains(k) && n.commits[t] < n.commits[u] && n.commits[u] <= n.safe_point);
                        },
                    }
                } else {
                    let d = choose|d: int| #[trigger] s.commits.dom().contains(d) && c[d].deletes.contains(k)
                        && s.commits[t] <= s.commits[d] && s.commits[d] <= s.safe_point && !s.installed.contains((d, k))
                        && (forall|u: int| #[trigger] s.installed.contains((u, k)) && c[u].data_keys.contains(k) ==> s.commits[u] > s.commits[d]);
                    assert(n.commits.dom().contains(d) && n.commits[d] == s.commits[d]);
                    assert(!n.installed.contains((d, k)));
                    assert forall|u: int| #[trigger] n.installed.contains((u, k)) && c[u].data_keys.contains(k) implies n.commits[u] > n.commits[d] by {
                        if s.installed.contains((u, k)) {
                            assert(n.commits[u] == s.commits[u]);
                        } else {
                            // a new record: an install of an owner, above the safe point
                            match a {
                                Action::CommitPrimary { txn } => { assert(txn == u); assert(owns(s, u, k)); assert(u > s.safe_point); assert(n.commits[u] > u); },
                                Action::ResolveCommit { txn, key } => { assert(txn == u); assert(owns(s, u, k)); assert(u > s.safe_point); assert(n.commits[u] > u); },
                                _ => { assert(false); },
                            }
                        }
                    }
                    assert(n.commits.dom().contains(d) && c[d].deletes.contains(k) && n.commits[t] <= n.commits[d] && n.commits[d] <= n.safe_point && !n.installed.contains((d, k)));
                }
            },
        }
    }
}

/// [T4] `pess_wf` is kept: a pessimistic lock is set with its conflict point and goes with its lock or by its
/// prewrite; a conflict point is set by an acquire (at or above the start) and cleared by an optimistic prewrite; a
/// ticket is above the conflict points (`IssueCommit`'s guard; an async decision by its minima, which are above them);
/// no ticketed unaborted transaction locks one of its keys pessimistically (each is prewritten, or installed).
#[verifier::rlimit(40)]
pub proof fn step_pess(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures pess_wf(c, apply(c, s, a)),
{
    let n = apply(c, s, a);
    assert(wf(c, s));
    assert(pess_wf(c, s));
    assert(commit_ready(c, s));
    assert forall|k: int| #[trigger] n.pess.dom().contains(k) implies n.locks.dom().contains(k) && !n.mins.dom().contains(k)
        && n.cp.dom().contains((n.locks[k], k)) && n.cp[(n.locks[k], k)] == n.pess[k] && n.pess[k] >= n.locks[k]
        && (n.tickets.dom().contains(n.locks[k]) && !n.aborted.contains(n.locks[k]) ==> !c[n.locks[k]].keys.contains(k)) by {
        match a {
            Action::AcquirePessimistic { txn, key, fut } if key == k => {
                // a fresh lock, or the transaction's pessimistic lock: no minimum either way
                if s.locks.dom().contains(k) { assert(s.pess.dom().contains(k)); }
                if s.tickets.dom().contains(txn) && !s.aborted.contains(txn) && c[txn].keys.contains(k) {
                    // pending (every key prewritten) or committed (installed or prewritten): never pessimistically locked
                    if pending(s, txn) { assert(all_locked(c, s, txn)); assert(owns(s, txn, k)); }
                    else { lemma_committed_key(c, s, txn, k); }
                    lemma_no_pess(c, s, txn, k);
                    assert(false);
                }
            },
            _ => {
                assert(s.pess.dom().contains(k));
                assert(s.locks.dom().contains(k) && n.locks[k] == s.locks[k]);
                let t = s.locks[k];
                assert(n.cp.dom().contains((t, k)) && n.cp[(t, k)] == s.cp[(t, k)]);
                match a {
                    Action::IssueCommit { txn, ts } if txn == t => {
                        if c[t].keys.contains(k) { assert(!s.pess.dom().contains(k)); }
                    },
                    Action::DecideAsync { txn, ts } if txn == t => {
                        if c[t].keys.contains(k) { assert(s.mins.dom().contains(k)); }
                    },
                    _ => {},
                }
            },
        }
    }
    assert forall|p: (int, int)| #[trigger] n.cp.dom().contains(p) implies n.lower.dom().contains(p.0) && n.cp[p] >= p.0
        && c[p.0].lockable.contains(p.1) by {
        if s.cp.dom().contains(p) && n.cp[p] == s.cp[p] { step_lower_bound(c, s, a, p.0); }
    }
    assert forall|k: int| #[trigger] n.mins.dom().contains(k) && n.cp.dom().contains((n.locks[k], k))
        implies n.mins[k] > n.cp[(n.locks[k], k)] by {
        match a {
            Action::PrewritePessimisticAsync { txn, key, min } if key == k => {},
            Action::AcquirePessimistic { txn, key, fut } if key == k => {
                if s.locks.dom().contains(k) { assert(s.pess.dom().contains(k)); }
                assert(!s.mins.dom().contains(k));
            },
            _ => {
                assert(s.mins.dom().contains(k));
                assert(s.locks.dom().contains(k) && n.locks[k] == s.locks[k]);
                assert(n.cp.dom().contains((s.locks[k], k)) && n.cp[(s.locks[k], k)] == s.cp[(s.locks[k], k)]);
            },
        }
    }
    assert forall|t: int, k: int| #![trigger n.cp.dom().contains((t, k)), n.tickets.dom().contains(t)]
        n.tickets.dom().contains(t) && !n.aborted.contains(t) && c[t].keys.contains(k) && n.cp.dom().contains((t, k))
            implies n.tickets[t] > n.cp[(t, k)] by {
        match a {
            Action::IssueCommit { txn, ts } if txn == t => {
                assert(c[t].keys.contains(k));
                assert(ts > cpt(s, t, k));
            },
            Action::DecideAsync { txn, ts } if txn == t => {
                assert(c[t].keys.contains(k));
                assert(owns(s, t, k) && s.mins.dom().contains(k));
                assert(s.mins[k] <= ts);
                assert(s.mins[k] > s.cp[(s.locks[k], k)]);
            },
            Action::AcquirePessimistic { txn, key, fut } if txn == t && key == k => {
                if pending(s, t) { assert(all_locked(c, s, t)); assert(owns(s, t, k)); }
                else { lemma_committed_key(c, s, t, k); }
                lemma_no_pess(c, s, t, k);
            },
            _ => {
                assert(s.tickets.dom().contains(t) && !s.aborted.contains(t));
                assert(s.cp.dom().contains((t, k)) && n.cp[(t, k)] == s.cp[(t, k)]);
            },
        }
    }
}

pub proof fn step_safe(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures inv(c, apply(c, s, a)),
{
    step_wf(c, s, a);
    step_pess(c, s, a); // [T4]
    step_ready(c, s, a);
    step_conflicts(c, s, a);
    step_reads(c, s, a);
    step_gc(c, s, a); // [GC]
    step_authority(c, s, a);
    step_async(c, s, a);
}

/// The invariant holds at every point of every finite execution, for arbitrary
/// keys, transactions and timestamps. No finite model-checking bound is used.
pub proof fn theorem_safety(c: Config, states: Seq<State>, actions: Seq<Action>, i: int)
    requires config_ok(c), behavior(c, states, actions), 0 <= i < states.len(),
    ensures inv(c, states[i]),
    decreases i,
{
    if i == 0 {
        init_safe(c);
    } else {
        theorem_safety(c, states, actions, i - 1);
        assert(step(c, states[i - 1], states[i], actions[i - 1]));
        step_safe(c, states[i - 1], actions[i - 1]);
    }
}

/// Decisions and observations cannot be retracted by a later step. (Rollback records can: `Collapse`, T1c; [GC]
/// installed records and fences too, by a collection; the decisions they recorded, `commits` / `aborted` /
/// `cancelled`, stay.)
pub proof fn step_monotone(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures
        s.commits.submap_of(apply(c, s, a).commits),
        s.aborted.subset_of(apply(c, s, a).aborted),
        s.cancelled.subset_of(apply(c, s, a).cancelled),
        s.reads.subset_of(apply(c, s, a).reads),
{}

/// Atomicity is stronger than merely giving the outcome an enum type.
pub proof fn atomicity(c: Config, s: State, t: int, k: int)
    requires config_ok(c), inv(c, s),
    ensures
        s.commits.dom().contains(t) ==> !s.aborted.contains(t),
        s.commits.dom().contains(t) ==> !s.cancelled.contains(t),
        s.installed.contains((t, k)) ==> s.commits.dom().contains(t)
            && !s.rollback.contains((t, k)) && !owns(s, t, k),
        s.aborted.contains(t) ==> !s.installed.contains((t, k)),
        s.cancelled.contains(t) ==> !s.installed.contains((t, k)),
        // [GC] or the record was collected (the commit at or below the safe point)
        s.commits.dom().contains(t) && c[t].keys.contains(k) ==>
            s.installed.contains((t, k)) || owns(s, t, k) || s.commits[t] <= s.safe_point,
        // [T3a] a fenced transaction never commits
        fenced(c, s, t) ==> !s.commits.dom().contains(t),
{
    if fenced(c, s, t) {
        let k2 = choose|k2: int| #[trigger] s.fence.contains((t, k2));
        assert(!s.commits.dom().contains(t));
    }
}

pub proof fn theorem_no_reversal(c: Config, states: Seq<State>, actions: Seq<Action>, i: int, j: int)
    requires config_ok(c), behavior(c, states, actions), 0 <= i <= j < states.len(),
    ensures states[i].commits.submap_of(states[j].commits),
        states[i].aborted.subset_of(states[j].aborted),
        states[i].cancelled.subset_of(states[j].cancelled),
        states[i].reads.subset_of(states[j].reads),
    decreases j - i,
{
    if i < j {
        theorem_no_reversal(c, states, actions, i, j - 1);
        theorem_safety(c, states, actions, j - 1);
        step_monotone(c, states[j - 1], actions[j - 1]);
        assert(states[j] == apply(c, states[j - 1], actions[j - 1]));
        assert forall|t: int| #![auto] states[i].commits.dom().contains(t) implies
            states[j].commits.dom().contains(t) && states[i].commits[t] == states[j].commits[t] by {
            assert(states[j - 1].commits.dom().contains(t));
            assert(states[j - 1].commits[t] == states[i].commits[t]);
        }
    }
}

/// [GC] Two reads at one snapshot of one key see the same value: the same writer, or no value and a `Delete`
/// writer (the `Delete` read before its collection, the gap after it).
pub open spec fn same_value(c: Config, a: Read, b: Read) -> bool {
    a.writer == b.writer
        || (a.writer == 0 && c[b.writer].deletes.contains(b.key))
        || (b.writer == 0 && c[a.writer].deletes.contains(a.key))
}

/// Two visible writers of one key at one snapshot with one commit timestamp are one transaction.
pub proof fn lemma_same_commit(c: Config, s: State, k: int, t: int, u: int)
    requires config_ok(c), inv(c, s), s.commits.dom().contains(t), s.commits.dom().contains(u),
        c[t].keys.contains(k), c[u].keys.contains(k), s.commits[t] == s.commits[u],
    ensures t == u,
{
    if t != u {
        // [T3a] `<=`: a commit is still strictly above its own start; [T4] above its conflict point
        assert(s.commits[t] <= cpt(s, u, k) || s.commits[u] <= cpt(s, t, k));
        lemma_ticket_above_cpt(c, s, t, k);
        lemma_ticket_above_cpt(c, s, u, k);
    }
}

/// [T4] The old statements, for writers without a conflict point on the key (optimistic writes): snapshot
/// isolation's first-committer-wins, and a lock at or above every installed version at its start.
pub proof fn corollary_optimistic(c: Config, s: State, t: int, u: int, k: int)
    requires config_ok(c), inv(c, s),
    ensures
        s.commits.dom().contains(t) && s.commits.dom().contains(u) && t != u && c[t].keys.contains(k) && c[u].keys.contains(k)
            && !s.cp.dom().contains((t, k)) && !s.cp.dom().contains((u, k)) ==> s.commits[t] <= u || s.commits[u] <= t,
        s.locks.dom().contains(k) && s.installed.contains((u, k)) && !s.cp.dom().contains((s.locks[k], k))
            ==> s.commits[u] <= s.locks[k],
{
    assert(write_conflict_free(c, s) && lock_order(s));
    if s.commits.dom().contains(t) && s.commits.dom().contains(u) && t != u && c[t].keys.contains(k) && c[u].keys.contains(k) {
        assert(s.commits[t] <= cpt(s, u, k) || s.commits[u] <= cpt(s, t, k));
    }
}

/// [T4] Two visible writers of one key at one snapshot with one commit timestamp are one transaction
/// (`lemma_same_commit`, quantified over the visible writers).
pub proof fn lemma_visible_unique(c: Config, s: State, ts: int, k: int)
    requires config_ok(c), inv(c, s),
    ensures forall|t: int, u: int| #[trigger] visible(c, s, ts, k, t) && #[trigger] visible(c, s, ts, k, u)
        && s.commits[t] == s.commits[u] ==> t == u,
{
    assert forall|t: int, u: int| #[trigger] visible(c, s, ts, k, t) && #[trigger] visible(c, s, ts, k, u)
        && s.commits[t] == s.commits[u] implies t == u by {
        lemma_same_commit(c, s, k, t, u);
    }
}

/// [T4] `repeatable_snapshot` from the two answers and the uniqueness of a commit timestamp among the visible
/// writers (split off for the resource limit: no invariant in context).
#[verifier::rlimit(120)]
#[verifier::spinoff_prover]
pub proof fn lemma_repeatable_core(c: Config, s: State, a: Read, b: Read)
    requires latest(c, s, a), latest(c, s, b), a.ts == b.ts, a.key == b.key,
        forall|t: int, u: int| #[trigger] visible(c, s, a.ts, a.key, t) && #[trigger] visible(c, s, a.ts, a.key, u)
            && s.commits[t] == s.commits[u] ==> t == u,
    ensures same_value(c, a, b),
{
    if a.writer != 0 && b.writer != 0 {
        assert(visible(c, s, b.ts, b.key, a.writer));
        assert(visible(c, s, a.ts, a.key, b.writer));
        assert(s.commits[a.writer] <= s.commits[b.writer] && s.commits[b.writer] <= s.commits[a.writer]);
    } else if a.writer == 0 && b.writer != 0 {
        // `b`'s writer is visible, so `a` sees a `Delete` at or above it, which `b` sees at or below its writer
        assert(visible(c, s, a.ts, a.key, b.writer));
        let d = choose|d: int| #[trigger] visible(c, s, a.ts, a.key, d) && c[d].deletes.contains(a.key) && s.commits[b.writer] <= s.commits[d];
        assert(s.commits[d] <= s.commits[b.writer]);
    } else if b.writer == 0 && a.writer != 0 {
        assert(visible(c, s, b.ts, b.key, a.writer));
        let d = choose|d: int| #[trigger] visible(c, s, b.ts, b.key, d) && c[d].deletes.contains(b.key) && s.commits[a.writer] <= s.commits[d];
        assert(s.commits[d] <= s.commits[a.writer]);
    }
}

pub proof fn repeatable_snapshot(c: Config, s: State, a: Read, b: Read)
    requires config_ok(c), inv(c, s), s.reads.contains(a), s.reads.contains(b),
        a.ts == b.ts, a.key == b.key,
    ensures same_value(c, a, b),
{
    assert(latest(c, s, a) && latest(c, s, b));
    lemma_visible_unique(c, s, a.ts, a.key);
    lemma_repeatable_core(c, s, a, b);
}

} // verus!

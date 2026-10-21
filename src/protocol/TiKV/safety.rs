//! Parameterized safety of the independent model; no implementation hypotheses.
use vstd::prelude::*;
use super::model::*;

verus! {

pub proof fn init_safe(c: Config)
    requires config_ok(c),
    ensures inv(c, initial()),
{}

/// All logical versions eligible for a successful read are physically installed.
pub proof fn read_correspondence(c: Config, s: State, r: Read)
    requires config_ok(c), inv(c, s), readable(c, s, r), local_latest(c, s, r),
    ensures latest(c, s, r),
{
    assert forall|t: int| #![auto] visible(c, s, r.ts, r.key, t)
        implies s.installed.contains((t, r.key)) by {
        assert(c.dom().contains(t));
        assert(c[t].keys.contains(r.key));
        if !s.installed.contains((t, r.key)) {
            assert(owns(s, t, r.key));
            assert(s.lower[t] <= s.commits[t]);
            assert(t < s.commits[t]);
        }
    }
    assert forall|t: int| visible(c, s, r.ts, r.key, t)
        implies r.writer != 0 && s.commits[t] <= s.commits[r.writer] by {
        assert(s.installed.contains((t, r.key)));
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
            assert(s.installed.contains((t, r.key)) || owns(s, t, r.key));
            assert(!owns(s, t, r.key));
            assert(s.installed.contains((t, r.key)));
            assert(s.commits[t] < r.writer);
        }
    }
}

pub proof fn commit_predecessor(c: Config, s: State, t: int, u: int, k: int)
    requires config_ok(c), inv(c, s), enabled(c, s, Action::CommitPrimary { txn: t }),
        s.commits.dom().contains(u), t != u, c[t].keys.contains(k), c[u].keys.contains(k),
    ensures s.commits[u] < t,
{
    assert(all_locked(c, s, t));
    assert(owns(s, t, k));
    assert(s.installed.contains((u, k)) || owns(s, u, k));
    assert(s.installed.contains((u, k)));
}

#[verifier::rlimit(40)]
pub proof fn step_wf(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures wf(c, apply(c, s, a)),
{
    assert(wf(c, s));
    let n = apply(c, s, a);
    assert forall|t: int| #![auto] n.lower.dom().contains(t)
        implies 0 < t <= n.clock && n.lower[t] >= c[t].initial_floor && n.lower[t] > t by {
        if s.lower.dom().contains(t) {
            assert(0 < t <= s.clock && s.lower[t] >= c[t].initial_floor && s.lower[t] > t);
        }
    }
    assert forall|t: int, u: int| #![auto] n.tickets.dom().contains(t) && n.lower.dom().contains(u)
        implies n.tickets[t] != u by {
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
    assert forall|t: int, u: int| #![auto] n.tickets.dom().contains(t) && n.tickets.dom().contains(u)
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
        }
    }
    assert forall|t: int| #![auto] n.cancelled.contains(t) implies n.lower.dom().contains(t)
        && !n.tickets.dom().contains(t) && !n.commits.dom().contains(t) by {
        match a {
            Action::Cancel { txn } if txn == t => {
                assert(pending(s, t));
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
        implies n.installed.contains((t, c[t].primary)) by {
        if s.commits.dom().contains(t) {
            assert(s.installed.contains((t, c[t].primary)));
        } else {
            assert(a == Action::CommitPrimary { txn: t });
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
                }
            },
        }
    }
    assert forall|t: int, k: int| #![auto] n.commits.dom().contains(t) && c[t].keys.contains(k)
        implies n.installed.contains((t, k)) || owns(n, t, k) by {
        match a {
            Action::CommitPrimary { txn } if txn == t => {
                assert(all_locked(c, s, t));
                assert(owns(s, t, k));
            },
            _ => {
                assert(s.commits.dom().contains(t));
                assert(s.installed.contains((t, k)) || owns(s, t, k));
            },
        }
    }
    assert forall|k: int, u: int| n.locks.dom().contains(k) && n.installed.contains((u, k))
        implies n.commits[u] < n.locks[k] by {
        match a {
            Action::Prewrite { txn, key } if key == k => {},
            _ => {
                assert(s.locks.dom().contains(k));
                assert(s.installed.contains((u, k)));
            },
        }
    }
}

pub proof fn step_conflicts(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures write_conflict_free(c, apply(c, s, a)),
{
    let n = apply(c, s, a);
    assert forall|t: int, u: int, k: int| #![auto] n.commits.dom().contains(t) && n.commits.dom().contains(u)
        && t != u && c[t].keys.contains(k) && c[u].keys.contains(k)
        implies n.commits[t] < u || n.commits[u] < t by {
        match a {
            Action::CommitPrimary { txn } if txn == t => {
                commit_predecessor(c, s, t, u, k);
            },
            Action::CommitPrimary { txn } if txn == u => {
                commit_predecessor(c, s, u, t, k);
            },
            _ => {},
        }
    }
}

#[verifier::rlimit(40)]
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
                assert forall|u: int| #[trigger] visible(c, n, r.ts, r.key, u)
                    implies r.writer != 0 && n.commits[u] <= n.commits[r.writer] by {
                    assert(visible(c, s, r.ts, r.key, u));
                }
            },
            Action::ReadThrough { read } if read == r => {
                read_through_correspondence(c, s, r);
                assert forall|u: int| #[trigger] visible(c, n, r.ts, r.key, u)
                    implies r.writer != 0 && n.commits[u] <= n.commits[r.writer] by {
                    assert(visible(c, s, r.ts, r.key, u));
                }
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
                    _ => {},
                }
                assert forall|u: int| visible(c, n, r.ts, r.key, u)
                    implies r.writer != 0 && n.commits[u] <= n.commits[r.writer] by {
                    assert(visible(c, s, r.ts, r.key, u));
                    assert(r.writer != 0 && s.commits[u] <= s.commits[r.writer]);
                }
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
                assert(t < s.tickets[t]);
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

pub proof fn step_safe(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures inv(c, apply(c, s, a)),
{
    step_wf(c, s, a);
    step_ready(c, s, a);
    step_conflicts(c, s, a);
    step_reads(c, s, a);
    step_authority(c, s, a);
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

/// Decisions and observations cannot be retracted by a later step. (Rollback records can: `Collapse`, T1c; the
/// decisions they recorded, `aborted` / `cancelled`, stay.)
pub proof fn step_monotone(c: Config, s: State, a: Action)
    requires config_ok(c), inv(c, s), enabled(c, s, a),
    ensures
        s.commits.submap_of(apply(c, s, a).commits),
        s.aborted.subset_of(apply(c, s, a).aborted),
        s.cancelled.subset_of(apply(c, s, a).cancelled),
        s.installed.subset_of(apply(c, s, a).installed),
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
        s.commits.dom().contains(t) && c[t].keys.contains(k) ==>
            s.installed.contains((t, k)) || owns(s, t, k),
{}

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

pub proof fn repeatable_snapshot(c: Config, s: State, a: Read, b: Read)
    requires config_ok(c), inv(c, s), s.reads.contains(a), s.reads.contains(b),
        a.ts == b.ts, a.key == b.key,
    ensures a.writer == b.writer,
{
    assert(latest(c, s, a) && latest(c, s, b));
    if a.writer != 0 {
        assert(c.dom().contains(a.writer));
        assert(c[a.writer].keys.contains(a.key));
        assert(visible(c, s, b.ts, b.key, a.writer));
    }
    if b.writer != 0 {
        assert(c.dom().contains(b.writer));
        assert(c[b.writer].keys.contains(b.key));
        assert(visible(c, s, a.ts, a.key, b.writer));
    }
    if a.writer != b.writer {
        assert(a.writer != 0 && b.writer != 0);
        assert(s.commits[a.writer] == s.commits[b.writer]);
        assert(s.commits[a.writer] < b.writer || s.commits[b.writer] < a.writer);
    }
}

} // verus!

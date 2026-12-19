//! [T0, T-slice] Composition (docs/ghost-log/tikv/roadmap.md §3.1, §3.4): the stores' logs and the environment
//! node's log, interleaved by a causal schedule, form a behaviour of the global spec (`model.rs`).
//!
//! The nodes are `cfg.n` stores and one environment node (index `cfg.n`: the TSO and the clients), each
//! holding a projection of the spec's state (`ghost_log.rs`). The composed state is `global`: the
//! projections glued back together (the per-key and per-transaction fields as the union over the
//! stores, the spec's `lower` derived as `max(initial_floor, pushed)`). `dnext` is one spec `step` on
//! the composed state; `admits` is the evidence check: the facts a segment's label claims of the world
//! outside its node hold in the composed state. The composition lemma per action
//! (`lemma_compose_action`) is the lift of the local certificate to the spec's step; the view lemmas
//! (`lemma_global_init`, `lemma_global_chars`) are what re-derive the old spec's state from the
//! projections. The spec's safety theorem is used on the composed behaviour and not re-proved
//! (`theorem_compose_tikv`).
use vstd::prelude::*;
use super::model::*;
use super::safety::{init_safe, step_safe, theorem_safety};
use super::ghost_log::*;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;

verus! {

// ---------------------------------------------------------------------------------------------------
// The composed state
// ---------------------------------------------------------------------------------------------------

pub struct DState {
    pub stores: Seq<Proj>,
    pub env: Proj,
}

pub open spec fn hosted(cfg: TCfg, k: int) -> bool {
    cfg.home.dom().contains(k) && 0 <= cfg.home[k] < cfg.n
}

pub open spec fn tx_known(cfg: TCfg, t: int) -> bool { cfg.c.dom().contains(t) }

/// The union over the first `n` stores of a per-store map (the stores' domains are disjoint under the
/// partition, so which union is immaterial).
pub open spec fn gmap<K, V>(ds: DState, n: int, f: spec_fn(Proj) -> Map<K, V>) -> Map<K, V>
    decreases n,
{
    if n <= 0 { Map::empty() } else { gmap(ds, n - 1, f).union_prefer_right(f(ds.stores[n - 1])) }
}

pub open spec fn gset<A>(ds: DState, n: int, f: spec_fn(Proj) -> Set<A>) -> Set<A>
    decreases n,
{
    if n <= 0 { Set::empty() } else { gset(ds, n - 1, f).union(f(ds.stores[n - 1])) }
}

pub open spec fn f_locks(s: Proj) -> Map<int, int> { s.locks }
pub open spec fn f_installed(s: Proj) -> Map<(int, int), int> { s.installed }
pub open spec fn f_mins(s: Proj) -> Map<int, int> { s.mins }
pub open spec fn f_rollback(s: Proj) -> Set<(int, int)> { s.rollback }
pub open spec fn f_fence(s: Proj) -> Set<(int, int)> { s.fence } // [T3b-3]
pub open spec fn f_reads(s: Proj) -> Set<Read> { s.reads }
pub open spec fn f_commits(s: Proj) -> Map<int, int> { s.commits }
pub open spec fn f_aborted(s: Proj) -> Set<int> { s.aborted }
pub open spec fn f_pushed(s: Proj) -> Map<int, int> { s.pushed }
pub open spec fn f_commit_auth(s: Proj) -> Map<int, int> { s.commit_auth }
pub open spec fn f_abort_auth(s: Proj) -> Set<int> { s.abort_auth }
pub open spec fn f_decided(s: Proj) -> Map<int, int> { s.decided } // [T3b-4]
pub open spec fn f_pess(s: Proj) -> Map<int, int> { s.pess } // [T4a]
pub open spec fn f_cp(s: Proj) -> Map<(int, int), int> { s.cp } // [T4a]

/// [T3b-4] The async decisions of every primary, as one map (the spec's tickets of the decided transactions).
pub open spec fn gdecided(cfg: TCfg, ds: DState) -> Map<int, int> { gmap(ds, cfg.n, |s: Proj| f_decided(s)) }

/// The pushes of every primary, as one map (named so that it can be a trigger).
pub open spec fn gpushed(cfg: TCfg, ds: DState) -> Map<int, int> { gmap(ds, cfg.n, |s: Proj| f_pushed(s)) }

/// The spec's `lower[t]`, derived: the environment's initial floor, raised by the primary's pushes.
pub open spec fn lower_of(cfg: TCfg, ds: DState, t: int) -> int {
    let f = ds.env.initial_floor[t];
    let pushed = gpushed(cfg, ds);
    if pushed.dom().contains(t) && pushed[t] > f { pushed[t] } else { f }
}

/// The projections glued back into the spec's state.
pub open spec fn global(cfg: TCfg, ds: DState) -> State {
    State {
        clock: ds.env.clock,
        lower: Map::new(ds.env.initial_floor.dom(), |t: int| lower_of(cfg, ds, t)),
        snapshots: ds.env.snapshots,
        locks: gmap(ds, cfg.n, |s: Proj| f_locks(s)),
        tickets: ds.env.tickets.union_prefer_right(gdecided(cfg, ds)), // [T3b-4] the TSO's, and the async decisions
        commits: gmap(ds, cfg.n, |s: Proj| f_commits(s)),
        aborted: gset(ds, cfg.n, |s: Proj| f_aborted(s)),
        cancelled: ds.env.cancelled,
        commit_auth: gmap(ds, cfg.n, |s: Proj| f_commit_auth(s)),
        abort_auth: gset(ds, cfg.n, |s: Proj| f_abort_auth(s)),
        bypass: ds.env.bypass,
        installed: gmap(ds, cfg.n, |s: Proj| f_installed(s)).dom(),
        rollback: gset(ds, cfg.n, |s: Proj| f_rollback(s)),
        reads: gset(ds, cfg.n, |s: Proj| f_reads(s)),
        // [T3b] the recorded minima are the stores'; the classic line decides nothing from them; [T3b-3] the fences
        // are the stores' (`check_secondary_locks`)
        mins: gmap(ds, cfg.n, |s: Proj| f_mins(s)), async_decided: gdecided(cfg, ds).dom(), fence: gset(ds, cfg.n, |s: Proj| f_fence(s)),
        safe_point: ds.env.safe_point, // [GC-3] the environment node's
        // [T4a] the stores' pessimistic locks and conflict points
        pess: gmap(ds, cfg.n, |s: Proj| f_pess(s)), cp: gmap(ds, cfg.n, |s: Proj| f_cp(s)),
    }
}

// ---------------------------------------------------------------------------------------------------
// The partition: what each node may hold
// ---------------------------------------------------------------------------------------------------

pub open spec fn home_of_tx(cfg: TCfg, t: int) -> int { primary_home(cfg, t) }

/// Store `i` holds only the per-key fields of the keys it hosts and the per-transaction fields of the
/// transactions whose primary it hosts; its environment fields are at their initial values.
pub open spec fn store_ok(cfg: TCfg, s: Proj, i: int) -> bool {
    &&& forall|k: int| #[trigger] s.locks.dom().contains(k) ==> hosted(cfg, k) && home_of(cfg, k) == i
    &&& forall|k: int| #[trigger] s.lock_min.dom().contains(k) ==> s.locks.dom().contains(k)
    &&& forall|k: int| #[trigger] s.locks.dom().contains(k) ==> s.lock_min.dom().contains(k)
    &&& forall|p: (int, int)| #[trigger] s.installed.dom().contains(p) ==> hosted(cfg, p.1) && home_of(cfg, p.1) == i
    &&& forall|k: int| #[trigger] s.mins.dom().contains(k) ==> hosted(cfg, k) && home_of(cfg, k) == i && s.locks.dom().contains(k)
    &&& forall|p: (int, int)| #[trigger] s.rollback.contains(p) ==> hosted(cfg, p.1) && home_of(cfg, p.1) == i
    &&& forall|p: (int, int)| #[trigger] s.fence.contains(p) ==> hosted(cfg, p.1) && home_of(cfg, p.1) == i // [T3b-3]
    // [T4a] a pessimistic lock is a lock of a pessimistic transaction; a conflict point is one's, on a hosted key
    &&& forall|k: int| #[trigger] s.pess.dom().contains(k) ==> s.locks.dom().contains(k) && cfg.pessimistic.contains(s.locks[k])
    &&& forall|p: (int, int)| #[trigger] s.cp.dom().contains(p) ==> hosted(cfg, p.1) && home_of(cfg, p.1) == i
        && cfg.pessimistic.contains(p.0)
    &&& forall|r: Read| #[trigger] s.reads.contains(r) ==> hosted(cfg, r.key) && home_of(cfg, r.key) == i
    &&& forall|t: int| #[trigger] s.commits.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.aborted.contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.pushed.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    // [T4b] a pushed transaction does not hold its primary pessimistically (`PushMin` skips a pessimistic lock; a
    // fresh lock on the primary is of a transaction neither committed nor aborted, hence unpushed)
    &&& forall|t: int| #[trigger] s.pushed.dom().contains(t) ==>
        !(s.pess.dom().contains(cfg.c[t].primary) && s.locks[cfg.c[t].primary] == t)
    // [T4c] a pessimistic lock's transaction has no rollback on the key (a fresh lock is refused after one; a rollback of
    // the locker takes the lock with it)
    &&& forall|k: int| #[trigger] s.pess.dom().contains(k) ==> !s.rollback.contains((s.locks[k], k))
    &&& forall|t: int| #[trigger] s.commit_auth.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.abort_auth.contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    // [T3b-4] a decision is a committed transaction's (its commit timestamp), at its primary
    &&& forall|t: int| #[trigger] s.decided.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
        && s.commits.dom().contains(t) && s.commits[t] == s.decided[t]
    &&& s.clock == 0 && s.snapshots.is_empty() && s.tickets.dom().is_empty() && s.cancelled.is_empty()
    &&& s.bypass.is_empty() && s.initial_floor.dom().is_empty()
    &&& s.safe_point == 0 // [GC] the environment's
}

/// The environment node holds only the environment projection.
pub open spec fn env_ok(e: Proj) -> bool {
    &&& e.locks.dom().is_empty() && e.lock_min.dom().is_empty() && e.installed.dom().is_empty() && e.rollback.is_empty() && e.reads.is_empty()
    &&& e.mins.dom().is_empty() && e.fence.is_empty() && e.decided.dom().is_empty()
    &&& e.commits.dom().is_empty() && e.aborted.is_empty() && e.pushed.dom().is_empty()
    &&& e.commit_auth.dom().is_empty() && e.abort_auth.is_empty()
    &&& e.pess.dom().is_empty() && e.cp.dom().is_empty() // [T4a]
}

pub open spec fn stores_ok(cfg: TCfg, ds: DState) -> bool {
    &&& ds.stores.len() == cfg.n
    &&& forall|i: int| 0 <= i < cfg.n ==> store_ok(cfg, #[trigger] ds.stores[i], i)
}

/// The partition, and the cross-node facts the local certificates rely on: an installed record's commit
/// timestamp is its transaction's commit (the primary's); a transaction pushed is a transaction begun,
/// and its primary is still locked by it or it is decided; a lock record's minimum commit timestamp is
/// at most the spec's `lower[t]`, and equal to it on the primary (so a commit's `commit_ts >=
/// lock.min_commit_ts` is the spec's `tickets[t] >= lower[t]`, and a read let through by
/// `min_commit_ts > read_ts` is `readable`).
pub open spec fn partition_ok(cfg: TCfg, ds: DState) -> bool {
    &&& stores_ok(cfg, ds)
    &&& env_ok(ds.env)
    &&& forall|i: int, p: (int, int)| 0 <= i < cfg.n && #[trigger] ds.stores[i].installed.dom().contains(p) ==>
        tx_known(cfg, p.0) && 0 <= primary_home(cfg, p.0) < cfg.n
            && ds.stores[primary_home(cfg, p.0)].commits.dom().contains(p.0)
            && ds.stores[primary_home(cfg, p.0)].commits[p.0] == ds.stores[i].installed[p]
    &&& forall|i: int, t: int| 0 <= i < cfg.n && #[trigger] ds.stores[i].pushed.dom().contains(t) ==>
        ds.env.initial_floor.dom().contains(t)
            && tx_known(cfg, t) && 0 <= primary_home(cfg, t) < cfg.n
            && (ds.stores[primary_home(cfg, t)].locks.dom().contains(cfg.c[t].primary)
                    && ds.stores[primary_home(cfg, t)].locks[cfg.c[t].primary] == t
                || ds.stores[primary_home(cfg, t)].commits.dom().contains(t)
                || ds.stores[primary_home(cfg, t)].aborted.contains(t))
    &&& forall|i: int, k: int| 0 <= i < cfg.n && #[trigger] ds.stores[i].locks.dom().contains(k) ==>
        lock_min_ok(cfg, ds, i, k)
    &&& forall|t: int| #[trigger] ds.env.initial_floor.dom().contains(t) ==>
        tx_known(cfg, t) && ds.env.initial_floor[t] == cfg.c[t].initial_floor
    // [T3b-4] a TSO ticket is never an async-decided transaction's (`wf`: a ticketed, undecided transaction fell back)
    &&& forall|t: int| #[trigger] ds.env.tickets.dom().contains(t) ==> !gdecided(cfg, ds).dom().contains(t)
}

/// The lock on `k` at store `i`: its record's minimum is at most `lower[t]`, or [T3b] it is the minimum an async
/// prewrite recorded for `(t, k)` (a read let through by it is `readable` by the spec's `mins` clause); and it is
/// `lower[t]` on the primary.
pub open spec fn lock_min_ok(cfg: TCfg, ds: DState, i: int, k: int) -> bool {
    let t = ds.stores[i].locks[k];
    &&& tx_known(cfg, t) && ds.env.initial_floor.dom().contains(t)
    &&& ds.stores[i].lock_min.dom().contains(k)
    &&& (ds.stores[i].lock_min[k] <= lower_of(cfg, ds, t)
        || (ds.stores[i].mins.dom().contains(k) && ds.stores[i].mins[k] == ds.stores[i].lock_min[k]))
    &&& (k == cfg.c[t].primary ==> ds.stores[i].lock_min[k] == lower_of(cfg, ds, t))
}

// ---------------------------------------------------------------------------------------------------
// The view lemmas: what the folded fields contain
// ---------------------------------------------------------------------------------------------------

/// A folded map over owner-partitioned stores: a key is in it exactly when its owner's store has it,
/// with the owner's value.
proof fn lemma_gmap<K, V>(ds: DState, n: int, f: spec_fn(Proj) -> Map<K, V>, owner: spec_fn(K) -> int)
    requires
        0 <= n <= ds.stores.len(),
        forall|i: int, k: K| 0 <= i < n && #[trigger] f(ds.stores[i]).dom().contains(k) ==> owner(k) == i,
    ensures
        forall|k: K| #[trigger] gmap(ds, n, f).dom().contains(k) <==>
            (0 <= owner(k) < n && f(ds.stores[owner(k)]).dom().contains(k)),
        forall|k: K| #[trigger] gmap(ds, n, f).dom().contains(k) ==> gmap(ds, n, f)[k] == f(ds.stores[owner(k)])[k],
    decreases n,
{
    if n > 0 {
        lemma_gmap(ds, n - 1, f, owner);
        let prev = gmap(ds, n - 1, f);
        let last = f(ds.stores[n - 1]);
        let whole = gmap(ds, n, f);
        assert forall|k: K| #[trigger] whole.dom().contains(k) implies
            (0 <= owner(k) < n && f(ds.stores[owner(k)]).dom().contains(k)) && whole[k] == f(ds.stores[owner(k)])[k] by {
            if last.dom().contains(k) {
                assert(owner(k) == n - 1);
            } else {
                assert(prev.dom().contains(k));
            }
        }
        assert forall|k: K| 0 <= owner(k) < n && f(ds.stores[owner(k)]).dom().contains(k) implies #[trigger] whole.dom().contains(k) by {
            if owner(k) == n - 1 {
                assert(last.dom().contains(k));
            } else {
                assert(prev.dom().contains(k));
            }
        }
    }
}

proof fn lemma_gset<A>(ds: DState, n: int, f: spec_fn(Proj) -> Set<A>, owner: spec_fn(A) -> int)
    requires
        0 <= n <= ds.stores.len(),
        forall|i: int, a: A| 0 <= i < n && #[trigger] f(ds.stores[i]).contains(a) ==> owner(a) == i,
    ensures
        forall|a: A| #[trigger] gset(ds, n, f).contains(a) <==> (0 <= owner(a) < n && f(ds.stores[owner(a)]).contains(a)),
    decreases n,
{
    if n > 0 {
        lemma_gset(ds, n - 1, f, owner);
        let prev = gset(ds, n - 1, f);
        let last = f(ds.stores[n - 1]);
        let whole = gset(ds, n, f);
        assert forall|a: A| #[trigger] whole.contains(a) implies (0 <= owner(a) < n && f(ds.stores[owner(a)]).contains(a)) by {
            if last.contains(a) { assert(owner(a) == n - 1); } else { assert(prev.contains(a)); }
        }
        assert forall|a: A| 0 <= owner(a) < n && f(ds.stores[owner(a)]).contains(a) implies #[trigger] whole.contains(a) by {
            if owner(a) == n - 1 { assert(last.contains(a)); } else { assert(prev.contains(a)); }
        }
    }
}

/// The composed fields, characterised through the partition.
pub open spec fn global_chars(cfg: TCfg, ds: DState) -> bool {
    let g = global(cfg, ds);
    &&& forall|k: int| #[trigger] g.locks.dom().contains(k) <==> (hosted(cfg, k) && ds.stores[home_of(cfg, k)].locks.dom().contains(k))
    &&& forall|k: int| #[trigger] g.locks.dom().contains(k) ==> g.locks[k] == ds.stores[home_of(cfg, k)].locks[k]
    &&& forall|p: (int, int)| #[trigger] g.installed.contains(p) <==> (hosted(cfg, p.1) && ds.stores[home_of(cfg, p.1)].installed.dom().contains(p))
    &&& forall|k: int| #[trigger] g.mins.dom().contains(k) <==> (hosted(cfg, k) && ds.stores[home_of(cfg, k)].mins.dom().contains(k))
    &&& forall|k: int| #[trigger] g.mins.dom().contains(k) ==> g.mins[k] == ds.stores[home_of(cfg, k)].mins[k]
    &&& forall|p: (int, int)| #[trigger] g.rollback.contains(p) <==> (hosted(cfg, p.1) && ds.stores[home_of(cfg, p.1)].rollback.contains(p))
    &&& forall|p: (int, int)| #[trigger] g.fence.contains(p) <==> (hosted(cfg, p.1) && ds.stores[home_of(cfg, p.1)].fence.contains(p)) // [T3b-3]
    &&& forall|r: Read| #[trigger] g.reads.contains(r) <==> (hosted(cfg, r.key) && ds.stores[home_of(cfg, r.key)].reads.contains(r))
    &&& forall|t: int| #[trigger] g.commits.dom().contains(t) <==> (0 <= primary_home(cfg, t) < cfg.n && ds.stores[primary_home(cfg, t)].commits.dom().contains(t))
    &&& forall|t: int| #[trigger] g.commits.dom().contains(t) ==> g.commits[t] == ds.stores[primary_home(cfg, t)].commits[t]
    &&& forall|t: int| #[trigger] g.aborted.contains(t) <==> (0 <= primary_home(cfg, t) < cfg.n && ds.stores[primary_home(cfg, t)].aborted.contains(t))
    &&& forall|t: int| #[trigger] g.commit_auth.dom().contains(t) <==> (0 <= primary_home(cfg, t) < cfg.n && ds.stores[primary_home(cfg, t)].commit_auth.dom().contains(t))
    &&& forall|t: int| #[trigger] g.commit_auth.dom().contains(t) ==> g.commit_auth[t] == ds.stores[primary_home(cfg, t)].commit_auth[t]
    &&& forall|t: int| #[trigger] g.abort_auth.contains(t) <==> (0 <= primary_home(cfg, t) < cfg.n && ds.stores[primary_home(cfg, t)].abort_auth.contains(t))
    &&& forall|t: int| #[trigger] gpushed(cfg, ds).dom().contains(t) <==>
        (0 <= primary_home(cfg, t) < cfg.n && ds.stores[primary_home(cfg, t)].pushed.dom().contains(t))
    &&& forall|t: int| #[trigger] gpushed(cfg, ds).dom().contains(t) ==> gpushed(cfg, ds)[t] == ds.stores[primary_home(cfg, t)].pushed[t]
    &&& forall|t: int| #[trigger] g.lower.dom().contains(t) <==> ds.env.initial_floor.dom().contains(t)
    &&& forall|t: int| #[trigger] g.lower.dom().contains(t) ==> g.lower[t] == lower_of(cfg, ds, t)
    // [T3b-4] the decisions
    &&& forall|t: int| #[trigger] gdecided(cfg, ds).dom().contains(t) <==>
        (0 <= primary_home(cfg, t) < cfg.n && ds.stores[primary_home(cfg, t)].decided.dom().contains(t))
    &&& forall|t: int| #[trigger] gdecided(cfg, ds).dom().contains(t) ==> gdecided(cfg, ds)[t] == ds.stores[primary_home(cfg, t)].decided[t]
    &&& forall|t: int| #[trigger] g.tickets.dom().contains(t) <==> (ds.env.tickets.dom().contains(t) || gdecided(cfg, ds).dom().contains(t))
    &&& forall|t: int| #[trigger] g.tickets.dom().contains(t) ==>
        g.tickets[t] == (if gdecided(cfg, ds).dom().contains(t) { gdecided(cfg, ds)[t] } else { ds.env.tickets[t] })
    &&& g.async_decided == gdecided(cfg, ds).dom()
    // [T4a] the pessimistic locks and the conflict points, and whose they are
    &&& forall|k: int| #[trigger] g.pess.dom().contains(k) <==> (hosted(cfg, k) && ds.stores[home_of(cfg, k)].pess.dom().contains(k))
    &&& forall|k: int| #[trigger] g.pess.dom().contains(k) ==> g.pess[k] == ds.stores[home_of(cfg, k)].pess[k]
    &&& forall|p: (int, int)| #[trigger] g.cp.dom().contains(p) <==> (hosted(cfg, p.1) && ds.stores[home_of(cfg, p.1)].cp.dom().contains(p))
    &&& forall|p: (int, int)| #[trigger] g.cp.dom().contains(p) ==> g.cp[p] == ds.stores[home_of(cfg, p.1)].cp[p]
    &&& forall|k: int| #[trigger] g.pess.dom().contains(k) ==> g.locks.dom().contains(k) && cfg.pessimistic.contains(g.locks[k])
    &&& forall|p: (int, int)| #[trigger] g.cp.dom().contains(p) ==> cfg.pessimistic.contains(p.0)
}

pub proof fn lemma_global_chars(cfg: TCfg, ds: DState)
    requires stores_ok(cfg, ds),
    ensures global_chars(cfg, ds),
{
    let n = cfg.n;
    lemma_gmap(ds, n, |s: Proj| f_locks(s), |k: int| home_of(cfg, k));
    lemma_gmap(ds, n, |s: Proj| f_installed(s), |p: (int, int)| home_of(cfg, p.1));
    lemma_gmap(ds, n, |s: Proj| f_mins(s), |k: int| home_of(cfg, k));
    lemma_gset(ds, n, |s: Proj| f_rollback(s), |p: (int, int)| home_of(cfg, p.1));
    lemma_gset(ds, n, |s: Proj| f_fence(s), |p: (int, int)| home_of(cfg, p.1));
    lemma_gset(ds, n, |s: Proj| f_reads(s), |r: Read| home_of(cfg, r.key));
    lemma_gmap(ds, n, |s: Proj| f_commits(s), |t: int| primary_home(cfg, t));
    lemma_gset(ds, n, |s: Proj| f_aborted(s), |t: int| primary_home(cfg, t));
    lemma_gmap(ds, n, |s: Proj| f_pushed(s), |t: int| primary_home(cfg, t));
    lemma_gmap(ds, n, |s: Proj| f_commit_auth(s), |t: int| primary_home(cfg, t));
    lemma_gset(ds, n, |s: Proj| f_abort_auth(s), |t: int| primary_home(cfg, t));
    lemma_gmap(ds, n, |s: Proj| f_decided(s), |t: int| primary_home(cfg, t)); // [T3b-4]
    lemma_gmap(ds, n, |s: Proj| f_pess(s), |k: int| home_of(cfg, k)); // [T4a]
    lemma_gmap(ds, n, |s: Proj| f_cp(s), |p: (int, int)| home_of(cfg, p.1));
    let g = global(cfg, ds);
    assert forall|k: int| #[trigger] g.locks.dom().contains(k) implies hosted(cfg, k) by {
        assert(ds.stores[home_of(cfg, k)].locks.dom().contains(k));
    }
    assert forall|p: (int, int)| #[trigger] g.installed.contains(p) implies hosted(cfg, p.1) by {
        assert(ds.stores[home_of(cfg, p.1)].installed.dom().contains(p));
    }
    assert forall|k: int| #[trigger] g.mins.dom().contains(k) implies hosted(cfg, k) by {
        assert(ds.stores[home_of(cfg, k)].mins.dom().contains(k));
    }
    assert forall|p: (int, int)| #[trigger] g.rollback.contains(p) implies hosted(cfg, p.1) by {
        assert(ds.stores[home_of(cfg, p.1)].rollback.contains(p));
    }
    assert forall|p: (int, int)| #[trigger] g.fence.contains(p) implies hosted(cfg, p.1) by {
        assert(ds.stores[home_of(cfg, p.1)].fence.contains(p));
    }
    assert forall|r: Read| #[trigger] g.reads.contains(r) implies hosted(cfg, r.key) by {
        assert(ds.stores[home_of(cfg, r.key)].reads.contains(r));
    }
    // [T4a]
    assert forall|k: int| #[trigger] g.pess.dom().contains(k) implies hosted(cfg, k) && ds.stores[home_of(cfg, k)].pess.dom().contains(k) by {
        assert(ds.stores[home_of(cfg, k)].pess.dom().contains(k));
        assert(ds.stores[home_of(cfg, k)].locks.dom().contains(k));
    }
    assert forall|p: (int, int)| #[trigger] g.cp.dom().contains(p) implies hosted(cfg, p.1) && cfg.pessimistic.contains(p.0) by {
        assert(ds.stores[home_of(cfg, p.1)].cp.dom().contains(p));
    }
    assert forall|k: int| #[trigger] g.pess.dom().contains(k) implies g.locks.dom().contains(k) && cfg.pessimistic.contains(g.locks[k]) by {
        let st = ds.stores[home_of(cfg, k)];
        assert(st.pess.dom().contains(k));
        assert(st.locks.dom().contains(k) && cfg.pessimistic.contains(st.locks[k]));
    }
}

// ---------------------------------------------------------------------------------------------------
// Evidence: what a label claims of the world outside its node, checked on the composed state
// ---------------------------------------------------------------------------------------------------

pub open spec fn ev_ok(cfg: TCfg, g: State, label: TLabel) -> bool {
    let ev = label.ev;
    match label.action {
        Action::Prewrite { txn: t, .. } => {
            &&& (ev.begun ==> g.lower.dom().contains(t))
            &&& (ev.decided_against ==> g.aborted.contains(t) || g.cancelled.contains(t) || crate::protocol::TiKV::model::fenced(cfg.c, g, t)) // [DS-M3] or fenced
            &&& (ev.above_sp ==> t > g.safe_point) // [GC]
        },
        // [T3b] the async prewrite: as `Prewrite`, plus the fallback claim
        Action::PrewriteAsync { txn: t, .. } => {
            &&& (ev.begun ==> g.lower.dom().contains(t))
            &&& (ev.decided_against ==> g.aborted.contains(t) || g.cancelled.contains(t) || crate::protocol::TiKV::model::fenced(cfg.c, g, t)) // [DS-M3] or fenced
            &&& (ev.fallen_back ==> fallen_back(cfg.c, g, t))
            &&& (ev.above_sp ==> t > g.safe_point) // [GC]
        },
        Action::IssueCommit { txn: t, ts } => {
            &&& (ev.pending ==> pending(g, t))
            &&& (ev.all_locked ==> all_locked(cfg.c, g, t))
            &&& (ev.lower_ok ==> g.lower.dom().contains(t) && ts >= g.lower[t])
            &&& (ev.ticket_ok ==> g.lower.dom().contains(t) && (!g.tickets.dom().contains(t) || g.tickets[t] < g.lower[t]))
            // [T3b]
            &&& (ev.mins_ok ==> forall|k: int| #![trigger g.mins.dom().contains(k)] owns(g, t, k) && g.mins.dom().contains(k) ==> ts >= g.mins[(k)])
            &&& (ev.not_all_mins ==> !all_mins(cfg.c, g, t))
            // [T4a]
            &&& (ev.cp_ok ==> forall|k: int| #![trigger cfg.c[t].keys.contains(k)] cfg.c[t].keys.contains(k) ==>
                !g.pess.dom().contains(k) && ts > cpt(g, t, k))
        },
        Action::CommitPrimary { txn: t } => {
            &&& (ev.begun ==> g.lower.dom().contains(t))
            &&& (ev.ticket.is_some() ==> g.tickets.dom().contains(t) && g.tickets[t] == ev.ticket.unwrap())
        },
        Action::ResolveCommit { txn: t, .. } => {
            ev.commit.is_some() ==> g.commit_auth.dom().contains(t) && g.commit_auth[t] == ev.commit.unwrap()
        },
        Action::ObserveStatus { txn: t } => ev.begun ==> g.lower.dom().contains(t),
        Action::ReadKey { read: r } => (ev.snapshot ==> g.snapshots.contains(r.ts)) && (ev.above_sp ==> r.ts > g.safe_point), // [GC]
        // [T1c]
        Action::AbortPrimary { txn: t } => (ev.begun ==> g.lower.dom().contains(t))
            && (ev.not_all_mins ==> !all_mins(cfg.c, g, t)) // [T3b]
            && (ev.fenced ==> crate::protocol::TiKV::model::fenced(cfg.c, g, t)) // [T3b-4 step 2b-3]
            && (ev.above_sp ==> t > g.safe_point), // [GC]
        Action::ResolveAbort { txn: t, .. } => ev.decided_against ==> g.abort_auth.contains(t) || g.cancelled.contains(t) || crate::protocol::TiKV::model::fenced(cfg.c, g, t) // [T3b-4 step 2b-3] or fenced
            || (t <= g.safe_point && g.lower.dom().contains(t) && !g.commits.dom().contains(t)), // [DS-M3] or below the safe point, uncommitted
        Action::PushMin { txn: t, .. } => ev.begun ==> g.lower.dom().contains(t),
        Action::FenceSecondary { txn: t, .. } => (ev.begun ==> g.lower.dom().contains(t)) && (ev.above_sp ==> t > g.safe_point), // [T3b-3] [GC]
        // [T3b-4] the async decision's claims
        Action::DecideAsync { txn: t, ts } => {
            &&& (ev.begun ==> g.lower.dom().contains(t))
            &&& (ev.not_cancelled ==> !g.cancelled.contains(t))
            &&& (ev.all_locked ==> all_locked(cfg.c, g, t))
            &&& (ev.all_mins ==> all_mins(cfg.c, g, t))
            &&& (ev.max_min ==> max_min(cfg.c, g, t, ts))
            &&& (ev.lower_ok ==> g.lower.dom().contains(t) && ts >= g.lower[t])
        },
        // [DS-M5] the claim is "begun and not committed" (the model's guard: an aborted transaction may be cancelled)
        Action::Cancel { txn: t } => (ev.pending ==> g.lower.dom().contains(t) && !g.commits.dom().contains(t))
            && (ev.no_mins ==> forall|k: int| !(owns(g, t, k) && #[trigger] g.mins.dom().contains(k))), // [T3b]
        // [GC] the advance's claim (the GC worker's resolve phase: no standing lock at or below the new safe point); a
        // collection's reading of the environment's safe point
        Action::AdvanceSafePoint { sp } => ev.locks_above ==> forall|k: int| #[trigger] g.locks.dom().contains(k) ==> g.locks[k] > sp,
        Action::GcVersion { .. } | Action::GcDelete { .. } | Action::GcNeutral { .. } | Action::GcFence { .. } =>
            ev.safe_point is Some ==> g.safe_point >= ev.safe_point.unwrap(), // [DS-M4] a reading of it, maybe an old one
        // [T4a] the acquire: as `Prewrite`; the async prewrite of a pessimistic lock: the fallback claim
        Action::AcquirePessimistic { txn: t, .. } => {
            &&& (ev.begun ==> g.lower.dom().contains(t))
            &&& (ev.decided_against ==> g.aborted.contains(t) || g.cancelled.contains(t) || crate::protocol::TiKV::model::fenced(cfg.c, g, t)) // [DS-M3] or fenced
            &&& (ev.above_sp ==> t > g.safe_point)
        },
        Action::PrewritePessimisticAsync { txn: t, .. } => ev.fallen_back ==> fallen_back(cfg.c, g, t),
        _ => true,
    }
}

// ---------------------------------------------------------------------------------------------------
// TiKV as an instance of the library's composition
// ---------------------------------------------------------------------------------------------------

pub open spec fn ds_init(cfg: TCfg) -> DState {
    DState { stores: Seq::new(cfg.n as nat, |i: int| proj_init()), env: proj_init() }
}

pub open spec fn node_at(ds: DState, i: int) -> Proj {
    if 0 <= i < ds.stores.len() { ds.stores[i] } else { ds.env }
}

pub open spec fn update_node(ds: DState, i: int, s: Proj) -> DState {
    if 0 <= i < ds.stores.len() { DState { stores: ds.stores.update(i, s), ..ds } } else { DState { env: s, ..ds } }
}

impl ComposeProtocol for TikvP {
    type Cfg = TCfg;
    type DState = DState;

    open spec fn n(cfg: TCfg) -> int { cfg.n + 1 }
    open spec fn cfg_ok(cfg: TCfg) -> bool { tcfg_ok(cfg) }
    open spec fn consts(cfg: TCfg, i: int) -> (TCfg, int) { (cfg, i) }
    open spec fn init_of(cfg: TCfg, i: int) -> Proj { proj_init() }
    open spec fn node_of(ds: DState, i: int) -> Proj { node_at(ds, i) }
    open spec fn dinit(cfg: TCfg) -> DState { ds_init(cfg) }
    /// Node `i` runs segment `k`: its projection moves to the segment's post-state.
    open spec fn dstep(cfg: TCfg, ds: DState, i: int, log: Seq<Entry>, k: int) -> DState {
        update_node(ds, i, gc::seg_post_from::<TikvP>(proj_init(), log, k))
    }
    /// One step of the spec on the composed state.
    open spec fn dnext(cfg: TCfg, ds: DState, ds_: DState) -> bool {
        exists|a: Action| #[trigger] step(cfg.c, global(cfg, ds), global(cfg, ds_), a)
    }
    open spec fn dinv(cfg: TCfg, ds: DState) -> bool {
        partition_ok(cfg, ds) && inv(cfg.c, global(cfg, ds))
    }
    /// The evidence the segment's label carries holds in the composed state before it runs.
    open spec fn admits(cfg: TCfg, ds: DState, i: int, log: Seq<Entry>, k: int) -> bool {
        ev_ok(cfg, global(cfg, ds), gc::seg_label::<TikvP>(log, k))
    }

    proof fn lemma_init(cfg: TCfg) {
        lemma_global_init(cfg);
        init_safe(cfg.c);
        let ds = ds_init(cfg);
        assert forall|i: int| 0 <= i < cfg.n implies store_ok(cfg, #[trigger] ds.stores[i], i) by {}
        assert forall|i: int| 0 <= i < cfg.n + 1 implies #[trigger] node_at(ds, i) == proj_init() by {}
    }

    proof fn lemma_step(cfg: TCfg, ds: DState, i: int, log: Seq<Entry>, k: int) {
        gc::lemma_seg_facts::<TikvP>(proj_init(), log, (cfg, i), k);
        let label = gc::seg_label::<TikvP>(log, k);
        let pre = gc::seg_pre_from::<TikvP>(proj_init(), log, k);
        let post = gc::seg_post_from::<TikvP>(proj_init(), log, k);
        assert(local_cert(cfg, i, pre, post, label));
        lemma_compose_action(cfg, ds, i, label, post);
        let ds_ = update_node(ds, i, post);
        assert(step(cfg.c, global(cfg, ds), global(cfg, ds_), label.action));
        step_safe(cfg.c, global(cfg, ds), label.action);
        assert forall|j: int| 0 <= j < cfg.n + 1 && j != i implies #[trigger] node_at(ds_, j) == node_at(ds, j) by {}
    }
}

// ---------------------------------------------------------------------------------------------------
// The view lemma at the start: the composed initial state is the spec's
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_global_init(cfg: TCfg)
    requires cfg.n >= 0,
    ensures global(cfg, ds_init(cfg)) == initial(),
{
    let ds = ds_init(cfg);
    let g = global(cfg, ds);
    assert(ds.stores.len() == cfg.n);
    assert forall|i: int| 0 <= i < cfg.n implies store_ok(cfg, #[trigger] ds.stores[i], i) by {}
    assert(stores_ok(cfg, ds));
    lemma_global_chars(cfg, ds);
    assert(g.lower =~= Map::<int, int>::empty());
    assert(g.locks =~= Map::<int, int>::empty());
    assert(g.mins =~= Map::<int, int>::empty());
    assert forall|i: int, k: int| 0 <= i < cfg.n && #[trigger] ds.stores[i].locks.dom().contains(k) implies lock_min_ok(cfg, ds, i, k) by {}
    assert(g.commits =~= Map::<int, int>::empty());
    assert(g.aborted =~= Set::<int>::empty());
    assert(g.commit_auth =~= Map::<int, int>::empty());
    assert(g.abort_auth =~= Set::<int>::empty());
    assert(g.installed =~= Set::<(int, int)>::empty());
    assert(g.rollback =~= Set::<(int, int)>::empty());
    assert(g.fence =~= Set::<(int, int)>::empty()); // [T3b-3]
    assert(gdecided(cfg, ds) =~= Map::<int, int>::empty()); // [T3b-4]
    assert(g.tickets =~= Map::<int, int>::empty());
    assert(g.async_decided =~= Set::<int>::empty());
    assert(g.reads =~= Set::<Read>::empty());
    assert(g.pess =~= Map::<int, int>::empty()); // [T4a]
    assert(g.cp =~= Map::<(int, int), int>::empty());
}

// ---------------------------------------------------------------------------------------------------
// The composition lemma: a local certificate, with its evidence true, is a step of the spec
// ---------------------------------------------------------------------------------------------------

/// The store-side fields of the composed state are equal when the stores agree on the field.
proof fn lemma_store_fields_same(cfg: TCfg, ds: DState, ds_: DState)
    requires
        stores_ok(cfg, ds), stores_ok(cfg, ds_),
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].installed == ds.stores[j].installed,
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].rollback == ds.stores[j].rollback,
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].reads == ds.stores[j].reads,
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].commits == ds.stores[j].commits,
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].aborted == ds.stores[j].aborted,
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].pushed == ds.stores[j].pushed,
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].commit_auth == ds.stores[j].commit_auth,
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].abort_auth == ds.stores[j].abort_auth,
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].mins == ds.stores[j].mins,
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].fence == ds.stores[j].fence, // [T3b-3]
        forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].decided == ds.stores[j].decided, // [T3b-4]
    ensures ({
        let g = global(cfg, ds);
        let g_ = global(cfg, ds_);
        &&& gdecided(cfg, ds_) =~= gdecided(cfg, ds)
        &&& g_.installed =~= g.installed
        &&& g_.mins =~= g.mins
        &&& g_.rollback =~= g.rollback
        &&& g_.fence =~= g.fence
        &&& g_.reads =~= g.reads
        &&& g_.commits =~= g.commits
        &&& g_.aborted =~= g.aborted
        &&& g_.commit_auth =~= g.commit_auth
        &&& g_.abort_auth =~= g.abort_auth
        &&& gpushed(cfg, ds_) =~= gpushed(cfg, ds)
        // [T4a] the pessimistic locks and the conflict points, when every store's are as they were
        &&& (forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].pess == ds.stores[j].pess) ==> g_.pess =~= g.pess
        &&& (forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].cp == ds.stores[j].cp) ==> g_.cp =~= g.cp
    }),
{
    lemma_global_chars(cfg, ds);
    lemma_global_chars(cfg, ds_);
    let g = global(cfg, ds);
    let g_ = global(cfg, ds_);
    assert forall|p: (int, int)| g_.installed.contains(p) == g.installed.contains(p) by {
        if hosted(cfg, p.1) { assert(ds_.stores[home_of(cfg, p.1)].installed == ds.stores[home_of(cfg, p.1)].installed); }
    }
    assert(g_.installed =~= g.installed);
    assert forall|k: int| #![auto] g_.mins.dom().contains(k) == g.mins.dom().contains(k)
        && (g_.mins.dom().contains(k) ==> g_.mins[k] == g.mins[k]) by {
        if hosted(cfg, k) { assert(ds_.stores[home_of(cfg, k)].mins == ds.stores[home_of(cfg, k)].mins); }
    }
    assert(g_.mins =~= g.mins);
    assert forall|p: (int, int)| g_.rollback.contains(p) == g.rollback.contains(p) by {
        if hosted(cfg, p.1) { assert(ds_.stores[home_of(cfg, p.1)].rollback == ds.stores[home_of(cfg, p.1)].rollback); }
    }
    assert(g_.rollback =~= g.rollback);
    assert forall|p: (int, int)| g_.fence.contains(p) == g.fence.contains(p) by {
        if hosted(cfg, p.1) { assert(ds_.stores[home_of(cfg, p.1)].fence == ds.stores[home_of(cfg, p.1)].fence); }
    }
    assert(g_.fence =~= g.fence);
    assert forall|t: int| #![auto] gdecided(cfg, ds_).dom().contains(t) == gdecided(cfg, ds).dom().contains(t)
        && (gdecided(cfg, ds_).dom().contains(t) ==> gdecided(cfg, ds_)[t] == gdecided(cfg, ds)[t]) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].decided == ds.stores[primary_home(cfg, t)].decided); }
    }
    assert(gdecided(cfg, ds_) =~= gdecided(cfg, ds));
    assert forall|r: Read| g_.reads.contains(r) == g.reads.contains(r) by {
        if hosted(cfg, r.key) { assert(ds_.stores[home_of(cfg, r.key)].reads == ds.stores[home_of(cfg, r.key)].reads); }
    }
    assert(g_.reads =~= g.reads);
    assert forall|t: int| #![auto] g_.commits.dom().contains(t) == g.commits.dom().contains(t)
        && (g_.commits.dom().contains(t) ==> g_.commits[t] == g.commits[t]) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].commits == ds.stores[primary_home(cfg, t)].commits); }
    }
    assert(g_.commits =~= g.commits);
    assert forall|t: int| g_.aborted.contains(t) == g.aborted.contains(t) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].aborted == ds.stores[primary_home(cfg, t)].aborted); }
    }
    assert(g_.aborted =~= g.aborted);
    assert forall|t: int| #![auto] g_.commit_auth.dom().contains(t) == g.commit_auth.dom().contains(t)
        && (g_.commit_auth.dom().contains(t) ==> g_.commit_auth[t] == g.commit_auth[t]) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].commit_auth == ds.stores[primary_home(cfg, t)].commit_auth); }
    }
    assert(g_.commit_auth =~= g.commit_auth);
    assert forall|t: int| g_.abort_auth.contains(t) == g.abort_auth.contains(t) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].abort_auth == ds.stores[primary_home(cfg, t)].abort_auth); }
    }
    assert(g_.abort_auth =~= g.abort_auth);
    assert forall|t: int| #![auto] gpushed(cfg, ds_).dom().contains(t) == gpushed(cfg, ds).dom().contains(t)
        && (gpushed(cfg, ds_).dom().contains(t) ==> gpushed(cfg, ds_)[t] == gpushed(cfg, ds)[t]) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].pushed == ds.stores[primary_home(cfg, t)].pushed); }
    }
    assert(gpushed(cfg, ds_) =~= gpushed(cfg, ds));
    if forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].pess == ds.stores[j].pess {
        assert forall|k: int| #![auto] g_.pess.dom().contains(k) == g.pess.dom().contains(k)
            && (g_.pess.dom().contains(k) ==> g_.pess[k] == g.pess[k]) by {
            if hosted(cfg, k) { assert(ds_.stores[home_of(cfg, k)].pess == ds.stores[home_of(cfg, k)].pess); }
        }
        assert(g_.pess =~= g.pess);
    }
    if forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds_.stores[j].cp == ds.stores[j].cp {
        assert forall|p: (int, int)| #![auto] g_.cp.dom().contains(p) == g.cp.dom().contains(p)
            && (g_.cp.dom().contains(p) ==> g_.cp[p] == g.cp[p]) by {
            if hosted(cfg, p.1) { assert(ds_.stores[home_of(cfg, p.1)].cp == ds.stores[home_of(cfg, p.1)].cp); }
        }
        assert(g_.cp =~= g.cp);
    }
}

/// [T4a] The composed pessimistic locks after store `i`'s projection is replaced, its own changed at `k` alone (or
/// not at all): the composed map changed the same way.
proof fn lemma_pess_at(cfg: TCfg, ds: DState, i: int, s_: Proj, k: int, f: int)
    requires stores_ok(cfg, ds), 0 <= i < cfg.n, store_ok(cfg, s_, i), hosted(cfg, k), home_of(cfg, k) == i,
    ensures
        s_.pess == ds.stores[i].pess ==> global(cfg, update_node(ds, i, s_)).pess == global(cfg, ds).pess,
        s_.pess == ds.stores[i].pess.remove(k) ==> global(cfg, update_node(ds, i, s_)).pess == global(cfg, ds).pess.remove(k),
        s_.pess == ds.stores[i].pess.insert(k, f) ==> global(cfg, update_node(ds, i, s_)).pess == global(cfg, ds).pess.insert(k, f),
{
    let ds_ = update_node(ds, i, s_);
    assert forall|j: int| 0 <= j < cfg.n implies store_ok(cfg, #[trigger] ds_.stores[j], j) by {}
    lemma_global_chars(cfg, ds);
    lemma_global_chars(cfg, ds_);
    let g = global(cfg, ds);
    let g_ = global(cfg, ds_);
    let s = ds.stores[i];
    assert(ds_.stores[i] == s_);
    // each key: another store's as it was; this store's as its projections say
    assert forall|k2: int| #![trigger g_.pess.dom().contains(k2)] #![trigger g.pess.dom().contains(k2)]
        hosted(cfg, k2) && home_of(cfg, k2) != i implies g_.pess.dom().contains(k2) == g.pess.dom().contains(k2)
        && (g.pess.dom().contains(k2) ==> g_.pess[k2] == g.pess[k2]) by {
        assert(ds_.stores[home_of(cfg, k2)] == ds.stores[home_of(cfg, k2)]);
    }
    assert forall|k2: int| #![trigger g_.pess.dom().contains(k2)] #![trigger g.pess.dom().contains(k2)]
        hosted(cfg, k2) && home_of(cfg, k2) == i implies g_.pess.dom().contains(k2) == s_.pess.dom().contains(k2)
        && (s_.pess.dom().contains(k2) ==> g_.pess[k2] == s_.pess[k2])
        && g.pess.dom().contains(k2) == s.pess.dom().contains(k2) && (s.pess.dom().contains(k2) ==> g.pess[k2] == s.pess[k2]) by {}
    if s_.pess == s.pess {
        assert(g_.pess =~= g.pess);
    }
    if s_.pess == s.pess.remove(k) {
        assert(g_.pess =~= g.pess.remove(k));
    }
    if s_.pess == s.pess.insert(k, f) {
        assert(g_.pess =~= g.pess.insert(k, f));
    }
}

/// [T4a] The same for the conflict points, changed at `(t, k)` alone (or not at all).
proof fn lemma_cp_at(cfg: TCfg, ds: DState, i: int, s_: Proj, t: int, k: int, f: int)
    requires stores_ok(cfg, ds), 0 <= i < cfg.n, store_ok(cfg, s_, i), hosted(cfg, k), home_of(cfg, k) == i,
    ensures
        s_.cp == ds.stores[i].cp ==> global(cfg, update_node(ds, i, s_)).cp == global(cfg, ds).cp,
        s_.cp == ds.stores[i].cp.remove((t, k)) ==> global(cfg, update_node(ds, i, s_)).cp == global(cfg, ds).cp.remove((t, k)),
        s_.cp == ds.stores[i].cp.insert((t, k), f) ==> global(cfg, update_node(ds, i, s_)).cp == global(cfg, ds).cp.insert((t, k), f),
{
    let ds_ = update_node(ds, i, s_);
    assert forall|j: int| 0 <= j < cfg.n implies store_ok(cfg, #[trigger] ds_.stores[j], j) by {}
    lemma_global_chars(cfg, ds);
    lemma_global_chars(cfg, ds_);
    let g = global(cfg, ds);
    let g_ = global(cfg, ds_);
    let s = ds.stores[i];
    assert(ds_.stores[i] == s_);
    assert forall|p: (int, int)| #![trigger g_.cp.dom().contains(p)] #![trigger g.cp.dom().contains(p)]
        hosted(cfg, p.1) && home_of(cfg, p.1) != i implies g_.cp.dom().contains(p) == g.cp.dom().contains(p)
        && (g.cp.dom().contains(p) ==> g_.cp[p] == g.cp[p]) by {
        assert(ds_.stores[home_of(cfg, p.1)] == ds.stores[home_of(cfg, p.1)]);
    }
    assert forall|p: (int, int)| #![trigger g_.cp.dom().contains(p)] #![trigger g.cp.dom().contains(p)]
        hosted(cfg, p.1) && home_of(cfg, p.1) == i implies g_.cp.dom().contains(p) == s_.cp.dom().contains(p)
        && (s_.cp.dom().contains(p) ==> g_.cp[p] == s_.cp[p])
        && g.cp.dom().contains(p) == s.cp.dom().contains(p) && (s.cp.dom().contains(p) ==> g.cp[p] == s.cp[p]) by {}
    if s_.cp == s.cp {
        assert(g_.cp =~= g.cp);
    }
    if s_.cp == s.cp.remove((t, k)) {
        assert(g_.cp =~= g.cp.remove((t, k)));
    }
    if s_.cp == s.cp.insert((t, k), f) {
        assert(g_.cp =~= g.cp.insert((t, k), f));
    }
}

/// After one store's projection is replaced, the composed fields: a field keyed at store `i` reads the new
/// projection, every other field reads as before; the environment fields are unchanged, and the derived
/// `lower` moves only through store `i`'s pushes.
proof fn lemma_update_chars(cfg: TCfg, ds: DState, i: int, s_: Proj)
    requires
        stores_ok(cfg, ds), 0 <= i < cfg.n, store_ok(cfg, s_, i),
    ensures ({
        let ds_ = update_node(ds, i, s_);
        let g = global(cfg, ds);
        let g_ = global(cfg, ds_);
        &&& stores_ok(cfg, ds_) && ds_.env == ds.env && ds_.stores.len() == cfg.n && ds_.stores[i] == s_
        &&& forall|j: int| 0 <= j < cfg.n && j != i ==> #[trigger] ds_.stores[j] == ds.stores[j]
        &&& global_chars(cfg, ds_)
        &&& g_.clock == g.clock && g_.snapshots == g.snapshots
        &&& g_.cancelled == g.cancelled && g_.bypass == g.bypass
        // [T3b-4] the decisions: the other primaries' as they were; the tickets as they were when this store's are
        &&& forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) ==>
            (#[trigger] gdecided(cfg, ds_).dom().contains(t) == gdecided(cfg, ds).dom().contains(t)
                && (gdecided(cfg, ds).dom().contains(t) ==> gdecided(cfg, ds_)[t] == gdecided(cfg, ds)[t]))
        &&& (s_.decided == ds.stores[i].decided ==> gdecided(cfg, ds_) =~= gdecided(cfg, ds) && g_.tickets =~= g.tickets && g_.async_decided =~= g.async_decided)
        &&& g_.lower.dom() == g.lower.dom()
        &&& forall|k: int| hosted(cfg, k) && home_of(cfg, k) != i ==>
            (#[trigger] g_.locks.dom().contains(k) == g.locks.dom().contains(k)
                && (g.locks.dom().contains(k) ==> g_.locks[k] == g.locks[k]))
        &&& forall|k: int| !hosted(cfg, k) ==> !(#[trigger] g_.locks.dom().contains(k)) && !g.locks.dom().contains(k)
        &&& forall|p: (int, int)| hosted(cfg, p.1) && home_of(cfg, p.1) != i ==>
            #[trigger] g_.installed.contains(p) == g.installed.contains(p)
        &&& forall|p: (int, int)| !hosted(cfg, p.1) ==> !(#[trigger] g_.installed.contains(p)) && !g.installed.contains(p)
        &&& forall|k: int| hosted(cfg, k) && home_of(cfg, k) != i ==>
            (#[trigger] g_.mins.dom().contains(k) == g.mins.dom().contains(k)
                && (g.mins.dom().contains(k) ==> g_.mins[k] == g.mins[k]))
        &&& forall|k: int| !hosted(cfg, k) ==> !(#[trigger] g_.mins.dom().contains(k)) && !g.mins.dom().contains(k)
        &&& forall|p: (int, int)| hosted(cfg, p.1) && home_of(cfg, p.1) != i ==>
            #[trigger] g_.rollback.contains(p) == g.rollback.contains(p)
        &&& forall|p: (int, int)| !hosted(cfg, p.1) ==> !(#[trigger] g_.rollback.contains(p)) && !g.rollback.contains(p)
        // [T3b-3] the fences: the other stores' as they were; this store's as its projection says
        &&& forall|p: (int, int)| hosted(cfg, p.1) && home_of(cfg, p.1) != i ==>
            #[trigger] g_.fence.contains(p) == g.fence.contains(p)
        &&& forall|p: (int, int)| !hosted(cfg, p.1) ==> !(#[trigger] g_.fence.contains(p)) && !g.fence.contains(p)
        &&& (s_.fence == ds.stores[i].fence ==> g_.fence =~= g.fence)
        // [T4a] the pessimistic locks and the conflict points, when this store's are as they were
        &&& (s_.pess == ds.stores[i].pess ==> g_.pess == g.pess)
        &&& (s_.cp == ds.stores[i].cp ==> g_.cp == g.cp)
        &&& forall|r: Read| hosted(cfg, r.key) && home_of(cfg, r.key) != i ==>
            #[trigger] g_.reads.contains(r) == g.reads.contains(r)
        &&& forall|r: Read| !hosted(cfg, r.key) ==> !(#[trigger] g_.reads.contains(r)) && !g.reads.contains(r)
        &&& forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) ==>
            (#[trigger] g_.commits.dom().contains(t) == g.commits.dom().contains(t)
                && (g.commits.dom().contains(t) ==> g_.commits[t] == g.commits[t]))
        &&& forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) ==>
            #[trigger] g_.aborted.contains(t) == g.aborted.contains(t)
        &&& forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) ==>
            (#[trigger] g_.commit_auth.dom().contains(t) == g.commit_auth.dom().contains(t)
                && (g.commit_auth.dom().contains(t) ==> g_.commit_auth[t] == g.commit_auth[t]))
        &&& forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) ==>
            #[trigger] g_.abort_auth.contains(t) == g.abort_auth.contains(t)
        &&& forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) ==>
            (#[trigger] gpushed(cfg, ds_).dom().contains(t) == gpushed(cfg, ds).dom().contains(t)
                && (gpushed(cfg, ds).dom().contains(t) ==> gpushed(cfg, ds_)[t] == gpushed(cfg, ds)[t]))
        &&& forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) && g.lower.dom().contains(t) ==>
            #[trigger] g_.lower[t] == g.lower[t]
    }),
{
    let ds_ = update_node(ds, i, s_);
    assert(ds_.stores.len() == cfg.n);
    assert forall|j: int| 0 <= j < cfg.n implies store_ok(cfg, #[trigger] ds_.stores[j], j) by {}
    lemma_global_chars(cfg, ds);
    lemma_global_chars(cfg, ds_);
    let g = global(cfg, ds);
    let g_ = global(cfg, ds_);
    assert(g_.lower.dom() =~= g.lower.dom());
    assert forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) implies
        (#[trigger] g_.commits.dom().contains(t) == g.commits.dom().contains(t)
            && (g.commits.dom().contains(t) ==> g_.commits[t] == g.commits[t])) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)] == ds.stores[primary_home(cfg, t)]); }
    }
    assert forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) implies
        #[trigger] g_.aborted.contains(t) == g.aborted.contains(t) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)] == ds.stores[primary_home(cfg, t)]); }
    }
    assert forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) implies
        (#[trigger] g_.commit_auth.dom().contains(t) == g.commit_auth.dom().contains(t)
            && (g.commit_auth.dom().contains(t) ==> g_.commit_auth[t] == g.commit_auth[t])) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)] == ds.stores[primary_home(cfg, t)]); }
    }
    assert forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) implies
        #[trigger] g_.abort_auth.contains(t) == g.abort_auth.contains(t) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)] == ds.stores[primary_home(cfg, t)]); }
    }
    assert forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) implies
        (#[trigger] gpushed(cfg, ds_).dom().contains(t) == gpushed(cfg, ds).dom().contains(t)
            && (gpushed(cfg, ds).dom().contains(t) ==> gpushed(cfg, ds_)[t] == gpushed(cfg, ds)[t])) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)] == ds.stores[primary_home(cfg, t)]); }
    }
    assert forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) && g.lower.dom().contains(t) implies
        #[trigger] g_.lower[t] == g.lower[t] by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)] == ds.stores[primary_home(cfg, t)]); }
        assert(gpushed(cfg, ds_).dom().contains(t) == gpushed(cfg, ds).dom().contains(t));
        // [2026-10-21] the derived floor, spelled out (the proof had become brittle)
        assert(g_.lower.dom().contains(t));
        assert(g.lower[t] == lower_of(cfg, ds, t));
        assert(g_.lower[t] == lower_of(cfg, ds_, t));
        assert(ds_.env.initial_floor[t] == ds.env.initial_floor[t]);
        if gpushed(cfg, ds).dom().contains(t) {
            assert(gpushed(cfg, ds_)[t] == gpushed(cfg, ds)[t]);
        }
    }
    // the remaining conjuncts, one by one (diagnostic 2026-10-21)
    assert(stores_ok(cfg, ds_));
    assert(ds_.env == ds.env);
    assert(ds_.stores[i] == s_);
    assert(forall|j: int| 0 <= j < cfg.n && j != i ==> #[trigger] ds_.stores[j] == ds.stores[j]);
    assert(global_chars(cfg, ds_));
    assert(g_.clock == g.clock && g_.snapshots == g.snapshots);
    assert(g_.cancelled == g.cancelled && g_.bypass == g.bypass);
    // [T3b-4] the decisions' frame
    assert forall|t: int| !(0 <= primary_home(cfg, t) < cfg.n && primary_home(cfg, t) == i) implies
        (#[trigger] gdecided(cfg, ds_).dom().contains(t) == gdecided(cfg, ds).dom().contains(t)
            && (gdecided(cfg, ds).dom().contains(t) ==> gdecided(cfg, ds_)[t] == gdecided(cfg, ds)[t])) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)] == ds.stores[primary_home(cfg, t)]); }
    }
    if s_.decided == ds.stores[i].decided {
        assert forall|t: int| #![auto] gdecided(cfg, ds_).dom().contains(t) == gdecided(cfg, ds).dom().contains(t)
            && (gdecided(cfg, ds_).dom().contains(t) ==> gdecided(cfg, ds_)[t] == gdecided(cfg, ds)[t]) by {
            if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].decided == ds.stores[primary_home(cfg, t)].decided); }
        }
        assert(gdecided(cfg, ds_) =~= gdecided(cfg, ds));
        assert(g_.tickets =~= g.tickets);
        assert(g_.async_decided =~= g.async_decided);
    }
    assert(g_.lower.dom() == g.lower.dom());
    assert forall|k: int| hosted(cfg, k) && home_of(cfg, k) != i implies
        (#[trigger] g_.locks.dom().contains(k) == g.locks.dom().contains(k)
            && (g.locks.dom().contains(k) ==> g_.locks[k] == g.locks[k])) by {
        assert(ds_.stores[home_of(cfg, k)] == ds.stores[home_of(cfg, k)]);
    }
    assert forall|k: int| !hosted(cfg, k) implies !(#[trigger] g_.locks.dom().contains(k)) && !g.locks.dom().contains(k) by {}
    assert forall|p: (int, int)| hosted(cfg, p.1) && home_of(cfg, p.1) != i implies
        #[trigger] g_.installed.contains(p) == g.installed.contains(p) by {
        assert(ds_.stores[home_of(cfg, p.1)] == ds.stores[home_of(cfg, p.1)]);
    }
    assert forall|p: (int, int)| !hosted(cfg, p.1) implies !(#[trigger] g_.installed.contains(p)) && !g.installed.contains(p) by {}
    assert forall|p: (int, int)| hosted(cfg, p.1) && home_of(cfg, p.1) != i implies
        #[trigger] g_.rollback.contains(p) == g.rollback.contains(p) by {
        assert(ds_.stores[home_of(cfg, p.1)] == ds.stores[home_of(cfg, p.1)]);
    }
    assert forall|p: (int, int)| !hosted(cfg, p.1) implies !(#[trigger] g_.rollback.contains(p)) && !g.rollback.contains(p) by {}
    assert forall|r: Read| hosted(cfg, r.key) && home_of(cfg, r.key) != i implies
        #[trigger] g_.reads.contains(r) == g.reads.contains(r) by {
        assert(ds_.stores[home_of(cfg, r.key)] == ds.stores[home_of(cfg, r.key)]);
    }
    assert forall|r: Read| !hosted(cfg, r.key) implies !(#[trigger] g_.reads.contains(r)) && !g.reads.contains(r) by {}
    // [T4a]
    if s_.pess == ds.stores[i].pess {
        assert forall|k: int| #![auto] g_.pess.dom().contains(k) == g.pess.dom().contains(k)
            && (g_.pess.dom().contains(k) ==> g_.pess[k] == g.pess[k]) by {
            if hosted(cfg, k) { assert(ds_.stores[home_of(cfg, k)].pess == ds.stores[home_of(cfg, k)].pess); }
        }
        assert(g_.pess =~= g.pess);
    }
    if s_.cp == ds.stores[i].cp {
        assert forall|p: (int, int)| #![auto] g_.cp.dom().contains(p) == g.cp.dom().contains(p)
            && (g_.cp.dom().contains(p) ==> g_.cp[p] == g.cp[p]) by {
            if hosted(cfg, p.1) { assert(ds_.stores[home_of(cfg, p.1)].cp == ds.stores[home_of(cfg, p.1)].cp); }
        }
        assert(g_.cp =~= g.cp);
    }
}

/// The lift (roadmap §3.4): `local_cert` on node `i` with `ev_ok` on the composed state is the spec's
/// `step`, and the partition is kept. One lemma per supported action (`lemma_compose_<action>`).
pub proof fn lemma_compose_action(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    match label.action {
        Action::Begin { txn: t } => lemma_compose_begin(cfg, ds, i, label, s_),
        Action::Snapshot { ts } => lemma_compose_snapshot(cfg, ds, i, label, s_),
        Action::IssueCommit { txn: t, ts } => lemma_compose_issue_commit(cfg, ds, i, label, s_),
        Action::Prewrite { txn: t, key: k } => lemma_compose_prewrite(cfg, ds, i, label, s_),
        Action::CommitPrimary { txn: t } => lemma_compose_commit_primary(cfg, ds, i, label, s_),
        Action::ResolveCommit { txn: t, key: k } => lemma_compose_resolve_commit(cfg, ds, i, label, s_),
        Action::ObserveStatus { txn: t } => lemma_compose_observe_status(cfg, ds, i, label, s_),
        Action::ReadKey { read: r } => lemma_compose_read_key(cfg, ds, i, label, s_),
        Action::AbortPrimary { txn: t } => lemma_compose_abort_primary(cfg, ds, i, label, s_),
        Action::ResolveAbort { txn: t, key: k } => lemma_compose_resolve_abort(cfg, ds, i, label, s_),
        Action::PushMin { txn: t, lower } => lemma_compose_push_min(cfg, ds, i, label, s_),
        Action::Collapse { txn: t, key: k } => lemma_compose_collapse(cfg, ds, i, label, s_),
        Action::Cancel { txn: t } => lemma_compose_cancel(cfg, ds, i, label, s_),
        Action::PrewriteAsync { txn: t, key: k, min } => lemma_compose_prewrite_async(cfg, ds, i, label, s_),
        Action::FenceSecondary { txn: t, key: k } => lemma_compose_fence_secondary(cfg, ds, i, label, s_), // [T3b-3]
        Action::DecideAsync { txn: t, ts } => lemma_compose_decide_async(cfg, ds, i, label, s_), // [T3b-4]
        // [GC]
        Action::AdvanceSafePoint { sp } => lemma_compose_advance_safe_point(cfg, ds, i, label, s_),
        Action::GcVersion { txn: t, key: k } => lemma_compose_gc_version(cfg, ds, i, label, s_),
        Action::GcDelete { txn: t, key: k } => lemma_compose_gc_delete(cfg, ds, i, label, s_),
        Action::GcNeutral { txn: t, key: k } => lemma_compose_gc_neutral(cfg, ds, i, label, s_),
        Action::GcFence { txn: t, key: k } => lemma_compose_gc_fence(cfg, ds, i, label, s_),
        // [T4a]
        Action::AcquirePessimistic { txn: t, key: k, fut: f } => lemma_compose_acquire(cfg, ds, i, label, s_),
        Action::PrewritePessimistic { txn: t, key: k } => lemma_compose_prewrite_pess(cfg, ds, i, label, s_),
        Action::PrewritePessimisticAsync { txn: t, key: k, min } => lemma_compose_prewrite_pess_async(cfg, ds, i, label, s_),
        Action::PessimisticRollback { txn: t, key: k } => lemma_compose_pess_rollback(cfg, ds, i, label, s_),
        _ => { assert(false); },
    }
}

/// [T3b-3] The fence composes: the key's lock and records are its store's (`!owns`, `!installed` local), the
/// transaction begun is the evidence; the composed `fence` gains the pair, nothing else moves.
proof fn lemma_compose_fence_secondary(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is FenceSecondary,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::FenceSecondary { txn: t, key: k } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(!owns(g, t, k));
    assert(!g.installed.contains((t, k)));
    assert(t > g.safe_point); // [GC] the evidence
    assert(enabled(c, g, label.action));
    assert(s_.locks == s.locks && s_.lock_min == s.lock_min && s_.mins == s.mins && s_.installed == s.installed && s_.reads == s.reads
        && s_.commits == s.commits && s_.aborted == s.aborted && s_.pushed == s.pushed
        && s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.rollback == s.rollback
        && s_.fence == s.fence.insert((t, k)));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|q: (int, int)| #[trigger] s_.fence.contains(q) implies hosted(cfg, q.1) && home_of(cfg, q.1) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks == s.locks); }
        }
    }
    assert(g_.installed =~= g.installed) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].installed == s.installed); }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.fence =~= g.fence.insert((t, k))) by {
        assert forall|q: (int, int)| #![auto] g_.fence.contains(q) == g.fence.insert((t, k)).contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i {
                assert(ds_.stores[i].fence.contains(q) == s.fence.insert((t, k)).contains(q));
            }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_.mins =~= g.mins) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins)[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        let ph = primary_home(cfg, q.0);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].locks == ds.stores[ph].locks && ds_.stores[ph].commits == ds.stores[ph].commits
            && ds_.stores[ph].aborted == ds.stores[ph].aborted);
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [T3b-4] The async decision composes: at the primary, `pending` is its own fields and the evidence (begun, not
/// cancelled); the keys' locks and minima and the maximum are the evidence; the composed `commits` and the joined
/// `tickets` gain `t` (no TSO ticket of `t` stands: `wf`'s "a ticketed, undecided, unaborted transaction fell back"
/// against `all_mins`), `async_decided` gains `t`.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover] // [DS-M4] its own prover: the minima's equality became brittle when `ev_ok` changed
proof fn lemma_compose_decide_async(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is DecideAsync,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::DecideAsync { txn: t, ts } => {
    assert(i == primary_home(cfg, t) && i < cfg.n);
    assert(0 <= primary_home(cfg, t) < cfg.n);
    assert(s == ds.stores[i]);
    assert(!g.commits.dom().contains(t));
    assert(!g.aborted.contains(t));
    assert(g.lower.dom().contains(t));
    assert(pending(g, t));
    assert(enabled(c, g, label.action));
    assert(s_ == Proj { commits: s.commits.insert(t, ts), decided: s.decided.insert(t, ts), commit_auth: s.commit_auth.insert(t, ts), ..s });
    assert(store_ok(cfg, s_, i)) by {
        assert forall|u: int| #[trigger] s_.commits.dom().contains(u) implies tx_known(cfg, u) && primary_home(cfg, u) == i by {}
        assert forall|u: int| #[trigger] s_.commit_auth.dom().contains(u) implies tx_known(cfg, u) && primary_home(cfg, u) == i by {} // [step 2b]
        assert forall|u: int| #[trigger] s_.decided.dom().contains(u) implies tx_known(cfg, u) && primary_home(cfg, u) == i
            && s_.commits.dom().contains(u) && s_.commits[u] == s_.decided[u] by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks == s.locks); }
        }
    }
    assert(g_.installed =~= g.installed) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].installed == s.installed); }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.fence =~= g.fence) by {
        assert forall|q: (int, int)| #![auto] g_.fence.contains(q) == g.fence.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].fence == s.fence); }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    assert(g_.mins =~= g.mins) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins)[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    lemma_global_chars(cfg, ds_);
    assert(g_.commits =~= g.commits.insert(t, ts)) by {
        assert forall|u: int| #![auto] g_.commits.dom().contains(u) == g.commits.insert(t, ts).dom().contains(u)
            && (g_.commits.dom().contains(u) ==> g_.commits[u] == g.commits.insert(t, ts)[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].commits == s.commits.insert(t, ts)); }
        }
    }
    assert(gdecided(cfg, ds_) =~= gdecided(cfg, ds).insert(t, ts)) by {
        assert forall|u: int| #![auto] gdecided(cfg, ds_).dom().contains(u) == gdecided(cfg, ds).insert(t, ts).dom().contains(u)
            && (gdecided(cfg, ds_).dom().contains(u) ==> gdecided(cfg, ds_)[u] == gdecided(cfg, ds).insert(t, ts)[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].decided == s.decided.insert(t, ts)); }
        }
    }
    assert(g_.tickets =~= g.tickets.insert(t, ts));
    assert(g_.async_decided =~= g.async_decided.insert(t));
    assert(g_.aborted =~= g.aborted) by {
        assert forall|u: int| #![auto] g_.aborted.contains(u) == g.aborted.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].aborted == s.aborted); }
        }
    }
    // [T3b-4 step 2b] the authority gains the decision (the primary's own entry)
    assert(g_.commit_auth =~= g.commit_auth.insert(t, ts)) by {
        assert forall|u: int| #![auto] g_.commit_auth.dom().contains(u) || g.commit_auth.insert(t, ts).dom().contains(u) implies
            g_.commit_auth.dom().contains(u) == g.commit_auth.insert(t, ts).dom().contains(u)
            && (g_.commit_auth.dom().contains(u) ==> g_.commit_auth[u] == g.commit_auth.insert(t, ts)[u]) by {
            if u != t && 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i {
                assert(ds_.stores[i].commit_auth.dom().contains(u) == s.commit_auth.dom().contains(u));
            }
        }
    }
    assert(g_.abort_auth =~= g.abort_auth) by {
        assert forall|u: int| #![auto] g_.abort_auth.contains(u) == g.abort_auth.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].abort_auth == s.abort_auth); }
        }
    }
    assert(gpushed(cfg, ds_) =~= gpushed(cfg, ds)) by {
        assert forall|u: int| #[trigger] gpushed(cfg, ds_).dom().contains(u) == gpushed(cfg, ds).dom().contains(u)
            && (gpushed(cfg, ds).dom().contains(u) ==> gpushed(cfg, ds_)[u] == gpushed(cfg, ds)[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i {
                assert(ds_.stores[i].pushed == s.pushed);
                assert(gpushed(cfg, ds_).dom().contains(u) == ds_.stores[i].pushed.dom().contains(u));
                assert(gpushed(cfg, ds).dom().contains(u) == ds.stores[i].pushed.dom().contains(u));
            }
        }
    }
    assert(g_.lower =~= g.lower) by {
        assert forall|u: int| #![auto] g_.lower.dom().contains(u) implies g_.lower[u] == g.lower[u] by {
            assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        }
    }
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        let ph = primary_home(cfg, q.0);
        if ph == i { assert(q.0 != t); assert(ds_.stores[i].commits == s.commits.insert(t, ts)); }
        else { assert(ds_.stores[ph].commits == ds.stores[ph].commits); }
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].locks == ds.stores[ph].locks && ds_.stores[ph].aborted == ds.stores[ph].aborted);
        if ds.stores[ph].commits.dom().contains(u) { assert(ds_.stores[ph].commits.dom().contains(u)); }
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert forall|u: int| #[trigger] ds_.env.tickets.dom().contains(u) implies !gdecided(cfg, ds_).dom().contains(u) by {
        if u == t {
            assert(g.tickets.dom().contains(t));
            assert(!g.async_decided.contains(t));
            assert(!all_mins(c, g, t));
            assert(false);
        }
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

proof fn lemma_compose_begin(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is Begin,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::Begin { txn: t } => {
    // the environment node: `t > clock`; `t` is not begun (wf: every begun transaction is at or
    // below the clock), so no store has pushed it and the derived `lower` gains exactly `t`
    assert(i == cfg.n);
    assert(ds_.stores == ds.stores);
    assert(enabled(c, g, label.action));
    assert(!ds.env.initial_floor.dom().contains(t)) by {
        if ds.env.initial_floor.dom().contains(t) { assert(g.lower.dom().contains(t)); }
    }
    lemma_store_fields_same(cfg, ds, ds_);
    lemma_global_chars(cfg, ds_);
    assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
        && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
        if hosted(cfg, k2) { assert(ds_.stores[home_of(cfg, k2)] == ds.stores[home_of(cfg, k2)]); }
    }
    assert(g_.locks =~= g.locks);
    assert(g_.lower =~= g.lower.insert(t, c[t].initial_floor)) by {
        assert forall|u: int| #![auto] g_.lower.dom().contains(u) implies g_.lower[u] == g.lower.insert(t, c[t].initial_floor)[u] by {
            let pushed = gpushed(cfg, ds_);
            if u == t {
                assert(!pushed.dom().contains(t)) by {
                    if pushed.dom().contains(t) {
                        assert(ds.stores[primary_home(cfg, t)].pushed.dom().contains(t));
                    }
                }
            }
        }
    }
    assert(g_ == apply(c, g, label.action));
    // the lock minima: `lower_of` is unchanged for every locked transaction (`t` holds no lock)
    assert forall|j: int, k: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k) implies lock_min_ok(cfg, ds_, j, k) by {
        let u = ds.stores[j].locks[k];
        assert(lock_min_ok(cfg, ds, j, k));
        assert(u != t);
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

proof fn lemma_compose_snapshot(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is Snapshot,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::Snapshot { ts } => {
    assert(i == cfg.n);
    assert(ds_.stores == ds.stores);
    assert(s == ds.env);
    assert(g.safe_point == s.safe_point); // [GC]
    assert(enabled(c, g, label.action));
    lemma_store_fields_same(cfg, ds, ds_);
    lemma_global_chars(cfg, ds_);
    assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
        && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
        if hosted(cfg, k2) { assert(ds_.stores[home_of(cfg, k2)] == ds.stores[home_of(cfg, k2)]); }
    }
    assert(g_.locks =~= g.locks);
    assert(g_.lower =~= g.lower);
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, k: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k) implies lock_min_ok(cfg, ds_, j, k) by {
        assert(lock_min_ok(cfg, ds, j, k));
        assert(lower_of(cfg, ds_, ds.stores[j].locks[k]) == lower_of(cfg, ds, ds.stores[j].locks[k]));
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

proof fn lemma_compose_issue_commit(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is IssueCommit,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::IssueCommit { txn: t, ts } => {
    // the environment node: the clock and the cancellations are its own, the rest is checked
    // evidence; the ticket map gains `t`
    assert(i == cfg.n);
    assert(ds_.stores == ds.stores);
    assert(s == ds.env);
    assert(g.safe_point == s.safe_point); // [GC]
    // [T4a] every key prewritten, the ticket above the conflict points: the claim for a pessimistic transaction; an
    // optimistic one holds no pessimistic lock and has no conflict point (`store_ok`), and the ticket is above the
    // clock, which is at or above its start
    assert forall|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k) implies !g.pess.dom().contains(k) && ts > cpt(g, t, k) by {
        if !cfg.pessimistic.contains(t) {
            assert(owns(g, t, k));
            if g.pess.dom().contains(k) { assert(cfg.pessimistic.contains(g.locks[k])); }
            assert(!g.cp.dom().contains((t, k)));
            assert(g.lower.dom().contains(t));
            assert(t <= g.clock);
        }
    }
    assert(enabled(c, g, label.action));
    lemma_store_fields_same(cfg, ds, ds_);
    lemma_global_chars(cfg, ds_);
    assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
        && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
        if hosted(cfg, k2) { assert(ds_.stores[home_of(cfg, k2)] == ds.stores[home_of(cfg, k2)]); }
    }
    assert(g_.locks =~= g.locks);
    assert(g_.lower =~= g.lower);
    // [T3b-4] no decision of `t` (pending): the joined tickets gain `t` as the environment's do
    assert(!gdecided(cfg, ds).dom().contains(t)) by {
        if gdecided(cfg, ds).dom().contains(t) { assert(ds.stores[primary_home(cfg, t)].commits.dom().contains(t)); assert(g.commits.dom().contains(t)); }
    }
    assert(g_.tickets =~= g.tickets.insert(t, ts));
    assert(g_.async_decided =~= g.async_decided);
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, k: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k) implies lock_min_ok(cfg, ds_, j, k) by {
        assert(lock_min_ok(cfg, ds, j, k));
        assert(lower_of(cfg, ds_, ds.stores[j].locks[k]) == lower_of(cfg, ds, ds.stores[j].locks[k]));
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [T3b] The async prewrite composes: `Prewrite`'s argument, plus the minimum's clauses — the reads at a hosted
/// key are its store's, so the local fence is the spec's; the fallback is the evidence; the recorded minimum joins
/// the composed `mins`; on the primary, `pushed` raised to the minimum is the spec's `lower[t] := raise(lower, min)`
/// (`t` unpushed, so `lower[t]` was the initial floor, which the minimum is at least).
#[verifier::rlimit(40)]
proof fn lemma_compose_prewrite_async(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is PrewriteAsync,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::PrewriteAsync { txn: t, key: k, min } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(!g.locks.dom().contains(k));
    assert(!g.installed.contains((t, k)));
    assert(!g.rollback.contains((t, k)) || ((g.aborted.contains(t) || g.cancelled.contains(t) || crate::protocol::TiKV::model::fenced(c, g, t)) && k != c[t].primary));
    assert forall|u: int| #![auto] g.installed.contains((u, k)) implies g.commits[u] <= t by {
        assert(s.installed.dom().contains((u, k)));
        assert(s.installed[(u, k)] <= t);
        assert(ds.stores[primary_home(cfg, u)].commits[u] == s.installed[(u, k)]);
        assert(g.commits.dom().contains(u));
    }
    assert(!g.fence.contains((t, k)));
    assert(t > g.safe_point); // [GC] the evidence
    assert(prewrite_ok(c, g, t, k));
    // the fence: the reads at `k` are this store's
    if c[t].data_keys.contains(k) && !ev.fallen_back {
        assert forall|r: Read| #[trigger] g.reads.contains(r) && r.key == k implies min > r.ts by {
            assert(s.reads.contains(r));
        }
    }
    assert(enabled(c, g, label.action));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i by {}
        assert forall|k2: int| #[trigger] s_.mins.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i && s_.locks.dom().contains(k2) by {}
        assert forall|u: int| #[trigger] s_.pushed.dom().contains(u) implies tx_known(cfg, u) && primary_home(cfg, u) == i by {
            if u == t && k == c[t].primary { assert(primary_home(cfg, t) == home_of(cfg, c[t].primary)); }
        }
    }
    lemma_update_chars(cfg, ds, i, s_);
    lemma_cp_at(cfg, ds, i, s_, t, k, 0); // [T4a] an async prewrite lock carries no conflict point
    assert(s_.cp == s.cp.remove((t, k)) && s_.pess == s.pess);
    assert(g_.cp == g.cp.remove((t, k)));
    // the hints the solver needs to connect the frame to the update (without them the field blocks below fail)
    assert(global_chars(cfg, ds_));
    assert(ds_.stores[i] == s_);
    assert(s_.commits == s.commits && s_.commit_auth == s.commit_auth && s_.aborted == s.aborted && s_.abort_auth == s.abort_auth);
    assert(s_.installed == s.installed && s_.rollback == s.rollback && s_.reads == s.reads);
    assert(s_.locks == s.locks.insert(k, t) && s_.mins == s.mins.insert(k, min));
    assert(g_.locks =~= g.locks.insert(k, t)) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) || g.locks.insert(k, t).dom().contains(k2) implies
            g_.locks.dom().contains(k2) == g.locks.insert(k, t).dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks.insert(k, t)[k2]) by {
            if k2 != k && hosted(cfg, k2) && home_of(cfg, k2) == i {
                assert(ds_.stores[i].locks.dom().contains(k2) == s.locks.dom().contains(k2));
            }
        }
    }
    assert(g_.mins =~= g.mins.insert(k, min)) by {
        assert forall|k2: int| #![auto] g_.mins.dom().contains(k2) || g.mins.insert(k, min).dom().contains(k2) implies
            g_.mins.dom().contains(k2) == g.mins.insert(k, min).dom().contains(k2)
            && (g_.mins.dom().contains(k2) ==> g_.mins[k2] == g.mins.insert(k, min)[k2]) by {
            if k2 != k && hosted(cfg, k2) && home_of(cfg, k2) == i {
                assert(ds_.stores[i].mins.dom().contains(k2) == s.mins.dom().contains(k2));
            }
        }
    }
    assert(g_.installed =~= g.installed) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].installed == s.installed); }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    assert(g_.commits =~= g.commits) by {
        assert forall|u: int| #![auto] g_.commits.dom().contains(u) == g.commits.dom().contains(u)
            && (g_.commits.dom().contains(u) ==> g_.commits[u] == g.commits[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].commits == s.commits); }
        }
    }
    assert(g_.aborted =~= g.aborted) by {
        assert forall|u: int| #![auto] g_.aborted.contains(u) == g.aborted.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].aborted == s.aborted); }
        }
    }
    assert(g_.commit_auth =~= g.commit_auth) by {
        assert forall|u: int| #![auto] g_.commit_auth.dom().contains(u) == g.commit_auth.dom().contains(u)
            && (g_.commit_auth.dom().contains(u) ==> g_.commit_auth[u] == g.commit_auth[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].commit_auth == s.commit_auth); }
        }
    }
    assert(g_.abort_auth =~= g.abort_auth) by {
        assert forall|u: int| #![auto] g_.abort_auth.contains(u) == g.abort_auth.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].abort_auth == s.abort_auth); }
        }
    }
    // the floor: `t`'s own, raised on the primary; every other transaction's as it was
    assert(g.lower.dom().contains(t));
    assert(ds.env.initial_floor.dom().contains(t));
    assert(ds.env.initial_floor[t] == c[t].initial_floor);
    assert(g.lower[t] == lower_of(cfg, ds, t));
    assert forall|u: int| #![auto] g.lower.dom().contains(u) && u != t implies g_.lower.dom().contains(u) && g_.lower[u] == g.lower[u] by {
        assert(g_.lower[u] == lower_of(cfg, ds_, u));
        assert(gpushed(cfg, ds_).dom().contains(u) == gpushed(cfg, ds).dom().contains(u)) by {
            if 0 <= primary_home(cfg, u) < cfg.n {
                if primary_home(cfg, u) == i { assert(s_.pushed.dom().contains(u) == s.pushed.dom().contains(u)); }
                else { assert(ds_.stores[primary_home(cfg, u)] == ds.stores[primary_home(cfg, u)]); }
            }
        }
        if gpushed(cfg, ds).dom().contains(u) {
            assert(gpushed(cfg, ds_)[u] == ds_.stores[primary_home(cfg, u)].pushed[u]);
            assert(gpushed(cfg, ds)[u] == ds.stores[primary_home(cfg, u)].pushed[u]);
            if primary_home(cfg, u) == i { assert(s_.pushed[u] == s.pushed[u]); }
        }
    }
    if k == c[t].primary {
        // `t` is not pushed: a pushed transaction holds its primary lock (not: `k` is free), is committed (not:
        // then `(t, k)` is installed) or is aborted (not: excluded by the local guard)
        assert(primary_home(cfg, t) == i);
        assert(!gpushed(cfg, ds).dom().contains(t)) by {
            if gpushed(cfg, ds).dom().contains(t) {
                let ph = primary_home(cfg, t);
                assert(ds.stores[ph].pushed.dom().contains(t));
                if ds.stores[ph].commits.dom().contains(t) {
                    assert(g.commits.dom().contains(t));
                    assert(g.installed.contains((t, c[t].primary)) || owns(g, t, c[t].primary));
                } else if ds.stores[ph].aborted.contains(t) {
                    assert(s.aborted.contains(t));
                }
            }
        }
        assert(!s.pushed.dom().contains(t));
        assert(lower_of(cfg, ds, t) == c[t].initial_floor);
        assert(s_.pushed == s.pushed.insert(t, min));
        assert(ds_.stores[primary_home(cfg, t)] == s_);
        assert(ds_.stores[primary_home(cfg, t)].pushed.dom().contains(t));
        assert(ds_.stores[primary_home(cfg, t)].pushed[t] == min);
        assert(gpushed(cfg, ds_).dom().contains(t));
        assert(gpushed(cfg, ds_)[t] == min);
        assert(lower_of(cfg, ds_, t) == raise(c[t].initial_floor, min));
        assert(g_.lower.dom().contains(t) && g_.lower[t] == raise(g.lower[t], min));
        assert(g_.lower =~= g.lower.insert(t, raise(g.lower[t], min)));
    } else {
        assert(s_.pushed == s.pushed);
        assert(gpushed(cfg, ds_).dom().contains(t) == gpushed(cfg, ds).dom().contains(t));
        if gpushed(cfg, ds).dom().contains(t) { assert(gpushed(cfg, ds_)[t] == gpushed(cfg, ds)[t]); }
        assert(g_.lower[t] == g.lower[t]);
        assert(g_.lower =~= g.lower);
    }
    assert(g_ == apply(c, g, label.action));
    // the partition
    assert forall|j: int, p: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(p) implies
        tx_known(cfg, p.0) && 0 <= primary_home(cfg, p.0) < cfg.n
            && ds_.stores[primary_home(cfg, p.0)].commits.dom().contains(p.0)
            && ds_.stores[primary_home(cfg, p.0)].commits[p.0] == ds_.stores[j].installed[p] by {
        assert(ds_.stores[j].installed == ds.stores[j].installed);
        assert(ds_.stores[primary_home(cfg, p.0)].commits == ds.stores[primary_home(cfg, p.0)].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        let ph = primary_home(cfg, u);
        if j == i && u == t && k == c[t].primary {
            assert(ph == i);
            assert(s_.locks.dom().contains(k) && s_.locks[k] == t);
        } else {
            assert(ds.stores[j].pushed.dom().contains(u));
            assert(ds_.stores[ph].commits == ds.stores[ph].commits && ds_.stores[ph].aborted == ds.stores[ph].aborted);
            if ds.stores[ph].locks.dom().contains(c[u].primary) && ds.stores[ph].locks[c[u].primary] == u {
                if ph == i {
                    assert(c[u].primary != k);
                    assert(s_.locks.dom().contains(c[u].primary) && s_.locks[c[u].primary] == u);
                }
            }
        }
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        if j == i && k2 == k {
            assert(ds_.stores[j].lock_min[k2] == min);
            assert(ds_.stores[j].mins.dom().contains(k) && ds_.stores[j].mins[k] == min);
            if k == c[t].primary { assert(lower_of(cfg, ds_, t) == raise(c[t].initial_floor, min)); assert(min >= c[t].initial_floor); }
        } else {
            assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
            assert(lock_min_ok(cfg, ds, j, k2));
            let u = ds.stores[j].locks[k2];
            assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
            assert(ds_.stores[j].mins.dom().contains(k2) == ds.stores[j].mins.dom().contains(k2));
            if ds.stores[j].mins.dom().contains(k2) { assert(ds_.stores[j].mins[k2] == ds.stores[j].mins[k2]); }
            // `u`'s floor: unchanged, or (`u == t`, `k` the primary) raised — the primary clause then needs the old lock
            // `k2` of `t`... `t` holds no lock before its primary's prewrite other than secondaries, whose minima are theirs
            if u == t && k == c[t].primary {
                assert(k2 != c[t].primary);
                assert(lower_of(cfg, ds_, t) >= lower_of(cfg, ds, t));
            } else {
                assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
            }
        }
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

proof fn lemma_compose_prewrite(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is Prewrite,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::Prewrite { txn: t, key: k } => {
    // a store: the lock, the installed versions and the rollback of `k` are its own; `lower[t]`'s
    // existence and the decision against `t` are the request's evidence; the commit of every
    // installed version is the timestamp the record carries (the partition's cross-node fact)
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(!g.locks.dom().contains(k));
    assert(!g.installed.contains((t, k)));
    assert(!g.rollback.contains((t, k)) || ((g.aborted.contains(t) || g.cancelled.contains(t) || crate::protocol::TiKV::model::fenced(c, g, t)) && k != c[t].primary));
    assert(!g.fence.contains((t, k))); // [T3b-3] local: the key's fences are this store's
    assert forall|u: int| #![auto] g.installed.contains((u, k)) implies g.commits[u] <= t by {
        assert(s.installed.dom().contains((u, k)));
        assert(s.installed[(u, k)] <= t);
        assert(ds.stores[primary_home(cfg, u)].commits[u] == s.installed[(u, k)]);
        assert(g.commits.dom().contains(u));
    }
    assert(t > g.safe_point); // [GC] the evidence
    assert(enabled(c, g, label.action));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    lemma_cp_at(cfg, ds, i, s_, t, k, 0); // [T4a] a prewrite lock carries no conflict point
    assert(s_.cp == s.cp.remove((t, k)) && s_.pess == s.pess);
    assert(g_.cp == g.cp.remove((t, k)));
    assert(g_.locks =~= g.locks.insert(k, t)) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) || g.locks.insert(k, t).dom().contains(k2) implies
            g_.locks.dom().contains(k2) == g.locks.insert(k, t).dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks.insert(k, t)[k2]) by {
            if k2 != k && hosted(cfg, k2) && home_of(cfg, k2) == i {
                assert(ds_.stores[i].locks.dom().contains(k2) == s.locks.dom().contains(k2));
            }
        }
    }
    lemma_store_fields_same(cfg, ds, ds_);
    assert(g_.lower =~= g.lower);
    assert(g_ == apply(c, g, label.action));
    // the partition: the new lock's minimum is `c[t].initial_floor`, which is `lower[t]`: `t` has not
    // been pushed (a pushed transaction holds its primary lock or is decided, and `t` is neither:
    // its primary is unlocked if `k` is the primary, and it is not committed or aborted ... when
    // `k` is the primary; when `k` is a secondary, `initial_floor <= lower` suffices)
    assert forall|j: int, p: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(p) implies
        tx_known(cfg, p.0) && 0 <= primary_home(cfg, p.0) < cfg.n
            && ds_.stores[primary_home(cfg, p.0)].commits.dom().contains(p.0)
            && ds_.stores[primary_home(cfg, p.0)].commits[p.0] == ds_.stores[j].installed[p] by {
        assert(ds_.stores[j].installed == ds.stores[j].installed);
        assert(ds_.stores[primary_home(cfg, p.0)].commits == ds.stores[primary_home(cfg, p.0)].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits && ds_.stores[ph].aborted == ds.stores[ph].aborted);
        if ds.stores[ph].locks.dom().contains(c[u].primary) && ds.stores[ph].locks[c[u].primary] == u {
            if ph == i {
                assert(c[u].primary != k);
                assert(s_.locks.dom().contains(c[u].primary) && s_.locks[c[u].primary] == u);
            }
        }
    }
    assert(g.lower.dom().contains(t));
    assert(ds.env.initial_floor.dom().contains(t));
    assert(ds.env.initial_floor[t] == c[t].initial_floor);
    assert(g.lower[t] == lower_of(cfg, ds, t));
    assert(g.lower[t] >= c[t].initial_floor);
    assert(lower_of(cfg, ds_, t) == lower_of(cfg, ds, t));
    if k == c[t].primary {
        // `t` is not pushed: a pushed transaction holds its primary lock (not: `k` is free), is
        // committed (not: then `(t, k)` is installed) or is aborted (not: then `(t, k)` is a rollback)
        assert(!gpushed(cfg, ds).dom().contains(t)) by {
            if gpushed(cfg, ds).dom().contains(t) {
                let ph = primary_home(cfg, t);
                assert(ds.stores[ph].pushed.dom().contains(t));
                assert(ph == i);
                if ds.stores[ph].commits.dom().contains(t) {
                    assert(g.commits.dom().contains(t));
                    // [T3b-4] committed: the primary's record installed or still locked by `t` (`commit_ready`); neither here
                    assert(g.installed.contains((t, c[t].primary)) || owns(g, t, c[t].primary));
                    assert(!g.locks.dom().contains(k));
                    assert(!g.installed.contains((t, k)));
                } else if ds.stores[ph].aborted.contains(t) {
                    // [T1c] excluded by the local guard: on the primary, `t` is not aborted
                    assert(s.aborted.contains(t));
                }
            }
        }
        assert(lower_of(cfg, ds, t) == c[t].initial_floor);
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        if j == i && k2 == k {
            assert(ds_.stores[j].lock_min[k2] == c[t].initial_floor);
        } else {
            assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
            assert(lock_min_ok(cfg, ds, j, k2));
            let u = ds.stores[j].locks[k2];
            assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
            assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
        }
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

proof fn lemma_compose_commit_primary(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is CommitPrimary,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::CommitPrimary { txn: t } => {
    // the primary's store: pending, the lock and the lock's minimum are its own; the ticket is
    // evidence; `tickets[t] >= lower[t]` is the lock minimum's check through `lock_min_ok`
    let p = c[t].primary;
    let ts = ev.ticket.unwrap();
    assert(i == primary_home(cfg, t) && i < cfg.n);
    assert(s == ds.stores[i]);
    assert(c[t].keys.contains(p));
    assert(hosted(cfg, p) && home_of(cfg, p) == i);
    assert(g.lower.dom().contains(t));
    assert(!g.commits.dom().contains(t) && !g.aborted.contains(t));
    assert(ds.stores[home_of(cfg, p)].locks.dom().contains(p) && ds.stores[home_of(cfg, p)].locks[p] == t);
    assert(g.locks.dom().contains(p));
    assert(owns(g, t, p));
    assert(g.tickets.dom().contains(t) && g.tickets[t] == ts);
    assert(lock_min_ok(cfg, ds, i, p));
    assert(g.lower[t] == lower_of(cfg, ds, t));
    assert(ts >= g.lower[t]);
    assert(enabled(c, g, label.action));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i by {}
        assert forall|q: (int, int)| #[trigger] s_.installed.dom().contains(q) implies hosted(cfg, q.1) && home_of(cfg, q.1) == i by {}
        assert forall|u: int| #[trigger] s_.commits.dom().contains(u) implies tx_known(cfg, u) && primary_home(cfg, u) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks.remove(p)) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) || g.locks.remove(p).dom().contains(k2) implies
            g_.locks.dom().contains(k2) == g.locks.remove(p).dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks.remove(p)[k2]) by {
            if k2 != p && hosted(cfg, k2) && home_of(cfg, k2) == i {
                assert(ds_.stores[i].locks.dom().contains(k2) == s.locks.dom().contains(k2));
            }
        }
    }
    assert(g_.installed =~= g.installed.insert((t, p))) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.insert((t, p)).contains(q) by {
            if q != (t, p) && hosted(cfg, q.1) && home_of(cfg, q.1) == i {
                assert(ds_.stores[i].installed.dom().contains(q) == s.installed.dom().contains(q));
            }
        }
    }
    assert(g_.commits =~= g.commits.insert(t, ts)) by {
        assert forall|u: int| #![auto] g_.commits.dom().contains(u) || g.commits.insert(t, ts).dom().contains(u) implies
            g_.commits.dom().contains(u) == g.commits.insert(t, ts).dom().contains(u)
            && (g_.commits.dom().contains(u) ==> g_.commits[u] == g.commits.insert(t, ts)[u]) by {
            if u != t && 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i {
                assert(ds_.stores[i].commits.dom().contains(u) == s.commits.dom().contains(u));
            }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    assert(g_.aborted =~= g.aborted) by {
        assert forall|u: int| #![auto] g_.aborted.contains(u) == g.aborted.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].aborted == s.aborted); }
        }
    }
    assert(g_.commit_auth =~= g.commit_auth) by {
        assert forall|u: int| #![auto] g_.commit_auth.dom().contains(u) == g.commit_auth.dom().contains(u)
            && (g_.commit_auth.dom().contains(u) ==> g_.commit_auth[u] == g.commit_auth[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].commit_auth == s.commit_auth); }
        }
    }
    assert(g_.abort_auth =~= g.abort_auth) by {
        assert forall|u: int| #![auto] g_.abort_auth.contains(u) == g.abort_auth.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].abort_auth == s.abort_auth); }
        }
    }
    assert(gpushed(cfg, ds_) =~= gpushed(cfg, ds)) by {
        assert forall|u: int| #![auto] gpushed(cfg, ds_).dom().contains(u) == gpushed(cfg, ds).dom().contains(u)
            && (gpushed(cfg, ds_).dom().contains(u) ==> gpushed(cfg, ds_)[u] == gpushed(cfg, ds)[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].pushed == s.pushed); }
        }
    }
    assert(g_.lower =~= g.lower);
    // [T4a] the primary's lock is not a pessimistic one (`pess_wf`: `t` ticketed and unaborted)
    assert(!g.pess.dom().contains(c[t].primary));
    assert(!s.pess.dom().contains(c[t].primary));
    assert(s_.pess =~= s.pess);
    assert(g_.mins =~= g.mins.remove(c[t].primary)) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins.remove(c[t].primary)).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins.remove(c[t].primary)).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins.remove(c[t].primary))[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    assert(g_ == apply(c, g, label.action));
    // the partition: the new record `(t, p) -> ts` is `t`'s commit; the pushed-transaction fact for
    // `t` moves from "primary locked" to "committed"; the lock minima of the other keys are unchanged
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        if j == i && q == (t, p) {
        } else {
            assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
            let ph = primary_home(cfg, q.0);
            if ph == i {
                assert(q.0 != t);
                assert(s_.commits.dom().contains(q.0) && s_.commits[q.0] == s.commits[q.0]);
            }
        }
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        if ph == i {
            if u == t {
                assert(s_.commits.dom().contains(t));
            } else {
                assert(c[u].primary != p || !(ds.stores[ph].locks.dom().contains(c[u].primary) && ds.stores[ph].locks[c[u].primary] == u));
                if ds.stores[ph].locks.dom().contains(c[u].primary) && ds.stores[ph].locks[c[u].primary] == u {
                    assert(s_.locks.dom().contains(c[u].primary) && s_.locks[c[u].primary] == u);
                }
            }
        }
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

proof fn lemma_compose_resolve_commit(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is ResolveCommit,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::ResolveCommit { txn: t, key: k } => {
    // a store: the lock is its own; the primary's reply (`commit_auth[t] == c`) is the evidence,
    // and `authority_sound` makes it `commits[t]`, so the new record carries `t`'s commit
    let cts = ev.commit.unwrap();
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(g.commit_auth.dom().contains(t) && g.commit_auth[t] == cts);
    assert(ds.stores[home_of(cfg, k)].locks.dom().contains(k) && ds.stores[home_of(cfg, k)].locks[k] == t);
    assert(g.locks.dom().contains(k));
    assert(owns(g, t, k));
    assert(enabled(c, g, label.action));
    assert(g.commits.dom().contains(t) && g.commits[t] == cts);
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i by {}
        assert forall|q: (int, int)| #[trigger] s_.installed.dom().contains(q) implies hosted(cfg, q.1) && home_of(cfg, q.1) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks.remove(k)) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) || g.locks.remove(k).dom().contains(k2) implies
            g_.locks.dom().contains(k2) == g.locks.remove(k).dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks.remove(k)[k2]) by {
            if k2 != k && hosted(cfg, k2) && home_of(cfg, k2) == i {
                assert(ds_.stores[i].locks.dom().contains(k2) == s.locks.dom().contains(k2));
            }
        }
    }
    assert(g_.installed =~= g.installed.insert((t, k))) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.insert((t, k)).contains(q) by {
            if q != (t, k) && hosted(cfg, q.1) && home_of(cfg, q.1) == i {
                assert(ds_.stores[i].installed.dom().contains(q) == s.installed.dom().contains(q));
            }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_.mins =~= g.mins.remove(k)) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins.remove(k)).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins.remove(k)).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins.remove(k))[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    // [T4a] the lock is not a pessimistic one (`pess_wf`: `t` committed)
    assert(!g.pess.dom().contains(k));
    assert(!s.pess.dom().contains(k));
    assert(s_.pess =~= s.pess);
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        let ph = primary_home(cfg, q.0);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
        if j == i && q == (t, k) {
            assert(g.commits[t] == ds.stores[ph].commits[t]);
        } else {
            assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        }
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits && ds_.stores[ph].aborted == ds.stores[ph].aborted);
        if ph == i && ds.stores[ph].locks.dom().contains(c[u].primary) && ds.stores[ph].locks[c[u].primary] == u {
            // `k` is `t`'s lock; `u`'s primary lock is `u`'s: a different key unless `u == t`, and `t`
            // is committed (so `(t, primary)` is installed and the primary is not locked by `t`)
            if c[u].primary == k {
                assert(u == t);
                // [T3b-4] `t` is committed (its primary's record installed, or — decided — its primary still locked):
                // the primary store's `commits` has it either way
                assert(g.commits.dom().contains(t));
                assert(ds.stores[ph].commits.dom().contains(t));
            } else {
                assert(s_.locks.dom().contains(c[u].primary) && s_.locks[c[u].primary] == u);
            }
        }
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

proof fn lemma_compose_observe_status(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is ObserveStatus,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::ObserveStatus { txn: t } => {
    // the primary's store: the status it replies with is its own
    assert(i == primary_home(cfg, t) && i < cfg.n);
    assert(0 <= primary_home(cfg, t) < cfg.n);
    assert(s == ds.stores[i]);
    assert(g.lower.dom().contains(t));
    assert(enabled(c, g, label.action));
    // the action touches only the authority fields
    if s.commits.dom().contains(t) {
        assert(s_ == Proj { commit_auth: s.commit_auth.insert(t, s.commits[t]), ..s });
    } else if s.aborted.contains(t) {
        assert(s_ == Proj { abort_auth: s.abort_auth.insert(t), ..s });
    } else {
        assert(s_ == s);
    }
    assert(s_.commits == s.commits && s_.aborted == s.aborted && s_.pushed == s.pushed && s_.locks == s.locks
        && s_.lock_min == s.lock_min && s_.installed == s.installed && s_.rollback == s.rollback && s_.reads == s.reads);
    assert(store_ok(cfg, s_, i)) by {
        assert forall|u: int| #[trigger] s_.commit_auth.dom().contains(u) implies tx_known(cfg, u) && primary_home(cfg, u) == i by {}
        assert forall|u: int| #[trigger] s_.abort_auth.contains(u) implies tx_known(cfg, u) && primary_home(cfg, u) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(ds_.stores[i] == s_);
    assert(stores_ok(cfg, ds_));
    assert(global_chars(cfg, ds_));
    assert(global_chars(cfg, ds));
    assert(ds.stores.len() == cfg.n && 0 <= i < cfg.n);
    assert(g_.locks =~= g.locks) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks == s.locks); }
        }
    }
    lemma_store_fields_same_key(cfg, ds, ds_, i);
    assert(g_.commits =~= g.commits) by {
        assert forall|u: int| #![auto] g_.commits.dom().contains(u) == g.commits.dom().contains(u)
            && (g_.commits.dom().contains(u) ==> g_.commits[u] == g.commits[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i {
                assert(ds_.stores[i].commits == s.commits);
                assert(g_.commits.dom().contains(u) == ds_.stores[i].commits.dom().contains(u));
                assert(g.commits.dom().contains(u) == ds.stores[i].commits.dom().contains(u));
                assert(ds.stores[i].commits == s.commits);
            }
        }
    }
    assert(g_.aborted =~= g.aborted) by {
        assert forall|u: int| #![auto] g_.aborted.contains(u) == g.aborted.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].aborted == s.aborted); }
        }
    }
    assert(gpushed(cfg, ds_) =~= gpushed(cfg, ds)) by {
        assert forall|u: int| #![auto] gpushed(cfg, ds_).dom().contains(u) == gpushed(cfg, ds).dom().contains(u)
            && (gpushed(cfg, ds_).dom().contains(u) ==> gpushed(cfg, ds_)[u] == gpushed(cfg, ds)[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].pushed == s.pushed); }
        }
    }
    assert(g_.lower =~= g.lower);
    if s.commits.dom().contains(t) {
        assert(ds.stores[primary_home(cfg, t)].commits.dom().contains(t));
        assert(g.commits.dom().contains(t));
        assert(g.commits[t] == ds.stores[primary_home(cfg, t)].commits[t]);
        assert(ds.stores[primary_home(cfg, t)] == s);
        assert(g.commits[t] == s.commits[t]);
        assert(g_.commit_auth =~= g.commit_auth.insert(t, g.commits[t])) by {
            assert forall|u: int| #![auto] g_.commit_auth.dom().contains(u) || g.commit_auth.insert(t, g.commits[t]).dom().contains(u) implies
                g_.commit_auth.dom().contains(u) == g.commit_auth.insert(t, g.commits[t]).dom().contains(u)
                && (g_.commit_auth.dom().contains(u) ==> g_.commit_auth[u] == g.commit_auth.insert(t, g.commits[t])[u]) by {
                if u != t && 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i {
                    assert(ds_.stores[i].commit_auth.dom().contains(u) == s.commit_auth.dom().contains(u));
                }
            }
        }
        assert(g_.abort_auth =~= g.abort_auth) by {
            assert forall|u: int| #![auto] g_.abort_auth.contains(u) == g.abort_auth.contains(u) by {
                if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].abort_auth == s.abort_auth); }
            }
        }
    } else if s.aborted.contains(t) {
        assert(!g.commits.dom().contains(t));
        assert(g.aborted.contains(t));
        assert(g_.abort_auth =~= g.abort_auth.insert(t)) by {
            assert forall|u: int| #![auto] g_.abort_auth.contains(u) == g.abort_auth.insert(t).contains(u) by {
                if u != t && 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i {
                    assert(ds_.stores[i].abort_auth.contains(u) == s.abort_auth.contains(u));
                }
            }
        }
        assert(g_.commit_auth =~= g.commit_auth) by {
            assert forall|u: int| #![auto] g_.commit_auth.dom().contains(u) == g.commit_auth.dom().contains(u)
                && (g_.commit_auth.dom().contains(u) ==> g_.commit_auth[u] == g.commit_auth[u]) by {
                if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].commit_auth == s.commit_auth); }
            }
        }
    } else {
        assert(!g.commits.dom().contains(t) && !g.aborted.contains(t));
        assert(s_ == s);
        assert(ds_.stores =~= ds.stores);
        assert(ds_ == ds);
    }
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds_.stores[j].installed == ds.stores[j].installed);
        assert(ds_.stores[primary_home(cfg, q.0)].commits == ds.stores[primary_home(cfg, q.0)].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits && ds_.stores[ph].aborted == ds.stores[ph].aborted && ds_.stores[ph].locks == ds.stores[ph].locks);
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks == ds_.stores[j].locks && ds.stores[j].lock_min == ds_.stores[j].lock_min);
        assert(lock_min_ok(cfg, ds, j, k2));
        assert(lower_of(cfg, ds_, ds.stores[j].locks[k2]) == lower_of(cfg, ds, ds.stores[j].locks[k2]));
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

proof fn lemma_compose_read_key(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is ReadKey,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::ReadKey { read: r } => {
    // a store: the lock and the records of the key are its own; the snapshot is evidence; a lock let
    // through by its minimum is readable because the minimum is at most `lower[t]`
    let k = r.key;
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(g.snapshots.contains(r.ts));
    assert(readable(c, g, r)) by {
        if s.locks.dom().contains(k) {
            let t = s.locks[k];
            assert(ds.stores[home_of(cfg, k)].locks.dom().contains(k) && ds.stores[home_of(cfg, k)].locks[k] == t);
            assert(global_chars(cfg, ds));
            assert(hosted(cfg, k) && ds.stores[home_of(cfg, k)].locks.dom().contains(k));
            assert(g.locks.dom().contains(k));
            assert(g.locks[k] == ds.stores[home_of(cfg, k)].locks[k]);
            assert(g.locks[k] == t);
            if s.pess.dom().contains(k) {
                assert(g.pess.dom().contains(k)); // [T4a] a pessimistic lock does not block the read
            } else if !(t > r.ts) && c[t].data_keys.contains(k) {
                assert(s.lock_min.dom().contains(k) && s.lock_min[k] > r.ts);
                assert(lock_min_ok(cfg, ds, i, k));
                assert(g.lower.dom().contains(t));
                assert(g.lower[t] == lower_of(cfg, ds, t));
                // [T3b] the record's minimum is under the floor, or it is the recorded async minimum of `(t, k)`
                if s.lock_min[k] <= lower_of(cfg, ds, t) {
                    assert(g.lower[t] >= s.lock_min[k]);
                } else {
                    assert(s.mins.dom().contains(k) && s.mins[k] == s.lock_min[k]);
                    assert(g.mins.dom().contains(k) && g.mins[k] == s.lock_min[k]);
                }
            }
        } else {
            assert(!g.locks.dom().contains(k));
        }
    }
    assert(local_latest(c, g, r)) by {
        if r.writer != 0 {
            assert(s.installed.dom().contains((r.writer, k)));
            assert(g.installed.contains((r.writer, k)));
            assert(g.commits.dom().contains(r.writer) && g.commits[r.writer] == s.installed[(r.writer, k)]);
        }
        assert forall|t: int| #![auto] g.installed.contains((t, k)) && c[t].data_keys.contains(k) && g.commits[t] <= r.ts implies
            r.writer != 0 && g.commits[t] <= g.commits[r.writer] by {
            assert(s.installed.dom().contains((t, k)));
            assert(g.commits[t] == s.installed[(t, k)]);
        }
    }
    assert(r.ts > g.safe_point); // [GC] the evidence
    assert(enabled(c, g, label.action));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|r2: Read| #[trigger] s_.reads.contains(r2) implies hosted(cfg, r2.key) && home_of(cfg, r2.key) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks == s.locks); }
        }
    }
    assert(g_.installed =~= g.installed) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].installed == s.installed); }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.reads =~= g.reads.insert(r)) by {
        assert forall|r2: Read| #![auto] g_.reads.contains(r2) == g.reads.insert(r).contains(r2) by {
            if r2 != r && hosted(cfg, r2.key) && home_of(cfg, r2.key) == i {
                assert(ds_.stores[i].reads.contains(r2) == s.reads.contains(r2));
            }
        }
    }
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_.mins =~= g.mins) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins)[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds_.stores[j].installed == ds.stores[j].installed);
        assert(ds_.stores[primary_home(cfg, q.0)].commits == ds.stores[primary_home(cfg, q.0)].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits && ds_.stores[ph].aborted == ds.stores[ph].aborted && ds_.stores[ph].locks == ds.stores[ph].locks);
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks == ds_.stores[j].locks && ds.stores[j].lock_min == ds_.stores[j].lock_min);
        assert(lock_min_ok(cfg, ds, j, k2));
        assert(lower_of(cfg, ds_, ds.stores[j].locks[k2]) == lower_of(cfg, ds, ds.stores[j].locks[k2]));
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// The composed fields of store `i` after a change that keeps its locks except (possibly) `k`'s, its installed
/// records and reads, and adds `(t, k)` to its rollbacks: the globals follow.
proof fn lemma_unlock_rollback_chars(cfg: TCfg, ds: DState, i: int, s_: Proj, t: int, k: int)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), 0 <= i < cfg.n, store_ok(cfg, s_, i),
        hosted(cfg, k), home_of(cfg, k) == i,
        s_.locks == (if ds.stores[i].locks.dom().contains(k) && ds.stores[i].locks[k] == t { ds.stores[i].locks.remove(k) } else { ds.stores[i].locks }),
        s_.installed == ds.stores[i].installed, s_.reads == ds.stores[i].reads,
        s_.rollback == ds.stores[i].rollback.insert((t, k)),
    ensures ({
        let g = global(cfg, ds);
        let g_ = global(cfg, update_node(ds, i, s_));
        &&& g_.locks =~= unlock(g, t, k)
        &&& g_.installed =~= g.installed
        &&& g_.rollback =~= g.rollback.insert((t, k))
        &&& g_.reads =~= g.reads
    }),
{
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = ds.stores[i];
    lemma_global_chars(cfg, ds);
    lemma_update_chars(cfg, ds, i, s_);
    assert(g.locks.dom().contains(k) == s.locks.dom().contains(k));
    if s.locks.dom().contains(k) { assert(g.locks[k] == s.locks[k]); }
    assert(owns(g, t, k) == (s.locks.dom().contains(k) && s.locks[k] == t));
    assert(g_.locks =~= unlock(g, t, k)) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) || unlock(g, t, k).dom().contains(k2) implies
            g_.locks.dom().contains(k2) == unlock(g, t, k).dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == unlock(g, t, k)[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i {
                assert(ds_.stores[i].locks == s_.locks);
            }
        }
    }
    assert(g_.installed =~= g.installed) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].installed == s.installed); }
        }
    }
    assert(g_.rollback =~= g.rollback.insert((t, k))) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.insert((t, k)).contains(q) by {
            if q != (t, k) && hosted(cfg, q.1) && home_of(cfg, q.1) == i {
                assert(ds_.stores[i].rollback.contains(q) == s.rollback.contains(q));
            }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
}

/// [T1c] `AbortPrimary{t}` at the primary's store: `t` is not committed (the store's field), `t` becomes aborted
/// with a rollback record on its primary, and the primary's lock goes if it is `t`'s.
proof fn lemma_compose_abort_primary(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is AbortPrimary,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::AbortPrimary { txn: t } => {
    let p = c[t].primary;
    assert(i == primary_home(cfg, t) && i < cfg.n);
    assert(s == ds.stores[i]);
    assert(c[t].keys.contains(p));
    assert(hosted(cfg, p) && home_of(cfg, p) == i);
    assert(g.lower.dom().contains(t));
    assert(!g.commits.dom().contains(t));
    // [T3b] the primary async-locked is the store's own fields (both at the primary's home)
    if !ev.not_all_mins && !ev.fenced { // [T3b-4 step 2b-3]
        assert(!(g.mins.dom().contains(p) && owns(g, t, p))) by {
            if g.mins.dom().contains(p) { assert(s.mins.dom().contains(p)); }
            if owns(g, t, p) { assert(s.locks.dom().contains(p) && s.locks[p] == t); }
        }
    }
    assert(t > g.safe_point); // [GC] the evidence
    assert(enabled(c, g, label.action));
    let owned = s.locks.dom().contains(p) && s.locks[p] == t;
    assert(s_.commits == s.commits && s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.pushed == s.pushed
        && s_.installed == s.installed && s_.reads == s.reads && s_.aborted == s.aborted.insert(t) && s_.rollback == s.rollback.insert((t, p)));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i by {}
        assert forall|q: (int, int)| #[trigger] s_.rollback.contains(q) implies hosted(cfg, q.1) && home_of(cfg, q.1) == i by {}
        assert forall|u: int| #[trigger] s_.aborted.contains(u) implies tx_known(cfg, u) && primary_home(cfg, u) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    lemma_unlock_rollback_chars(cfg, ds, i, s_, t, p);
    assert(g_.aborted =~= g.aborted.insert(t)) by {
        assert forall|u: int| #![auto] g_.aborted.contains(u) == g.aborted.insert(t).contains(u) by {
            if u != t && 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].aborted == s_.aborted); }
        }
    }
    assert(g_.commits =~= g.commits) by {
        assert forall|u: int| #![auto] g_.commits.dom().contains(u) == g.commits.dom().contains(u)
            && (g_.commits.dom().contains(u) ==> g_.commits[u] == g.commits[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].commits == s.commits); }
        }
    }
    assert(g_.commit_auth =~= g.commit_auth) by { // [T3b-4 step 2b-3] the steps spelled out (the block became brittle)
        assert forall|u: int| #![auto] g_.commit_auth.dom().contains(u) == g.commit_auth.dom().contains(u)
            && (g_.commit_auth.dom().contains(u) ==> g_.commit_auth[u] == g.commit_auth[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n {
                if primary_home(cfg, u) == i {
                    assert(ds_.stores[i].commit_auth == s.commit_auth);
                    assert(ds.stores[i].commit_auth == s.commit_auth);
                } else {
                    assert(ds_.stores[primary_home(cfg, u)] == ds.stores[primary_home(cfg, u)]);
                }
                assert(g_.commit_auth.dom().contains(u) == ds_.stores[primary_home(cfg, u)].commit_auth.dom().contains(u));
                assert(g.commit_auth.dom().contains(u) == ds.stores[primary_home(cfg, u)].commit_auth.dom().contains(u));
            }
        }
    }
    assert(g_.abort_auth =~= g.abort_auth) by {
        assert forall|u: int| #![auto] g_.abort_auth.contains(u) == g.abort_auth.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].abort_auth == s.abort_auth); }
        }
    }
    assert(gpushed(cfg, ds_) =~= gpushed(cfg, ds)) by {
        assert forall|u: int| #![auto] gpushed(cfg, ds_).dom().contains(u) == gpushed(cfg, ds).dom().contains(u)
            && (gpushed(cfg, ds_).dom().contains(u) ==> gpushed(cfg, ds_)[u] == gpushed(cfg, ds)[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].pushed == s.pushed); }
        }
    }
    assert(g_.lower =~= g.lower);
    if owned {
        assert(g_.mins =~= g.mins.remove(p)) by {
            assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins.remove(p)).dom().contains(q) implies
                g_.mins.dom().contains(q) == (g.mins.remove(p)).dom().contains(q)
                && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins.remove(p))[q]) by {
                if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
            }
        }
    } else {
        assert(g_.mins =~= g.mins) by {
            assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins).dom().contains(q) implies
                g_.mins.dom().contains(q) == (g.mins).dom().contains(q)
                && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins)[q]) by {
                if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
            }
        }
    }
    assert(owns(g, t, p) == owned) by {
        assert(g.locks.dom().contains(p) <==> ds.stores[home_of(cfg, p)].locks.dom().contains(p));
        if owned {
            assert(ds.stores[i].locks.dom().contains(p) && ds.stores[i].locks[p] == t);
            assert(g.locks[p] == ds.stores[home_of(cfg, p)].locks[p]);
        } else if g.locks.dom().contains(p) {
            assert(g.locks[p] == ds.stores[i].locks[p]);
        }
    }
    assert(g_.mins =~= unmin(g, t, p));
    // [T4a] the pessimistic mark goes with the lock
    lemma_pess_at(cfg, ds, i, s_, p, 0);
    assert(g_.pess == unpess(g, t, p));
    assert(g_ == apply(c, g, label.action));
    // the partition: installed records and commits untouched; `t`'s pushed fact now holds through `aborted`; the
    // other primaries' locks are untouched (only `t`'s own lock on `p` goes)
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        let ph = primary_home(cfg, q.0);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
        if ph == i {
            if u == t {
                assert(s_.aborted.contains(t));
            } else {
                assert(ds_.stores[ph].aborted.contains(u) == s.aborted.contains(u));
                if ds.stores[ph].locks.dom().contains(c[u].primary) && ds.stores[ph].locks[c[u].primary] == u {
                    assert(c[u].primary != p || !owned);
                    assert(s_.locks.dom().contains(c[u].primary) && s_.locks[c[u].primary] == u);
                }
            }
        }
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [T1c] `ResolveAbort{t, k}` at `k`'s store: the decision against `t` is the request's evidence; `k`'s lock goes if
/// it is `t`'s, and a rollback record of `(t, k)` is written.
proof fn lemma_compose_resolve_abort(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is ResolveAbort,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::ResolveAbort { txn: t, key: k } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(g.abort_auth.contains(t) || g.cancelled.contains(t) || crate::protocol::TiKV::model::fenced(c, g, t) // [T3b-4 step 2b-3]
        || (t <= g.safe_point && g.lower.dom().contains(t) && !g.commits.dom().contains(t))); // [DS-M3]
    if k == c[t].primary {
        assert(primary_home(cfg, t) == i);
        assert(g.aborted.contains(t));
    }
    assert(enabled(c, g, label.action));
    let owned = s.locks.dom().contains(k) && s.locks[k] == t;
    assert(s_.commits == s.commits && s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.pushed == s.pushed
        && s_.installed == s.installed && s_.reads == s.reads && s_.aborted == s.aborted && s_.rollback == s.rollback.insert((t, k)));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i by {}
        assert forall|q: (int, int)| #[trigger] s_.rollback.contains(q) implies hosted(cfg, q.1) && home_of(cfg, q.1) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    lemma_unlock_rollback_chars(cfg, ds, i, s_, t, k);
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    if s.locks.dom().contains(k) && s.locks[k] == t {
        assert(g_.mins =~= g.mins.remove(k)) by {
            assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins.remove(k)).dom().contains(q) implies
                g_.mins.dom().contains(q) == (g.mins.remove(k)).dom().contains(q)
                && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins.remove(k))[q]) by {
                if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
            }
        }
    } else {
        assert(s_.mins == s.mins);
        assert(ds_.stores[i].mins == ds.stores[i].mins);
        assert(g_.mins =~= g.mins) by {
            assert forall|q: int| #![trigger g_.mins.dom().contains(q)] #![trigger g.mins.dom().contains(q)]
                g_.mins.dom().contains(q) == g.mins.dom().contains(q)
                && (g_.mins.dom().contains(q) ==> g_.mins[q] == g.mins[q]) by {
                if hosted(cfg, q) && home_of(cfg, q) == i {
                    assert(g_.mins.dom().contains(q) == ds_.stores[i].mins.dom().contains(q));
                    assert(g.mins.dom().contains(q) == ds.stores[i].mins.dom().contains(q));
                    if g_.mins.dom().contains(q) {
                        assert(g_.mins[q] == ds_.stores[i].mins[q]);
                        assert(g.mins[q] == ds.stores[i].mins[q]);
                    }
                }
            }
        }
    }
    assert(owns(g, t, k) == (s.locks.dom().contains(k) && s.locks[k] == t)) by {
        assert(hosted(cfg, k) && home_of(cfg, k) == i);
        assert(g.locks.dom().contains(k) <==> ds.stores[home_of(cfg, k)].locks.dom().contains(k));
        if g.locks.dom().contains(k) { assert(g.locks[k] == ds.stores[i].locks[k]); }
    }
    assert(g_.mins =~= unmin(g, t, k));
    // [T4a] the pessimistic mark goes with the lock
    lemma_pess_at(cfg, ds, i, s_, k, 0);
    assert(g_.pess == unpess(g, t, k));
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        let ph = primary_home(cfg, q.0);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits && ds_.stores[ph].aborted == ds.stores[ph].aborted);
        if ph == i && ds.stores[ph].locks.dom().contains(c[u].primary) && ds.stores[ph].locks[c[u].primary] == u {
            if c[u].primary == k && owned {
                // the lock on `k` is `t`'s and `u`'s: `u == t`, and `k` is `t`'s primary, so `t` is aborted
                assert(u == t);
                assert(s.aborted.contains(t));
            } else {
                assert(s_.locks.dom().contains(c[u].primary) && s_.locks[c[u].primary] == u);
            }
        }
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [T1c] `PushMin{t, lower}` at the primary's store: `t` pending and holding its primary (the store's fields), the
/// new floor at least the primary's lock minimum, which is `lower[t]`; the pushed floor and the lock minimum move
/// together, so `lower[t]` moves to `lower` and `lock_min_ok` is kept.
proof fn lemma_compose_push_min(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is PushMin,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::PushMin { txn: t, lower } => {
    let p = c[t].primary;
    assert(i == primary_home(cfg, t) && i < cfg.n);
    assert(s == ds.stores[i]);
    assert(c[t].keys.contains(p));
    assert(hosted(cfg, p) && home_of(cfg, p) == i);
    assert(g.lower.dom().contains(t));
    assert(!g.commits.dom().contains(t)); // [PL-2] uncommitted, aborted or not
    assert(ds.stores[home_of(cfg, p)].locks.dom().contains(p) && ds.stores[home_of(cfg, p)].locks[p] == t);
    assert(g.locks.dom().contains(p));
    assert(owns(g, t, p));
    assert(lock_min_ok(cfg, ds, i, p));
    assert(g.lower[t] == lower_of(cfg, ds, t));
    assert(s.lock_min[p] == lower_of(cfg, ds, t));
    assert(lower >= g.lower[t]);
    assert(enabled(c, g, label.action));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.lock_min.dom().contains(k2) implies s_.locks.dom().contains(k2) by {}
        assert forall|u: int| #[trigger] s_.pushed.dom().contains(u) implies tx_known(cfg, u) && primary_home(cfg, u) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks == s.locks); }
        }
    }
    assert(g_.installed =~= g.installed) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].installed == s.installed); }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    assert(g_.commits =~= g.commits) by {
        assert forall|u: int| #![auto] g_.commits.dom().contains(u) == g.commits.dom().contains(u)
            && (g_.commits.dom().contains(u) ==> g_.commits[u] == g.commits[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].commits == s.commits); }
        }
    }
    assert(g_.aborted =~= g.aborted) by {
        assert forall|u: int| #![auto] g_.aborted.contains(u) == g.aborted.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].aborted == s.aborted); }
        }
    }
    assert(g_.commit_auth =~= g.commit_auth) by {
        assert forall|u: int| #![auto] g_.commit_auth.dom().contains(u) == g.commit_auth.dom().contains(u)
            && (g_.commit_auth.dom().contains(u) ==> g_.commit_auth[u] == g.commit_auth[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].commit_auth == s.commit_auth); }
        }
    }
    assert(g_.abort_auth =~= g.abort_auth) by {
        assert forall|u: int| #![auto] g_.abort_auth.contains(u) == g.abort_auth.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].abort_auth == s.abort_auth); }
        }
    }
    assert(gpushed(cfg, ds_) =~= gpushed(cfg, ds).insert(t, lower)) by {
        assert forall|u: int| #![auto] gpushed(cfg, ds_).dom().contains(u) || gpushed(cfg, ds).insert(t, lower).dom().contains(u) implies
            gpushed(cfg, ds_).dom().contains(u) == gpushed(cfg, ds).insert(t, lower).dom().contains(u)
            && (gpushed(cfg, ds_).dom().contains(u) ==> gpushed(cfg, ds_)[u] == gpushed(cfg, ds).insert(t, lower)[u]) by {
            if u != t && 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i {
                assert(ds_.stores[i].pushed.dom().contains(u) == s.pushed.dom().contains(u));
            }
        }
    }
    // the derived floor: `t`'s moves to `lower` (at least its initial floor), the others' are unchanged
    assert(g_.lower =~= g.lower.insert(t, lower)) by {
        assert(g_.lower.dom() =~= g.lower.insert(t, lower).dom());
        assert forall|u: int| #![auto] g_.lower.dom().contains(u) implies g_.lower[u] == g.lower.insert(t, lower)[u] by {
            assert(g_.lower[u] == lower_of(cfg, ds_, u));
            if u == t {
                assert(ds.env.initial_floor[t] <= lower_of(cfg, ds, t));
                assert(gpushed(cfg, ds_)[t] == lower);
            } else {
                assert(g.lower[u] == lower_of(cfg, ds, u));
                assert(gpushed(cfg, ds_).dom().contains(u) == gpushed(cfg, ds).dom().contains(u));
                if gpushed(cfg, ds).dom().contains(u) { assert(gpushed(cfg, ds_)[u] == gpushed(cfg, ds)[u]); }
            }
        }
    }
    assert(g_.mins =~= g.mins) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins)[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    assert(g_ == apply(c, g, label.action));
    // the partition: `t`'s pushed fact (begun, holding its primary); the lock minima: the primary's is the new
    // floor, the other keys' are at most `lower[t]`, which only rose
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        let ph = primary_home(cfg, q.0);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].locks == ds.stores[ph].locks && ds_.stores[ph].commits == ds.stores[ph].commits && ds_.stores[ph].aborted == ds.stores[ph].aborted);
        if j == i && u == t {
            assert(ds.env.initial_floor.dom().contains(t));
        } else {
            assert(ds.stores[j].pushed.dom().contains(u));
        }
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(ds_.stores[j].mins == ds.stores[j].mins);
        if u == t {
            assert(lower_of(cfg, ds_, t) == lower);
            if j == i && k2 == p {
                assert(ds_.stores[j].lock_min[k2] == lower);
            } else {
                assert(k2 != p);
                assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
                // [T3b] under the old floor (so under the new), or the recorded async minimum (unchanged)
                if ds.stores[j].lock_min[k2] <= lower_of(cfg, ds, t) {
                    assert(ds.stores[j].lock_min[k2] <= lower);
                }
            }
        } else {
            assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
            if j == i { assert(k2 != p); }
            assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
        }
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [T1c] `Collapse{t, k}` at `k`'s store: the rollback record is the store's own; it goes, nothing else moves.
/// [T1c] `Cancel{t}` at the environment node: `t` pending is the client's claim about the stores (checked by
/// `ev_ok`), the ticket's absence the node's own field; the cancellations gain `t`, the stores are untouched.
proof fn lemma_compose_cancel(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is Cancel,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::Cancel { txn: t } => {
    assert(i == cfg.n);
    assert(ds_.stores == ds.stores);
    assert(s == ds.env);
    // [T3b-4] no decision of `t` (pending: not committed; a decision is a commit): the composed tickets lack `t`
    assert(!gdecided(cfg, ds).dom().contains(t)) by {
        if gdecided(cfg, ds).dom().contains(t) { assert(ds.stores[primary_home(cfg, t)].commits.dom().contains(t)); assert(g.commits.dom().contains(t)); }
    }
    assert(!g.tickets.dom().contains(t));
    assert(enabled(c, g, label.action));
    lemma_store_fields_same(cfg, ds, ds_);
    lemma_global_chars(cfg, ds_);
    assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
        && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
        if hosted(cfg, k2) { assert(ds_.stores[home_of(cfg, k2)] == ds.stores[home_of(cfg, k2)]); }
    }
    assert(g_.locks =~= g.locks);
    assert(g_.lower =~= g.lower);
    assert(g_.cancelled =~= g.cancelled.insert(t));
    assert(g_ == apply(c, g, label.action));
        },
        _ => {},
    }
}

proof fn lemma_compose_collapse(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is Collapse,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::Collapse { txn: t, key: k } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(g.rollback.contains((t, k)));
    assert(enabled(c, g, label.action));
    assert(s_.locks == s.locks && s_.lock_min == s.lock_min && s_.installed == s.installed && s_.reads == s.reads
        && s_.commits == s.commits && s_.aborted == s.aborted && s_.pushed == s.pushed
        && s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.rollback == s.rollback.remove((t, k)));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|q: (int, int)| #[trigger] s_.rollback.contains(q) implies hosted(cfg, q.1) && home_of(cfg, q.1) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks == s.locks); }
        }
    }
    assert(g_.installed =~= g.installed) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].installed == s.installed); }
        }
    }
    assert(g_.rollback =~= g.rollback.remove((t, k))) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.remove((t, k)).contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i {
                assert(ds_.stores[i].rollback.contains(q) == s.rollback.remove((t, k)).contains(q));
            }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_.mins =~= g.mins) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins)[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        let ph = primary_home(cfg, q.0);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].locks == ds.stores[ph].locks && ds_.stores[ph].commits == ds.stores[ph].commits
            && ds_.stores[ph].aborted == ds.stores[ph].aborted);
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}


/// [GC] `AdvanceSafePoint { sp }` at the environment node: `sp` at or above the node's own safe point; that every
/// store's lock is above `sp` is the event's claim (`ev_ok`); the composed safe point becomes `sp`, nothing else
/// moves.
proof fn lemma_compose_advance_safe_point(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is AdvanceSafePoint,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::AdvanceSafePoint { sp } => {
    assert(i == cfg.n);
    assert(ds_.stores == ds.stores);
    assert(s == ds.env);
    assert(g.safe_point == s.safe_point);
    assert(enabled(c, g, label.action));
    assert(s_ == (Proj { safe_point: sp, ..s }));
    lemma_store_fields_same(cfg, ds, ds_);
    lemma_global_chars(cfg, ds_);
    assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
        && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
        if hosted(cfg, k2) { assert(ds_.stores[home_of(cfg, k2)] == ds.stores[home_of(cfg, k2)]); }
    }
    assert(g_.locks =~= g.locks);
    assert(g_.lower =~= g.lower) by {
        assert forall|u: int| #![auto] g_.lower.dom().contains(u) implies g_.lower[u] == g.lower[u] by {
            assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        }
    }
    assert(g_.tickets =~= g.tickets);
    assert(g_ == apply(c, g, label.action));
    assert(env_ok(ds_.env));
    assert forall|j: int, k: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k) implies lock_min_ok(cfg, ds_, j, k) by {
        let u = ds.stores[j].locks[k];
        assert(lock_min_ok(cfg, ds, j, k));
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [GC] `GcVersion` at the key's store: the record is the store's own; it goes, nothing else moves; the guard's
/// timestamps are the records' (the partition ties a record's commit timestamp to its primary store's `commits`), the
/// safe point the environment's (the evidence).
proof fn lemma_compose_gc_version(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is GcVersion,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::GcVersion { txn: t, key: k } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(g.safe_point >= ev.safe_point.unwrap());
    assert(g.installed.contains((t, k)));
    assert(g.commits.dom().contains(t) && g.commits[t] == s.installed[(t, k)]) by {
        assert(ds.stores[i].installed.dom().contains((t, k)));
        let ph = primary_home(cfg, t);
        assert(ds.stores[ph].commits.dom().contains(t) && ds.stores[ph].commits[t] == ds.stores[i].installed[(t, k)]);
    }
    let u = choose|u: int| #[trigger] s.installed.dom().contains((u, k)) && c.dom().contains(u) && c[u].data_keys.contains(k)
        && s.installed[(t, k)] < s.installed[(u, k)] && s.installed[(u, k)] <= ev.safe_point.unwrap();
    assert(g.installed.contains((u, k)));
    assert(g.commits.dom().contains(u) && g.commits[u] == s.installed[(u, k)]) by {
        let ph = primary_home(cfg, u);
        assert(ds.stores[ph].commits.dom().contains(u) && ds.stores[ph].commits[u] == ds.stores[i].installed[(u, k)]);
    }
    assert(g.installed.contains((u, k)) && c[u].data_keys.contains(k) && g.commits[t] < g.commits[u] && g.commits[u] <= g.safe_point);
    assert(enabled(c, g, label.action));
    assert(s_.locks == s.locks && s_.lock_min == s.lock_min && s_.installed == s.installed.remove((t, k)) && s_.reads == s.reads
        && s_.commits == s.commits && s_.aborted == s.aborted && s_.pushed == s.pushed
        && s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.rollback == s.rollback && s_.fence == s.fence);
    assert(store_ok(cfg, s_, i)) by {
        assert forall|q: (int, int)| #[trigger] s_.installed.dom().contains(q) implies hosted(cfg, q.1) && home_of(cfg, q.1) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks == s.locks); }
        }
    }
    assert(g_.installed =~= g.installed.remove((t, k))) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.remove((t, k)).contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i {
                assert(ds_.stores[i].installed.dom().contains(q) == s.installed.remove((t, k)).dom().contains(q));
            }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.fence =~= g.fence) by {
        assert forall|q: (int, int)| #![auto] g_.fence.contains(q) == g.fence.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].fence == s.fence); }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_.mins =~= g.mins) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins)[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    assert(g_.safe_point == g.safe_point);
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        let ph = primary_home(cfg, q.0);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].locks == ds.stores[ph].locks && ds_.stores[ph].commits == ds.stores[ph].commits
            && ds_.stores[ph].aborted == ds.stores[ph].aborted);
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [GC] `GcDelete` at the key's store: the record is the store's own; it goes, nothing else moves; the guard's
/// timestamps are the records' (the partition ties a record's commit timestamp to its primary store's `commits`), the
/// safe point the environment's (the evidence).
#[verifier::spinoff_prover] // [1PC-3] its own prover: the minima's equality became brittle when `TCfg` gained a field
proof fn lemma_compose_gc_delete(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is GcDelete,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::GcDelete { txn: t, key: k } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(g.safe_point >= ev.safe_point.unwrap());
    assert(g.installed.contains((t, k)));
    assert(g.commits.dom().contains(t) && g.commits[t] == s.installed[(t, k)]) by {
        assert(ds.stores[i].installed.dom().contains((t, k)));
        let ph = primary_home(cfg, t);
        assert(ds.stores[ph].commits.dom().contains(t) && ds.stores[ph].commits[t] == ds.stores[i].installed[(t, k)]);
    }
    assert forall|u: int| #[trigger] g.installed.contains((u, k)) && c[u].data_keys.contains(k) && u != t implies g.commits[u] > g.commits[t] by {
        assert(ds.stores[i].installed.dom().contains((u, k)));
        assert(tx_known(cfg, u));
        let ph = primary_home(cfg, u);
        assert(ds.stores[ph].commits.dom().contains(u) && ds.stores[ph].commits[u] == ds.stores[i].installed[(u, k)]);
        assert(g.commits[u] == s.installed[(u, k)]);
    }
    assert(enabled(c, g, label.action));
    assert(s_.locks == s.locks && s_.lock_min == s.lock_min && s_.installed == s.installed.remove((t, k)) && s_.reads == s.reads
        && s_.commits == s.commits && s_.aborted == s.aborted && s_.pushed == s.pushed
        && s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.rollback == s.rollback && s_.fence == s.fence);
    assert(store_ok(cfg, s_, i)) by {
        assert forall|q: (int, int)| #[trigger] s_.installed.dom().contains(q) implies hosted(cfg, q.1) && home_of(cfg, q.1) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks == s.locks); }
        }
    }
    assert(g_.installed =~= g.installed.remove((t, k))) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.remove((t, k)).contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i {
                assert(ds_.stores[i].installed.dom().contains(q) == s.installed.remove((t, k)).dom().contains(q));
            }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.fence =~= g.fence) by {
        assert forall|q: (int, int)| #![auto] g_.fence.contains(q) == g.fence.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].fence == s.fence); }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_.mins =~= g.mins) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins)[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    assert(g_.safe_point == g.safe_point);
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        let ph = primary_home(cfg, q.0);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].locks == ds.stores[ph].locks && ds_.stores[ph].commits == ds.stores[ph].commits
            && ds_.stores[ph].aborted == ds.stores[ph].aborted);
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [GC] `GcNeutral` at the key's store: the record is the store's own; it goes, nothing else moves; the guard's
/// timestamps are the records' (the partition ties a record's commit timestamp to its primary store's `commits`), the
/// safe point the environment's (the evidence).
proof fn lemma_compose_gc_neutral(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is GcNeutral,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::GcNeutral { txn: t, key: k } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(g.safe_point >= ev.safe_point.unwrap());
    assert(g.installed.contains((t, k)));
    assert(g.commits.dom().contains(t) && g.commits[t] == s.installed[(t, k)]) by {
        assert(ds.stores[i].installed.dom().contains((t, k)));
        let ph = primary_home(cfg, t);
        assert(ds.stores[ph].commits.dom().contains(t) && ds.stores[ph].commits[t] == ds.stores[i].installed[(t, k)]);
    }
    assert(enabled(c, g, label.action));
    assert(s_.locks == s.locks && s_.lock_min == s.lock_min && s_.installed == s.installed.remove((t, k)) && s_.reads == s.reads
        && s_.commits == s.commits && s_.aborted == s.aborted && s_.pushed == s.pushed
        && s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.rollback == s.rollback && s_.fence == s.fence);
    assert(store_ok(cfg, s_, i)) by {
        assert forall|q: (int, int)| #[trigger] s_.installed.dom().contains(q) implies hosted(cfg, q.1) && home_of(cfg, q.1) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks == s.locks); }
        }
    }
    assert(g_.installed =~= g.installed.remove((t, k))) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.remove((t, k)).contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i {
                assert(ds_.stores[i].installed.dom().contains(q) == s.installed.remove((t, k)).dom().contains(q));
            }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.fence =~= g.fence) by {
        assert forall|q: (int, int)| #![auto] g_.fence.contains(q) == g.fence.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].fence == s.fence); }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_.mins =~= g.mins) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins)[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    assert(g_.safe_point == g.safe_point);
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        let ph = primary_home(cfg, q.0);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].locks == ds.stores[ph].locks && ds_.stores[ph].commits == ds.stores[ph].commits
            && ds_.stores[ph].aborted == ds.stores[ph].aborted);
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [GC] `GcFence` at the key's store: the record is the store's own; it goes, nothing else moves; the guard's
/// timestamps are the records' (the partition ties a record's commit timestamp to its primary store's `commits`), the
/// safe point the environment's (the evidence).
proof fn lemma_compose_gc_fence(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is GcFence,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::GcFence { txn: t, key: k } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(g.safe_point >= ev.safe_point.unwrap());
    assert(g.fence.contains((t, k)));
    assert(enabled(c, g, label.action));
    assert(s_.locks == s.locks && s_.lock_min == s.lock_min && s_.installed == s.installed && s_.reads == s.reads
        && s_.commits == s.commits && s_.aborted == s.aborted && s_.pushed == s.pushed
        && s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth && s_.rollback == s.rollback && s_.fence == s.fence.remove((t, k)));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|q: (int, int)| #[trigger] s_.fence.contains(q) implies hosted(cfg, q.1) && home_of(cfg, q.1) == i by {}
    }
    lemma_update_chars(cfg, ds, i, s_);
    assert(g_.locks =~= g.locks) by {
        assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2)
            && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
            if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks == s.locks); }
        }
    }
    assert(g_.installed =~= g.installed) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].installed == s.installed); }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.fence =~= g.fence.remove((t, k))) by {
        assert forall|q: (int, int)| #![auto] g_.fence.contains(q) == g.fence.remove((t, k)).contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i {
                assert(ds_.stores[i].fence.contains(q) == s.fence.remove((t, k)).contains(q));
            }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_.mins =~= g.mins) by {
        assert forall|q: int| #![auto] g_.mins.dom().contains(q) || (g.mins).dom().contains(q) implies
            g_.mins.dom().contains(q) == (g.mins).dom().contains(q)
            && (g_.mins.dom().contains(q) ==> g_.mins[q] == (g.mins)[q]) by {
            if hosted(cfg, q) && home_of(cfg, q) == i { assert(ds_.stores[i].mins == s_.mins); }
        }
    }
    assert(g_.safe_point == g.safe_point);
    assert(g_ == apply(c, g, label.action));
    assert forall|j: int, q: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(q) implies
        tx_known(cfg, q.0) && 0 <= primary_home(cfg, q.0) < cfg.n
            && ds_.stores[primary_home(cfg, q.0)].commits.dom().contains(q.0)
            && ds_.stores[primary_home(cfg, q.0)].commits[q.0] == ds_.stores[j].installed[q] by {
        assert(ds.stores[j].installed.dom().contains(q) && ds.stores[j].installed[q] == ds_.stores[j].installed[q]);
        let ph = primary_home(cfg, q.0);
        assert(ds_.stores[ph].commits == ds.stores[ph].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        assert(ds_.stores[j].pushed == ds.stores[j].pushed);
        let ph = primary_home(cfg, u);
        assert(ds_.stores[ph].locks == ds.stores[ph].locks && ds_.stores[ph].commits == ds.stores[ph].commits
            && ds_.stores[ph].aborted == ds.stores[ph].aborted);
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

// ---------------------------------------------------------------------------------------------------
// [T4a] The pessimistic actions
// ---------------------------------------------------------------------------------------------------

/// [T4a] The frame of a pessimistic action at store `i`: the composed fields it leaves alone (its records, reads,
/// fences and the per-transaction fields) are as they were, and so is every lock but `k`'s.
proof fn lemma_pess_frame(cfg: TCfg, ds: DState, i: int, s_: Proj, k: int)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), 0 <= i < cfg.n, store_ok(cfg, s_, i), hosted(cfg, k), home_of(cfg, k) == i,
        s_.installed == ds.stores[i].installed, s_.rollback == ds.stores[i].rollback, s_.reads == ds.stores[i].reads,
        s_.fence == ds.stores[i].fence,
        s_.commits == ds.stores[i].commits, s_.aborted == ds.stores[i].aborted, s_.commit_auth == ds.stores[i].commit_auth,
        s_.abort_auth == ds.stores[i].abort_auth, s_.decided == ds.stores[i].decided,
        forall|k2: int| k2 != k ==> (#[trigger] s_.locks.dom().contains(k2) == ds.stores[i].locks.dom().contains(k2))
            && (s_.locks.dom().contains(k2) ==> s_.locks[k2] == ds.stores[i].locks[k2]),
    ensures ({
        let g = global(cfg, ds);
        let g_ = global(cfg, update_node(ds, i, s_));
        &&& g_.installed =~= g.installed && g_.rollback =~= g.rollback && g_.reads =~= g.reads && g_.fence =~= g.fence
        &&& g_.commits =~= g.commits && g_.aborted =~= g.aborted && g_.commit_auth =~= g.commit_auth && g_.abort_auth =~= g.abort_auth
        &&& g_.tickets =~= g.tickets && g_.async_decided =~= g.async_decided
        &&& g_.clock == g.clock && g_.snapshots == g.snapshots && g_.cancelled == g.cancelled && g_.bypass == g.bypass
        &&& g_.safe_point == g.safe_point
        &&& forall|k2: int| k2 != k ==> (#[trigger] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2))
            && (g.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2])
        &&& g_.locks.dom().contains(k) == s_.locks.dom().contains(k)
        &&& (s_.locks.dom().contains(k) ==> g_.locks[k] == s_.locks[k])
        &&& g_.mins.dom().contains(k) == s_.mins.dom().contains(k)
        &&& (s_.mins.dom().contains(k) ==> g_.mins[k] == s_.mins[k])
        &&& forall|k2: int| k2 != k && (s_.mins.dom().contains(k2) == ds.stores[i].mins.dom().contains(k2))
            && (s_.mins.dom().contains(k2) ==> s_.mins[k2] == ds.stores[i].mins[k2]) ==>
            (#[trigger] g_.mins.dom().contains(k2) == g.mins.dom().contains(k2))
            && (g.mins.dom().contains(k2) ==> g_.mins[k2] == g.mins[k2])
    }),
{
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = ds.stores[i];
    lemma_global_chars(cfg, ds);
    lemma_update_chars(cfg, ds, i, s_);
    assert(global_chars(cfg, ds_));
    assert(ds_.stores[i] == s_);
    assert(g_.commits =~= g.commits) by {
        assert forall|u: int| #![auto] g_.commits.dom().contains(u) == g.commits.dom().contains(u)
            && (g_.commits.dom().contains(u) ==> g_.commits[u] == g.commits[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].commits == s.commits); }
        }
    }
    assert(g_.aborted =~= g.aborted) by {
        assert forall|u: int| #![auto] g_.aborted.contains(u) == g.aborted.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].aborted == s.aborted); }
        }
    }
    assert(g_.commit_auth =~= g.commit_auth) by {
        assert forall|u: int| #![trigger g_.commit_auth.dom().contains(u)] #![trigger g.commit_auth.dom().contains(u)]
            g_.commit_auth.dom().contains(u) == g.commit_auth.dom().contains(u)
            && (g_.commit_auth.dom().contains(u) ==> g_.commit_auth[u] == g.commit_auth[u]) by {
            if 0 <= primary_home(cfg, u) < cfg.n {
                if primary_home(cfg, u) == i { assert(ds_.stores[i].commit_auth == s.commit_auth); }
                else { assert(ds_.stores[primary_home(cfg, u)] == ds.stores[primary_home(cfg, u)]); }
            }
        }
    }
    assert(g_.abort_auth =~= g.abort_auth) by {
        assert forall|u: int| #![auto] g_.abort_auth.contains(u) == g.abort_auth.contains(u) by {
            if 0 <= primary_home(cfg, u) < cfg.n && primary_home(cfg, u) == i { assert(ds_.stores[i].abort_auth == s.abort_auth); }
        }
    }
    assert(g_.installed =~= g.installed) by {
        assert forall|q: (int, int)| #![auto] g_.installed.contains(q) == g.installed.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].installed == s.installed); }
        }
    }
    assert(g_.rollback =~= g.rollback) by {
        assert forall|q: (int, int)| #![auto] g_.rollback.contains(q) == g.rollback.contains(q) by {
            if hosted(cfg, q.1) && home_of(cfg, q.1) == i { assert(ds_.stores[i].rollback == s.rollback); }
        }
    }
    assert(g_.reads =~= g.reads) by {
        assert forall|r: Read| #![auto] g_.reads.contains(r) == g.reads.contains(r) by {
            if hosted(cfg, r.key) && home_of(cfg, r.key) == i { assert(ds_.stores[i].reads == s.reads); }
        }
    }
    assert forall|k2: int| k2 != k implies (#[trigger] g_.locks.dom().contains(k2) == g.locks.dom().contains(k2))
        && (g.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks[k2]) by {
        if hosted(cfg, k2) && home_of(cfg, k2) == i { assert(ds_.stores[i].locks.dom().contains(k2) == s.locks.dom().contains(k2)); }
    }
    assert forall|k2: int| k2 != k && (s_.mins.dom().contains(k2) == s.mins.dom().contains(k2))
        && (s_.mins.dom().contains(k2) ==> s_.mins[k2] == s.mins[k2]) implies
        (#[trigger] g_.mins.dom().contains(k2) == g.mins.dom().contains(k2))
        && (g.mins.dom().contains(k2) ==> g_.mins[k2] == g.mins[k2]) by {
        if hosted(cfg, k2) {
            if home_of(cfg, k2) == i { assert(ds_.stores[i].mins == s_.mins); assert(ds.stores[i].mins == s.mins); }
            else { assert(ds_.stores[home_of(cfg, k2)] == ds.stores[home_of(cfg, k2)]); }
        }
    }
}

/// [T4a] The installed records' commits and the pushes' transactions are kept by a pessimistic action at store `i`
/// that writes no record and no commit, and keeps every primary lock whose transaction is pushed.
proof fn lemma_pess_partition(cfg: TCfg, ds: DState, i: int, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), 0 <= i < cfg.n, store_ok(cfg, s_, i),
        s_.installed == ds.stores[i].installed, s_.commits == ds.stores[i].commits, s_.aborted == ds.stores[i].aborted,
        forall|u: int| #[trigger] s_.pushed.dom().contains(u) ==> ds.stores[i].pushed.dom().contains(u)
            || (s_.locks.dom().contains(cfg.c[u].primary) && s_.locks[cfg.c[u].primary] == u && ds.env.initial_floor.dom().contains(u)
                && tx_known(cfg, u) && primary_home(cfg, u) == i),
        forall|u: int| #[trigger] ds.stores[i].pushed.dom().contains(u)
            && ds.stores[i].locks.dom().contains(cfg.c[u].primary) && ds.stores[i].locks[cfg.c[u].primary] == u
            && !ds.stores[i].commits.dom().contains(u) && !ds.stores[i].aborted.contains(u)
            ==> s_.locks.dom().contains(cfg.c[u].primary) && s_.locks[cfg.c[u].primary] == u,
    ensures ({
        let ds_ = update_node(ds, i, s_);
        &&& forall|j: int, p: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(p) ==>
            tx_known(cfg, p.0) && 0 <= primary_home(cfg, p.0) < cfg.n
                && ds_.stores[primary_home(cfg, p.0)].commits.dom().contains(p.0)
                && ds_.stores[primary_home(cfg, p.0)].commits[p.0] == ds_.stores[j].installed[p]
        &&& forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) ==>
            ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
            && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(cfg.c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[cfg.c[u].primary] == u
                || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u))
    }),
{
    let ds_ = update_node(ds, i, s_);
    let c = cfg.c;
    assert forall|j: int, p: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(p) implies
        tx_known(cfg, p.0) && 0 <= primary_home(cfg, p.0) < cfg.n
            && ds_.stores[primary_home(cfg, p.0)].commits.dom().contains(p.0)
            && ds_.stores[primary_home(cfg, p.0)].commits[p.0] == ds_.stores[j].installed[p] by {
        assert(ds_.stores[j].installed == ds.stores[j].installed);
        assert(ds_.stores[primary_home(cfg, p.0)].commits == ds.stores[primary_home(cfg, p.0)].commits);
    }
    assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
        ds_.env.initial_floor.dom().contains(u) && tx_known(cfg, u) && 0 <= primary_home(cfg, u) < cfg.n
        && (ds_.stores[primary_home(cfg, u)].locks.dom().contains(c[u].primary) && ds_.stores[primary_home(cfg, u)].locks[c[u].primary] == u
            || ds_.stores[primary_home(cfg, u)].commits.dom().contains(u) || ds_.stores[primary_home(cfg, u)].aborted.contains(u)) by {
        let ph = primary_home(cfg, u);
        if j == i && !ds.stores[i].pushed.dom().contains(u) {
            assert(ph == i && ds_.stores[ph] == s_);
        } else {
            assert(ds.stores[j].pushed.dom().contains(u));
            assert(ds_.stores[ph].commits == ds.stores[ph].commits && ds_.stores[ph].aborted == ds.stores[ph].aborted);
            if ds.stores[ph].locks.dom().contains(c[u].primary) && ds.stores[ph].locks[c[u].primary] == u
                && !ds.stores[ph].commits.dom().contains(u) && !ds.stores[ph].aborted.contains(u) {
                if ph == i {
                    assert(ds.stores[i].pushed.dom().contains(u));
                    assert(s_.locks.dom().contains(c[u].primary) && s_.locks[c[u].primary] == u);
                }
            }
        }
    }
}

/// [T4a] The acquire composes: `Prewrite`'s argument (the key's lock, records and fences are its store's; `t` begun,
/// above the safe point and the decision against it are the evidence), the conflict check at the lock's
/// `for_update_ts` against the commit timestamps the installed records carry. A fresh lock carries the start's floor,
/// which is `lower[t]` on the primary (`t` unpushed: neither aborted nor committed, and its primary free); a re-lock
/// keeps the lock and its minimum.
#[verifier::rlimit(40)]
proof fn lemma_compose_acquire(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is AcquirePessimistic,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::AcquirePessimistic { txn: t, key: k, fut: f } => {
    assert(c[t].lockable.contains(k));
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    let relock = s.locks.dom().contains(k);
    assert(g.locks.dom().contains(k) == relock);
    if relock {
        assert(s.locks[k] == t && s.pess.dom().contains(k));
        assert(g.locks[k] == t);
        assert(g.pess.dom().contains(k) && g.pess[k] == s.pess[k]);
        assert(!s.mins.dom().contains(k)) by { assert(pess_wf(c, g)); assert(!g.mins.dom().contains(k)); }
        // [T4b] the record checks the local guard skips on a re-lock: `wf`, the lock being `t`'s
        assert(crate::protocol::TiKV::model::wf(c, g));
        assert(!g.installed.contains((t, k)));
        assert(!g.rollback.contains((t, k)) || ((g.aborted.contains(t) || g.cancelled.contains(t) || crate::protocol::TiKV::model::fenced(c, g, t)) && k != c[t].primary));
        assert(!g.fence.contains((t, k))) by { if g.fence.contains((t, k)) { assert(!crate::protocol::TiKV::model::owns(g, t, k)); } }
    } else {
        assert(!g.pess.dom().contains(k));
        assert(!s.mins.dom().contains(k));
    }
    let af = acquired_fut_local(s, t, k, f);
    assert(acquired_fut(g, t, k, f) == af);
    assert(!g.installed.contains((t, k)));
    assert(!g.rollback.contains((t, k)) || ((g.aborted.contains(t) || g.cancelled.contains(t) || crate::protocol::TiKV::model::fenced(c, g, t)) && k != c[t].primary));
    assert(!g.fence.contains((t, k)));
    assert forall|u: int| #![auto] g.installed.contains((u, k)) implies g.commits[u] <= acquired_fut(g, t, k, f) by {
        assert(s.installed.dom().contains((u, k)));
        assert(ds.stores[primary_home(cfg, u)].commits[u] == s.installed[(u, k)]);
        assert(g.commits.dom().contains(u));
        if relock {
            // [T4c] a re-lock: every installed version at or below the lock's conflict point (`lock_order`), its
            // `for_update_ts` (`pess_wf`)
            assert(crate::protocol::TiKV::model::lock_order(g));
            assert(g.commits[u] <= crate::protocol::TiKV::model::cpt(g, g.locks[k], k));
            assert(g.cp.dom().contains((t, k)) && g.cp[(t, k)] == g.pess[k]);
        } else {
            assert(s.installed[(u, k)] <= af);
        }
    }
    assert(t > g.safe_point);
    assert(acquire_ok(c, g, t, k, f));
    assert(enabled(c, g, label.action));
    assert(s_.locks.dom().contains(k) && s_.locks[k] == t);
    assert(s_.pess == s.pess.insert(k, af) && s_.cp == s.cp.insert((t, k), af));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i by {}
        assert forall|k2: int| #[trigger] s_.pess.dom().contains(k2) implies s_.locks.dom().contains(k2) && cfg.pessimistic.contains(s_.locks[k2]) by {
            if k2 != k { assert(s.pess.dom().contains(k2)); }
        }
        assert forall|p: (int, int)| #[trigger] s_.cp.dom().contains(p) implies hosted(cfg, p.1) && home_of(cfg, p.1) == i && cfg.pessimistic.contains(p.0) by {
            if p != (t, k) { assert(s.cp.dom().contains(p)); }
        }
        // [T4c] no rollback of a pessimistic lock's transaction on its key: a fresh lock's guard; the others as they were
        assert forall|k2: int| #[trigger] s_.pess.dom().contains(k2) implies !s_.rollback.contains((s_.locks[k2], k2)) by {
            if k2 != k { assert(s.pess.dom().contains(k2)); } else if relock { assert(s.pess.dom().contains(k)); }
        }
        // [T4b] a pushed transaction does not hold its primary pessimistically: a re-lock's lock stood already; a fresh
        // lock on the primary is of an unpushed transaction (a pushed one holds its primary, or is decided)
        assert forall|u: int| #[trigger] s_.pushed.dom().contains(u) implies
            !(s_.pess.dom().contains(c[u].primary) && s_.locks[c[u].primary] == u) by {
            assert(s.pushed.dom().contains(u));
            if c[u].primary == k && s_.locks[k] == u {
                assert(u == t);
                if !relock {
                    assert(ds.stores[i].pushed.dom().contains(t));
                    assert(primary_home(cfg, t) == i);
                    assert(false);
                }
            }
        }
    }
    lemma_update_chars(cfg, ds, i, s_);
    lemma_pess_at(cfg, ds, i, s_, k, af);
    lemma_cp_at(cfg, ds, i, s_, t, k, af);
    lemma_pess_frame(cfg, ds, i, s_, k);
    assert(g_.pess == g.pess.insert(k, af));
    assert(g_.cp == g.cp.insert((t, k), af));
    assert(g_.locks =~= g.locks.insert(k, t));
    assert(g_.mins =~= g.mins);
    assert(s_.pushed == s.pushed);
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_ == apply(c, g, label.action));
    // the partition: a fresh lock's minimum is `c[t].initial_floor`, which is `lower[t]` (on the primary `t` is not
    // pushed: a pushed transaction holds its primary, or is committed or aborted, and the local guard excludes all
    // three)
    lemma_pess_partition(cfg, ds, i, s_);
    assert(g.lower.dom().contains(t));
    assert(ds.env.initial_floor.dom().contains(t) && ds.env.initial_floor[t] == c[t].initial_floor);
    assert(g.lower[t] == lower_of(cfg, ds, t));
    assert(lower_of(cfg, ds, t) >= c[t].initial_floor);
    if !relock && k == c[t].primary {
        assert(primary_home(cfg, t) == i);
        assert(!gpushed(cfg, ds).dom().contains(t)) by {
            if gpushed(cfg, ds).dom().contains(t) { assert(s.pushed.dom().contains(t)); }
        }
        assert(lower_of(cfg, ds, t) == c[t].initial_floor);
    }
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        if j == i && k2 == k {
            if relock {
                assert(lock_min_ok(cfg, ds, j, k2));
                assert(ds_.stores[j].lock_min[k2] == s.lock_min[k2]);
                assert(ds_.stores[j].mins.dom().contains(k2) == s.mins.dom().contains(k2));
            } else {
                assert(ds_.stores[j].lock_min[k2] == c[t].initial_floor);
            }
            assert(lower_of(cfg, ds_, t) == lower_of(cfg, ds, t));
        } else {
            assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
            assert(lock_min_ok(cfg, ds, j, k2));
            let u = ds.stores[j].locks[k2];
            assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
            assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
            assert(ds_.stores[j].mins == ds.stores[j].mins);
        }
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [T4a] The prewrite of a pessimistic lock composes: the lock and its mark are the key's store's; only the mark
/// goes (the lock, its minimum and its conflict point stay).
#[verifier::rlimit(40)]
proof fn lemma_compose_prewrite_pess(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is PrewritePessimistic,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::PrewritePessimistic { txn: t, key: k } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(s.locks.dom().contains(k) && s.locks[k] == t && s.pess.dom().contains(k));
    assert(ds.stores[home_of(cfg, k)].locks.dom().contains(k));
    assert(g.locks.dom().contains(k));
    assert(g.locks[k] == ds.stores[home_of(cfg, k)].locks[k]);
    assert(g.locks.dom().contains(k) && g.locks[k] == t);
    assert(g.pess.dom().contains(k));
    assert(enabled(c, g, label.action));
    assert(s_.pess == s.pess.remove(k));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.pess.dom().contains(k2) implies s_.locks.dom().contains(k2) && cfg.pessimistic.contains(s_.locks[k2]) by {
            assert(s.pess.dom().contains(k2));
        }
    }
    lemma_update_chars(cfg, ds, i, s_);
    lemma_pess_at(cfg, ds, i, s_, k, 0);
    lemma_pess_frame(cfg, ds, i, s_, k);
    assert(g_.pess == g.pess.remove(k));
    assert(g_.cp == g.cp);
    assert(g_.locks =~= g.locks);
    assert(g_.mins =~= g.mins);
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_ == apply(c, g, label.action));
    lemma_pess_partition(cfg, ds, i, s_);
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
        assert(ds_.stores[j].mins == ds.stores[j].mins);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [T4a] The async prewrite of a pessimistic lock composes: `PrewriteAsync`'s minimum clauses (the reads at the key
/// are its store's, the fallback the evidence), above the conflict point (the lock's mark); the recorded minimum joins
/// the composed `mins`; on the primary the floor is raised to the minimum, which is at least the lock's minimum,
/// `lower[t]` (`lock_min_ok`).
#[verifier::rlimit(60)]
proof fn lemma_compose_prewrite_pess_async(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is PrewritePessimisticAsync,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    let ev = label.ev;
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::PrewritePessimisticAsync { txn: t, key: k, min } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(s.locks.dom().contains(k) && s.locks[k] == t && s.pess.dom().contains(k));
    assert(ds.stores[home_of(cfg, k)].locks.dom().contains(k));
    assert(g.locks.dom().contains(k));
    assert(g.locks[k] == ds.stores[home_of(cfg, k)].locks[k]);
    assert(g.locks.dom().contains(k) && g.locks[k] == t);
    assert(g.pess.dom().contains(k) && g.pess[k] == s.pess[k]);
    if c[t].data_keys.contains(k) && !ev.fallen_back {
        assert forall|r: Read| #[trigger] g.reads.contains(r) && r.key == k implies min > r.ts by {
            assert(s.reads.contains(r));
        }
    }
    assert(enabled(c, g, label.action));
    // the lock carries no minimum (`pess_wf`), and its own is `lower[t]` on the primary
    assert(!g.mins.dom().contains(k)) by { assert(pess_wf(c, g)); }
    assert(!s.mins.dom().contains(k));
    assert(lock_min_ok(cfg, ds, i, k));
    assert(s_.pess == s.pess.remove(k) && s_.mins == s.mins.insert(k, min) && s_.locks == s.locks);
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.mins.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i && s_.locks.dom().contains(k2) by {}
        assert forall|k2: int| #[trigger] s_.pess.dom().contains(k2) implies s_.locks.dom().contains(k2) && cfg.pessimistic.contains(s_.locks[k2]) by {
            assert(s.pess.dom().contains(k2));
        }
        assert forall|u: int| #[trigger] s_.pushed.dom().contains(u) implies tx_known(cfg, u) && primary_home(cfg, u) == i by {
            if u == t && k == c[t].primary { assert(primary_home(cfg, t) == home_of(cfg, c[t].primary)); }
        }
    }
    lemma_update_chars(cfg, ds, i, s_);
    lemma_pess_at(cfg, ds, i, s_, k, 0);
    lemma_pess_frame(cfg, ds, i, s_, k);
    assert(g_.pess == g.pess.remove(k));
    assert(g_.cp == g.cp);
    assert(g_.locks =~= g.locks);
    assert(g_.mins =~= g.mins.insert(k, min));
    // the floor: `t`'s own, raised on the primary; every other transaction's as it was
    assert(g.lower.dom().contains(t));
    assert(ds.env.initial_floor.dom().contains(t) && ds.env.initial_floor[t] == c[t].initial_floor);
    assert(g.lower[t] == lower_of(cfg, ds, t));
    assert forall|u: int| #![auto] g.lower.dom().contains(u) && u != t implies g_.lower.dom().contains(u) && g_.lower[u] == g.lower[u] by {
        assert(g_.lower[u] == lower_of(cfg, ds_, u));
        assert(gpushed(cfg, ds_).dom().contains(u) == gpushed(cfg, ds).dom().contains(u)) by {
            if 0 <= primary_home(cfg, u) < cfg.n {
                if primary_home(cfg, u) == i { assert(s_.pushed.dom().contains(u) == s.pushed.dom().contains(u)); }
                else { assert(ds_.stores[primary_home(cfg, u)] == ds.stores[primary_home(cfg, u)]); }
            }
        }
        if gpushed(cfg, ds).dom().contains(u) {
            assert(gpushed(cfg, ds_)[u] == ds_.stores[primary_home(cfg, u)].pushed[u]);
            assert(gpushed(cfg, ds)[u] == ds.stores[primary_home(cfg, u)].pushed[u]);
            if primary_home(cfg, u) == i { assert(s_.pushed[u] == s.pushed[u]); }
        }
    }
    if k == c[t].primary {
        // the lock's minimum is `lower[t]`, the minimum at least it: the push is the minimum
        assert(primary_home(cfg, t) == i);
        assert(s.lock_min[k] == lower_of(cfg, ds, t));
        assert(min >= lower_of(cfg, ds, t));
        assert(gpushed(cfg, ds).dom().contains(t) == s.pushed.dom().contains(t));
        if s.pushed.dom().contains(t) { assert(gpushed(cfg, ds)[t] == s.pushed[t]); assert(s.pushed[t] <= min); }
        assert(pushed_raise(s, t, min) == min);
        assert(s_.pushed == s.pushed.insert(t, min));
        assert(ds_.stores[primary_home(cfg, t)] == s_);
        assert(ds_.stores[primary_home(cfg, t)].pushed.dom().contains(t));
        assert(ds_.stores[primary_home(cfg, t)].pushed[t] == min);
        assert(gpushed(cfg, ds_).dom().contains(t));
        assert(gpushed(cfg, ds_)[t] == min);
        assert(min >= c[t].initial_floor);
        assert(lower_of(cfg, ds_, t) == min);
        assert(g_.lower.dom().contains(t) && g_.lower[t] == raise(g.lower[t], min));
        assert(g_.lower =~= g.lower.insert(t, raise(g.lower[t], min)));
    } else {
        assert(s_.pushed == s.pushed);
        assert(gpushed(cfg, ds_).dom().contains(t) == gpushed(cfg, ds).dom().contains(t)) by {
            if 0 <= primary_home(cfg, t) < cfg.n {
                if primary_home(cfg, t) != i { assert(ds_.stores[primary_home(cfg, t)] == ds.stores[primary_home(cfg, t)]); }
            }
        }
        if gpushed(cfg, ds).dom().contains(t) {
            assert(gpushed(cfg, ds_)[t] == ds_.stores[primary_home(cfg, t)].pushed[t]);
            assert(gpushed(cfg, ds)[t] == ds.stores[primary_home(cfg, t)].pushed[t]);
            if primary_home(cfg, t) == i { assert(s_.pushed[t] == s.pushed[t]); }
            else { assert(ds_.stores[primary_home(cfg, t)] == ds.stores[primary_home(cfg, t)]); }
        }
        assert(g_.lower[t] == g.lower[t]);
        assert(g_.lower =~= g.lower);
    }
    assert(g_ == apply(c, g, label.action));
    // the partition
    lemma_pess_partition(cfg, ds, i, s_);
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        if j == i && k2 == k {
            assert(ds_.stores[j].lock_min[k2] == min);
            assert(ds_.stores[j].mins.dom().contains(k) && ds_.stores[j].mins[k] == min);
            if k == c[t].primary { assert(lower_of(cfg, ds_, t) == min); }
        } else {
            assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
            assert(lock_min_ok(cfg, ds, j, k2));
            let u = ds.stores[j].locks[k2];
            assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
            assert(ds_.stores[j].mins.dom().contains(k2) == ds.stores[j].mins.dom().contains(k2));
            if ds.stores[j].mins.dom().contains(k2) { assert(ds_.stores[j].mins[k2] == ds.stores[j].mins[k2]); }
            if u == t && k == c[t].primary {
                assert(k2 != c[t].primary);
                assert(lower_of(cfg, ds_, t) >= lower_of(cfg, ds, t));
            } else {
                assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
            }
        }
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// [T4a] The pessimistic rollback composes: the lock and its mark are the key's store's and go together (a
/// pessimistic lock carries no minimum); the primary's goes only unpushed (the local guard), so the pushes keep
/// their primaries.
#[verifier::rlimit(40)]
proof fn lemma_compose_pess_rollback(cfg: TCfg, ds: DState, i: int, label: TLabel, s_: Proj)
    requires
        tcfg_ok(cfg), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)),
        0 <= i < cfg.n + 1,
        local_cert(cfg, i, node_at(ds, i), s_, label),
        ev_ok(cfg, global(cfg, ds), label),
        label.action is PessimisticRollback,
    ensures
        enabled(cfg.c, global(cfg, ds), label.action),
        global(cfg, update_node(ds, i, s_)) == apply(cfg.c, global(cfg, ds), label.action),
        partition_ok(cfg, update_node(ds, i, s_)),
{
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
    lemma_global_chars(cfg, ds);
    match label.action {
        Action::PessimisticRollback { txn: t, key: k } => {
    assert(i == home_of(cfg, k) && i < cfg.n);
    assert(hosted(cfg, k));
    assert(s == ds.stores[i]);
    assert(s.locks.dom().contains(k) && s.locks[k] == t && s.pess.dom().contains(k));
    assert(ds.stores[home_of(cfg, k)].locks.dom().contains(k));
    assert(g.locks.dom().contains(k));
    assert(g.locks[k] == ds.stores[home_of(cfg, k)].locks[k]);
    assert(g.locks.dom().contains(k) && g.locks[k] == t);
    assert(g.pess.dom().contains(k));
    assert(enabled(c, g, label.action));
    assert(!g.mins.dom().contains(k)) by { assert(pess_wf(c, g)); }
    assert(!s.mins.dom().contains(k));
    assert(s_.mins =~= s.mins);
    assert(s_.locks == s.locks.remove(k) && s_.pess == s.pess.remove(k));
    assert(store_ok(cfg, s_, i)) by {
        assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i by {}
        assert forall|k2: int| #[trigger] s_.mins.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i && s_.locks.dom().contains(k2) by {
            assert(s.mins.dom().contains(k2));
        }
        assert forall|k2: int| #[trigger] s_.pess.dom().contains(k2) implies s_.locks.dom().contains(k2) && cfg.pessimistic.contains(s_.locks[k2]) by {
            assert(s.pess.dom().contains(k2));
        }
    }
    lemma_update_chars(cfg, ds, i, s_);
    lemma_pess_at(cfg, ds, i, s_, k, 0);
    lemma_pess_frame(cfg, ds, i, s_, k);
    assert(g_.pess == g.pess.remove(k));
    assert(g_.cp == g.cp);
    assert(g_.locks =~= g.locks.remove(k));
    assert(g_.mins =~= g.mins);
    lemma_store_fields_same_tx(cfg, ds, ds_, i);
    assert(g_.lower =~= g.lower);
    assert(g_ == apply(c, g, label.action));
    // the partition: a pushed transaction's primary lock stays (the rolled-back primary is unpushed: [T4c] `store_ok`, a
    // push skips a pessimistic primary)
    assert(store_ok(cfg, s, i));
    assert forall|u: int| #[trigger] s.pushed.dom().contains(u)
        && s.locks.dom().contains(c[u].primary) && s.locks[c[u].primary] == u
        && !s.commits.dom().contains(u) && !s.aborted.contains(u)
        implies s_.locks.dom().contains(c[u].primary) && s_.locks[c[u].primary] == u by {
        if c[u].primary == k {
            assert(u == t);
            assert(!(s.pess.dom().contains(c[u].primary) && s.locks[c[u].primary] == u));
        }
    }
    lemma_pess_partition(cfg, ds, i, s_);
    assert forall|j: int, k2: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].locks.dom().contains(k2) implies lock_min_ok(cfg, ds_, j, k2) by {
        assert(ds.stores[j].locks.dom().contains(k2) && ds.stores[j].locks[k2] == ds_.stores[j].locks[k2]);
        assert(lock_min_ok(cfg, ds, j, k2));
        let u = ds.stores[j].locks[k2];
        assert(lower_of(cfg, ds_, u) == lower_of(cfg, ds, u));
        assert(ds_.stores[j].lock_min[k2] == ds.stores[j].lock_min[k2]);
        assert(ds_.stores[j].mins == ds.stores[j].mins);
    }
    assert(partition_ok(cfg, ds_));
        }
        _ => { assert(false); }
    }
}

/// The per-transaction (primary-store) fields of the composed state are unchanged when store `i`'s
/// per-transaction projection is.
proof fn lemma_store_fields_same_tx(cfg: TCfg, ds: DState, ds_: DState, i: int)
    requires
        stores_ok(cfg, ds), stores_ok(cfg, ds_), 0 <= i < cfg.n, ds_.env == ds.env,
        forall|j: int| 0 <= j < cfg.n && j != i ==> #[trigger] ds_.stores[j] == ds.stores[j],
        ds_.stores[i].commits == ds.stores[i].commits, ds_.stores[i].aborted == ds.stores[i].aborted,
        ds_.stores[i].pushed == ds.stores[i].pushed, ds_.stores[i].commit_auth == ds.stores[i].commit_auth,
        ds_.stores[i].abort_auth == ds.stores[i].abort_auth,
        ds_.stores[i].decided == ds.stores[i].decided, // [T3b-4]
    ensures ({
        let g = global(cfg, ds);
        let g_ = global(cfg, ds_);
        &&& gdecided(cfg, ds_) =~= gdecided(cfg, ds)
        &&& g_.commits =~= g.commits
        &&& g_.aborted =~= g.aborted
        &&& g_.commit_auth =~= g.commit_auth
        &&& g_.abort_auth =~= g.abort_auth
        &&& gpushed(cfg, ds_) =~= gpushed(cfg, ds)
    }),
{
    lemma_global_chars(cfg, ds);
    lemma_global_chars(cfg, ds_);
    let g = global(cfg, ds);
    let g_ = global(cfg, ds_);
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] ds_.stores[j].commits == ds.stores[j].commits
        && ds_.stores[j].aborted == ds.stores[j].aborted && ds_.stores[j].pushed == ds.stores[j].pushed
        && ds_.stores[j].commit_auth == ds.stores[j].commit_auth && ds_.stores[j].abort_auth == ds.stores[j].abort_auth by {}
    assert forall|t: int| #![auto] g_.commits.dom().contains(t) == g.commits.dom().contains(t)
        && (g_.commits.dom().contains(t) ==> g_.commits[t] == g.commits[t]) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].commits == ds.stores[primary_home(cfg, t)].commits); }
    }
    assert forall|t: int| g_.aborted.contains(t) == g.aborted.contains(t) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].aborted == ds.stores[primary_home(cfg, t)].aborted); }
    }
    assert forall|t: int| #![auto] g_.commit_auth.dom().contains(t) == g.commit_auth.dom().contains(t)
        && (g_.commit_auth.dom().contains(t) ==> g_.commit_auth[t] == g.commit_auth[t]) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].commit_auth == ds.stores[primary_home(cfg, t)].commit_auth); }
    }
    assert forall|t: int| g_.abort_auth.contains(t) == g.abort_auth.contains(t) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].abort_auth == ds.stores[primary_home(cfg, t)].abort_auth); }
    }
    assert forall|t: int| #![auto] gpushed(cfg, ds_).dom().contains(t) == gpushed(cfg, ds).dom().contains(t)
        && (gpushed(cfg, ds_).dom().contains(t) ==> gpushed(cfg, ds_)[t] == gpushed(cfg, ds)[t]) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].pushed == ds.stores[primary_home(cfg, t)].pushed); }
    }
    // [T3b-4] the decisions, as the commits
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] ds_.stores[j].decided == ds.stores[j].decided by {}
    assert forall|t: int| #![auto] gdecided(cfg, ds_).dom().contains(t) == gdecided(cfg, ds).dom().contains(t)
        && (gdecided(cfg, ds_).dom().contains(t) ==> gdecided(cfg, ds_)[t] == gdecided(cfg, ds)[t]) by {
        if 0 <= primary_home(cfg, t) < cfg.n { assert(ds_.stores[primary_home(cfg, t)].decided == ds.stores[primary_home(cfg, t)].decided); }
    }
    assert(gdecided(cfg, ds_) =~= gdecided(cfg, ds));
}

/// The per-key fields other than the locks are unchanged when store `i`'s are.
proof fn lemma_store_fields_same_key(cfg: TCfg, ds: DState, ds_: DState, i: int)
    requires
        stores_ok(cfg, ds), stores_ok(cfg, ds_), 0 <= i < cfg.n, ds_.env == ds.env,
        forall|j: int| 0 <= j < cfg.n && j != i ==> #[trigger] ds_.stores[j] == ds.stores[j],
        ds_.stores[i].installed == ds.stores[i].installed, ds_.stores[i].rollback == ds.stores[i].rollback,
        ds_.stores[i].reads == ds.stores[i].reads, ds_.stores[i].mins == ds.stores[i].mins,
    ensures ({
        let g = global(cfg, ds);
        let g_ = global(cfg, ds_);
        &&& g_.installed =~= g.installed
        &&& g_.mins =~= g.mins
        &&& g_.rollback =~= g.rollback
        &&& g_.reads =~= g.reads
    }),
{
    lemma_global_chars(cfg, ds);
    lemma_global_chars(cfg, ds_);
    let g = global(cfg, ds);
    let g_ = global(cfg, ds_);
    assert forall|k: int| #![auto] g_.mins.dom().contains(k) == g.mins.dom().contains(k)
        && (g_.mins.dom().contains(k) ==> g_.mins[k] == g.mins[k]) by {
        if hosted(cfg, k) { assert(ds_.stores[home_of(cfg, k)].mins == ds.stores[home_of(cfg, k)].mins); }
    }
    assert(g_.mins =~= g.mins);
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] ds_.stores[j].installed == ds.stores[j].installed
        && ds_.stores[j].rollback == ds.stores[j].rollback && ds_.stores[j].reads == ds.stores[j].reads by {}
    assert forall|p: (int, int)| g_.installed.contains(p) == g.installed.contains(p) by {
        if hosted(cfg, p.1) { assert(ds_.stores[home_of(cfg, p.1)].installed == ds.stores[home_of(cfg, p.1)].installed); }
    }
    assert forall|p: (int, int)| g_.rollback.contains(p) == g.rollback.contains(p) by {
        if hosted(cfg, p.1) { assert(ds_.stores[home_of(cfg, p.1)].rollback == ds.stores[home_of(cfg, p.1)].rollback); }
    }
    assert forall|r: Read| g_.reads.contains(r) == g.reads.contains(r) by {
        if hosted(cfg, r.key) { assert(ds_.stores[home_of(cfg, r.key)].reads == ds.stores[home_of(cfg, r.key)].reads); }
    }
}

// ---------------------------------------------------------------------------------------------------
// The theorem, in the spec's terms: a composed behaviour is a behaviour of `model.rs`
// ---------------------------------------------------------------------------------------------------

/// The states of the composed behaviour, read as spec states.
pub open spec fn spec_states(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<State> {
    Seq::new((sched.len() + 1) as nat, |k: int| global(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, k)))
}

/// The spec action each schedule entry takes (chosen from `dnext`).
pub open spec fn spec_actions(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<Action> {
    Seq::new(sched.len() as nat, |k: int|
        choose|a: Action| #[trigger] step(cfg.c, global(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, k)),
            global(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, k + 1)), a))
}

/// Certified node logs under a causal schedule are a behaviour of the spec, so the spec's safety
/// invariant holds at every composed state (the spec's `theorem_safety`, not re-proved).
pub proof fn theorem_compose_tikv(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires
        gc::certs_ok::<TikvP>(cfg, logs), gc::sched_ok::<TikvP>(cfg, logs, sched), gc::causal::<TikvP>(cfg, logs, sched),
    ensures
        behavior(cfg.c, spec_states(cfg, logs, sched), spec_actions(cfg, logs, sched)),
        forall|k: int| 0 <= k <= sched.len() ==> inv(cfg.c, #[trigger] spec_states(cfg, logs, sched)[k]),
{
    gc::theorem_compose::<TikvP>(cfg, logs, sched);
    lemma_global_init(cfg);
    let states = spec_states(cfg, logs, sched);
    let actions = spec_actions(cfg, logs, sched);
    let b = gc::behavior_of::<TikvP>(cfg, logs, sched);
    assert(states[0] == initial());
    assert forall|k: int| 0 <= k < actions.len() implies step(cfg.c, states[k], states[k + 1], actions[k]) by {
        assert(TikvP::dnext(cfg, b[k], b[k + 1]));
        assert(b[k] == gc::ds_at::<TikvP>(cfg, logs, sched, k));
        assert(b[k + 1] == gc::ds_at::<TikvP>(cfg, logs, sched, k + 1));
    }
    assert(behavior(cfg.c, states, actions));
    assert forall|k: int| 0 <= k <= sched.len() implies inv(cfg.c, #[trigger] states[k]) by {
        theorem_safety(cfg.c, states, actions, k);
    }
}

} // verus!

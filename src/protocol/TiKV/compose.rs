//! [T0] Composition (docs/ghost-log/tikv/roadmap.md §3.1, §3.4): the stores' logs and the environment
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
pub open spec fn f_rollback(s: Proj) -> Set<(int, int)> { s.rollback }
pub open spec fn f_reads(s: Proj) -> Set<Read> { s.reads }
pub open spec fn f_commits(s: Proj) -> Map<int, int> { s.commits }
pub open spec fn f_aborted(s: Proj) -> Set<int> { s.aborted }
pub open spec fn f_pushed(s: Proj) -> Map<int, int> { s.pushed }
pub open spec fn f_commit_auth(s: Proj) -> Map<int, int> { s.commit_auth }
pub open spec fn f_abort_auth(s: Proj) -> Set<int> { s.abort_auth }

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
        tickets: ds.env.tickets,
        commits: gmap(ds, cfg.n, |s: Proj| f_commits(s)),
        aborted: gset(ds, cfg.n, |s: Proj| f_aborted(s)),
        cancelled: ds.env.cancelled,
        commit_auth: gmap(ds, cfg.n, |s: Proj| f_commit_auth(s)),
        abort_auth: gset(ds, cfg.n, |s: Proj| f_abort_auth(s)),
        bypass: ds.env.bypass,
        installed: gmap(ds, cfg.n, |s: Proj| f_installed(s)).dom(),
        rollback: gset(ds, cfg.n, |s: Proj| f_rollback(s)),
        reads: gset(ds, cfg.n, |s: Proj| f_reads(s)),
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
    &&& forall|p: (int, int)| #[trigger] s.installed.dom().contains(p) ==> hosted(cfg, p.1) && home_of(cfg, p.1) == i
    &&& forall|p: (int, int)| #[trigger] s.rollback.contains(p) ==> hosted(cfg, p.1) && home_of(cfg, p.1) == i
    &&& forall|r: Read| #[trigger] s.reads.contains(r) ==> hosted(cfg, r.key) && home_of(cfg, r.key) == i
    &&& forall|t: int| #[trigger] s.commits.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.aborted.contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.pushed.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.commit_auth.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.abort_auth.contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& s.clock == 0 && s.snapshots.is_empty() && s.tickets.dom().is_empty() && s.cancelled.is_empty()
    &&& s.bypass.is_empty() && s.initial_floor.dom().is_empty()
}

/// The environment node holds only the environment projection.
pub open spec fn env_ok(e: Proj) -> bool {
    &&& e.locks.dom().is_empty() && e.installed.dom().is_empty() && e.rollback.is_empty() && e.reads.is_empty()
    &&& e.commits.dom().is_empty() && e.aborted.is_empty() && e.pushed.dom().is_empty()
    &&& e.commit_auth.dom().is_empty() && e.abort_auth.is_empty()
}

pub open spec fn stores_ok(cfg: TCfg, ds: DState) -> bool {
    &&& ds.stores.len() == cfg.n
    &&& forall|i: int| 0 <= i < cfg.n ==> store_ok(cfg, #[trigger] ds.stores[i], i)
}

/// The partition, and the two cross-node facts the local certificates rely on: an installed record's
/// commit timestamp is its transaction's commit (the primary's), and a transaction pushed is a
/// transaction begun.
pub open spec fn partition_ok(cfg: TCfg, ds: DState) -> bool {
    &&& stores_ok(cfg, ds)
    &&& env_ok(ds.env)
    &&& forall|i: int, p: (int, int)| 0 <= i < cfg.n && #[trigger] ds.stores[i].installed.dom().contains(p) ==>
        tx_known(cfg, p.0) && 0 <= primary_home(cfg, p.0) < cfg.n
            && ds.stores[primary_home(cfg, p.0)].commits.dom().contains(p.0)
            && ds.stores[primary_home(cfg, p.0)].commits[p.0] == ds.stores[i].installed[p]
    &&& forall|i: int, t: int| 0 <= i < cfg.n && #[trigger] ds.stores[i].pushed.dom().contains(t) ==>
        ds.env.initial_floor.dom().contains(t)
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
    &&& forall|p: (int, int)| #[trigger] g.rollback.contains(p) <==> (hosted(cfg, p.1) && ds.stores[home_of(cfg, p.1)].rollback.contains(p))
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
}

pub proof fn lemma_global_chars(cfg: TCfg, ds: DState)
    requires stores_ok(cfg, ds),
    ensures global_chars(cfg, ds),
{
    let n = cfg.n;
    lemma_gmap(ds, n, |s: Proj| f_locks(s), |k: int| home_of(cfg, k));
    lemma_gmap(ds, n, |s: Proj| f_installed(s), |p: (int, int)| home_of(cfg, p.1));
    lemma_gset(ds, n, |s: Proj| f_rollback(s), |p: (int, int)| home_of(cfg, p.1));
    lemma_gset(ds, n, |s: Proj| f_reads(s), |r: Read| home_of(cfg, r.key));
    lemma_gmap(ds, n, |s: Proj| f_commits(s), |t: int| primary_home(cfg, t));
    lemma_gset(ds, n, |s: Proj| f_aborted(s), |t: int| primary_home(cfg, t));
    lemma_gmap(ds, n, |s: Proj| f_pushed(s), |t: int| primary_home(cfg, t));
    lemma_gmap(ds, n, |s: Proj| f_commit_auth(s), |t: int| primary_home(cfg, t));
    lemma_gset(ds, n, |s: Proj| f_abort_auth(s), |t: int| primary_home(cfg, t));
    let g = global(cfg, ds);
    assert forall|k: int| #[trigger] g.locks.dom().contains(k) implies hosted(cfg, k) by {
        assert(ds.stores[home_of(cfg, k)].locks.dom().contains(k));
    }
    assert forall|p: (int, int)| #[trigger] g.installed.contains(p) implies hosted(cfg, p.1) by {
        assert(ds.stores[home_of(cfg, p.1)].installed.dom().contains(p));
    }
    assert forall|p: (int, int)| #[trigger] g.rollback.contains(p) implies hosted(cfg, p.1) by {
        assert(ds.stores[home_of(cfg, p.1)].rollback.contains(p));
    }
    assert forall|r: Read| #[trigger] g.reads.contains(r) implies hosted(cfg, r.key) by {
        assert(ds.stores[home_of(cfg, r.key)].reads.contains(r));
    }
}

// ---------------------------------------------------------------------------------------------------
// Evidence: what a label claims of the world outside its node, checked on the composed state
// ---------------------------------------------------------------------------------------------------

pub open spec fn ev_ok(cfg: TCfg, g: State, label: TLabel) -> bool {
    match label.action {
        Action::Prewrite { txn: t, .. } => {
            &&& (label.ev.begun ==> g.lower.dom().contains(t))
            &&& (label.ev.decided_against ==> g.aborted.contains(t) || g.cancelled.contains(t))
        },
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
    assert(g.commits =~= Map::<int, int>::empty());
    assert(g.aborted =~= Set::<int>::empty());
    assert(g.commit_auth =~= Map::<int, int>::empty());
    assert(g.abort_auth =~= Set::<int>::empty());
    assert(g.installed =~= Set::<(int, int)>::empty());
    assert(g.rollback =~= Set::<(int, int)>::empty());
    assert(g.reads =~= Set::<Read>::empty());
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
    ensures ({
        let g = global(cfg, ds);
        let g_ = global(cfg, ds_);
        &&& g_.installed =~= g.installed
        &&& g_.rollback =~= g.rollback
        &&& g_.reads =~= g.reads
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
    assert forall|p: (int, int)| g_.installed.contains(p) == g.installed.contains(p) by {
        if hosted(cfg, p.1) { assert(ds_.stores[home_of(cfg, p.1)].installed == ds.stores[home_of(cfg, p.1)].installed); }
    }
    assert(g_.installed =~= g.installed);
    assert forall|p: (int, int)| g_.rollback.contains(p) == g.rollback.contains(p) by {
        if hosted(cfg, p.1) { assert(ds_.stores[home_of(cfg, p.1)].rollback == ds.stores[home_of(cfg, p.1)].rollback); }
    }
    assert(g_.rollback =~= g.rollback);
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
}

/// The lift (roadmap §3.4): `local_cert` on node `i` with `ev_ok` on the composed state is the spec's
/// `step`, and the partition is kept.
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
    let c = cfg.c;
    let g = global(cfg, ds);
    let ds_ = update_node(ds, i, s_);
    let g_ = global(cfg, ds_);
    let s = node_at(ds, i);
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
            assert(partition_ok(cfg, ds_));
        },
        Action::Snapshot { ts } => {
            assert(i == cfg.n);
            assert(ds_.stores == ds.stores);
            assert(enabled(c, g, label.action));
            lemma_store_fields_same(cfg, ds, ds_);
            lemma_global_chars(cfg, ds_);
            assert(g_.locks =~= g.locks);
            assert(g_.lower =~= g.lower);
            assert(g_ == apply(c, g, label.action));
            assert(partition_ok(cfg, ds_));
        },
        Action::Prewrite { txn: t, key: k } => {
            // a store: the lock, the installed versions and the rollback of `k` are its own; `lower[t]`'s
            // existence and the decision against `t` are the request's evidence; the commit of every
            // installed version is the timestamp the record carries (the partition's cross-node fact)
            assert(i == home_of(cfg, k) && i < cfg.n);
            assert(hosted(cfg, k));
            assert(s == ds.stores[i]);
            assert(!g.locks.dom().contains(k));
            assert(!g.installed.contains((t, k)));
            assert(!g.rollback.contains((t, k)) || ((g.aborted.contains(t) || g.cancelled.contains(t)) && k != c[t].primary));
            assert forall|u: int| #![auto] g.installed.contains((u, k)) implies g.commits[u] < t by {
                assert(s.installed.dom().contains((u, k)));
                assert(s.installed[(u, k)] < t);
                assert(ds.stores[primary_home(cfg, u)].commits[u] == s.installed[(u, k)]);
                assert(g.commits.dom().contains(u));
            }
            assert(enabled(c, g, label.action));
            // the partition after: only store `i`'s lock map changed, by one hosted key
            assert(store_ok(cfg, s_, i)) by {
                assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies hosted(cfg, k2) && home_of(cfg, k2) == i by {}
            }
            assert forall|j: int| 0 <= j < cfg.n implies store_ok(cfg, #[trigger] ds_.stores[j], j) by {}
            assert(stores_ok(cfg, ds_));
            lemma_store_fields_same(cfg, ds, ds_);
            lemma_global_chars(cfg, ds_);
            assert(g_.locks =~= g.locks.insert(k, t)) by {
                assert forall|k2: int| #![auto] g_.locks.dom().contains(k2) || g.locks.insert(k, t).dom().contains(k2) implies
                    g_.locks.dom().contains(k2) == g.locks.insert(k, t).dom().contains(k2)
                    && (g_.locks.dom().contains(k2) ==> g_.locks[k2] == g.locks.insert(k, t)[k2]) by {
                    if k2 != k {
                        if hosted(cfg, k2) && home_of(cfg, k2) == i {
                            assert(ds_.stores[i].locks.dom().contains(k2) == s.locks.dom().contains(k2));
                        }
                    }
                }
            }
            assert(g_.lower =~= g.lower);
            assert(g_ == apply(c, g, label.action));
            assert forall|j: int, p: (int, int)| 0 <= j < cfg.n && #[trigger] ds_.stores[j].installed.dom().contains(p) implies
                tx_known(cfg, p.0) && 0 <= primary_home(cfg, p.0) < cfg.n
                    && ds_.stores[primary_home(cfg, p.0)].commits.dom().contains(p.0)
                    && ds_.stores[primary_home(cfg, p.0)].commits[p.0] == ds_.stores[j].installed[p] by {
                assert(ds_.stores[j].installed == ds.stores[j].installed);
                assert(ds_.stores[primary_home(cfg, p.0)].commits == ds.stores[primary_home(cfg, p.0)].commits);
            }
            assert forall|j: int, u: int| 0 <= j < cfg.n && #[trigger] ds_.stores[j].pushed.dom().contains(u) implies
                ds_.env.initial_floor.dom().contains(u) by {
                assert(ds_.stores[j].pushed == ds.stores[j].pushed);
            }
            assert(partition_ok(cfg, ds_));
        },
        _ => { assert(false); },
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

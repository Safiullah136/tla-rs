//! [T-slice] A store's run composed with the environment's (acceptance point 1 of roadmap §5). The store contract
//! (`store.rs`) keeps, beside the store's history, the environment node's log and the schedule of the run so far,
//! composed (`protocol::TiKV::compose_ext`); every append — a batch's segments, a read's, the primary's reply, the
//! TSO's and the client's actions — extends the run by segments whose evidence holds in the run's state. This
//! module gives the evidence of the slice's labels from the run's state (`lemma_run_state`: the single-store
//! configuration's composed state, field by field) and the folded logs of the bridges composed.

use vstd::prelude::*;
use crate::protocol::TiKV::model::{Action, State, inv, pending, all_locked, owns, all_mins, fallen_back, Read};
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, TLabel, Ev, Entry, no_ev, replay, log_inv, fully_closed, action_seg, lemma_action_seg, home_of,
    local_guard, local_apply, local_cert, primary_home, is_env, tcfg_ok, proj_init};
use crate::protocol::TiKV::compose::{DState, global, node_at, update_node, ev_ok, partition_ok, tx_known, gmap, gset, lower_of, gpushed,
    f_locks, f_commits, f_aborted, f_pushed, f_commit_auth};
use crate::protocol::TiKV::compose_ext::{composed, final_state, ends_closed, ext_logs, lemma_extend, lemma_final_replay, lemma_final_inv, lemma_composed_init};
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded};
use crate::ports::tikv::surface::views::{MvccView, view_ok, TTL_BOUND};
use crate::ports::tikv::surface::couple::{mine, couple, store_facts, fresh_at, fresh_start, commit_chain, commit_label, commit_action,
    commit_ev, prewrite_label, prewrite_async_label, read_label, untouched};
use crate::ports::tikv::surface::segments::{commit_log, prewrite_log, lemma_commit_segments, lemma_prewrite_segments, keys_hosted,
    prewrite_log_async, prewrite_log_async_base, lemma_prewrite_segments_async, async_writes, classic_writes, fb_writes, fb_witness,
    muts_hosted, floor_of, prewrite_writes};
use crate::ports::tikv::surface::abort::{fence_outcome, fence_log, fence_stages, fence_witness, fence_label, lemma_fence_segments, csl_hosted, csl_log, csl_sched, csl_stages, lemma_csl_chain_segments, lemma_csl_outcome_stable}; // [T3b-3]
use crate::ports::tikv::surface::couple::lock_txn;
use crate::ports::tikv::surface::couple::{decided_at, decided_commit}; // [T3b-4 step 2b]
use crate::ports::tikv::surface::views::lock_at;
use crate::ports::tikv::storage::txn::commands::check_secondary_locks::{SecondaryLockStatus, csl_chain, csl_key_outcome}; // [T3b-3]
use crate::ports::tikv::surface::abort::{cleanup_outcome, cleanup_log, cleanup_sched, cu_stages, cu_witness, abort_label, abort_ev, collapse_label,
    lemma_cleanup_segments, rollback_shape_outcome, rb_log, rb_stages, rb_witness, lemma_rollback_segments, check_outcome, ck_log, ck_stages,
    ck_rollback, ck_pushes, lemma_check_is_rollback, lemma_check_segments, push_label, rollback_chain, rollback_log, rollback_sched, rb_run_view,
    lemma_rollback_chain_segments, lemma_cleanup_outcome_stable, cleanup_outcome_at, resolve_chain, resolve_log, resolve_sched, rl_hosted, rl_fresh, rl_fresh_of,
    rl_key, rl_txn, rl_cts, rl_old, resolve_outcome_at, lemma_resolve_chain_segments, lemma_commit_outcome_stable};
use crate::ports::tikv::txn_types::Lock;
use crate::ports::tikv::surface::couple::{lock_floor, lemma_untouched};
use crate::ports::tikv::storage::TxnStatus;
use crate::ports::tikv::surface::store::{read_log, read_admitted, store_inv, lemma_read_log_inv};
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::txn_types::{Key, Mutation, OldValue, TimeStamp, TsSet, ts_set_has};

verus! {

broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM] `coupled` is `view_ok` and the Couple

// ---------------------------------------------------------------------------------------------------
// The single-store run
// ---------------------------------------------------------------------------------------------------

/// The slice's configuration: one store (index 0) and the environment node (index 1). [T4c] Pessimistic transactions
/// admitted (the clause `cfg.pessimistic` empty, T4a's, lifted).
/// [MS-1b] (Kept for the harness's one-store configurations.) One store and the environment.
pub open spec fn single(cfg: TCfg) -> bool { tcfg_ok(cfg) && cfg.n == 1 }

/// [MS-2] The run's logs by store index: this store's at `si`, the other stores' in index order (`others`, `si`
/// skipped), the environment's at `n`.
pub open spec fn run_logs(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>) -> Seq<Seq<Entry>> {
    Seq::new((cfg.n + 1) as nat, |j: int| node_log(cfg, si, log, env, others, j))
}

/// [MS-2] A schedule entry, as this store's lemmas write it, is a position: 0 this store, 1..n-1 the other stores in
/// order, `n` the environment; the composed run's schedule is the positions' store indices (`sched_idx`). So the
/// segment builders (`commit_sched`, ...) say "this store" without naming its index.
pub open spec fn pos_idx(cfg: TCfg, si: int, p: int) -> int {
    if p == 0 { si } else if p == cfg.n { cfg.n } else if p - 1 < si { p - 1 } else { p }
}
pub open spec fn sched_idx(cfg: TCfg, si: int, sched: Seq<int>) -> Seq<int> {
    Seq::new(sched.len(), |k: int| pos_idx(cfg, si, sched[k]))
}

/// [MS-1b] The log of node `j` of the run, as this store sees it (`run_logs`'s entry).
pub open spec fn node_log(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, j: int) -> Seq<Entry> {
    if j == cfg.n { env } else { store_log(cfg, si, log, others, j) }
}
/// [MS-1c] The log of store `j` ([MS-2] this store at `si`, the others in index order): what the cross-store evidence
/// reads; the environment's log plays no part, so the evidence is kept syntactically across the environment's events.
pub open spec fn store_log(cfg: TCfg, si: int, log: Seq<Entry>, others: Seq<Seq<Entry>>, j: int) -> Seq<Entry> {
    if j == si { log } else if j < si { others[j] } else { others[j - 1] }
}
/// [MS-1b] The projection of the store hosting key `k`, and of the store hosting `t`'s primary.
pub open spec fn home_proj(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, k: int) -> Proj {
    replay(store_log(cfg, si, log, others, home_of(cfg, k)))
}
pub open spec fn prim_proj(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int) -> Proj {
    replay(store_log(cfg, si, log, others, primary_home(cfg, t)))
}

/// [MS-1b] The client's claims at the TSO's issue of `t`'s commit timestamp, at the stores: `t` pending and unpushed at
/// its primary's store; every key of `t` locked by `t` at its home, with no minimum (the client asks the TSO only after
/// a fallback, host-contract.md); [T4c-H3h] a pessimistic transaction's conversion claim (`pess_issue_ok`).
pub open spec fn issue_premises(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int, ts: int) -> bool {
    &&& !prim_proj(cfg, si, log, env, others, t).commits.dom().contains(t) && !prim_proj(cfg, si, log, env, others, t).aborted.contains(t)
    &&& !prim_proj(cfg, si, log, env, others, t).pushed.dom().contains(t)
    &&& forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==>
        home_proj(cfg, si, log, env, others, k).locks.dom().contains(k) && home_proj(cfg, si, log, env, others, k).locks[k] == t
    &&& no_async_lock(cfg, si, log, env, others, t)
    &&& cfg.pessimistic.contains(t) ==> pess_issue_ok(cfg, si, log, env, others, t, ts)
}

/// [MS-1b] No lock of `t` carries a minimum, at any key `t` may lock (a lock of `t` is on a key it writes or a lockable
/// one, `wf`), at the key's home: the classic line's client contract at the TSO's issue and at a cancellation.
pub open spec fn no_async_lock(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int) -> bool {
    forall|k: int| (cfg.c[t].keys.contains(k) || cfg.c[t].lockable.contains(k))
        && #[trigger] home_proj(cfg, si, log, env, others, k).locks.dom().contains(k) && home_proj(cfg, si, log, env, others, k).locks[k] == t
        ==> !home_proj(cfg, si, log, env, others, k).mins.dom().contains(k)
}

/// [MS-1c] The cross-store evidence, read off the primary's store (the client's knowledge of the primary's reply:
/// `ObserveStatus`, the resolver's status check): the commit authority, the abort authority, the decision; and a fence
/// of `t` at any store (`check_secondary_locks`' record at a secondary, wherever it lives).
pub open spec fn prim_log(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int) -> Seq<Entry> {
    store_log(cfg, si, log, others, primary_home(cfg, t))
}
pub open spec fn prim_authorized(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int, cts: int) -> bool {
    authorized(prim_log(cfg, si, log, env, others, t), t, cts)
}
pub open spec fn prim_abort_auth(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int) -> bool {
    replay(prim_log(cfg, si, log, env, others, t)).abort_auth.contains(t)
}
pub open spec fn prim_decided_at(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int, cts: int) -> bool {
    decided_at(replay(prim_log(cfg, si, log, env, others, t)), t, cts)
}
pub open spec fn fenced_any(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int) -> bool {
    exists|j: int| 0 <= j < cfg.n && fenced_at(#[trigger] store_log(cfg, si, log, others, j), t)
}

/// [MS-1c] The cross-store evidence is kept across a step of this store that keeps its abort authority and grows its
/// commit authority and its decisions: the primary's store is this one (the frame) or another (untouched).
pub proof fn lemma_prim_evidence_kept(cfg: TCfg, si: int, log0: Seq<Entry>, log1: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int, cts: int)
    requires
        forall|u: int, c: int| #[trigger] authorized(log0, u, c) ==> authorized(log1, u, c),
        // [DS-W6] the abort authority only grows (a status segment of a rolled-back transaction adds to it)
        forall|u: int| #[trigger] replay(log0).abort_auth.contains(u) ==> replay(log1).abort_auth.contains(u),
        forall|u: int, c: int| #[trigger] decided_at(replay(log0), u, c) ==> decided_at(replay(log1), u, c),
    ensures
        prim_authorized(cfg, si, log0, env, others, t, cts) ==> prim_authorized(cfg, si, log1, env, others, t, cts),
        prim_abort_auth(cfg, si, log0, env, others, t) ==> prim_abort_auth(cfg, si, log1, env, others, t),
        replay(log1).abort_auth == replay(log0).abort_auth ==> prim_abort_auth(cfg, si, log1, env, others, t) == prim_abort_auth(cfg, si, log0, env, others, t),
        prim_decided_at(cfg, si, log0, env, others, t, cts) ==> prim_decided_at(cfg, si, log1, env, others, t, cts),
        commit_evidence_at(cfg, si, log0, env, others, t, cts) ==> commit_evidence_at(cfg, si, log1, env, others, t, cts),
{
    if primary_home(cfg, t) == si {
        assert(prim_log(cfg, si, log0, env, others, t) == log0 && prim_log(cfg, si, log1, env, others, t) == log1);
    } else {
        assert(prim_log(cfg, si, log0, env, others, t) == prim_log(cfg, si, log1, env, others, t));
    }
}

/// [MS-1c] A fence at any store stays across a step of this store under which its fences only grow.
pub proof fn lemma_fenced_any_grows(cfg: TCfg, si: int, log0: Seq<Entry>, log1: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int)
    requires forall|p: (int, int)| #[trigger] replay(log0).fence.contains(p) ==> replay(log1).fence.contains(p),
    ensures fenced_any(cfg, si, log0, env, others, t) ==> fenced_any(cfg, si, log1, env, others, t),
{
    if fenced_any(cfg, si, log0, env, others, t) {
        let j = choose|j: int| 0 <= j < cfg.n && fenced_at(#[trigger] store_log(cfg, si, log0, others, j), t);
        if j == si { // [MS-2] this store
            let k2 = choose|k2: int| #[trigger] replay(log0).fence.contains((t, k2));
            assert(replay(log1).fence.contains((t, k2)));
            assert(fenced_at(store_log(cfg, si, log1, others, si), t));
        } else {
            assert(store_log(cfg, si, log1, others, j) == store_log(cfg, si, log0, others, j));
        }
    }
}

/// [MS-3] The evidence a transaction carries is kept when the other stores' evidence grows (this store's untouched).
pub proof fn lemma_evidence_kept_others(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others0: Seq<Seq<Entry>>, others1: Seq<Seq<Entry>>, t: int, cts: int)
    requires others_grow(cfg, si, others0, others1), tx_known(cfg, t),
    ensures
        prim_authorized(cfg, si, log, env, others0, t, cts) ==> prim_authorized(cfg, si, log, env, others1, t, cts),
        prim_abort_auth(cfg, si, log, env, others0, t) ==> prim_abort_auth(cfg, si, log, env, others1, t),
        prim_decided_at(cfg, si, log, env, others0, t, cts) ==> prim_decided_at(cfg, si, log, env, others1, t, cts),
        commit_evidence_at(cfg, si, log, env, others0, t, cts) ==> commit_evidence_at(cfg, si, log, env, others1, t, cts),
        fenced_any(cfg, si, log, env, others0, t) ==> fenced_any(cfg, si, log, env, others1, t),
{
    let ph = primary_home(cfg, t);
    assert(cfg.c[t].keys.contains(cfg.c[t].primary)); // a known transaction's primary is hosted (`tcfg_ok`)
    if ph != si {
        let q = others_slot(si, ph);
        assert(store_log(cfg, si, log, others0, ph) == others0[q] && store_log(cfg, si, log, others1, ph) == others1[q]);
        assert(evidence_grows(replay(others0[q]), replay(others1[q])));
    }
    if fenced_any(cfg, si, log, env, others0, t) {
        let j = choose|j: int| 0 <= j < cfg.n && fenced_at(#[trigger] store_log(cfg, si, log, others0, j), t);
        let k2 = choose|k2: int| #[trigger] replay(store_log(cfg, si, log, others0, j)).fence.contains((t, k2));
        if j != si {
            let q = others_slot(si, j);
            assert(store_log(cfg, si, log, others0, j) == others0[q] && store_log(cfg, si, log, others1, j) == others1[q]);
            assert(evidence_grows(replay(others0[q]), replay(others1[q])));
            assert(replay(others1[q]).fence.contains((t, k2)));
        }
        assert(fenced_at(store_log(cfg, si, log, others1, j), t));
    }
}

/// [MS-1b] The other stores hold no lock of `t`: a transaction whose keys are all this store's (the drivers' runs).
pub open spec fn txn_local(cfg: TCfg, si: int, others: Seq<Seq<Entry>>, t: int) -> bool {
    forall|q: int, k: int| 0 <= q < others.len() && #[trigger] replay(others[q]).locks.dom().contains(k) ==> replay(others[q]).locks[k] != t
}

/// The store's history and the environment's log compose under the schedule. Opaque, as `composed`.
/// [T3b-4] The classic run: no async decision recorded yet (`decided` empty), so the composed tickets are the
/// environment's; T3b-4 step 2 (the decision's host hook) lifts the clause with the overlapped-rollback model (T3b-5).
#[verifier::opaque]
pub open spec fn store_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    tcfg_ok(cfg) && 0 <= si < cfg.n && others.len() == cfg.n - 1 // [MS-1b] n stores; [MS-2] this store at `si`
        && composed(cfg, run_logs(cfg, si, log, env, others), sched_idx(cfg, si, sched)) // [T3b-4 step 2] the decisions are in
}

/// The run's composed state.
pub open spec fn run_state(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>) -> DState {
    final_state(cfg, run_logs(cfg, si, log, env, others), sched_idx(cfg, si, sched))
}

/// [T2-3d] The spec's well-formedness at the run's state, read back in the logs' terms (`lemma_final_inv`,
/// `lemma_run_state`): the tickets are injective and never a begun transaction's timestamp; a commit's timestamp is
/// the transaction's ticket. What keeps one command's freshness facts out of another's effect.
pub open spec fn run_wf(cfg: TCfg, i: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>) -> bool {
    let s = replay(log);
    let e = replay(env);
    &&& tcfg_ok(cfg) && others.len() == cfg.n - 1 // [MS-1c] the configuration (a known transaction's primary is hosted)
    &&& forall|t: int, u: int| #![auto] e.tickets.dom().contains(t) && e.tickets.dom().contains(u) && t != u ==> e.tickets[t] != e.tickets[u]
    &&& forall|t: int, u: int| #![auto] e.tickets.dom().contains(t) && e.initial_floor.dom().contains(u) ==> e.tickets[t] != u
    // [T3b-4 step 2] a commit is the transaction's ticket: the environment's, or its own decision
    &&& forall|t: int| #[trigger] s.commits.dom().contains(t) ==>
        (s.decided.dom().contains(t) && s.commits[t] == s.decided[t]) || (e.tickets.dom().contains(t) && s.commits[t] == e.tickets[t])
    &&& forall|t: int| #[trigger] e.tickets.dom().contains(t) ==> !s.decided.dom().contains(t)
    &&& forall|t: int| #[trigger] s.decided.dom().contains(t) ==> t < s.decided[t] && s.commits.dom().contains(t) && s.commits[t] == s.decided[t]
    // a decided-against transaction began (`authority_sound`: the abort authority is of aborted transactions; `wf`)
    &&& forall|t: int| #[trigger] s.abort_auth.contains(t) ==> e.initial_floor.dom().contains(t)
    &&& forall|t: int| #[trigger] e.cancelled.contains(t) ==> e.initial_floor.dom().contains(t)
    // [T2-4e] an installed record's commit timestamp is its transaction's ticket (`partition_ok`: the commit's, at the
    // transaction's primary store; `wf`: the ticket's, above the start) — [MS-1b] in the local terms: the transaction
    // began and the record is above its start; a rollback record's transaction began (`wf`: it was aborted or
    // cancelled, which began)
    &&& forall|p: (int, int)| #[trigger] s.installed.dom().contains(p) ==> e.initial_floor.dom().contains(p.0) && p.0 < s.installed[p]
    &&& forall|p: (int, int)| #[trigger] s.rollback.contains(p) ==> e.initial_floor.dom().contains(p.0)
    // [T3b-3] a fence's transaction began (`wf`)
    &&& forall|p: (int, int)| #[trigger] s.fence.contains(p) ==> e.initial_floor.dom().contains(p.0)
    // [T3b-5] the lock order (`lock_order`): an installed version of a key a transaction locks is at or below the
    // locker's start timestamp ([T4c] its conflict point: the start, or a pessimistic lock's `for_update_ts`); a ticket is
    // above its transaction (`wf`). What the commit's freshness is read from (`lemma_installed_below_commit`) once decided
    // timestamps may coincide with begun ones.
    &&& forall|k: int, u: int| #![auto] s.locks.dom().contains(k) && s.installed.dom().contains((u, k)) ==> s.installed[(u, k)] <= proj_cpt(s, s.locks[k], k)
    &&& forall|t: int| #[trigger] e.tickets.dom().contains(t) ==> t < e.tickets[t]
    // [T3b-4 step 2b-3] a fenced transaction never commits (`wf`): what keeps the resolver's rollback of an async primary
    // off a decided transaction
    &&& forall|p: (int, int)| #[trigger] s.fence.contains(p) ==> !s.commits.dom().contains(p.0)
    // [C-2] the abort authority is of an aborted transaction, which never commits (`authority_sound`, `wf`): what keeps the
    // resolver's rollback of an async primary on the authority off a decided transaction
    &&& forall|t: int| #[trigger] s.abort_auth.contains(t) ==> !s.commits.dom().contains(t)
    // [MS-1b] a fact of this store's is at its home (the partition, `store_ok`): the keys it hosts, the transactions
    // whose primary it hosts
    &&& forall|k: int| #[trigger] s.locks.dom().contains(k) ==> mine(cfg, i, k)
    &&& forall|k: int| #[trigger] s.mins.dom().contains(k) ==> mine(cfg, i, k)
    &&& forall|k: int| #[trigger] s.pess.dom().contains(k) ==> mine(cfg, i, k)
    &&& forall|p: (int, int)| #[trigger] s.cp.dom().contains(p) ==> mine(cfg, i, p.1)
    &&& forall|p: (int, int)| #[trigger] s.installed.dom().contains(p) ==> mine(cfg, i, p.1)
    &&& forall|p: (int, int)| #[trigger] s.rollback.contains(p) ==> mine(cfg, i, p.1)
    &&& forall|p: (int, int)| #[trigger] s.fence.contains(p) ==> mine(cfg, i, p.1)
    &&& forall|t: int| #[trigger] s.commits.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.aborted.contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.commit_auth.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.abort_auth.contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.decided.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    &&& forall|t: int| #[trigger] s.pushed.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == i
    // [MS-1c] at every store: an abort authority's and a fence's transaction began (the cross-store evidence)
    &&& forall|j: int, t: int| 0 <= j < cfg.n && #[trigger] replay(store_log(cfg, i, log, others, j)).abort_auth.contains(t) ==> e.initial_floor.dom().contains(t)
    &&& forall|j: int, p: (int, int)| 0 <= j < cfg.n && #[trigger] replay(store_log(cfg, i, log, others, j)).fence.contains(p) ==> e.initial_floor.dom().contains(p.0)
    // [MS-1c] a decision at a transaction's primary store is above its start (`wf`: a ticket is)
    &&& forall|t: int| tx_known(cfg, t) && #[trigger] prim_proj(cfg, i, log, env, others, t).decided.dom().contains(t) ==> t < prim_proj(cfg, i, log, env, others, t).decided[t]
}

/// [T4c] The conflict point of `t` at `k` in a store's projection (the spec's `cpt`): a pessimistic acquire's
/// `for_update_ts`, else the start.
pub open spec fn proj_cpt(s: Proj, t: int, k: int) -> int {
    if s.cp.dom().contains((t, k)) { s.cp[(t, k)] } else { t }
}

/// [T4c] The conflict points against the commit timestamps (`pess_wf`: an unaborted transaction's conflict point on a key
/// of its own is below its ticket — the TSO's, or its decision), and the commit authority's transaction not aborted
/// (`authority_sound`, `wf`): what bounds an installed version below a converted lock's commit.
pub open spec fn run_wf_cp(cfg: TCfg, i: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>) -> bool {
    let s = replay(log);
    let e = replay(env);
    &&& forall|t: int, k: int| #![trigger s.cp.dom().contains((t, k)), e.tickets.dom().contains(t)]
        e.tickets.dom().contains(t) && !s.aborted.contains(t) && tx_known(cfg, t) && primary_home(cfg, t) == i && cfg.c[t].keys.contains(k)
        && s.cp.dom().contains((t, k)) ==> s.cp[(t, k)] < e.tickets[t] // [MS-1b] the transaction's status is this store's
    &&& forall|t: int, k: int| #![trigger s.cp.dom().contains((t, k)), s.decided.dom().contains(t)]
        s.decided.dom().contains(t) && !s.aborted.contains(t) && tx_known(cfg, t) && primary_home(cfg, t) == i && cfg.c[t].keys.contains(k)
        && s.cp.dom().contains((t, k)) ==> s.cp[(t, k)] < s.decided[t]
    &&& forall|t: int| #[trigger] s.commit_auth.dom().contains(t) && tx_known(cfg, t) ==> !s.aborted.contains(t)
    // [MS-1c] for a transaction whose primary is at another store: the same, its status read at its primary's store
    &&& forall|t: int, k: int| #![trigger s.cp.dom().contains((t, k)), e.tickets.dom().contains(t)]
        e.tickets.dom().contains(t) && tx_known(cfg, t) && !prim_proj(cfg, i, log, env, others, t).aborted.contains(t) && cfg.c[t].keys.contains(k)
        && s.cp.dom().contains((t, k)) ==> s.cp[(t, k)] < e.tickets[t]
    &&& forall|t: int, k: int| #![trigger s.cp.dom().contains((t, k)), prim_proj(cfg, i, log, env, others, t).decided.dom().contains(t)]
        tx_known(cfg, t) && prim_proj(cfg, i, log, env, others, t).decided.dom().contains(t) && !prim_proj(cfg, i, log, env, others, t).aborted.contains(t)
        && cfg.c[t].keys.contains(k) && s.cp.dom().contains((t, k)) ==> s.cp[(t, k)] < prim_proj(cfg, i, log, env, others, t).decided[t]
    &&& forall|t: int| tx_known(cfg, t) && #[trigger] prim_proj(cfg, i, log, env, others, t).commit_auth.dom().contains(t) ==> !prim_proj(cfg, i, log, env, others, t).aborted.contains(t)
}

#[verifier::spinoff_prover] // [PL-2] the projection's new field (`gave_up`) unsettled the shared solver's context here
pub proof fn lemma_run_wf_cp(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>)
    requires store_composed(cfg, si, log, env, others, sched),
    ensures run_wf_cp(cfg, si, log, env, others),
{
    reveal(store_composed);
    let logs = run_logs(cfg, si, log, env, others);
    crate::protocol::TiKV::compose_ext::lemma_final_inv(cfg, logs, sched_idx(cfg, si, sched));
    lemma_run_state(cfg, si, log, env, others, sched);
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    let s = replay(log);
    let e = replay(env);
    crate::protocol::TiKV::compose::lemma_global_chars(cfg, ds);
    assert(crate::protocol::TiKV::model::pess_wf(cfg.c, g));
    assert(crate::protocol::TiKV::model::wf(cfg.c, g));
    assert(crate::protocol::TiKV::model::authority_sound(g));
    assert(crate::protocol::TiKV::compose::store_ok(cfg, ds.stores[si], si));
    assert forall|t: int, k: int| #![trigger s.cp.dom().contains((t, k)), e.tickets.dom().contains(t)]
        e.tickets.dom().contains(t) && !s.aborted.contains(t) && tx_known(cfg, t) && primary_home(cfg, t) == si && cfg.c[t].keys.contains(k)
        && s.cp.dom().contains((t, k)) implies s.cp[(t, k)] < e.tickets[t] by {
        assert(0 <= primary_home(cfg, t) < cfg.n);
        assert(!g.aborted.contains(t));
        assert(ds.env.tickets.dom().contains(t));
        assert(!crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t)); // [MS-1b] `partition_ok`: a TSO ticket is never a decided transaction's
        assert(g.tickets.dom().contains(t) && g.tickets[t] == e.tickets[t]);
        assert(g.cp.dom().contains((t, k)) && g.cp[(t, k)] == s.cp[(t, k)]);
    }
    assert forall|t: int, k: int| #![trigger s.cp.dom().contains((t, k)), s.decided.dom().contains(t)]
        s.decided.dom().contains(t) && !s.aborted.contains(t) && tx_known(cfg, t) && primary_home(cfg, t) == si && cfg.c[t].keys.contains(k)
        && s.cp.dom().contains((t, k)) implies s.cp[(t, k)] < s.decided[t] by {
        assert(0 <= primary_home(cfg, t) < cfg.n);
        assert(!g.aborted.contains(t));
        assert(crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t) && crate::protocol::TiKV::compose::gdecided(cfg, ds)[t] == s.decided[t]);
        assert(g.tickets.dom().contains(t) && g.tickets[t] == s.decided[t]);
        assert(g.cp.dom().contains((t, k)) && g.cp[(t, k)] == s.cp[(t, k)]);
    }
    assert forall|t: int| #[trigger] s.commit_auth.dom().contains(t) && tx_known(cfg, t) implies !s.aborted.contains(t) by {
        assert(0 <= primary_home(cfg, t) < cfg.n);
        assert(primary_home(cfg, t) == si);
        assert(g.commit_auth.dom().contains(t));
        assert(g.commits.dom().contains(t));
        assert(!g.aborted.contains(t));
    }
    // [MS-1c] the cross-store forms, through the homes
    lemma_home_state(cfg, si, log, env, others, sched);
    assert forall|t: int, k: int| #![trigger s.cp.dom().contains((t, k)), e.tickets.dom().contains(t)]
        e.tickets.dom().contains(t) && tx_known(cfg, t) && !prim_proj(cfg, si, log, env, others, t).aborted.contains(t) && cfg.c[t].keys.contains(k)
        && s.cp.dom().contains((t, k)) implies s.cp[(t, k)] < e.tickets[t] by {
        assert(mine(cfg, si, k)); // `store_ok`: a conflict point is on a hosted key
        assert(ds.stores[home_of(cfg, k)] == s);
        assert(g.cp.dom().contains((t, k)) && g.cp[(t, k)] == s.cp[(t, k)]);
        assert(!g.aborted.contains(t));
        assert(ds.env.tickets.dom().contains(t));
        assert(!crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t));
        assert(g.tickets.dom().contains(t) && g.tickets[t] == e.tickets[t]);
    }
    assert forall|t: int, k: int| #![trigger s.cp.dom().contains((t, k)), prim_proj(cfg, si, log, env, others, t).decided.dom().contains(t)]
        tx_known(cfg, t) && prim_proj(cfg, si, log, env, others, t).decided.dom().contains(t) && !prim_proj(cfg, si, log, env, others, t).aborted.contains(t)
        && cfg.c[t].keys.contains(k) && s.cp.dom().contains((t, k)) implies s.cp[(t, k)] < prim_proj(cfg, si, log, env, others, t).decided[t] by {
        assert(mine(cfg, si, k));
        assert(ds.stores[home_of(cfg, k)] == s);
        assert(g.cp.dom().contains((t, k)) && g.cp[(t, k)] == s.cp[(t, k)]);
        assert(!g.aborted.contains(t));
        assert(crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t));
        assert(crate::protocol::TiKV::compose::gdecided(cfg, ds)[t] == prim_proj(cfg, si, log, env, others, t).decided[t]);
        assert(g.tickets.dom().contains(t) && g.tickets[t] == prim_proj(cfg, si, log, env, others, t).decided[t]);
    }
    assert forall|t: int| tx_known(cfg, t) && #[trigger] prim_proj(cfg, si, log, env, others, t).commit_auth.dom().contains(t) implies !prim_proj(cfg, si, log, env, others, t).aborted.contains(t) by {
        assert(g.commit_auth.dom().contains(t));
        assert(g.commits.dom().contains(t));
        assert(!g.aborted.contains(t));
    }
}

/// [CS-3] What a commit's reply reads of the run, at the transaction's primary's store (the spec's `pess_wf` and `wf`): a
/// pessimistic lock of a ticketed, unaborted transaction is not on one of its keys; a record installed at a transaction's
/// primary means the transaction committed.
pub open spec fn run_wf_reply(cfg: TCfg, i: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>) -> bool {
    let s = replay(log);
    let e = replay(env);
    &&& forall|k: int| #[trigger] s.pess.dom().contains(k) && tx_known(cfg, s.locks[k]) && primary_home(cfg, s.locks[k]) == i
        && e.tickets.dom().contains(s.locks[k]) && !s.aborted.contains(s.locks[k]) ==> !cfg.c[s.locks[k]].keys.contains(k)
    &&& forall|t: int| #![trigger s.installed.dom().contains((t, cfg.c[t].primary))]
        tx_known(cfg, t) && primary_home(cfg, t) == i && s.installed.dom().contains((t, cfg.c[t].primary)) ==> s.commits.dom().contains(t)
}

pub proof fn lemma_run_wf_reply(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>)
    requires store_composed(cfg, si, log, env, others, sched),
    ensures run_wf_reply(cfg, si, log, env, others),
{
    lemma_run_wf(cfg, si, log, env, others, sched);
    reveal(store_composed);
    let logs = run_logs(cfg, si, log, env, others);
    crate::protocol::TiKV::compose_ext::lemma_final_inv(cfg, logs, sched_idx(cfg, si, sched));
    lemma_run_state(cfg, si, log, env, others, sched);
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    let s = replay(log);
    let e = replay(env);
    crate::protocol::TiKV::compose::lemma_global_chars(cfg, ds);
    lemma_home_state(cfg, si, log, env, others, sched);
    assert(crate::protocol::TiKV::model::pess_wf(cfg.c, g));
    assert(crate::protocol::TiKV::model::wf(cfg.c, g));
    assert forall|k: int| #[trigger] s.pess.dom().contains(k) && tx_known(cfg, s.locks[k]) && primary_home(cfg, s.locks[k]) == si
        && e.tickets.dom().contains(s.locks[k]) && !s.aborted.contains(s.locks[k]) implies !cfg.c[s.locks[k]].keys.contains(k) by {
        let t = s.locks[k];
        assert(mine(cfg, si, k));
        assert(ds.stores[home_of(cfg, k)] == s);
        assert(g.pess.dom().contains(k) && g.locks.dom().contains(k) && g.locks[k] == t);
        assert(0 <= primary_home(cfg, t) < cfg.n);
        assert(!g.aborted.contains(t));
        assert(ds.env.tickets.dom().contains(t));
        assert(g.tickets.dom().contains(t));
    }
    assert forall|t: int| #![trigger s.installed.dom().contains((t, cfg.c[t].primary))]
        tx_known(cfg, t) && primary_home(cfg, t) == si && s.installed.dom().contains((t, cfg.c[t].primary)) implies s.commits.dom().contains(t) by {
        assert(0 <= primary_home(cfg, t) < cfg.n);
        assert(ds.stores[primary_home(cfg, t)] == s);
        assert(g.installed.contains((t, cfg.c[t].primary)));
        assert(g.commits.dom().contains(t));
    }
}

pub proof fn lemma_run_wf(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>)
    requires store_composed(cfg, si, log, env, others, sched),
    ensures run_wf(cfg, si, log, env, others),
{
    reveal(store_composed);
    let logs = run_logs(cfg, si, log, env, others);
    crate::protocol::TiKV::compose_ext::lemma_final_inv(cfg, logs, sched_idx(cfg, si, sched));
    lemma_run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, run_state(cfg, si, log, env, others, sched));
    assert(crate::protocol::TiKV::model::wf(cfg.c, g));
    assert(crate::protocol::TiKV::model::authority_sound(g));
    assert forall|t: int| #[trigger] replay(log).abort_auth.contains(t) implies replay(env).initial_floor.dom().contains(t) by {
        assert(g.abort_auth.contains(t));
        assert(g.aborted.contains(t));
        assert(g.lower.dom().contains(t));
    }
    // [C-2] an authorized abort never commits
    assert forall|t: int| #[trigger] replay(log).abort_auth.contains(t) implies !replay(log).commits.dom().contains(t) by {
        assert(g.abort_auth.contains(t));
        assert(g.aborted.contains(t));
        if replay(log).commits.dom().contains(t) { assert(g.commits.dom().contains(t)); assert(!g.aborted.contains(t)); }
    }
    // [T2-4e] the installed values and the rollbacks' transactions
    let ds = run_state(cfg, si, log, env, others, sched);
    let s = replay(log);
    let e = replay(env);
    assert(crate::protocol::TiKV::compose::partition_ok(cfg, ds));
    reveal_with_fuel(crate::protocol::TiKV::compose::gset, 3);
    crate::protocol::TiKV::compose::lemma_global_chars(cfg, ds); // [PL-2] the composed state's characterization, before its first use
    // [MS-1b] an installed record's commit is its transaction's, at the transaction's primary store (`partition_ok`), a ticket above the start (`wf`)
    assert forall|p: (int, int)| #[trigger] s.installed.dom().contains(p) implies e.initial_floor.dom().contains(p.0) && p.0 < s.installed[p] by {
        assert(ds.stores[si].installed.dom().contains(p));
        let ph = primary_home(cfg, p.0);
        assert(0 <= ph < cfg.n && ds.stores[ph].commits.dom().contains(p.0) && ds.stores[ph].commits[p.0] == s.installed[p]);
        assert(crate::protocol::TiKV::compose::global_chars(cfg, ds)); // [PL-2]
        assert(g == global(cfg, ds));
        assert(g.commits.dom().contains(p.0));
        assert(g.commits[p.0] == ds.stores[ph].commits[p.0]);
        assert(g.tickets.dom().contains(p.0) && g.commits[p.0] == g.tickets[p.0]);
        assert(g.lower.dom().contains(p.0) && p.0 < g.tickets[p.0]);
    }
    // [T3b-4 step 2] a commit's ticket: its own decision, or the environment's (the decision wins in the join)
    assert forall|t: int| #[trigger] s.commits.dom().contains(t) implies
        (s.decided.dom().contains(t) && s.commits[t] == s.decided[t]) || (e.tickets.dom().contains(t) && s.commits[t] == e.tickets[t]) by {
        assert(g.commits.dom().contains(t));
        assert(g.tickets.dom().contains(t) && g.commits[t] == g.tickets[t]);
        if s.decided.dom().contains(t) { assert(g.tickets[t] == s.decided[t]); } else { assert(g.tickets[t] == e.tickets[t]); }
    }
    // [T3b-4 step 2] the environment's tickets are the composed state's undecided ones (`run_state`: the join prefers
    // the decision, and the two are disjoint); the TSO's injectivity clauses (`wf`) read through them
    assert forall|t: int| #[trigger] e.tickets.dom().contains(t) implies
        !s.decided.dom().contains(t) && g.tickets.dom().contains(t) && !g.async_decided.contains(t) && g.tickets[t] == e.tickets[t] by {
        assert(ds.env.tickets.dom().contains(t));
        assert(!crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t)); // [MS-1b] `partition_ok`
        if s.decided.dom().contains(t) { assert(crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t)); }
    }
    assert forall|t: int, u: int| #![auto] e.tickets.dom().contains(t) && e.tickets.dom().contains(u) && t != u implies e.tickets[t] != e.tickets[u] by {
        assert(g.tickets[t] == e.tickets[t] && g.tickets[u] == e.tickets[u]);
        assert(!g.async_decided.contains(t) && !g.async_decided.contains(u));
    }
    assert forall|t: int, u: int| #![auto] e.tickets.dom().contains(t) && e.initial_floor.dom().contains(u) implies e.tickets[t] != u by {
        assert(g.tickets[t] == e.tickets[t] && !g.async_decided.contains(t));
        assert(g.lower.dom().contains(u));
    }
    assert forall|t: int| #[trigger] s.decided.dom().contains(t) implies t < s.decided[t] && s.commits.dom().contains(t) && s.commits[t] == s.decided[t] by {
        assert(crate::protocol::TiKV::compose::store_ok(cfg, ds.stores[si], si));
        assert(g.tickets.dom().contains(t) && g.tickets[t] == s.decided[t]);
    }
    assert forall|p: (int, int)| #[trigger] s.rollback.contains(p) implies e.initial_floor.dom().contains(p.0) by {
        assert(crate::protocol::TiKV::compose::f_rollback(ds.stores[si]).contains(p));
        assert(g.rollback.contains(p));
        // [T3b-3] `wf`: a rollback's transaction began ([GC] stated as such: its fence may be collected)
        assert(g.lower.dom().contains(p.0));
    }
    assert forall|p: (int, int)| #[trigger] s.fence.contains(p) implies e.initial_floor.dom().contains(p.0) by {
        assert(crate::protocol::TiKV::compose::f_fence(ds.stores[si]).contains(p));
        assert(g.fence.contains(p));
        assert(g.lower.dom().contains(p.0));
    }
    // [T3b-5] the lock order and the tickets' height, off the composed state's invariant
    assert(crate::protocol::TiKV::model::lock_order(g));
    crate::protocol::TiKV::compose::lemma_global_chars(cfg, ds);
    assert forall|k: int, u: int| #![auto] s.locks.dom().contains(k) && s.installed.dom().contains((u, k)) implies s.installed[(u, k)] <= proj_cpt(s, s.locks[k], k) by {
        assert(ds.stores[si].installed.dom().contains((u, k)));
        let ph = primary_home(cfg, u); // [MS-1b] the record's commit is at the transaction's primary store
        assert(0 <= ph < cfg.n && ds.stores[ph].commits.dom().contains(u) && ds.stores[ph].commits[u] == s.installed[(u, k)]);
        assert(g.commits.dom().contains(u)); // [PL-2] split (the joint assertion is unsettled)
        assert(g.commits[u] == ds.stores[ph].commits[u]);
        assert(crate::protocol::TiKV::compose::hosted(cfg, k) && crate::protocol::TiKV::ghost_log::home_of(cfg, k) == si);
        assert(g.installed.contains((u, k)));
        assert(g.locks.dom().contains(k) && g.locks[k] == s.locks[k]);
        // [T4c] the conflict point is the store's
        assert(g.cp.dom().contains((g.locks[k], k)) == s.cp.dom().contains((s.locks[k], k)));
        if s.cp.dom().contains((s.locks[k], k)) { assert(g.cp[(g.locks[k], k)] == s.cp[(s.locks[k], k)]); }
        assert(g.commits[u] <= crate::protocol::TiKV::model::cpt(g, g.locks[k], k));
    }
    assert forall|t: int| #[trigger] e.tickets.dom().contains(t) implies t < e.tickets[t] by {
        assert(g.tickets.dom().contains(t) && g.tickets[t] == e.tickets[t]);
    }
    // [T3b-4 step 2b-3] a fenced transaction never commits
    assert forall|p: (int, int)| #[trigger] s.fence.contains(p) implies !s.commits.dom().contains(p.0) by {
        assert(crate::protocol::TiKV::compose::f_fence(ds.stores[si]).contains(p));
        assert(g.fence.contains(p));
        assert(!g.commits.dom().contains(p.0));
        if s.commits.dom().contains(p.0) { assert(primary_home(cfg, p.0) == si); assert(g.commits.dom().contains(p.0)); }
    }
    // [MS-1c] at every store
    lemma_home_state(cfg, si, log, env, others, sched);
    assert forall|j: int, t: int| 0 <= j < cfg.n && #[trigger] replay(store_log(cfg, si, log, others, j)).abort_auth.contains(t) implies e.initial_floor.dom().contains(t) by {
        assert(node_log(cfg, si, log, env, others, j) == store_log(cfg, si, log, others, j));
        assert(ds.stores[j].abort_auth.contains(t));
        assert(crate::protocol::TiKV::compose::store_ok(cfg, ds.stores[j], j));
        assert(g.abort_auth.contains(t));
        assert(g.aborted.contains(t));
        assert(g.lower.dom().contains(t));
    }
    assert forall|j: int, p: (int, int)| 0 <= j < cfg.n && #[trigger] replay(store_log(cfg, si, log, others, j)).fence.contains(p) implies e.initial_floor.dom().contains(p.0) by {
        assert(node_log(cfg, si, log, env, others, j) == store_log(cfg, si, log, others, j));
        assert(ds.stores[j].fence.contains(p));
        assert(crate::protocol::TiKV::compose::store_ok(cfg, ds.stores[j], j));
        assert(g.fence.contains(p));
        assert(g.lower.dom().contains(p.0));
    }
    assert forall|t: int| tx_known(cfg, t) && #[trigger] prim_proj(cfg, si, log, env, others, t).decided.dom().contains(t) implies t < prim_proj(cfg, si, log, env, others, t).decided[t] by {
        assert(crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t));
        assert(crate::protocol::TiKV::compose::gdecided(cfg, ds)[t] == prim_proj(cfg, si, log, env, others, t).decided[t]);
        assert(g.tickets.dom().contains(t) && g.tickets[t] == prim_proj(cfg, si, log, env, others, t).decided[t]);
    }
}

/// The evidence the environment's log holds.
/// [GC] A begun transaction above the safe point: the TSO began it, and the safe point has not passed it (P-GC1:
/// the clients' promise; an advance past `t` takes the evidence from every command of `t`, which is what the GC
/// worker's resolve phase, P-GC3, promises never happens to a live one).
pub open spec fn begun(env: Seq<Entry>, t: int) -> bool { replay(env).initial_floor.dom().contains(t) && t > replay(env).safe_point }
pub open spec fn ticketed(env: Seq<Entry>, t: int, cts: int) -> bool {
    replay(env).tickets.dom().contains(t) && replay(env).tickets[t] == cts
}
/// [GC] A snapshot timestamp above the safe point (P-GC2).
pub open spec fn snapshotted(env: Seq<Entry>, ts: int) -> bool { replay(env).snapshots.contains(ts) && ts > replay(env).safe_point }
/// The evidence the store's own log holds: the primary replied that `t` committed at `cts`.
pub open spec fn authorized(log: Seq<Entry>, t: int, cts: int) -> bool {
    replay(log).commit_auth.dom().contains(t) && replay(log).commit_auth[t] == cts
}
/// [T3b-4 step 2b-3] The transaction is fenced in the store's history: a fence record at one of its secondaries
/// (`check_secondary_locks` found it unlocked). The resolver's evidence for rolling back an async transaction.
pub open spec fn fenced_at(log: Seq<Entry>, t: int) -> bool { exists|k: int| #[trigger] replay(log).fence.contains((t, k)) }
/// [T3b-4 step 2b-3] The transaction's own async lock at key `k`, in the projection's terms.
pub open spec fn async_own_proj(log: Seq<Entry>, k: int, t: int) -> bool {
    replay(log).locks.dom().contains(k) && replay(log).locks[k] == t && replay(log).mins.dom().contains(k)
}

/// [MS-1b] The composed state of the run, in the logs' terms: store 0's projection is this store's, the others' theirs,
/// the environment's the environment's; the global state's fields are theirs by home (`global_chars`, the partition,
/// the spec's invariant); this store's fields are the composed state's at its keys and at the transactions whose
/// primary it hosts, and a fact of this store's is at its home.
pub proof fn lemma_run_state(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>)
    requires store_composed(cfg, si, log, env, others, sched),
    ensures ({
        let ds = run_state(cfg, si, log, env, others, sched);
        let g = global(cfg, ds);
        let s = replay(log);
        let e = replay(env);
        &&& tcfg_ok(cfg) && others.len() == cfg.n - 1
        &&& ds.stores.len() == cfg.n && ds.stores[si] == s && ds.env == e
        &&& forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds.stores[j] == replay(store_log(cfg, si, log, others, j)) // [MS-2]
        &&& crate::protocol::TiKV::compose::global_chars(cfg, ds) && partition_ok(cfg, ds) && inv(cfg.c, g)
        &&& crate::protocol::TiKV::compose::store_ok(cfg, s, si)
        // the environment's fields
        &&& g.snapshots == e.snapshots && g.cancelled == e.cancelled && g.clock == e.clock && g.safe_point == e.safe_point && g.bypass == e.bypass
        &&& g.lower.dom() == e.initial_floor.dom()
        &&& forall|t: int| #[trigger] e.initial_floor.dom().contains(t) && !gpushed(cfg, ds).dom().contains(t) ==> g.lower[t] == e.initial_floor[t]
        // [T3b-4 step 2] the joined tickets: the environment's, the primaries' decisions winning
        &&& g.async_decided == crate::protocol::TiKV::compose::gdecided(cfg, ds).dom()
        &&& forall|t: int| #[trigger] g.tickets.dom().contains(t) <==> (e.tickets.dom().contains(t) || crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t))
        &&& forall|t: int| #[trigger] g.tickets.dom().contains(t) ==>
            g.tickets[t] == (if crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t) { crate::protocol::TiKV::compose::gdecided(cfg, ds)[t] } else { e.tickets[t] })
        // this store's fields are the composed state's at its keys
        &&& forall|k: int| mine(cfg, si, k) ==> ((#[trigger] g.locks.dom().contains(k)) == s.locks.dom().contains(k)) && (s.locks.dom().contains(k) ==> g.locks[k] == s.locks[k])
        &&& forall|k: int| mine(cfg, si, k) ==> ((#[trigger] g.mins.dom().contains(k)) == s.mins.dom().contains(k)) && (s.mins.dom().contains(k) ==> g.mins[k] == s.mins[k])
        &&& forall|k: int| mine(cfg, si, k) ==> ((#[trigger] g.pess.dom().contains(k)) == s.pess.dom().contains(k)) && (s.pess.dom().contains(k) ==> g.pess[k] == s.pess[k])
        &&& forall|p: (int, int)| mine(cfg, si, p.1) ==> ((#[trigger] g.cp.dom().contains(p)) == s.cp.dom().contains(p)) && (s.cp.dom().contains(p) ==> g.cp[p] == s.cp[p])
        &&& forall|p: (int, int)| mine(cfg, si, p.1) ==> ((#[trigger] g.installed.contains(p)) == s.installed.dom().contains(p))
        &&& forall|p: (int, int)| mine(cfg, si, p.1) ==> ((#[trigger] g.rollback.contains(p)) == s.rollback.contains(p))
        &&& forall|p: (int, int)| mine(cfg, si, p.1) ==> ((#[trigger] g.fence.contains(p)) == s.fence.contains(p))
        &&& forall|r: Read| mine(cfg, si, r.key) ==> ((#[trigger] g.reads.contains(r)) == s.reads.contains(r))
        // and at the transactions whose primary it hosts
        &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == si ==> ((#[trigger] g.commits.dom().contains(t)) == s.commits.dom().contains(t)) && (s.commits.dom().contains(t) ==> g.commits[t] == s.commits[t])
        &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == si ==> ((#[trigger] g.aborted.contains(t)) == s.aborted.contains(t))
        &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == si ==> ((#[trigger] g.commit_auth.dom().contains(t)) == s.commit_auth.dom().contains(t)) && (s.commit_auth.dom().contains(t) ==> g.commit_auth[t] == s.commit_auth[t])
        &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == si ==> ((#[trigger] g.abort_auth.contains(t)) == s.abort_auth.contains(t))
        &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == si ==> ((#[trigger] crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t)) == s.decided.dom().contains(t))
            && (s.decided.dom().contains(t) ==> crate::protocol::TiKV::compose::gdecided(cfg, ds)[t] == s.decided[t])
        &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == si ==> ((#[trigger] gpushed(cfg, ds).dom().contains(t)) == s.pushed.dom().contains(t)) && (s.pushed.dom().contains(t) ==> gpushed(cfg, ds)[t] == s.pushed[t])
        // a fact of this store's is at its home (`store_ok`)
        &&& forall|k: int| #[trigger] s.locks.dom().contains(k) ==> mine(cfg, si, k)
        &&& forall|k: int| #[trigger] s.mins.dom().contains(k) ==> mine(cfg, si, k)
        &&& forall|k: int| #[trigger] s.pess.dom().contains(k) ==> mine(cfg, si, k)
        &&& forall|p: (int, int)| #[trigger] s.cp.dom().contains(p) ==> mine(cfg, si, p.1)
        &&& forall|p: (int, int)| #[trigger] s.installed.dom().contains(p) ==> mine(cfg, si, p.1)
        &&& forall|p: (int, int)| #[trigger] s.rollback.contains(p) ==> mine(cfg, si, p.1)
        &&& forall|p: (int, int)| #[trigger] s.fence.contains(p) ==> mine(cfg, si, p.1)
        &&& forall|r: Read| #[trigger] s.reads.contains(r) ==> mine(cfg, si, r.key)
        &&& forall|t: int| #[trigger] s.commits.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == si
        &&& forall|t: int| #[trigger] s.aborted.contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == si
        &&& forall|t: int| #[trigger] s.commit_auth.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == si
        &&& forall|t: int| #[trigger] s.abort_auth.contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == si
        &&& forall|t: int| #[trigger] s.decided.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == si
        &&& forall|t: int| #[trigger] s.pushed.dom().contains(t) ==> tx_known(cfg, t) && primary_home(cfg, t) == si
    }),
{
    reveal(store_composed);
    let logs = run_logs(cfg, si, log, env, others);
    lemma_final_replay(cfg, logs, sched_idx(cfg, si, sched));
    lemma_final_inv(cfg, logs, sched_idx(cfg, si, sched));
    let ds = run_state(cfg, si, log, env, others, sched);
    assert(logs[si] == log);
    assert(logs[cfg.n] == env);
    assert(node_at(ds, si) == replay(logs[si]));
    assert(node_at(ds, cfg.n) == replay(logs[cfg.n]));
    assert(ds.stores.len() == cfg.n);
    assert(ds.stores[si] == replay(log));
    assert(ds.env == replay(env));
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] ds.stores[j] == replay(store_log(cfg, si, log, others, j)) by {
        assert(logs[j] == node_log(cfg, si, log, env, others, j));
        assert(node_at(ds, j) == replay(logs[j]));
    }
    let s = replay(log);
    let e = replay(env);
    let g = global(cfg, ds);
    crate::protocol::TiKV::compose::lemma_global_chars(cfg, ds);
    assert(crate::protocol::TiKV::compose::store_ok(cfg, ds.stores[si], si));
    assert(g.lower.dom() =~= e.initial_floor.dom());
    assert forall|t: int| #[trigger] e.initial_floor.dom().contains(t) && !gpushed(cfg, ds).dom().contains(t) implies g.lower[t] == e.initial_floor[t] by {
        assert(g.lower[t] == lower_of(cfg, ds, t));
    }
    assert(g.async_decided =~= crate::protocol::TiKV::compose::gdecided(cfg, ds).dom());
}

/// [MS-1b] The composed state's fields at every key and every transaction, in the home projections' terms (`home_proj`,
/// `prim_proj`): what the environment node's claims about the stores are checked against.
pub proof fn lemma_home_state(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>)
    requires store_composed(cfg, si, log, env, others, sched),
    ensures ({
        let ds = run_state(cfg, si, log, env, others, sched);
        let g = global(cfg, ds);
        &&& forall|j: int| 0 <= j < cfg.n ==> #[trigger] ds.stores[j] == replay(node_log(cfg, si, log, env, others, j))
        &&& forall|k: int| crate::protocol::TiKV::compose::hosted(cfg, k) ==> ((#[trigger] g.locks.dom().contains(k)) == home_proj(cfg, si, log, env, others, k).locks.dom().contains(k))
            && (g.locks.dom().contains(k) ==> g.locks[k] == home_proj(cfg, si, log, env, others, k).locks[k])
        &&& forall|k: int| crate::protocol::TiKV::compose::hosted(cfg, k) ==> ((#[trigger] g.mins.dom().contains(k)) == home_proj(cfg, si, log, env, others, k).mins.dom().contains(k))
            && (g.mins.dom().contains(k) ==> g.mins[k] == home_proj(cfg, si, log, env, others, k).mins[k])
        &&& forall|k: int| crate::protocol::TiKV::compose::hosted(cfg, k) ==> ((#[trigger] g.pess.dom().contains(k)) == home_proj(cfg, si, log, env, others, k).pess.dom().contains(k))
            && (g.pess.dom().contains(k) ==> g.pess[k] == home_proj(cfg, si, log, env, others, k).pess[k])
        &&& forall|p: (int, int)| crate::protocol::TiKV::compose::hosted(cfg, p.1) ==> ((#[trigger] g.cp.dom().contains(p)) == home_proj(cfg, si, log, env, others, p.1).cp.dom().contains(p))
            && (g.cp.dom().contains(p) ==> g.cp[p] == home_proj(cfg, si, log, env, others, p.1).cp[p])
        &&& forall|p: (int, int)| crate::protocol::TiKV::compose::hosted(cfg, p.1) ==> ((#[trigger] g.installed.contains(p)) == home_proj(cfg, si, log, env, others, p.1).installed.dom().contains(p))
        &&& forall|p: (int, int)| crate::protocol::TiKV::compose::hosted(cfg, p.1) ==> ((#[trigger] g.rollback.contains(p)) == home_proj(cfg, si, log, env, others, p.1).rollback.contains(p))
        &&& forall|p: (int, int)| crate::protocol::TiKV::compose::hosted(cfg, p.1) ==> ((#[trigger] g.fence.contains(p)) == home_proj(cfg, si, log, env, others, p.1).fence.contains(p))
        &&& forall|t: int| tx_known(cfg, t) ==> ((#[trigger] g.commits.dom().contains(t)) == prim_proj(cfg, si, log, env, others, t).commits.dom().contains(t))
            && (g.commits.dom().contains(t) ==> g.commits[t] == prim_proj(cfg, si, log, env, others, t).commits[t])
        &&& forall|t: int| tx_known(cfg, t) ==> ((#[trigger] g.aborted.contains(t)) == prim_proj(cfg, si, log, env, others, t).aborted.contains(t))
        &&& forall|t: int| tx_known(cfg, t) ==> ((#[trigger] g.commit_auth.dom().contains(t)) == prim_proj(cfg, si, log, env, others, t).commit_auth.dom().contains(t))
            && (g.commit_auth.dom().contains(t) ==> g.commit_auth[t] == prim_proj(cfg, si, log, env, others, t).commit_auth[t])
        &&& forall|t: int| tx_known(cfg, t) ==> ((#[trigger] g.abort_auth.contains(t)) == prim_proj(cfg, si, log, env, others, t).abort_auth.contains(t))
        &&& forall|t: int| tx_known(cfg, t) ==> ((#[trigger] crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t)) == prim_proj(cfg, si, log, env, others, t).decided.dom().contains(t))
            && (prim_proj(cfg, si, log, env, others, t).decided.dom().contains(t) ==> crate::protocol::TiKV::compose::gdecided(cfg, ds)[t] == prim_proj(cfg, si, log, env, others, t).decided[t])
        &&& forall|t: int| tx_known(cfg, t) ==> ((#[trigger] gpushed(cfg, ds).dom().contains(t)) == prim_proj(cfg, si, log, env, others, t).pushed.dom().contains(t))
            && (prim_proj(cfg, si, log, env, others, t).pushed.dom().contains(t) ==> gpushed(cfg, ds)[t] == prim_proj(cfg, si, log, env, others, t).pushed[t])
        // a lock of a known transaction is on a lockable key of its: a key it writes, or [T4] a pessimistic lock's (`wf`)
        &&& forall|k: int| #[trigger] g.locks.dom().contains(k) && tx_known(cfg, g.locks[k]) ==>
            cfg.c[g.locks[k]].lockable.contains(k) && (g.pess.dom().contains(k) || cfg.c[g.locks[k]].keys.contains(k))
        // a known transaction's primary is hosted (`tcfg_ok`, `config_ok`)
        &&& forall|t: int| tx_known(cfg, t) ==> 0 <= #[trigger] primary_home(cfg, t) < cfg.n
    }),
{
    lemma_run_state(cfg, si, log, env, others, sched);
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    assert forall|j: int| 0 <= j < cfg.n implies #[trigger] ds.stores[j] == replay(node_log(cfg, si, log, env, others, j)) by {
        assert(ds.stores[j] == replay(store_log(cfg, si, log, others, j)));
    }
    assert forall|t: int| tx_known(cfg, t) implies 0 <= primary_home(cfg, t) < cfg.n by {
        assert(cfg.c[t].keys.contains(cfg.c[t].primary));
    }
}

/// The run's composed state carries the spec's invariant.
pub proof fn lemma_run_inv(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>)
    requires store_composed(cfg, si, log, env, others, sched),
    ensures partition_ok(cfg, run_state(cfg, si, log, env, others, sched)), inv(cfg.c, global(cfg, run_state(cfg, si, log, env, others, sched))),
{
    reveal(store_composed);
    lemma_final_inv(cfg, run_logs(cfg, si, log, env, others), sched_idx(cfg, si, sched));
}

// ---------------------------------------------------------------------------------------------------
// One segment appended, on either node
// ---------------------------------------------------------------------------------------------------

/// A certified store segment whose evidence holds in the run's state extends the run.
pub proof fn lemma_store_segment(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, label: TLabel)
    requires
        store_composed(cfg, si, log, env, others, sched),
        log_inv(cfg, si, action_seg(cfg, log, label)), fully_closed(action_seg(cfg, log, label)),
        ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), label),
    ensures store_composed(cfg, si, action_seg(cfg, log, label), env, others, sched.push(0)),
{
    reveal(store_composed);
    lemma_env_cert(cfg, si, log, env, others, sched);
    let logs = run_logs(cfg, si, log, env, others);
    lemma_extend(cfg, logs, sched_idx(cfg, si, sched), si, label); // [MS-2] position 0 is this store, index `si`
    assert(ext_logs(cfg, logs, si, label) =~= run_logs(cfg, si, action_seg(cfg, log, label), env, others));
    assert(sched_idx(cfg, si, sched.push(0)) =~= sched_idx(cfg, si, sched).push(si));
}

/// A certified environment segment whose evidence holds in the run's state extends the run.
pub proof fn lemma_env_segment(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, label: TLabel)
    requires
        store_composed(cfg, si, log, env, others, sched),
        log_inv(cfg, cfg.n, action_seg(cfg, env, label)), fully_closed(action_seg(cfg, env, label)),
        ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), label),
    ensures store_composed(cfg, si, log, action_seg(cfg, env, label), others, sched.push(cfg.n)),
{
    reveal(store_composed);
    let logs = run_logs(cfg, si, log, env, others);
    lemma_extend(cfg, logs, sched_idx(cfg, si, sched), cfg.n, label);
    assert(ext_logs(cfg, logs, cfg.n, label) =~= run_logs(cfg, si, log, action_seg(cfg, env, label), others));
    assert(sched_idx(cfg, si, sched.push(cfg.n)) =~= sched_idx(cfg, si, sched).push(cfg.n));
}

/// The environment's log is certified (the composed run's certificate at node `n`), and this store's (at `si`).
pub proof fn lemma_env_cert(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>)
    requires store_composed(cfg, si, log, env, others, sched),
    ensures log_inv(cfg, cfg.n, env), fully_closed(env), log_inv(cfg, si, log), fully_closed(log), tcfg_ok(cfg), others.len() == cfg.n - 1, 0 <= si < cfg.n,
{
    reveal(store_composed);
    reveal(composed);
    let logs = run_logs(cfg, si, log, env, others);
    assert(logs[cfg.n] == env && logs[si] == log);
    assert(crate::protocol::ghost_log_compose::node_cert_from::<crate::protocol::TiKV::ghost_log::TikvP>(proj_init(), logs[cfg.n], (cfg, cfg.n)));
    assert(crate::protocol::ghost_log_compose::node_cert_from::<crate::protocol::TiKV::ghost_log::TikvP>(proj_init(), logs[si], (cfg, si)));
}

// ---------------------------------------------------------------------------------------------------
// [MS-3] Another store's step
// ---------------------------------------------------------------------------------------------------

/// [MS-3] The position of store `j` in this store's schedule (0 this store, 1..n-1 the others in order: `pos_idx`'s
/// inverse), and its slot in `others`.
pub open spec fn idx_pos(cfg: TCfg, si: int, j: int) -> int { if j == si { 0 } else if j < si { j + 1 } else { j } }
pub open spec fn others_slot(si: int, j: int) -> int { if j < si { j } else { j - 1 } }

/// [MS-3] The other stores' logs after store `j` appended the segment of `label`.
pub open spec fn others_after(cfg: TCfg, si: int, others: Seq<Seq<Entry>>, j: int, label: TLabel) -> Seq<Seq<Entry>> {
    others.update(others_slot(si, j), action_seg(cfg, others[others_slot(si, j)], label))
}

/// [MS-3] Another store's step as the host relays it: store `j` (not this one) takes a supported action whose local
/// guard holds of its projection, with its evidence at the composed state — what store `j`'s own verified instance
/// establishes of each of its steps (`lemma_store_segment` there); and no fence is collected (`GcFence`, the GC's,
/// is outside the port's actions).
pub open spec fn other_step_ok(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, j: int, label: TLabel) -> bool {
    &&& 0 <= j < cfg.n && j != si
    &&& crate::protocol::TiKV::ghost_log::supported(label.action) && !(label.action is GcFence)
    &&& local_guard(cfg, j, replay(store_log(cfg, si, log, others, j)), label.ev, label.action)
    &&& crate::protocol::TiKV::ghost_log::own_ok(cfg, j, replay(store_log(cfg, si, log, others, j)), label) // [DS-W4]
    &&& ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), label)
}

/// [MS-3] Another store's step extends the run: its certified segment at index `j`, the schedule's entry its position.
/// This store's log and the environment's are untouched; store `j`'s projection is the action's effect.
pub proof fn lemma_other_segment(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, j: int, label: TLabel)
    requires store_composed(cfg, si, log, env, others, sched), other_step_ok(cfg, si, log, env, others, sched, j, label),
    ensures
        store_composed(cfg, si, log, env, others_after(cfg, si, others, j, label), sched.push(idx_pos(cfg, si, j))),
        replay(store_log(cfg, si, log, others_after(cfg, si, others, j, label), j))
            == local_apply(cfg, replay(store_log(cfg, si, log, others, j)), label.ev, label.action),
        forall|q: int| 0 <= q < cfg.n && q != j ==> #[trigger] store_log(cfg, si, log, others_after(cfg, si, others, j, label), q) == store_log(cfg, si, log, others, q),
        others_after(cfg, si, others, j, label).len() == others.len(),
{
    reveal(store_composed);
    let logs = run_logs(cfg, si, log, env, others);
    let lj = store_log(cfg, si, log, others, j);
    let o2 = others_after(cfg, si, others, j, label);
    assert(logs[j] == lj);
    assert(crate::protocol::ghost_log_compose::node_cert_from::<crate::protocol::TiKV::ghost_log::TikvP>(proj_init(), logs[j], (cfg, j))) by {
        reveal(composed);
    }
    lemma_action_seg(cfg, j, lj, label);
    lemma_extend(cfg, logs, sched_idx(cfg, si, sched), j, label);
    assert(store_log(cfg, si, log, o2, j) == action_seg(cfg, lj, label));
    assert forall|q: int| 0 <= q < cfg.n && q != j implies #[trigger] store_log(cfg, si, log, o2, q) == store_log(cfg, si, log, others, q) by {
        if q != si { assert(others_slot(si, q) != others_slot(si, j)); }
    }
    assert(ext_logs(cfg, logs, j, label) =~= run_logs(cfg, si, log, env, o2));
    assert(sched_idx(cfg, si, sched.push(idx_pos(cfg, si, j))) =~= sched_idx(cfg, si, sched).push(j));
}

/// [MS-3] The evidence a store holds only grows: its commit authority and decisions (with their values), its abort
/// authority, its fences.
pub open spec fn evidence_grows(s0: Proj, s1: Proj) -> bool {
    &&& forall|t: int| #[trigger] s0.commit_auth.dom().contains(t) ==> s1.commit_auth.dom().contains(t) && s1.commit_auth[t] == s0.commit_auth[t]
    &&& forall|t: int| #[trigger] s0.abort_auth.contains(t) ==> s1.abort_auth.contains(t)
    &&& forall|t: int| #[trigger] s0.decided.dom().contains(t) ==> s1.decided.dom().contains(t) && s1.decided[t] == s0.decided[t]
    &&& forall|p: (int, int)| #[trigger] s0.fence.contains(p) ==> s1.fence.contains(p)
}

/// [MS-3] The other stores' evidence grows (another store's step): the same stores, each one's evidence a superset.
pub open spec fn others_grow(cfg: TCfg, si: int, others0: Seq<Seq<Entry>>, others1: Seq<Seq<Entry>>) -> bool {
    &&& tcfg_ok(cfg) && others1.len() == others0.len() && others0.len() == cfg.n - 1 && 0 <= si < cfg.n
    &&& forall|q: int| 0 <= q < others0.len() ==> evidence_grows(replay(#[trigger] others0[q]), replay(others1[q]))
}

/// [MS-3] Another store's step grows the other stores' evidence: store `j`'s by `lemma_other_evidence`, the rest untouched.
pub proof fn lemma_other_grow(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, j: int, label: TLabel)
    requires store_composed(cfg, si, log, env, others, sched), other_step_ok(cfg, si, log, env, others, sched, j, label),
    ensures others_grow(cfg, si, others, others_after(cfg, si, others, j, label)),
{
    reveal(store_composed);
    lemma_other_evidence(cfg, si, log, env, others, sched, j, label);
    let o2 = others_after(cfg, si, others, j, label);
    let qj = others_slot(si, j);
    assert(store_log(cfg, si, log, others, j) == others[qj] && store_log(cfg, si, log, o2, j) == o2[qj]);
    assert forall|q: int| 0 <= q < others.len() implies evidence_grows(replay(#[trigger] others[q]), replay(o2[q])) by {
        if q != qj { assert(o2[q] == others[q]); }
    }
}

/// [MS-3] Another store's step grows its evidence: an authority is set once, at the transaction's commit (`ObserveStatus`
/// re-records the commit it holds: `authority_sound`), a decision is a pending transaction's (`DecideAsync`), and no
/// fence is collected (`other_step_ok`).
pub proof fn lemma_other_evidence(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, j: int, label: TLabel)
    requires store_composed(cfg, si, log, env, others, sched), other_step_ok(cfg, si, log, env, others, sched, j, label),
    ensures evidence_grows(replay(store_log(cfg, si, log, others, j)), replay(store_log(cfg, si, log, others_after(cfg, si, others, j, label), j))),
{
    lemma_other_segment(cfg, si, log, env, others, sched, j, label);
    lemma_run_state(cfg, si, log, env, others, sched);
    lemma_home_state(cfg, si, log, env, others, sched);
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    let s0 = replay(store_log(cfg, si, log, others, j));
    let s1 = local_apply(cfg, s0, label.ev, label.action);
    assert(ds.stores[j] == s0);
    assert(crate::protocol::TiKV::compose::store_ok(cfg, ds.stores[j], j));
    assert(crate::protocol::TiKV::model::authority_sound(g));
    match label.action {
        Action::ObserveStatus { txn: t } => {
            if s0.commits.dom().contains(t) && s0.commit_auth.dom().contains(t) {
                // the authority already recorded is the commit (`authority_sound`, at the transaction's primary store: here)
                assert(primary_home(cfg, t) == j && tx_known(cfg, t));
                let pp = prim_proj(cfg, si, log, env, others, t);
                assert(pp == s0);
                assert(pp.commit_auth.dom().contains(t) && pp.commits.dom().contains(t));
                assert(g.commit_auth.dom().contains(t));
                assert(g.commit_auth[t] == pp.commit_auth[t]);
                assert(g.commits.dom().contains(t));
                assert(g.commits[t] == pp.commits[t]);
            }
        },
        Action::DecideAsync { txn: t, ts } => {
            // a pending transaction: no authority (`store_ok`: the authority is of committed transactions? read it at the
            // composed state) and no decision of it
            assert(!s0.commits.dom().contains(t));
            assert(primary_home(cfg, t) == j && tx_known(cfg, t));
            assert(prim_proj(cfg, si, log, env, others, t) == s0);
            if s0.commit_auth.dom().contains(t) { assert(g.commit_auth.dom().contains(t)); assert(g.commits.dom().contains(t)); assert(s0.commits.dom().contains(t)); }
            if s0.decided.dom().contains(t) { assert(s0.commits.dom().contains(t)); }
        },
        _ => {},
    }
}

// ---------------------------------------------------------------------------------------------------
// The evidence of the slice's store labels, from the run's state
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_ev_commit(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, k: int, t: int, cts: int)
    requires
        store_composed(cfg, si, log, env, others, sched), tx_known(cfg, t),
        begun(env, t), commit_evidence_at(cfg, si, log, env, others, t, cts),
        k != cfg.c[t].primary ==> prim_authorized(cfg, si, log, env, others, t, cts), // [MS-1c] the primary's store's authority
    ensures ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), commit_label(cfg, replay(log), k, t, cts)),
{
    lemma_run_state(cfg, si, log, env, others, sched);
    lemma_run_wf(cfg, si, log, env, others, sched); // [T3b-4 step 2] a ticketed transaction is not decided: its joined ticket is the environment's
    // [MS-1b] the claims at the composed state, per transaction: the ticket (the environment's, or the primary's decision,
    // at this store), the authority (this store's: the transaction's primary is here)
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    let s = replay(log);
    lemma_home_state(cfg, si, log, env, others, sched);
    let pp = prim_proj(cfg, si, log, env, others, t);
    let ph = primary_home(cfg, t);
    assert(0 <= ph < cfg.n && ds.stores[ph] == pp);
    if ticketed(env, t, cts) {
        assert(ds.env.tickets.dom().contains(t));
        assert(!crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t));
        assert(g.tickets.dom().contains(t) && g.tickets[t] == cts);
    } else {
        assert(prim_decided_at(cfg, si, log, env, others, t, cts) && prim_authorized(cfg, si, log, env, others, t, cts));
        assert(pp.decided.dom().contains(t) && pp.decided[t] == cts);
        assert(crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t));
        assert(crate::protocol::TiKV::compose::gdecided(cfg, ds)[t] == pp.decided[t]);
        assert(g.tickets.dom().contains(t) && g.tickets[t] == cts);
    }
    if prim_authorized(cfg, si, log, env, others, t, cts) {
        assert(pp.commit_auth.dom().contains(t) && pp.commit_auth[t] == cts);
        assert(g.commit_auth.dom().contains(t));
        assert(g.commit_auth[t] == pp.commit_auth[t]);
    }
    if replay(log).decided.dom().contains(t) {
        // [T3b-4 step 2b] decided: no ticket of the environment's (`run_wf`), so the evidence is the decision with its
        // authority; the action is `ResolveCommit` at every key, checked against `commit_auth`
        assert(!ticketed(env, t, cts));
    }
}

/// [T3b-4 step 2b] The evidence a commit at `cts` carries: the TSO's ticket, or the primary's decision with its own
/// authority (`decide_async` records both). A plain disjunction: monotone in both logs, so it survives every effect
/// and the decision itself; `run_wf` tells the arms apart (a ticketed transaction is never decided).
pub open spec fn commit_evidence_at(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int, cts: int) -> bool {
    ticketed(env, t, cts) || (prim_decided_at(cfg, si, log, env, others, t, cts) && prim_authorized(cfg, si, log, env, others, t, cts)) // [MS-1c] at the primary's store
}

/// [T3b-4 step 2b] What the certificate needs of the evidence: a ticketed transaction is not decided, a decided one is
/// committed at its decision (`run_wf`).
pub proof fn lemma_decided_commit_of_evidence(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, t: int, cts: int)
    requires store_composed(cfg, si, log, env, others, sched), commit_evidence_at(cfg, si, log, env, others, t, cts),
    ensures decided_commit(replay(log), t, cts),
{
    lemma_run_wf(cfg, si, log, env, others, sched);
    let s = replay(log);
    if s.decided.dom().contains(t) {
        assert(primary_home(cfg, t) == si); // `run_wf`: a decision is this store's only at its primary
        assert(prim_log(cfg, si, log, env, others, t) == log);
        if ticketed(env, t, cts) { assert(!s.decided.dom().contains(t)); } // `run_wf`: a TSO ticket is never a decided transaction's
        else { assert(decided_at(s, t, cts)); }
    }
}

pub proof fn lemma_ev_prewrite(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, k: int, t: int)
    requires store_composed(cfg, si, log, env, others, sched), begun(env, t),
    ensures ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), prewrite_label(k, t)),
{
    lemma_run_state(cfg, si, log, env, others, sched);
}

/// [T1c] A rollback's evidence: at the primary the transaction begun; elsewhere the decision against it (the primary's
/// abort observed into the store's own history, or the client's cancellation in the environment's).
pub proof fn lemma_ev_abort(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, kb: Seq<u8>, t: int, g: bool)
    requires
        store_composed(cfg, si, log, env, others, sched), tx_known(cfg, t),
        // [T3b-4 step 2b-3] at the primary: begun, and under the fence if the transaction's own async lock stands there;
        // elsewhere the decision against it, or the fence
        // [C-2] or the store's abort authority (the resolver's: `CheckTxnStatus` wrote or found the rollback record)
        // [MS-1c] the authority at the primary's store, a fence at any store
        kid(kb) == cfg.c[t].primary ==> begun(env, t) && (crate::ports::tikv::surface::abort::async_own(v, kb, t) ==> fenced_any(cfg, si, log, env, others, t) || replay(log).abort_auth.contains(t)),
        kid(kb) != cfg.c[t].primary ==> prim_abort_auth(cfg, si, log, env, others, t) || replay(env).cancelled.contains(t) || fenced_any(cfg, si, log, env, others, t),
    ensures ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), abort_label(cfg, kid(kb), t, abort_ev(cfg, log, v, kb, t, g))),
{
    lemma_run_state(cfg, si, log, env, others, sched);
    lemma_home_state(cfg, si, log, env, others, sched);
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    if replay(log).abort_auth.contains(t) { assert(g.abort_auth.contains(t)); } // [C-2]
    if prim_abort_auth(cfg, si, log, env, others, t) { assert(prim_proj(cfg, si, log, env, others, t).abort_auth.contains(t)); assert(g.abort_auth.contains(t)); }
    if fenced_any(cfg, si, log, env, others, t) { lemma_fenced_any_global(cfg, si, log, env, others, sched, t); }
}

/// [MS-1c] A fence of `t` at any store is the composed state's.
pub proof fn lemma_fenced_any_global(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, t: int)
    requires store_composed(cfg, si, log, env, others, sched), fenced_any(cfg, si, log, env, others, t),
    ensures crate::protocol::TiKV::model::fenced(cfg.c, global(cfg, run_state(cfg, si, log, env, others, sched)), t),
{
    lemma_run_state(cfg, si, log, env, others, sched);
    lemma_home_state(cfg, si, log, env, others, sched);
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    let j = choose|j: int| 0 <= j < cfg.n && fenced_at(#[trigger] store_log(cfg, si, log, others, j), t);
    let k2 = choose|k2: int| #[trigger] replay(store_log(cfg, si, log, others, j)).fence.contains((t, k2));
    assert(node_log(cfg, si, log, env, others, j) == store_log(cfg, si, log, others, j));
    assert(ds.stores[j].fence.contains((t, k2)));
    assert(crate::protocol::TiKV::compose::store_ok(cfg, ds.stores[j], j));
    assert(crate::protocol::TiKV::compose::hosted(cfg, k2) && home_of(cfg, k2) == j);
    assert(g.fence.contains((t, k2)));
}

pub proof fn lemma_ev_read(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, kb: Seq<u8>, ts: int)
    requires store_composed(cfg, si, log, env, others, sched), snapshotted(env, ts),
    ensures ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), read_label(v, kb, ts)),
{
    lemma_run_state(cfg, si, log, env, others, sched);
}

/// The primary's reply: `ObserveStatus{t}`, with the request's `Begin` evidence.
pub open spec fn observe_label(t: int) -> TLabel {
    TLabel { action: Action::ObserveStatus { txn: t }, ev: Ev { begun: true, ..no_ev() } }
}

pub proof fn lemma_ev_observe(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, t: int)
    requires store_composed(cfg, si, log, env, others, sched), begun(env, t),
    ensures ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), observe_label(t)),
{
    lemma_run_state(cfg, si, log, env, others, sched);
}

// ---------------------------------------------------------------------------------------------------
// The folded logs of the bridges, composed
// ---------------------------------------------------------------------------------------------------

/// The schedule after a commit command's segments: the store once per key written.
pub open spec fn commit_sched(sched: Seq<int>, outs: Seq<Option<ReleasedLock>>, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 { sched } else {
        let s = commit_sched(sched, outs, j - 1);
        if outs[j - 1] is Some { s.push(0) } else { s }
    }
}

/// A commit command's segments extend the run: each key's label is admitted (the transaction begun and ticketed
/// in the environment; a secondary's commit authorized by the primary's reply in the store's own history).
pub proof fn lemma_commit_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, keys: Seq<Key>,
    start_ts: TimeStamp, cts: TimeStamp, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        commit_chain(v, keys, start_ts, cts, states, outs),
        keys_hosted(cfg, si, keys, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        // [T2-4e] the committed keys' freshness (as `lemma_commit_segments`)
        forall|j2: int| 0 <= j2 < keys.len() && outs[j2] is Some ==> fresh_at(replay(log), kid((#[trigger] keys[j2]).0@), cts.0 as int),
        start_ts.0 < cts.0,
        begun(env, start_ts.0 as int), commit_evidence_at(cfg, si, log, env, others, start_ts.0 as int, cts.0 as int), // [T3b-4 step 2b]
        forall|j2: int| 0 <= j2 < keys.len() && kid((#[trigger] keys[j2]).0@) != cfg.c[start_ts.0 as int].primary ==>
            prim_authorized(cfg, si, log, env, others, start_ts.0 as int, cts.0 as int), // [MS-1c]
        0 <= j <= keys.len(),
        !replay(log).gave_up.contains(start_ts.0 as int), // [PL-2] the client contract
    ensures
        store_composed(cfg, si, commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j), env, others, commit_sched(sched, outs, j)),
{
    // [PL-9] the classic freshness gives what the general composition needs (`lemma_marked_of_fresh`)
    assert forall|j2: int| 0 <= j2 < keys.len() && outs[j2] is Some implies
        crate::ports::tikv::surface::segments::commit_key_ok(replay(log), v, (#[trigger] keys[j2]).0@, cts.0 as int) by {
        assert(is_encoded(keys[j2].0@) && mine(cfg, si, kid(keys[j2].0@)));
        crate::ports::tikv::surface::couple::lemma_marked_of_fresh(cfg, si, v, replay(log), keys[j2].0@, cts.0 as int);
    }
    lemma_commit_log_composed_m(cfg, si, log, env, others, sched, v, keys, start_ts, cts, states, outs, j);
}

/// [TIO-5c] A classic commit's effect, of a TSO-ticketed transaction, adds only segments that claim the facts the command
/// carries (`run_model::segs_claim`): every prefix of the chain is composed (`lemma_commit_log_composed_m`), so the
/// ticketed transaction is undecided at the store throughout (`run_wf`), and the chain's labels are the command's.
pub proof fn lemma_commit_log_claims_eff(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    c: crate::ports::tikv::storage::txn::commands::Commit, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        commit_chain(v, c.keys@, c.lock_ts, c.commit_ts, states, outs),
        keys_hosted(cfg, si, c.keys@, c.lock_ts.0 as int), tx_known(cfg, c.lock_ts.0 as int),
        forall|j2: int| 0 <= j2 < c.keys@.len() && outs[j2] is Some ==> crate::ports::tikv::surface::segments::commit_key_ok(replay(log), v, (#[trigger] c.keys@[j2]).0@, c.commit_ts.0 as int),
        c.lock_ts.0 < c.commit_ts.0,
        begun(env, c.lock_ts.0 as int), commit_evidence_at(cfg, si, log, env, others, c.lock_ts.0 as int, c.commit_ts.0 as int),
        forall|j2: int| 0 <= j2 < c.keys@.len() && kid((#[trigger] c.keys@[j2]).0@) != cfg.c[c.lock_ts.0 as int].primary ==>
            prim_authorized(cfg, si, log, env, others, c.lock_ts.0 as int, c.commit_ts.0 as int),
        !replay(log).gave_up.contains(c.lock_ts.0 as int),
        ticketed(env, c.lock_ts.0 as int, c.commit_ts.0 as int),
    ensures
        crate::ports::tikv::surface::run_model::segs_claim(cfg, log,
            commit_log(cfg, log, c.keys@, c.lock_ts.0 as int, c.commit_ts.0 as int, outs, c.keys@.len() as int),
            crate::ports::tikv::storage::txn::commands::Command::Commit(c)),
{
    let t = c.lock_ts.0 as int;
    let cts = c.commit_ts.0 as int;
    let keys = c.keys@;
    assert forall|j2: int| 0 <= j2 <= keys.len() implies
        !(#[trigger] replay(commit_log(cfg, log, keys, t, cts, outs, j2))).decided.dom().contains(t) by {
        lemma_commit_log_composed_m(cfg, si, log, env, others, sched, v, keys, c.lock_ts, c.commit_ts, states, outs, j2);
        lemma_run_wf(cfg, si, commit_log(cfg, log, keys, t, cts, outs, j2), env, others, commit_sched(sched, outs, j2));
    }
    crate::ports::tikv::surface::run_model::lemma_commit_log_claims(cfg, log, c, outs, keys.len() as int);
}

pub proof fn lemma_commit_log_composed_m(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, keys: Seq<Key>,
    start_ts: TimeStamp, cts: TimeStamp, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        commit_chain(v, keys, start_ts, cts, states, outs),
        keys_hosted(cfg, si, keys, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        // [T2-4e] the committed keys' freshness (as `lemma_commit_segments_m`: [PL-9] as a commit needs it)
        forall|j2: int| 0 <= j2 < keys.len() && outs[j2] is Some ==> crate::ports::tikv::surface::segments::commit_key_ok(replay(log), v, (#[trigger] keys[j2]).0@, cts.0 as int),
        start_ts.0 < cts.0,
        begun(env, start_ts.0 as int), commit_evidence_at(cfg, si, log, env, others, start_ts.0 as int, cts.0 as int), // [T3b-4 step 2b]
        forall|j2: int| 0 <= j2 < keys.len() && kid((#[trigger] keys[j2]).0@) != cfg.c[start_ts.0 as int].primary ==>
            prim_authorized(cfg, si, log, env, others, start_ts.0 as int, cts.0 as int), // [MS-1c]
        0 <= j <= keys.len(),
        !replay(log).gave_up.contains(start_ts.0 as int), // [PL-2] the client contract
    ensures
        store_composed(cfg, si, commit_log(cfg, log, keys, start_ts.0 as int, cts.0 as int, outs, j), env, others, commit_sched(sched, outs, j)),
    decreases j,
{
    let t = start_ts.0 as int;
    let c = cts.0 as int;
    lemma_env_cert(cfg, si, log, env, others, sched);
    lemma_decided_commit_of_evidence(cfg, si, log, env, others, sched, t, c); // [T3b-4 step 2b]
    if j > 0 {
        lemma_commit_log_composed_m(cfg, si, log, env, others, sched, v, keys, start_ts, cts, states, outs, j - 1);
        let l = commit_log(cfg, log, keys, t, c, outs, j - 1);
        let sc = commit_sched(sched, outs, j - 1);
        if outs[j - 1] is Some && outs[j - 1].unwrap().commit_ts.0 == 0 {
            // [T4c] a stale pessimistic lock's rollback: no evidence
            let kb = keys[j - 1].0@;
            let label = crate::ports::tikv::surface::couple::pess_rollback_label(kid(kb), t);
            crate::ports::tikv::surface::segments::lemma_commit_segments_m(cfg, si, log, v, keys, start_ts, cts, states, outs, j - 1);
            crate::ports::tikv::surface::segments::lemma_commit_segments_m(cfg, si, log, v, keys, start_ts, cts, states, outs, j);
            assert(commit_log(cfg, log, keys, t, c, outs, j) == action_seg(cfg, l, label));
            lemma_store_segment(cfg, si, l, env, others, sc, label);
        } else if outs[j - 1] is Some {
            let kb = keys[j - 1].0@;
            let label = commit_label(cfg, replay(l), kid(kb), t, c);
            crate::ports::tikv::surface::segments::lemma_commit_segments_m(cfg, si, log, v, keys, start_ts, cts, states, outs, j - 1);
            crate::ports::tikv::surface::segments::lemma_commit_segments_m(cfg, si, log, v, keys, start_ts, cts, states, outs, j);
            assert(commit_log(cfg, log, keys, t, c, outs, j) == action_seg(cfg, l, label));
            assert(replay(l).commit_auth == replay(log).commit_auth);
            assert(replay(l).decided == replay(log).decided); // [T3b-4 step 2b] the evidence's decision, framed
            lemma_ev_commit(cfg, si, l, env, others, sc, kid(kb), t, c);
            lemma_store_segment(cfg, si, l, env, others, sc, label);
        }
    }
}

/// [T4c-H3f] An acquire's evidence: the transaction begun (as a prewrite's).
pub proof fn lemma_ev_acquire(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, k: int, t: int, f: int)
    requires store_composed(cfg, si, log, env, others, sched), begun(env, t),
    ensures ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), crate::ports::tikv::surface::couple::acquire_label(k, t, f)),
{
    lemma_run_state(cfg, si, log, env, others, sched);
}

/// [T4c-H3f] An acquire's segments extend the run: each written lock's label admitted (the transaction begun).
pub proof fn lemma_acq_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    keys: Seq<(Key, bool, bool)>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, fut: TimeStamp, min_commit_ts: TimeStamp,
    allow: bool, states: Seq<Seq<Modify>>,
    outs: Seq<crate::ports::tikv::storage::mvcc::Result<(crate::ports::tikv::storage::PessimisticLockKeyResult, crate::ports::tikv::txn_types::OldValue)>>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_chain(v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs),
        crate::ports::tikv::surface::segments::acq_premises(cfg, si, log, keys, start_ts, primary, ttl, fut, min_commit_ts),
        begun(env, start_ts.0 as int),
        0 <= j <= keys.len(),
    ensures
        store_composed(cfg, si, crate::ports::tikv::surface::segments::acq_log(cfg, log, keys, start_ts.0 as int, states, j), env,
            others,
            crate::ports::tikv::surface::segments::acq_sched(sched, states, j)),
    decreases j,
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    if j > 0 {
        lemma_acq_log_composed(cfg, si, log, env, others, sched, v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs, j - 1);
        crate::ports::tikv::surface::segments::lemma_acq_segments(cfg, si, log, v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs, j);
        let l = crate::ports::tikv::surface::segments::acq_log(cfg, log, keys, start_ts.0 as int, states, j - 1);
        let sc = crate::ports::tikv::surface::segments::acq_sched(sched, states, j - 1);
        if crate::ports::tikv::surface::segments::acq_writes(states, j - 1) {
            let f = crate::ports::tikv::surface::segments::acq_lock(states, j - 1).for_update_ts.0 as int;
            let label = crate::ports::tikv::surface::couple::acquire_label(kid(keys[j - 1].0.0@), start_ts.0 as int, f);
            assert(crate::ports::tikv::surface::segments::acq_log(cfg, log, keys, start_ts.0 as int, states, j) == action_seg(cfg, l, label));
            lemma_ev_acquire(cfg, si, l, env, others, sc, kid(keys[j - 1].0.0@), start_ts.0 as int, f);
            lemma_store_segment(cfg, si, l, env, others, sc, label);
        }
    }
}

/// [T4c-H3g] A pessimistic prewrite's segments extend the run: the conversion's `PrewritePessimistic` carries no evidence,
/// a pushed primary's `PushMin` and the amend's `AcquirePessimistic` the transaction begun.
pub proof fn lemma_pp_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, ms: Seq<Mutation>,
    start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp,
    states: Seq<Seq<Modify>>, outs: Seq<crate::ports::tikv::storage::mvcc::Result<(TimeStamp, crate::ports::tikv::txn_types::OldValue)>>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_pess(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts,
            txn_source, fut, states, outs),
        crate::ports::tikv::surface::segments::pp_premises(cfg, si, ms, start_ts, primary, ttl, min_commit_ts, fut),
        begun(env, start_ts.0 as int),
        0 <= j <= ms.len(),
    ensures
        store_composed(cfg, si, crate::ports::tikv::surface::segments::pp_log(cfg, log, v, ms, start_ts.0 as int, states, j), env, others, crate::ports::tikv::surface::segments::pp_sched(sched, cfg, v, ms, states, j)),
    decreases j,
{
    let t = start_ts.0 as int;
    lemma_env_cert(cfg, si, log, env, others, sched);
    if j > 0 {
        lemma_pp_log_composed(cfg, si, log, env, others, sched, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, states, outs, j - 1);
        crate::ports::tikv::surface::segments::lemma_pp_segments(cfg, si, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, states, outs, j);
        let l = crate::ports::tikv::surface::segments::pp_log(cfg, log, v, ms, t, states, j - 1);
        let sc = crate::ports::tikv::surface::segments::pp_sched(sched, cfg, v, ms, states, j - 1);
        let k = kid(ms[j - 1].spec_key().0@);
        if crate::ports::tikv::surface::segments::pp_writes(states, j - 1) {
            let l1 = crate::ports::tikv::surface::segments::pp_mid(cfg, log, v, ms, t, states, j - 1);
            if lock_at(v, ms[j - 1].spec_key().0@) is Some {
                let label1 = crate::ports::tikv::surface::couple::prewrite_pess_label(k, t);
                assert(l1 == action_seg(cfg, l, label1));
                lemma_store_segment(cfg, si, l, env, others, sc, label1);
                let lk = crate::ports::tikv::surface::codec::lock_of(crate::ports::tikv::surface::segments::pp_bytes(states, j - 1)).unwrap();
                if crate::ports::tikv::surface::couple::conv_pushed(cfg, lk) {
                    let label2 = crate::ports::tikv::surface::abort::push_label(t, lock_floor(lk));
                    assert(crate::ports::tikv::surface::segments::pp_log(cfg, log, v, ms, t, states, j) == action_seg(cfg, l1, label2));
                    lemma_ev_push(cfg, si, l1, env, others, sc.push(0), t, lock_floor(lk));
                    lemma_store_segment(cfg, si, l1, env, others, sc.push(0), label2);
                } else {
                    assert(crate::ports::tikv::surface::segments::pp_log(cfg, log, v, ms, t, states, j) == l1);
                }
            } else {
                let label1 = crate::ports::tikv::surface::couple::acquire_label(k, t, t);
                assert(l1 == action_seg(cfg, l, label1));
                lemma_ev_acquire(cfg, si, l, env, others, sc, k, t, t);
                lemma_store_segment(cfg, si, l, env, others, sc, label1);
                let label2 = crate::ports::tikv::surface::couple::prewrite_pess_label(k, t);
                assert(crate::ports::tikv::surface::segments::pp_log(cfg, log, v, ms, t, states, j) == action_seg(cfg, l1, label2));
                lemma_store_segment(cfg, si, l1, env, others, sc.push(0), label2);
            }
        }
    }
}

/// [T4c-H3f] A pessimistic rollback's segments extend the run: a `PessimisticRollback` carries no evidence.
pub proof fn lemma_pr_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, keys: Seq<Key>,
    start_ts: TimeStamp, fut: TimeStamp, states: Seq<MvccTxn>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_chain(v, keys, start_ts, fut, states),
        crate::ports::tikv::surface::segments::pr_hosted(cfg, si, keys),
        0 <= j <= keys.len(),
    ensures
        store_composed(cfg, si, crate::ports::tikv::surface::segments::pr_log(cfg, log, v, keys, start_ts, fut, j), env,
            others,
            crate::ports::tikv::surface::segments::pr_sched(sched, v, keys, start_ts, fut, j)),
    decreases j,
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    if j > 0 {
        lemma_pr_log_composed(cfg, si, log, env, others, sched, v, keys, start_ts, fut, states, j - 1);
        crate::ports::tikv::surface::segments::lemma_pr_segments(cfg, si, log, v, keys, start_ts, fut, states, j);
        let l = crate::ports::tikv::surface::segments::pr_log(cfg, log, v, keys, start_ts, fut, j - 1);
        let sc = crate::ports::tikv::surface::segments::pr_sched(sched, v, keys, start_ts, fut, j - 1);
        if crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_rolls(v, keys[j - 1].0@, start_ts, fut) {
            let label = crate::ports::tikv::surface::couple::pess_rollback_label(kid(keys[j - 1].0@), start_ts.0 as int);
            assert(crate::ports::tikv::surface::segments::pr_log(cfg, log, v, keys, start_ts, fut, j) == action_seg(cfg, l, label));
            lemma_store_segment(cfg, si, l, env, others, sc, label);
        }
    }
}

/// [T1c] A rollback shape's segments extend the run: the rollback's label is admitted (its evidence), the collapse
/// carries none.
pub proof fn lemma_rollback_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, kb: Seq<u8>,
    start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool, old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        rollback_shape_outcome(v, kb, start_ts, collapse_own, collapse_missing, old, new, r),
        is_encoded(kb), mine(cfg, si, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        start_ts.0 > 0,
        kid(kb) == cfg.c[start_ts.0 as int].primary ==> begun(env, start_ts.0 as int)
            && (crate::ports::tikv::surface::abort::async_own(v, kb, start_ts.0 as int) ==> fenced_any(cfg, si, log, env, others, start_ts.0 as int) || replay(log).abort_auth.contains(start_ts.0 as int)), // [T3b-4 step 2b-3] [C-2] or the authority
        kid(kb) != cfg.c[start_ts.0 as int].primary ==>
            prim_abort_auth(cfg, si, log, env, others, start_ts.0 as int) || replay(env).cancelled.contains(start_ts.0 as int) || fenced_any(cfg, si, log, env, others, start_ts.0 as int), // [MS-1c]
        0 <= j <= rb_stages(v, kb, start_ts, collapse_own, collapse_missing, old, new),
    ensures store_composed(cfg, si, rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j), env,
        others,
        cleanup_sched(sched, crate::ports::tikv::surface::abort::rb_segs(v, kb, start_ts, collapse_own, collapse_missing, old, new, j))), // [T3b-5 step 3c (C)] segments
    decreases j,
{
    let t = start_ts.0 as int;
    let k = kid(kb);
    lemma_env_cert(cfg, si, log, env, others, sched);
    // [T3b-4 step 2b-3] the transaction's own async lock at its primary: fenced or authorized (the evidence), hence not decided
    if k == cfg.c[t].primary && crate::ports::tikv::surface::abort::async_own(v, kb, t) {
        lemma_run_wf(cfg, si, log, env, others, sched);
        if fenced_any(cfg, si, log, env, others, t) { lemma_no_decided_of_fence(cfg, si, log, env, others, sched, t); } else { lemma_no_decided_of_auth(cfg, si, log, env, others, sched, t); } // [C-2]
    }
    let norec = crate::ports::tikv::surface::abort::rb_norec(v, kb, start_ts, collapse_missing); // [T3b-5 step 3c (C)]
    let own = crate::ports::tikv::surface::abort::cu_own(v, kb, start_ts);
    if j == 1 && norec && !own {
        // [T3b-5 step 3c (C)] the earlier rollback's collapse alone: no evidence
        lemma_rollback_segments(cfg, si, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, r, 1);
        let c = rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new).1.unwrap();
        let label = collapse_label(k, c);
        assert(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == action_seg(cfg, log, label));
        assert(ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), label));
        lemma_store_segment(cfg, si, log, env, others, sched, label);
        assert(crate::ports::tikv::surface::abort::rb_segs(v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == 1);
    } else if j == 1 && norec {
        // [T3b-5 step 3c (C)] the own lock at a secondary released without a record: the rollback's segment (its evidence),
        // then its entry's collapse (none)
        lemma_rollback_segments(cfg, si, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, r, 1);
        let label1 = abort_label(cfg, k, t, abort_ev(cfg, log, v, kb, t, crate::ports::tikv::surface::abort::rb_gives_up(v, kb, start_ts, collapse_missing)));
        let la = action_seg(cfg, log, label1);
        assert(log_inv(cfg, si, la) && fully_closed(la)); // the chain certified the pair's first segment
        lemma_ev_abort(cfg, si, log, env, others, sched, v, kb, t, crate::ports::tikv::surface::abort::rb_gives_up(v, kb, start_ts, collapse_missing));
        lemma_store_segment(cfg, si, log, env, others, sched, label1);
        let sc1 = sched.push(0);
        let label2 = collapse_label(k, t);
        assert(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == action_seg(cfg, la, label2));
        assert(ev_ok(cfg, global(cfg, run_state(cfg, si, la, env, others, sc1)), label2));
        lemma_store_segment(cfg, si, la, env, others, sc1, label2);
        assert(crate::ports::tikv::surface::abort::rb_segs(v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == 2);
        assert(cleanup_sched(sched, 2) == sc1.push(0));
    } else if j == 1 {
        lemma_rollback_segments(cfg, si, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, r, 1);
        let label = abort_label(cfg, k, t, abort_ev(cfg, log, v, kb, t, crate::ports::tikv::surface::abort::rb_gives_up(v, kb, start_ts, collapse_missing)));
        assert(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == action_seg(cfg, log, label));
        lemma_ev_abort(cfg, si, log, env, others, sched, v, kb, t, crate::ports::tikv::surface::abort::rb_gives_up(v, kb, start_ts, collapse_missing));
        lemma_store_segment(cfg, si, log, env, others, sched, label);
        assert(crate::ports::tikv::surface::abort::rb_segs(v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == 1);
    } else if j == 2 {
        lemma_rollback_log_composed(cfg, si, log, env, others, sched, v, kb, start_ts, collapse_own, collapse_missing, old, new, r, 1);
        let l1 = rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1);
        let n1 = crate::ports::tikv::surface::abort::rb_segs(v, kb, start_ts, collapse_own, collapse_missing, old, new, 1);
        let sc1 = cleanup_sched(sched, n1);
        assert(crate::ports::tikv::surface::abort::rb_segs(v, kb, start_ts, collapse_own, collapse_missing, old, new, 2) == n1 + 1);
        assert(cleanup_sched(sched, n1 + 1) == sc1.push(0));
        lemma_rollback_segments(cfg, si, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, r, 2);
        let c = rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new).1.unwrap();
        let label = collapse_label(k, c);
        assert(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 2) == action_seg(cfg, l1, label));
        // a collapse carries no evidence
        assert(ev_ok(cfg, global(cfg, run_state(cfg, si, l1, env, others, sc1)), label));
        lemma_store_segment(cfg, si, l1, env, others, sc1, label);
    }
}

/// [T1c] A cleanup's segments extend the run (the rollback shape, collapsing iff unprotected).
pub proof fn lemma_cleanup_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, kb: Seq<u8>,
    start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        cleanup_outcome(v, kb, start_ts, protect, old, new, r),
        is_encoded(kb), mine(cfg, si, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        start_ts.0 > 0,
        kid(kb) == cfg.c[start_ts.0 as int].primary ==> begun(env, start_ts.0 as int)
            && (crate::ports::tikv::surface::abort::async_own(v, kb, start_ts.0 as int) ==> fenced_any(cfg, si, log, env, others, start_ts.0 as int) || replay(log).abort_auth.contains(start_ts.0 as int)), // [T3b-4 step 2b-3] [C-2]
        kid(kb) != cfg.c[start_ts.0 as int].primary ==>
            prim_abort_auth(cfg, si, log, env, others, start_ts.0 as int) || replay(env).cancelled.contains(start_ts.0 as int) || fenced_any(cfg, si, log, env, others, start_ts.0 as int), // [MS-1c]
        0 <= j <= cu_stages(v, kb, start_ts, protect, old, new),
    ensures store_composed(cfg, si, cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j), env,
        others,
        cleanup_sched(sched, crate::ports::tikv::surface::abort::rb_segs(v, kb, start_ts, !protect, !protect, old, new, j))), // [T3b-5 step 3c (C)] segments
{
    lemma_rollback_log_composed(cfg, si, log, env, others, sched, v, kb, start_ts, !protect, !protect, old, new, r, j);
}

/// [T1c] The evidence a rollback command's keys carry, held by the run: at the primary the transaction begun; at a
/// secondary the decision against it (the primary's abort observed, or the client's cancellation).
pub open spec fn abort_evidence_keys(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, keys: Seq<Key>, t: int) -> bool {
    forall|j: int| 0 <= j < keys.len() ==> {
        let k = kid((#[trigger] keys[j]).0@);
        &&& (k == cfg.c[t].primary ==> begun(env, t))
        &&& (k != cfg.c[t].primary ==> prim_abort_auth(cfg, si, log, env, others, t) || replay(env).cancelled.contains(t))
    }
}

/// [T1c] A rollback command's chain extends the run: each key's segments are admitted (the evidence per key; the
/// store's `abort_auth` is untouched by the chain).
pub proof fn lemma_rollback_chain_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, keys: Seq<Key>,
    start_ts: TimeStamp, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        rollback_chain(v, keys, start_ts, states, outs),
        keys_hosted(cfg, si, keys, start_ts.0 as int), tx_known(cfg, start_ts.0 as int), start_ts.0 > 0,
        // [T3b-4 step 2b-3] the chain's premise per key (the client's evidence implies it over classic locks, the resolver's always)
        abort_chain_premise_keys(cfg, si, log, env, others, keys, start_ts.0 as int),
        0 <= j <= keys.len(),
    ensures store_composed(cfg, si, rollback_log(cfg, log, v, keys, start_ts, states, j), env, others, rollback_sched(sched, v, keys, start_ts, states, j)),
    decreases j,
{
    let t = start_ts.0 as int;
    lemma_env_cert(cfg, si, log, env, others, sched);
    lemma_run_wf(cfg, si, log, env, others, sched); // [T3b-4 step 2b-3]
    lemma_rollback_keys_premises(cfg, si, log, env, others, sched, v, keys, t);
    if j > 0 {
        lemma_rollback_chain_composed(cfg, si, log, env, others, sched, v, keys, start_ts, states, outs, j - 1);
        lemma_rollback_chain_segments(cfg, si, log, v, keys, start_ts, states, outs, j - 1);
        let l = rollback_log(cfg, log, v, keys, start_ts, states, j - 1);
        let sc = rollback_sched(sched, v, keys, start_ts, states, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        let kb = keys[j - 1].0@;
        let old = states[j - 1];
        let new = states[j];
        let r = outs[j - 1];
        let st = cu_stages(vv, kb, start_ts, false, old, new);
        assert(cleanup_outcome_at(v, keys, start_ts, states, outs, j - 1));
        assert(cleanup_outcome(v, kb, start_ts, false, old, new, r));
        assert(untouched(old.modifies@, kb));
        lemma_cleanup_outcome_stable(v, old.modifies@, kb, start_ts, false, old, new, r);
        assert(replay(l).abort_auth == replay(log).abort_auth);
        assert(is_encoded(kb) && mine(cfg, si, kid(kb)) && cfg.c[t].keys.contains(kid(kb)));
        lemma_untouched(v, old.modifies@, kb); // [T3b-2] the key's lock at the running view is the start's
        // [T3b-4 step 2b-3] the evidence at the stage: the primary's own async lock fenced (through the Couple at the start), the fence framed
        let k = kid(kb);
        if k == cfg.c[t].primary && crate::ports::tikv::surface::abort::async_own(vv, kb, t) {
            assert(lock_at(v, kb) == lock_at(vv, kb));
            crate::ports::tikv::surface::codec::axiom_kid(kb);
            assert(crate::ports::tikv::surface::codec::kof(k) == kb);
            assert(is_encoded(kb) && mine(cfg, si, k));
                assert(lock_at(v, kof(k)) is Some && lock_at(v, kof(k)).unwrap().use_async_commit);
                assert(replay(log).locks.dom().contains(k));
                assert(replay(log).locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
                assert(replay(log).mins.dom().contains(k));
            assert(async_own_proj(log, k, t));
            assert(fenced_any(cfg, si, log, env, others, t) || replay(log).abort_auth.contains(t)); // [C-2]
        }
        lemma_fenced_any_grows(cfg, si, log, l, env, others, t); // [MS-1c] a fence at any store stays; the authorities and decisions as they were
        lemma_prim_evidence_kept(cfg, si, log, l, env, others, t, 0);
        lemma_cleanup_log_composed(cfg, si, l, env, others, sc, vv, kb, start_ts, false, old, new, r, st);
        assert(rollback_log(cfg, log, v, keys, start_ts, states, j) == cleanup_log(cfg, l, vv, kb, start_ts, false, old, new, st));
        assert(rollback_sched(sched, v, keys, start_ts, states, j) == cleanup_sched(sc, crate::ports::tikv::surface::abort::cu_segs(vv, kb, start_ts, false, old, new))); // [T3b-5 step 3c (C)]
    }
}

/// [T1c] The evidence a resolve's locks carry, held by the run: for a commit, the transaction begun and ticketed at
/// the status's timestamp, a secondary's commit authorized by the primary's reply; for a rollback, the rollback's.
pub open spec fn resolve_evidence(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, done: int) -> bool {
    forall|j: int| 0 <= j < done ==> #[trigger] resolve_evidence_at(cfg, si, log, env, others, key_locks, statuses, j)
}
/// The evidence of lock `j`'s resolution ([T2-3d] named, so that it can be carried per lock).
pub open spec fn resolve_evidence_at(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, j: int) -> bool {
    let k = kid(rl_key(key_locks, j));
    let t = rl_txn(key_locks, j).0 as int;
    let cts = rl_cts(statuses, key_locks, j).0 as int;
    if cts != 0 {
        &&& begun(env, t) && commit_evidence_at(cfg, si, log, env, others, t, cts) // [T3b-4 step 2b]
        &&& (k != cfg.c[t].primary ==> prim_authorized(cfg, si, log, env, others, t, cts))
    } else {
        // [T3b-4 step 2b-3] [C-2] at the primary: begun, and the store's abort authority or a fence (the resolver's rollback
        // follows `CheckTxnStatus`, which wrote or found the record, or `CheckSecondaryLocks`, which fenced — never bare
        // `begun`: evidence that survives the transaction's own late async prewrite); elsewhere the decision against it, or the fence
        &&& (k == cfg.c[t].primary ==> begun(env, t) && (prim_abort_auth(cfg, si, log, env, others, t) || fenced_any(cfg, si, log, env, others, t)))
        &&& (k != cfg.c[t].primary ==> prim_abort_auth(cfg, si, log, env, others, t) || replay(env).cancelled.contains(t) || fenced_any(cfg, si, log, env, others, t))
    }
}

/// [C-2] An abort-authorized transaction is neither committed nor decided (`run_wf`: the authority is of an aborted
/// transaction, which never commits; a decision is a commit).
pub proof fn lemma_no_decided_of_auth(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, t: int)
    requires store_composed(cfg, si, log, env, others, sched), tx_known(cfg, t), prim_abort_auth(cfg, si, log, env, others, t),
    ensures !replay(log).commits.dom().contains(t), !replay(log).decided.dom().contains(t),
{
    lemma_run_state(cfg, si, log, env, others, sched);
    lemma_home_state(cfg, si, log, env, others, sched);
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    assert(prim_proj(cfg, si, log, env, others, t).abort_auth.contains(t));
    assert(g.abort_auth.contains(t)); // the primary's store's
    assert(g.aborted.contains(t)); // `authority_sound`
    assert(!g.commits.dom().contains(t)); // `wf`
    if replay(log).commits.dom().contains(t) { assert(primary_home(cfg, t) == si); assert(g.commits.dom().contains(t)); }
    if replay(log).decided.dom().contains(t) { assert(replay(log).commits.dom().contains(t)); } // `store_ok`
}

/// [T3b-4 step 2b-3] A fenced transaction is neither committed nor decided: a fence says it never commits (`run_wf`), and
/// a decision is a commit.
pub proof fn lemma_no_decided_of_fence(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, t: int)
    requires store_composed(cfg, si, log, env, others, sched), tx_known(cfg, t), fenced_any(cfg, si, log, env, others, t),
    ensures !replay(log).commits.dom().contains(t), !replay(log).decided.dom().contains(t),
{
    lemma_run_state(cfg, si, log, env, others, sched);
    lemma_fenced_any_global(cfg, si, log, env, others, sched, t);
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    let k = choose|k: int| #[trigger] g.fence.contains((t, k));
    assert(!g.commits.dom().contains(t)); // `wf`: a fenced transaction never commits
    if replay(log).commits.dom().contains(t) { assert(primary_home(cfg, t) == si); assert(g.commits.dom().contains(t)); }
    if replay(log).decided.dom().contains(t) { assert(replay(log).commits.dom().contains(t)); }
}

/// [T3b-4 step 2b-3] The resolver's rollback chain premise: a fenced transaction is not decided (its own async lock at the
/// primary, read through the Couple).
pub proof fn lemma_rollback_keys_premises(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, keys: Seq<Key>, t: int)
    requires
        store_composed(cfg, si, log, env, others, sched), tx_known(cfg, t), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)), keys_hosted(cfg, si, keys, t),
        abort_chain_premise_keys(cfg, si, log, env, others, keys, t),
    ensures forall|j2: int| 0 <= j2 < keys.len() && kid((#[trigger] keys[j2]).0@) == cfg.c[t].primary && crate::ports::tikv::surface::abort::async_own(v, keys[j2].0@, t) ==>
        !replay(log).decided.dom().contains(t),
{
    assert forall|j2: int| 0 <= j2 < keys.len() && kid((#[trigger] keys[j2]).0@) == cfg.c[t].primary && crate::ports::tikv::surface::abort::async_own(v, keys[j2].0@, t) implies
        !replay(log).decided.dom().contains(t) by {
        let kb = keys[j2].0@;
        let k = kid(kb);
        crate::ports::tikv::surface::codec::axiom_kid(kb);
        assert(crate::ports::tikv::surface::codec::kof(k) == kb);
        assert(is_encoded(kb) && mine(cfg, si, k));
                assert(lock_at(v, kof(k)) is Some && lock_at(v, kof(k)).unwrap().use_async_commit);
                assert(replay(log).locks.dom().contains(k));
                assert(replay(log).locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
                assert(replay(log).mins.dom().contains(k));
        assert(async_own_proj(log, k, t));
        if fenced_any(cfg, si, log, env, others, t) { lemma_no_decided_of_fence(cfg, si, log, env, others, sched, t); } else { lemma_no_decided_of_auth(cfg, si, log, env, others, sched, t); } // [C-2]
    }
}

/// [C-2] The chain's premise per key of a rollback: at the primary the transaction begun and — if its own async lock
/// stands there — fenced or abort-authorized; elsewhere the decision against it or the fence. The client's evidence
/// gives it over classic locks (`lemma_resolver_evidence_of_client`), the resolver's evidence always
/// (`lemma_chain_premise_of_resolver`).
pub open spec fn abort_chain_premise_keys(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, keys: Seq<Key>, t: int) -> bool {
    forall|j: int| 0 <= j < keys.len() ==> {
        let k = kid((#[trigger] keys[j]).0@);
        &&& (k == cfg.c[t].primary ==> begun(env, t) && (async_own_proj(log, k, t) ==> fenced_any(cfg, si, log, env, others, t) || prim_abort_auth(cfg, si, log, env, others, t)))
        &&& (k != cfg.c[t].primary ==> prim_abort_auth(cfg, si, log, env, others, t) || replay(env).cancelled.contains(t) || fenced_any(cfg, si, log, env, others, t))
    }
}

/// [C-2] The resolver's evidence implies the chain's premise.
pub proof fn lemma_chain_premise_of_resolver(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, keys: Seq<Key>, t: int)
    requires resolver_abort_evidence_keys(cfg, si, log, env, others, keys, t),
    ensures abort_chain_premise_keys(cfg, si, log, env, others, keys, t),
{
    assert forall|j: int| 0 <= j < keys.len() implies ({
        let k = kid((#[trigger] keys[j]).0@);
        &&& (k == cfg.c[t].primary ==> begun(env, t) && (async_own_proj(log, k, t) ==> fenced_any(cfg, si, log, env, others, t) || prim_abort_auth(cfg, si, log, env, others, t)))
        &&& (k != cfg.c[t].primary ==> prim_abort_auth(cfg, si, log, env, others, t) || replay(env).cancelled.contains(t) || fenced_any(cfg, si, log, env, others, t))
    }) by {}
}

/// [T3b-4 step 2b-3] The client's rollback evidence over classic locks gives the chain's premise (no async lock of its own).
pub proof fn lemma_resolver_evidence_of_client(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, v: MvccView, keys: Seq<Key>, t: int)
    requires
        couple(cfg, si, v, replay(log)), keys_hosted(cfg, si, keys, t),
        abort_evidence_keys(cfg, si, log, env, others, keys, t),
        forall|j2: int| 0 <= j2 < keys.len() ==> crate::ports::tikv::surface::views::classic_lock(v, (#[trigger] keys[j2]).0@),
    ensures abort_chain_premise_keys(cfg, si, log, env, others, keys, t),
{
    assert forall|j: int| 0 <= j < keys.len() implies ({
        let k = kid((#[trigger] keys[j]).0@);
        &&& (k == cfg.c[t].primary ==> begun(env, t) && (async_own_proj(log, k, t) ==> fenced_any(cfg, si, log, env, others, t) || prim_abort_auth(cfg, si, log, env, others, t)))
        &&& (k != cfg.c[t].primary ==> prim_abort_auth(cfg, si, log, env, others, t) || replay(env).cancelled.contains(t) || fenced_any(cfg, si, log, env, others, t))
    }) by {
        let kb = keys[j].0@;
        let k = kid(kb);
        crate::ports::tikv::surface::codec::axiom_kid(kb);
        assert(crate::ports::tikv::surface::codec::kof(k) == kb);
        assert(is_encoded(kb) && mine(cfg, si, k));
        if k == cfg.c[t].primary && async_own_proj(log, k, t) {
            // [1PC-3] at the primary a minimum is an async record's (a raised classic record is a secondary's)
            assert(replay(log).mins.dom().contains(k) && replay(log).locks.dom().contains(k));
            assert(lock_at(v, kof(k)) is Some && crate::ports::tikv::surface::couple::lock_txn(lock_at(v, kof(k)).unwrap()) == t);
            assert(!crate::ports::tikv::surface::couple::raised_classic(cfg, k, lock_at(v, kof(k)).unwrap()));
            assert(lock_at(v, kof(k)) is Some && lock_at(v, kof(k)).unwrap().use_async_commit);
            assert(false);
        }
    }
}

/// [T3b-4 step 2b-3] The resolver's chain premise per lock: a fenced transaction is not decided.
pub proof fn lemma_resolve_locks_premises(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>)
    requires
        store_composed(cfg, si, log, env, others, sched), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)), rl_hosted(cfg, si, key_locks, statuses),
        resolve_evidence(cfg, si, log, env, others, key_locks, statuses, key_locks.len() as int),
    ensures forall|j2: int| 0 <= j2 < key_locks.len() && rl_cts(statuses, key_locks, j2).0 == 0 && kid(#[trigger] rl_key(key_locks, j2)) == cfg.c[rl_txn(key_locks, j2).0 as int].primary
        && crate::ports::tikv::surface::abort::async_own(v, rl_key(key_locks, j2), rl_txn(key_locks, j2).0 as int) ==> !replay(log).decided.dom().contains(rl_txn(key_locks, j2).0 as int),
{
    assert forall|j2: int| 0 <= j2 < key_locks.len() && rl_cts(statuses, key_locks, j2).0 == 0 && kid(#[trigger] rl_key(key_locks, j2)) == cfg.c[rl_txn(key_locks, j2).0 as int].primary
        && crate::ports::tikv::surface::abort::async_own(v, rl_key(key_locks, j2), rl_txn(key_locks, j2).0 as int) implies !replay(log).decided.dom().contains(rl_txn(key_locks, j2).0 as int) by {
        let kb = rl_key(key_locks, j2);
        let k = kid(kb);
        let t = rl_txn(key_locks, j2).0 as int;
        assert(resolve_evidence_at(cfg, si, log, env, others, key_locks, statuses, j2));
        crate::ports::tikv::surface::codec::axiom_kid(kb);
        assert(crate::ports::tikv::surface::codec::kof(k) == kb);
        assert(is_encoded(kb) && mine(cfg, si, k));
                assert(lock_at(v, kof(k)) is Some && lock_at(v, kof(k)).unwrap().use_async_commit);
                assert(replay(log).locks.dom().contains(k));
                assert(replay(log).locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
                assert(replay(log).mins.dom().contains(k));
        assert(async_own_proj(log, k, t));
        if fenced_any(cfg, si, log, env, others, t) { lemma_no_decided_of_fence(cfg, si, log, env, others, sched, t); } else { lemma_no_decided_of_auth(cfg, si, log, env, others, sched, t); } // [C-2]
    }
}

/// [T3b-4 step 2b-3] The resolver's rollback evidence per key (`ResolveLockLite` without a commit timestamp): as the
/// client's `abort_evidence_keys`, with the fence admitted — [C-2] and at the primary the store's abort authority or the
/// fence, never bare `begun` (the arrival evidence that survives the transaction's own late async prewrite).
pub open spec fn resolver_abort_evidence_keys(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, keys: Seq<Key>, t: int) -> bool {
    forall|j: int| 0 <= j < keys.len() ==> {
        let k = kid((#[trigger] keys[j]).0@);
        &&& (k == cfg.c[t].primary ==> begun(env, t) && (prim_abort_auth(cfg, si, log, env, others, t) || fenced_any(cfg, si, log, env, others, t)))
        &&& (k != cfg.c[t].primary ==> prim_abort_auth(cfg, si, log, env, others, t) || replay(env).cancelled.contains(t) || fenced_any(cfg, si, log, env, others, t))
    }
}

/// [T2-3d] The evidence of a resolve reads the evidence fields alone: the same at a history with the same fields.
pub proof fn lemma_resolve_evidence_frame(cfg: TCfg, si: int, log0: Seq<Entry>, log1: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, done: int)
    requires
        resolve_evidence(cfg, si, log0, env, others, key_locks, statuses, done),
        replay(log1).commit_auth == replay(log0).commit_auth, replay(log1).abort_auth == replay(log0).abort_auth,
        replay(log1).decided == replay(log0).decided, // [T3b-4 step 2b]
        // [T3b-4 step 2b-3] the fences grow ([C-2] the primary's evidence is the authority or the fence: no clause on the locks)
        forall|p: (int, int)| #[trigger] replay(log0).fence.contains(p) ==> replay(log1).fence.contains(p),
    ensures resolve_evidence(cfg, si, log1, env, others, key_locks, statuses, done),
{
    assert forall|j: int| 0 <= j < done implies #[trigger] resolve_evidence_at(cfg, si, log1, env, others, key_locks, statuses, j) by {
        assert(resolve_evidence_at(cfg, si, log0, env, others, key_locks, statuses, j));
        let t = rl_txn(key_locks, j).0 as int;
        let cts = rl_cts(statuses, key_locks, j).0 as int;
        let k = kid(rl_key(key_locks, j));
        // [MS-1c] the evidence at the primary's store is kept (the authorities and the decisions as they were), a fence stays
        lemma_prim_evidence_kept(cfg, si, log0, log1, env, others, t, cts);
        lemma_fenced_any_grows(cfg, si, log0, log1, env, others, t);
    }
}

/// [T1c] A resolve command's chain extends the run: each lock's segments are admitted (the evidence per lock; the
/// store's `commit_auth` and `abort_auth` are untouched by the chain).
pub proof fn lemma_resolve_chain_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, done: int, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        resolve_chain(v, key_locks, statuses, states, outs, done),
        rl_hosted(cfg, si, key_locks, statuses),
        crate::ports::tikv::surface::abort::rl_key_ok_of(replay(log), v, key_locks, statuses, outs, 0), // [T2-4e] [PL-9]
        forall|j2: int| 0 <= j2 < key_locks.len() && rl_cts(statuses, key_locks, j2).0 != 0 ==>
            decided_commit(replay(log), (#[trigger] rl_txn(key_locks, j2)).0 as int, rl_cts(statuses, key_locks, j2).0 as int), // [T3b-4 step 2b]
        resolve_evidence(cfg, si, log, env, others, key_locks, statuses, key_locks.len() as int),
        0 <= j <= done,
        crate::ports::tikv::surface::ready::rl_not_given_up(replay(log), key_locks, statuses), // [PL-2] the resolver's contract
    ensures store_composed(cfg, si, resolve_log(cfg, log, v, key_locks, statuses, states, outs, j), env, others, resolve_sched(sched, v, key_locks, statuses, states, outs, j)),
    decreases j,
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    lemma_run_wf(cfg, si, log, env, others, sched); // [T3b-4 step 2b-3]
    lemma_resolve_locks_premises(cfg, si, log, env, others, sched, v, key_locks, statuses);
    if j > 0 {
        lemma_resolve_chain_composed(cfg, si, log, env, others, sched, v, key_locks, statuses, states, outs, done, j - 1);
        lemma_resolve_chain_segments(cfg, si, log, v, key_locks, statuses, states, outs, done, j - 1);
        let l = resolve_log(cfg, log, v, key_locks, statuses, states, outs, j - 1);
        let sc = resolve_sched(sched, v, key_locks, statuses, states, outs, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        let kb = rl_key(key_locks, j - 1);
        let k = kid(kb);
        let t = rl_txn(key_locks, j - 1);
        let tt = t.0 as int;
        let cts = rl_cts(statuses, key_locks, j - 1);
        let old = rl_old(key_locks, states, j - 1);
        let new = states[j];
        let r = outs[j - 1];
        assert(resolve_outcome_at(v, key_locks, statuses, states, outs, j - 1));
        assert(old.modifies@ == states[j - 1].modifies@);
        assert(untouched(old.modifies@, kb));
        assert(replay(l).commit_auth == replay(log).commit_auth && replay(l).abort_auth == replay(log).abort_auth);
        assert(replay(l).decided == replay(log).decided); // [T3b-4 step 2b]
        assert(resolve_evidence_at(cfg, si, log, env, others, key_locks, statuses, j - 1)); // [T2-3d] the per-lock clause, named
        if cts.0 != 0 {
            if r is Some && r.unwrap().commit_ts.0 == 0 {
                // [T4c] a stale pessimistic lock's rollback: no evidence
                lemma_resolve_chain_segments(cfg, si, log, v, key_locks, statuses, states, outs, done, j);
                let label = crate::ports::tikv::surface::couple::pess_rollback_label(k, tt);
                assert(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j) == action_seg(cfg, l, label));
                lemma_store_segment(cfg, si, l, env, others, sc, label);
            } else if r is Some {
                lemma_resolve_chain_segments(cfg, si, log, v, key_locks, statuses, states, outs, done, j);
                let label = commit_label(cfg, replay(l), k, tt, cts.0 as int);
                assert(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j) == action_seg(cfg, l, label));
                lemma_ev_commit(cfg, si, l, env, others, sc, k, tt, cts.0 as int);
                lemma_store_segment(cfg, si, l, env, others, sc, label);
            }
        } else {
            lemma_cleanup_outcome_stable(v, old.modifies@, kb, t, false, old, new, r);
            let st = cu_stages(vv, kb, t, false, old, new);
            lemma_untouched(v, old.modifies@, kb); // [T3b-2]
            // [T3b-4 step 2b-3] the primary's async lock, if the transaction's own, is fenced: the evidence in the projection's
            // terms at the start, through the Couple (the key's lock at the running view is the start's), the fence framed
            if k == cfg.c[tt].primary && crate::ports::tikv::surface::abort::async_own(vv, kb, tt) {
                assert(lock_at(v, kb) == lock_at(vv, kb));
                crate::ports::tikv::surface::codec::axiom_kid(kb);
                assert(crate::ports::tikv::surface::codec::kof(k) == kb);
                assert(is_encoded(kb) && mine(cfg, si, k));
                assert(lock_at(v, kof(k)) is Some && lock_at(v, kof(k)).unwrap().use_async_commit);
                assert(replay(log).locks.dom().contains(k));
                assert(replay(log).locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
                assert(replay(log).mins.dom().contains(k));
                assert(async_own_proj(log, k, tt));
                assert(fenced_any(cfg, si, log, env, others, tt) || replay(log).abort_auth.contains(tt)); // [C-2]
            }
            lemma_fenced_any_grows(cfg, si, log, l, env, others, tt); // [MS-1c] a fence at any store stays; the authorities and decisions as they were
            lemma_prim_evidence_kept(cfg, si, log, l, env, others, tt, 0);
            lemma_cleanup_log_composed(cfg, si, l, env, others, sc, vv, kb, t, false, old, new, r, st);
        }
    }
}

/// [T1c] A push's evidence: the transaction begun.
pub proof fn lemma_ev_push(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, t: int, lower: int)
    requires store_composed(cfg, si, log, env, others, sched), begun(env, t),
    ensures ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), push_label(t, lower)),
{
    lemma_run_state(cfg, si, log, env, others, sched);
}

/// [T1c] A check's segments extend the run: the TTL rollback's (at the primary: the transaction begun), the push's
/// (the same evidence), or none.
pub proof fn lemma_check_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, kb: Seq<u8>,
    lock_ts: TimeStamp, current_ts: TimeStamp, caller_start_ts: TimeStamp, rollback_if_not_exist: bool, resolving: bool,
    old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>), j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        check_outcome(v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r),
        is_encoded(kb), mine(cfg, si, kid(kb)), tx_known(cfg, lock_ts.0 as int), kid(kb) == cfg.c[lock_ts.0 as int].primary,
        lock_ts.0 > 0,
        begun(env, lock_ts.0 as int),
        0 <= j <= ck_stages(v, kb, lock_ts, caller_start_ts, old, new, r),
    ensures store_composed(cfg, si, ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j), env, others, cleanup_sched(sched, j)),
{
    let t = lock_ts.0 as int;
    let k = kid(kb);
    lemma_env_cert(cfg, si, log, env, others, sched);
    assert(cfg.c.dom().contains(t));
    assert(cfg.c[t].keys.contains(cfg.c[t].primary)); // `config_ok`
    if ck_rollback(v, kb, lock_ts, r) {
        lemma_check_is_rollback(v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r);
        lemma_rollback_log_composed(cfg, si, log, env, others, sched, v, kb, lock_ts, true, false, old, new, r.1, j);
        // [T3b-5 step 3c (C)] a stage is a segment here: the own lock at the primary is protected (the Couple's clause), a
        // missing lock's record is protected (no unprotected action)
        if crate::ports::tikv::surface::abort::cu_own(v, kb, lock_ts) {
            crate::ports::tikv::surface::abort::lemma_own_protected_of_couple(cfg, si, v, replay(log), kb, lock_ts);
        }
        assert(!crate::ports::tikv::surface::abort::rb_norec(v, kb, lock_ts, false));
        assert(crate::ports::tikv::surface::abort::rb_segs(v, kb, lock_ts, true, false, old, new, j) == (if j <= 0 { 0int } else { j }));
        assert(cleanup_sched(sched, (if j <= 0 { 0int } else { j })) == cleanup_sched(sched, j));
    } else if ck_pushes(v, kb, lock_ts, caller_start_ts, r) && j >= 1 {
        lemma_check_segments(cfg, si, log, v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r, 1);
        let label = push_label(t, lock_floor(r.0->Uncommitted_lock));
        assert(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, 1) == action_seg(cfg, log, label));
        lemma_ev_push(cfg, si, log, env, others, sched, t, lock_floor(r.0->Uncommitted_lock));
        lemma_store_segment(cfg, si, log, env, others, sched, label);
    } else if crate::ports::tikv::surface::abort::ck_pess_unlock(v, kb, lock_ts, r) && j >= 1 {
        // [T4c] the stale pessimistic primary's rollback: no evidence
        lemma_check_segments(cfg, si, log, v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r, 1);
        let label = crate::ports::tikv::surface::couple::pess_rollback_label(k, t);
        assert(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, 1) == action_seg(cfg, log, label));
        lemma_store_segment(cfg, si, log, env, others, sched, label);
    }
}

/// The schedule after a prewrite command's segments: the store once per mutation written.
pub open spec fn prewrite_sched(sched: Seq<int>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 { sched } else {
        let s = prewrite_sched(sched, v, ms, start_ts, outs, j - 1);
        if prewrite_writes(v, ms[j - 1].spec_key().0@, ms[j - 1], start_ts, outs[j - 1]) { s.push(0) } else { s }
    }
}

/// A prewrite command's segments extend the run: each mutation's label is admitted (the transaction begun).
pub proof fn lemma_prewrite_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, ms: Seq<Mutation>,
    start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs),
        muts_hosted(cfg, si, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[start_ts.0 as int].primary, // [T3b-5 step 3c (C)]
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        begun(env, start_ts.0 as int),
        0 <= j <= ms.len(),
    ensures
        store_composed(cfg, si, prewrite_log(cfg, log, v, ms, start_ts, outs, j), env, others, prewrite_sched(sched, v, ms, start_ts, outs, j)),
    decreases j,
{
    let t = start_ts.0 as int;
    lemma_env_cert(cfg, si, log, env, others, sched);
    if j > 0 {
        lemma_prewrite_log_composed(cfg, si, log, env, others, sched, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs, j - 1);
        let l = prewrite_log(cfg, log, v, ms, start_ts, outs, j - 1);
        let sc = prewrite_sched(sched, v, ms, start_ts, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        if prewrite_writes(v, kb, ms[j - 1], start_ts, outs[j - 1]) {
            let label = prewrite_label(kid(kb), t);
            lemma_prewrite_segments(cfg, si, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states, outs, j);
            assert(prewrite_log(cfg, log, v, ms, start_ts, outs, j) == action_seg(cfg, l, label));
            lemma_ev_prewrite(cfg, si, l, env, others, sc, kid(kb), t);
            lemma_store_segment(cfg, si, l, env, others, sc, label);
        }
    }
}

/// [T3b-2] An async prewrite's evidence: the transaction begun; the fallback claim witnessed in the store's own
/// projection (the fallback step's classic record, or the classic duplicate lock it met: `fb_witness`).
pub proof fn lemma_ev_prewrite_async(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, k: int, t: int, min: int, fb: bool, kw: int)
    requires
        store_composed(cfg, si, log, env, others, sched), begun(env, t), tx_known(cfg, t),
        fb ==> cfg.c[t].keys.contains(kw) && fb_witness(replay(log), kw, t) && !cfg.pessimistic.contains(t), // [T4c] an optimistic transaction
    ensures ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), prewrite_async_label(k, t, min, fb)),
{
    lemma_run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, run_state(cfg, si, log, env, others, sched));
    if fb {
        assert(owns(g, t, kw) && !g.mins.dom().contains(kw));
        // [T4a] and not a pessimistic lock: [T4c] the transaction is an optimistic one (the request's client contract)
        reveal(store_composed);
        crate::protocol::TiKV::compose_ext::lemma_final_inv(cfg, run_logs(cfg, si, log, env, others), sched_idx(cfg, si, sched));
        crate::protocol::TiKV::compose::lemma_global_chars(cfg, run_state(cfg, si, log, env, others, sched));
        assert(!g.pess.dom().contains(kw)) by {
            if g.pess.dom().contains(kw) { assert(cfg.pessimistic.contains(g.locks[kw])); }
        }
        assert(fallen_back(cfg.c, g, t));
    }
}

/// [T3b-2] The schedule after an async prewrite command's segments: the store once per record written (the fallback's
/// at the base).
pub open spec fn prewrite_sched_async(sched: Seq<int>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 { if fb_writes(ms, fb, states, outs) { sched.push(0) } else { sched } } else {
        let s = prewrite_sched_async(sched, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        if j - 1 == fb { s }
        else if async_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) || classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) { s.push(0) }
        else { s }
    }
}

/// [T3b-2] An async prewrite command's segments extend the run: each record's label is admitted (the transaction
/// begun; the fallback claim witnessed).
pub proof fn lemma_prewrite_log_async_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, ms: Seq<Mutation>,
    start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs),
        sk is Some,
        muts_hosted(cfg, si, ms, start_ts.0 as int), tx_known(cfg, start_ts.0 as int),
        kid(crate::ports::tikv::surface::codec::enc_key(primary)) == cfg.c[start_ts.0 as int].primary, // [T3b-5 step 3c (C)]
        start_ts.0 > 0, ttl < TTL_BOUND,
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        !cfg.one_pc.contains(start_ts.0 as int), // [1PC-3] an async request's transaction is not a one-phase one (the client contract)
        !cfg.pessimistic.contains(start_ts.0 as int), // [T4c] nor a pessimistic one (the client contract)
        fb < ms.len() && crate::ports::tikv::storage::txn::too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
        fb >= ms.len() ==> forall|j2: int, r: Read| 0 <= j2 < ms.len() && async_writes(v, ms, start_ts, primary, sk, fb, outs, j2)
            && cfg.c[start_ts.0 as int].data_keys.contains(kid(ms[j2].spec_key().0@)) // [T3b-6]
            && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) ==> outs[j2].unwrap().0.0 as int > r.ts,
        begun(env, start_ts.0 as int),
        0 <= j <= ms.len(),
    ensures
        store_composed(cfg, si, prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j), env,
            others,
            prewrite_sched_async(sched, v, ms, start_ts, primary, sk, fb, states, outs, j)),
    decreases j,
{
    let t = start_ts.0 as int;
    lemma_env_cert(cfg, si, log, env, others, sched);
    if j == 0 {
        if fb_writes(ms, fb, states, outs) {
            let kb = ms[fb].spec_key().0@;
            let label = prewrite_label(kid(kb), t);
            lemma_prewrite_segments_async(cfg, si, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, 0);
            assert(prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, 0) == action_seg(cfg, log, label));
            lemma_ev_prewrite(cfg, si, log, env, others, sched, kid(kb), t);
            lemma_store_segment(cfg, si, log, env, others, sched, label);
        }
    } else {
        lemma_prewrite_log_async_composed(cfg, si, log, env, others, sched, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j - 1);
        let l = prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let sc = prewrite_sched_async(sched, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        if j - 1 == fb {
        } else if async_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            let fbf = fb < ms.len();
            let min = outs[j - 1].unwrap().0.0 as int;
            let label = prewrite_async_label(kid(kb), t, min, fbf);
            lemma_prewrite_segments_async(cfg, si, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j - 1);
            lemma_prewrite_segments_async(cfg, si, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j);
            assert(prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == action_seg(cfg, l, label));
            let kw = if fbf { kid(ms[fb].spec_key().0@) } else { 0 };
            if fbf { assert(cfg.c[t].keys.contains(kw) && fb_witness(replay(l), kw, t)); }
            lemma_ev_prewrite_async(cfg, si, l, env, others, sc, kid(kb), t, min, fbf, kw);
            lemma_store_segment(cfg, si, l, env, others, sc, label);
        } else if classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            let label = prewrite_label(kid(kb), t);
            lemma_prewrite_segments_async(cfg, si, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sk, fb, states, outs, j);
            assert(prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == action_seg(cfg, l, label));
            lemma_ev_prewrite(cfg, si, l, env, others, sc, kid(kb), t);
            lemma_store_segment(cfg, si, l, env, others, sc, label);
        }
    }
}

/// [T3b-3] A fence's evidence: the transaction begun.
pub proof fn lemma_ev_fence(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, k: int, t: int)
    requires store_composed(cfg, si, log, env, others, sched), begun(env, t),
    ensures ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), fence_label(k, t)),
{
    lemma_run_state(cfg, si, log, env, others, sched);
}

/// [T3b-3] A fence's segments extend the run: the record's label is admitted (the transaction begun), the collapse
/// carries none.
pub proof fn lemma_fence_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, kb: Seq<u8>,
    start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        fence_outcome(v, kb, start_ts, old, new),
        is_encoded(kb), mine(cfg, si, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        kid(kb) != cfg.c[start_ts.0 as int].primary,
        start_ts.0 > 0,
        !(lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == start_ts.0 as int),
        begun(env, start_ts.0 as int),
        0 <= j <= fence_stages(v, kb, start_ts, old, new),
    ensures store_composed(cfg, si, fence_log(cfg, log, v, kb, start_ts, old, new, j), env, others, cleanup_sched(sched, j)),
    decreases j,
{
    let t = start_ts.0 as int;
    let k = kid(kb);
    lemma_env_cert(cfg, si, log, env, others, sched);
    if j == 1 {
        lemma_fence_segments(cfg, si, log, v, kb, start_ts, old, new, 1);
        let label = fence_label(k, t);
        assert(fence_log(cfg, log, v, kb, start_ts, old, new, 1) == action_seg(cfg, log, label));
        lemma_ev_fence(cfg, si, log, env, others, sched, k, t);
        lemma_store_segment(cfg, si, log, env, others, sched, label);
    } else if j == 2 {
        lemma_fence_log_composed(cfg, si, log, env, others, sched, v, kb, start_ts, old, new, 1);
        let l1 = fence_log(cfg, log, v, kb, start_ts, old, new, 1);
        let sc1 = cleanup_sched(sched, 1);
        lemma_fence_segments(cfg, si, log, v, kb, start_ts, old, new, 2);
        let c = fence_witness(v, kb, start_ts, old, new).unwrap();
        let label = collapse_label(k, c);
        assert(fence_log(cfg, log, v, kb, start_ts, old, new, 2) == action_seg(cfg, l1, label));
        assert(ev_ok(cfg, global(cfg, run_state(cfg, si, l1, env, others, sc1)), label));
        lemma_store_segment(cfg, si, l1, env, others, sc1, label);
    }
}

/// [T3b-3] A check-secondary-locks command's chain extends the run: each fenced key's segments are admitted (the
/// transaction begun: the request's start timestamp).
pub proof fn lemma_csl_chain_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, keys: Seq<Key>,
    start_ts: TimeStamp, states: Seq<MvccTxn>, sts: Seq<SecondaryLockStatus>, done: int, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        csl_chain(v, keys, start_ts, states, sts, done),
        csl_hosted(cfg, si, keys, start_ts.0 as int), tx_known(cfg, start_ts.0 as int), start_ts.0 > 0,
        begun(env, start_ts.0 as int),
        0 <= j <= done,
    ensures store_composed(cfg, si, csl_log(cfg, log, v, keys, start_ts, states, j), env, others, csl_sched(sched, v, keys, start_ts, states, j)),
    decreases j,
{
    let t = start_ts.0 as int;
    lemma_env_cert(cfg, si, log, env, others, sched);
    lemma_csl_chain_segments(cfg, si, log, v, keys, start_ts, states, sts, done, j); // [T4c] the chain's own facts at `j`
    if j > 0 {
        lemma_csl_chain_composed(cfg, si, log, env, others, sched, v, keys, start_ts, states, sts, done, j - 1);
        lemma_csl_chain_segments(cfg, si, log, v, keys, start_ts, states, sts, done, j - 1);
        let l = csl_log(cfg, log, v, keys, start_ts, states, j - 1);
        let sc = csl_sched(sched, v, keys, start_ts, states, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        let kb = keys[j - 1].0@;
        let k = kid(kb);
        let old = states[j - 1];
        let new = states[j];
        let st = sts[j - 1];
        let stg = csl_stages(vv, kb, start_ts, old, new);
        assert(csl_key_outcome(v, kb, start_ts, old, new, st));
        assert(untouched(old.modifies@, kb));
        lemma_csl_outcome_stable(v, old.modifies@, kb, start_ts, old, new, st);
        if new == old {
            assert(stg == 0);
            assert(csl_log(cfg, log, v, keys, start_ts, states, j) == l);
            assert(csl_sched(sched, v, keys, start_ts, states, j) == sc);
        } else if crate::ports::tikv::surface::abort::csl_pess(vv, kb, start_ts) {
            // [T4c] the transaction's own pessimistic lock: its pessimistic rollback (no evidence), then the fence at the
            // unlocked view
            assert(st is RolledBack);
            let s = replay(l);
            let mid = crate::ports::tikv::surface::abort::csl_mid(vv, kb, start_ts, old, new);
            assert(crate::ports::tikv::storage::mvcc::appended_del(old, mid, crate::ports::tikv::shims::engine_traits::CF_LOCK, kb)
                && fence_outcome(vv, kb, start_ts, mid, new));
            assert(is_encoded(kb) && mine(cfg, si, k) && cfg.c[t].keys.contains(k) && k != cfg.c[t].primary);
            crate::ports::tikv::surface::codec::axiom_kid(kb);
            assert(kof(k) == kb);
            // the Couple at the running view, step by step
            assert(mine(cfg, si, k));
            assert(lock_at(vv, kof(k)) is Some);
            assert(s.locks.dom().contains(k));
            assert(s.locks[k] == lock_txn(lock_at(vv, kof(k)).unwrap()));
            assert(lock_txn(lock_at(vv, kb).unwrap()) == t);
            assert(crate::ports::tikv::surface::couple::is_pess_lock(lock_at(vv, kof(k)).unwrap()));
            assert(s.pess.dom().contains(k));
            assert(!crate::ports::tikv::surface::couple::has_min(cfg, k, lock_at(vv, kof(k)).unwrap()));
            assert(!s.mins.dom().contains(k));
            let label = crate::ports::tikv::surface::couple::pess_rollback_label(k, t);
            crate::ports::tikv::surface::couple::lemma_pess_rollback_cert(cfg, si, vv, s, kb, start_ts);
            lemma_action_seg(cfg, si, l, label);
            let l1 = action_seg(cfg, l, label);
            crate::ports::tikv::surface::couple::lemma_pess_rollback_keeps_facts(cfg, si, s, k, t);
            lemma_store_segment(cfg, si, l, env, others, sc, label);
            let vu = crate::ports::tikv::surface::couple::pess_rollback_view(vv, kb);
            crate::ports::tikv::surface::abort::lemma_fence_outcome_unlocked(vv, kb, start_ts, mid, new);
            assert(lock_at(vu, kb) is None);
            let f = crate::ports::tikv::surface::abort::fence_stages(vu, kb, start_ts, mid, new);
            assert(stg == 1 + f);
            lemma_fence_log_composed(cfg, si, l1, env, others, sc.push(0), vu, kb, start_ts, mid, new, f);
            assert(csl_log(cfg, log, v, keys, start_ts, states, j) == fence_log(cfg, l1, vu, kb, start_ts, mid, new, f));
            assert(cleanup_sched(sc.push(0), f) == cleanup_sched(sc, stg));
            assert(csl_sched(sched, v, keys, start_ts, states, j) == cleanup_sched(sc, stg));
        } else {
            assert(st is RolledBack);
            assert(is_encoded(kb) && mine(cfg, si, k));
            assert(fence_outcome(vv, kb, start_ts, old, new));
            assert(is_encoded(kb) && mine(cfg, si, k) && cfg.c[t].keys.contains(k) && k != cfg.c[t].primary);
            assert(!(lock_at(vv, kb) is Some && lock_txn(lock_at(vv, kb).unwrap()) == t)) by {
                if lock_at(vv, kb) is Some { assert(lock_at(vv, kb).unwrap().ts != start_ts); }
            }
            lemma_fence_log_composed(cfg, si, l, env, others, sc, vv, kb, start_ts, old, new, stg);
            assert(csl_log(cfg, log, v, keys, start_ts, states, j) == fence_log(cfg, l, vv, kb, start_ts, old, new, stg));
            assert(csl_sched(sched, v, keys, start_ts, states, j) == cleanup_sched(sc, stg));
        }
    }
}

/// The schedule after a read's snapshot.
pub open spec fn read_sched(sched: Seq<int>, v: MvccView, key: Key, ts: TimeStamp) -> Seq<int> {
    if read_admitted(v, key, ts) { sched.push(0) } else { sched }
}

/// A read's segment extends the run (its snapshot timestamp issued by the environment).
pub proof fn lemma_read_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, key: Key, ts: TimeStamp, bypass: TsSet)
    requires
        store_composed(cfg, si, log, env, others, sched), store_inv(cfg, si, log, v),
        is_encoded(key.0@), mine(cfg, si, kid(key.0@)), ts.0 < u64::MAX,
        forall|t: TimeStamp| !(#[trigger] ts_set_has(bypass, t)),
        snapshotted(env, ts.0 as int),
    ensures store_composed(cfg, si, read_log(cfg, log, v, key, ts), env, others, read_sched(sched, v, key, ts)),
{
    lemma_read_log_inv(cfg, si, log, v, key, ts, bypass);
    if read_admitted(v, key, ts) {
        let label = read_label(v, key.0@, ts.0 as int);
        lemma_ev_read(cfg, si, log, env, others, sched, v, key.0@, ts.0 as int);
        lemma_store_segment(cfg, si, log, env, others, sched, label);
    }
}

/// The primary's reply to a commit: `ObserveStatus{t}` appended to the store's history; the store's invariant is
/// kept (the Couple reads no status-authority field) and the reply authorizes `t`'s commit for the secondaries.
pub proof fn lemma_observe_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, t: int)
    requires
        store_composed(cfg, si, log, env, others, sched), store_inv(cfg, si, log, v),
        tx_known(cfg, t), primary_home(cfg, t) == si, begun(env, t),
    ensures
        store_composed(cfg, si, action_seg(cfg, log, observe_label(t)), env, others, sched.push(0)),
        store_inv(cfg, si, action_seg(cfg, log, observe_label(t)), v),
        replay(log).commits.dom().contains(t) ==> authorized(action_seg(cfg, log, observe_label(t)), t, replay(log).commits[t]),
        replay(action_seg(cfg, log, observe_label(t))).commits == replay(log).commits,
        replay(action_seg(cfg, log, observe_label(t))).locks == replay(log).locks,
        replay(action_seg(cfg, log, observe_label(t))).gave_up == replay(log).gave_up, // [PL-2]
        replay(action_seg(cfg, log, observe_label(t))).installed == replay(log).installed,
        replay(action_seg(cfg, log, observe_label(t))).fence == replay(log).fence, // [T3b-3] the frame on the fences
        replay(action_seg(cfg, log, observe_label(t))).rollback == replay(log).rollback,
        replay(action_seg(cfg, log, observe_label(t))).aborted == replay(log).aborted,
        replay(action_seg(cfg, log, observe_label(t))).pushed == replay(log).pushed,
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    let s = replay(log);
    let label = observe_label(t);
    let a = Action::ObserveStatus { txn: t };
    assert(!is_env(cfg, si));
    assert(local_guard(cfg, si, s, label.ev, a));
    lemma_action_seg(cfg, si, log, label);
    let s_ = local_apply(cfg, s, label.ev, a);
    assert(replay(action_seg(cfg, log, label)) == s_);
    assert(s_.locks == s.locks && s_.lock_min == s.lock_min && s_.installed == s.installed && s_.rollback == s.rollback
        && s_.commits == s.commits && s_.aborted == s.aborted && s_.pushed == s.pushed && s_.decided == s.decided);
    // [T3b-4 step 2b] the authority facts after the observation: the entry is the commit's; a decided transaction's
    // authority was its decision, which is its commit
    assert forall|u: int| #[trigger] s_.commit_auth.dom().contains(u) implies s_.commits.dom().contains(u) && s_.commit_auth[u] == s_.commits[u] by {
        if u != t || !s.commits.dom().contains(t) { assert(s.commit_auth.dom().contains(u) && s_.commit_auth[u] == s.commit_auth[u]); }
    }
    assert forall|u: int| #[trigger] s_.decided.dom().contains(u) implies s_.commit_auth.dom().contains(u) && s_.commit_auth[u] == s_.decided[u] by {
        assert(s.commit_auth.dom().contains(u) && s.commit_auth[u] == s.decided[u]);
        if u == t && s.commits.dom().contains(t) { assert(s.commit_auth[t] == s.commits[t]); }
    }
    assert forall|u: int| #[trigger] s_.abort_auth.contains(u) implies s_.aborted.contains(u) by { // [T3b-4 step 2b-3]
        if !s.abort_auth.contains(u) { assert(u == t && s.aborted.contains(t)); }
    }
    crate::ports::tikv::surface::segments::lemma_couple_same_proj(cfg, si, v, s, s_);
    lemma_ev_observe(cfg, si, log, env, others, sched, t);
    lemma_store_segment(cfg, si, log, env, others, sched, label);
}

// ---------------------------------------------------------------------------------------------------
// The environment's actions
// ---------------------------------------------------------------------------------------------------

pub open spec fn begin_label(t: int) -> TLabel { TLabel { action: Action::Begin { txn: t }, ev: no_ev() } }
pub open spec fn snapshot_label(ts: int) -> TLabel { TLabel { action: Action::Snapshot { ts }, ev: no_ev() } }
/// The TSO issues `t`'s commit timestamp: the environment node's claims about the stores, all made.
pub open spec fn issue_label(t: int, ts: int) -> TLabel {
    TLabel { action: Action::IssueCommit { txn: t, ts }, ev: Ev { pending: true, all_locked: true, lower_ok: true, ticket_ok: true,
        mins_ok: true, not_all_mins: true, ..no_ev() } }
}

/// [T4c-H3h] The TSO's issue for a pessimistic transaction: the claims of `issue_label`, and `cp_ok` (every key of `t`
/// prewritten, no pessimistic lock of it standing, the commit timestamp above `t`'s conflict points).
pub open spec fn issue_label_p(t: int, ts: int) -> TLabel {
    TLabel { action: Action::IssueCommit { txn: t, ts }, ev: Ev { pending: true, all_locked: true, lower_ok: true, ticket_ok: true,
        mins_ok: true, not_all_mins: true, cp_ok: true, ..no_ev() } }
}

/// [T4c-H3h] The TSO's issue by the transaction's kind.
pub open spec fn issue_label_c(cfg: TCfg, t: int, ts: int) -> TLabel {
    if cfg.pessimistic.contains(t) { issue_label_p(t, ts) } else { issue_label(t, ts) }
}

/// [T4c-H3h] A pessimistic transaction's issue premise (the client's, after its prewrite replies): no pessimistic lock
/// at a key of `t` (every one converted), the commit timestamp above each key's conflict point (the TSO is monotonic and
/// the client asks for the commit timestamp after its last acquire).
pub open spec fn pess_issue_ok(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int, ts: int) -> bool {
    forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> !home_proj(cfg, si, log, env, others, k).pess.dom().contains(k)
        && ts > proj_cpt(home_proj(cfg, si, log, env, others, k), t, k)
}

/// `Begin{t}`: a fresh transaction (above the clock).
pub proof fn lemma_env_begin(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, t: int)
    requires store_composed(cfg, si, log, env, others, sched), cfg.c.dom().contains(t), t > replay(env).clock,
        t > replay(env).safe_point, // [GC] a new transaction is above the safe point (the TSO's clock is)
    ensures ({
        let env2 = action_seg(cfg, env, begin_label(t));
        &&& store_composed(cfg, si, log, env2, others, sched.push(cfg.n))
        &&& replay(env2).safe_point == replay(env).safe_point // [GC] no host event advances the safe point
        &&& replay(env2).initial_floor.dom() == replay(env).initial_floor.dom().insert(t)
        &&& begun(env2, t) && replay(env2).initial_floor[t] == cfg.c[t].initial_floor
        &&& forall|u: int| #[trigger] begun(env, u) ==> begun(env2, u)
        &&& forall|u: int| u != t && #[trigger] begun(env2, u) ==> begun(env, u) && replay(env2).initial_floor[u] == replay(env).initial_floor[u]
        &&& replay(env2).tickets == replay(env).tickets && replay(env2).snapshots == replay(env).snapshots.insert(t)
        &&& replay(env2).cancelled == replay(env).cancelled && replay(env2).clock == t
    }),
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    let e = replay(env);
    let label = begin_label(t);
    assert(is_env(cfg, cfg.n));
    assert(local_guard(cfg, cfg.n, e, label.ev, label.action));
    lemma_action_seg(cfg, cfg.n, env, label);
    let e2 = local_apply(cfg, e, label.ev, label.action);
    assert(replay(action_seg(cfg, env, label)) == e2);
    lemma_run_state(cfg, si, log, env, others, sched);
    lemma_env_segment(cfg, si, log, env, others, sched, label);
}

/// [T1c] `Cancel{t}`: the client gives up on `t` (begun, no ticket; pending at the store: not committed, not aborted).
pub open spec fn cancel_label(t: int) -> TLabel {
    TLabel { action: Action::Cancel { txn: t }, ev: Ev { pending: true, no_mins: true, ..no_ev() } }
}

pub proof fn lemma_env_cancel(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, t: int)
    requires
        store_composed(cfg, si, log, env, others, sched), cfg.c.dom().contains(t),
        begun(env, t), !replay(env).tickets.dom().contains(t),
        // [MS-1b] pending at its primary's store; [T3b] a cancellation is of a transaction without async locks (the classic
        // line): none at any key of its, at the key's home
        !prim_proj(cfg, si, log, env, others, t).commits.dom().contains(t), !prim_proj(cfg, si, log, env, others, t).aborted.contains(t),
        no_async_lock(cfg, si, log, env, others, t),
    ensures ({
        let env2 = action_seg(cfg, env, cancel_label(t));
        &&& store_composed(cfg, si, log, env2, others, sched.push(cfg.n))
        &&& replay(env2).safe_point == replay(env).safe_point // [GC] no host event advances the safe point
        &&& replay(env2).cancelled == replay(env).cancelled.insert(t)
        &&& replay(env2).initial_floor == replay(env).initial_floor && replay(env2).tickets == replay(env).tickets
        &&& replay(env2).snapshots == replay(env).snapshots && replay(env2).clock == replay(env).clock
        &&& forall|u: int| #[trigger] begun(env, u) ==> begun(env2, u)
    }),
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    let e = replay(env);
    let label = cancel_label(t);
    assert(is_env(cfg, cfg.n));
    assert(local_guard(cfg, cfg.n, e, label.ev, label.action));
    lemma_action_seg(cfg, cfg.n, env, label);
    let e2 = local_apply(cfg, e, label.ev, label.action);
    assert(replay(action_seg(cfg, env, label)) == e2);
    lemma_run_state(cfg, si, log, env, others, sched);
    // the claim: `t` pending in the composed state (begun; not committed, not aborted at its primary's store)
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    lemma_home_state(cfg, si, log, env, others, sched);
    assert(pending(g, t));
    // [T3b] no async lock of `t`: a lock of `t` is on a key of `t` (`wf`), at the key's home
    assert forall|k: int| !(owns(g, t, k) && #[trigger] g.mins.dom().contains(k)) by {
        if owns(g, t, k) && g.mins.dom().contains(k) {
            assert(cfg.c[t].lockable.contains(k));
            assert(crate::protocol::TiKV::compose::hosted(cfg, k));
            assert(home_proj(cfg, si, log, env, others, k).locks.dom().contains(k) && home_proj(cfg, si, log, env, others, k).locks[k] == t);
            assert(home_proj(cfg, si, log, env, others, k).mins.dom().contains(k));
        }
    }
    assert(ev_ok(cfg, g, label));
    lemma_env_segment(cfg, si, log, env, others, sched, label);
}

/// `Snapshot{ts}`: a read timestamp (above the clock).
pub proof fn lemma_env_snapshot(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, ts: int)
    requires store_composed(cfg, si, log, env, others, sched), ts > replay(env).clock,
        ts > replay(env).safe_point, // [GC] P-GC2
    ensures ({
        let env2 = action_seg(cfg, env, snapshot_label(ts));
        &&& store_composed(cfg, si, log, env2, others, sched.push(cfg.n))
        &&& replay(env2).safe_point == replay(env).safe_point // [GC] no host event advances the safe point
        &&& snapshotted(env2, ts)
        &&& replay(env2).initial_floor == replay(env).initial_floor && replay(env2).tickets == replay(env).tickets
        &&& replay(env2).cancelled == replay(env).cancelled && replay(env2).clock == ts
        &&& forall|u: int| #[trigger] snapshotted(env, u) ==> snapshotted(env2, u)
    }),
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    let e = replay(env);
    let label = snapshot_label(ts);
    assert(local_guard(cfg, cfg.n, e, label.ev, label.action));
    lemma_action_seg(cfg, cfg.n, env, label);
    lemma_run_state(cfg, si, log, env, others, sched);
    lemma_env_segment(cfg, si, log, env, others, sched, label);
}

/// [T4c-H3h] A pessimistic transaction's conversion claim read through the composition: the pessimistic marks and conflict
/// points are the composed state's at the keys' homes ([MS-1b]).
proof fn lemma_issue_cp_ok(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, t: int, ts: int)
    requires
        store_composed(cfg, si, log, env, others, sched), pess_issue_ok(cfg, si, log, env, others, t, ts), tx_known(cfg, t),
        forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> home_proj(cfg, si, log, env, others, k).locks.dom().contains(k) && home_proj(cfg, si, log, env, others, k).locks[k] == t,
    ensures ({
        let g = global(cfg, run_state(cfg, si, log, env, others, sched));
        forall|k: int| #![trigger cfg.c[t].keys.contains(k)] cfg.c[t].keys.contains(k) ==>
            !g.pess.dom().contains(k) && ts > crate::protocol::TiKV::model::cpt(g, t, k)
    }),
{
    reveal(store_composed);
    crate::protocol::TiKV::compose_ext::lemma_final_inv(cfg, run_logs(cfg, si, log, env, others), sched_idx(cfg, si, sched));
    lemma_run_state(cfg, si, log, env, others, sched);
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    lemma_home_state(cfg, si, log, env, others, sched);
    assert forall|k: int| #![trigger cfg.c[t].keys.contains(k)] cfg.c[t].keys.contains(k) implies
        !g.pess.dom().contains(k) && ts > crate::protocol::TiKV::model::cpt(g, t, k) by {
        let hp = home_proj(cfg, si, log, env, others, k);
        assert(hp.locks.dom().contains(k));
        assert(crate::protocol::TiKV::compose::hosted(cfg, k));
        assert(!hp.pess.dom().contains(k) && ts > proj_cpt(hp, t, k));
        assert(g.cp.dom().contains((t, k)) == hp.cp.dom().contains((t, k)));
        if hp.cp.dom().contains((t, k)) { assert(g.cp[(t, k)] == hp.cp[(t, k)]); }
    }
}

/// `IssueCommit{t, ts}`: the TSO issues `t`'s commit timestamp once every key of `t` is locked by `t` (the
/// prewrites took effect), `t` is still pending, and `ts` is above the clock and `t`'s floor.
pub proof fn lemma_env_issue_commit(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, t: int, ts: int)
    requires
        store_composed(cfg, si, log, env, others, sched), cfg.c.dom().contains(t),
        ts > replay(env).clock, begun(env, t), ts >= replay(env).initial_floor[t],
        !replay(env).tickets.dom().contains(t), !replay(env).cancelled.contains(t),
        issue_premises(cfg, si, log, env, others, t, ts), // [MS-1b] the client's claims at the stores (by home)
    ensures ({
        let env2 = action_seg(cfg, env, issue_label_c(cfg, t, ts));
        &&& store_composed(cfg, si, log, env2, others, sched.push(cfg.n))
        &&& replay(env2).safe_point == replay(env).safe_point // [GC] no host event advances the safe point
        &&& ticketed(env2, t, ts)
        &&& replay(env2).initial_floor == replay(env).initial_floor && replay(env2).snapshots == replay(env).snapshots
        &&& replay(env2).cancelled == replay(env).cancelled && replay(env2).clock == ts
        &&& forall|u: int, c: int| #[trigger] ticketed(env, u, c) ==> ticketed(env2, u, c)
    }),
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    let e = replay(env);
    let label = issue_label_c(cfg, t, ts);
    assert(local_guard(cfg, cfg.n, e, label.ev, label.action));
    lemma_action_seg(cfg, cfg.n, env, label);
    lemma_run_state(cfg, si, log, env, others, sched);
    let ds = run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, ds);
    lemma_home_state(cfg, si, log, env, others, sched);
    let ph = primary_home(cfg, t);
    assert(0 <= ph < cfg.n);
    let pp = prim_proj(cfg, si, log, env, others, t);
    assert(!pp.commits.dom().contains(t) && !pp.aborted.contains(t) && !pp.pushed.dom().contains(t));
    assert(!g.commits.dom().contains(t)) by { if g.commits.dom().contains(t) { assert(pp.commits.dom().contains(t)); } }
    assert(!g.aborted.contains(t)) by { if g.aborted.contains(t) { assert(pp.aborted.contains(t)); } }
    assert(g.lower.dom().contains(t));
    assert(pending(g, t));
    assert forall|k: int| #![auto] cfg.c[t].keys.contains(k) implies owns(g, t, k) by {
        let hp = home_proj(cfg, si, log, env, others, k);
        assert(hp.locks.dom().contains(k) && hp.locks[k] == t);
        assert(crate::protocol::TiKV::compose::hosted(cfg, k));
        assert(0 <= home_of(cfg, k) < cfg.n);
        assert(ds.stores[home_of(cfg, k)] == hp);
        assert(ds.stores[home_of(cfg, k)].locks.dom().contains(k));
        assert(g.locks.dom().contains(k));
        assert(g.locks[k] == ds.stores[home_of(cfg, k)].locks[k]);
        assert(g.locks[k] == t);
    }
    assert(all_locked(cfg.c, g, t));
    assert(!gpushed(cfg, ds).dom().contains(t));
    assert(g.lower[t] == e.initial_floor[t]);
    // [T3b] the minima claims: `t` holds no async lock (a lock of `t` is on a key of `t`, `wf`, at the key's home), so none
    // bounds `ts`, and its primary (a key of `t`) is not async-locked: `!all_mins`
    assert forall|k: int| #![trigger g.mins.dom().contains(k)] owns(g, t, k) && g.mins.dom().contains(k) implies ts >= g.mins[k] by {
        assert(cfg.c[t].lockable.contains(k));
        assert(crate::protocol::TiKV::compose::hosted(cfg, k));
        assert(home_proj(cfg, si, log, env, others, k).locks.dom().contains(k) && home_proj(cfg, si, log, env, others, k).locks[k] == t);
        assert(!home_proj(cfg, si, log, env, others, k).mins.dom().contains(k));
        assert(!g.mins.dom().contains(k));
    }
    assert(!all_mins(cfg.c, g, t)) by {
        let p = cfg.c[t].primary;
        assert(cfg.c[t].keys.contains(p));
        assert(owns(g, t, p));
        assert(!g.mins.dom().contains(p));
    }
    // [T3b-4 step 2] no ticket of `t` at all: none from the TSO (the premise), none of its own (a decided transaction is
    // committed at its primary's store, and `t` is not)
    assert(!crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t)) by {
        if crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t) {
            assert(ds.stores[ph].decided.dom().contains(t));
            assert(crate::protocol::TiKV::compose::store_ok(cfg, ds.stores[ph], ph));
            assert(ds.stores[ph].commits.dom().contains(t));
        }
    }
    assert(!g.tickets.dom().contains(t));
    // [T4c-H3h] a pessimistic transaction's conversion claim: the pessimistic marks and conflict points are the homes'
    if cfg.pessimistic.contains(t) { lemma_issue_cp_ok(cfg, si, log, env, others, sched, t, ts); }
    assert(ev_ok(cfg, g, label));
    lemma_env_segment(cfg, si, log, env, others, sched, label);
}

/// [T3b-4 step 2] The decision of an async transaction at its primary (`DecideAsync{t, ts}`): the client's or the
/// resolver's aggregate of the prewrite replies, as the store's segment with the claims the composition checks.
pub open spec fn decide_label(t: int, ts: int) -> TLabel {
    TLabel { action: Action::DecideAsync { txn: t, ts }, ev: Ev { begun: true, not_cancelled: true, all_locked: true, all_mins: true, max_min: true, lower_ok: true, ..no_ev() } }
}

/// [T3b-4 step 2b] The client's (or the resolver's) aggregate of the prewrite replies, as the hook's fresh premise: `t`
/// neither cancelled, committed, aborted nor pushed, every key of `t` locked by `t` with a minimum at most `ts`, one
/// equal to it, `ts` at or above the floor.
pub open spec fn decide_fresh(cfg: TCfg, log: Seq<Entry>, env: Seq<Entry>, t: int, ts: int) -> bool {
    let s = replay(log);
    &&& !replay(env).cancelled.contains(t)
    &&& !s.commits.dom().contains(t) && !s.aborted.contains(t)
    &&& s.lock_min.dom().contains(cfg.c[t].primary) && s.lock_min[cfg.c[t].primary] <= ts // the floor: the primary's lock floor
    &&& forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> s.locks.dom().contains(k) && s.locks[k] == t && s.mins.dom().contains(k)
    &&& forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> s.mins[k] <= ts
    &&& exists|k: int| #[trigger] cfg.c[t].keys.contains(k) && s.mins[k] == ts
}

/// [T3b-4 step 2b] The history after the hook: the decision's segment, or the history as it was when `t` is already
/// decided at `ts` — a second decider (the resolver, with the client alive) computes the same maximum (`min_sound`) and
/// records nothing. What makes the hook idempotent, as TiKV's resolver needs it (it never consults the primary).
pub open spec fn decide_segs(cfg: TCfg, log: Seq<Entry>, t: int, ts: int) -> Seq<Entry> {
    if decided_at(replay(log), t, ts) { log } else { action_seg(cfg, log, decide_label(t, ts)) }
}
pub open spec fn decide_sched(log: Seq<Entry>, sched: Seq<int>, t: int, ts: int) -> Seq<int> {
    if decided_at(replay(log), t, ts) { sched } else { sched.push(0) }
}

/// [T3b-4 step 2] The decision composes: `t` begun and not cancelled (the environment's), every key of `t` locked by
/// `t` with a minimum, `ts` their maximum and at least the floor (the store's own fields), `t` neither committed nor
/// aborted nor pushed; the history gains the decision, the view is untouched.
pub proof fn lemma_decide_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, t: int, ts: int)
    requires
        store_composed(cfg, si, log, env, others, sched), store_inv(cfg, si, log, v),
        tx_known(cfg, t), primary_home(cfg, t) == si,
        begun(env, t), !replay(env).cancelled.contains(t),
        !replay(log).commits.dom().contains(t), !replay(log).aborted.contains(t),
        // [T3b-4 step 2b] the floor is the primary's lock floor (`partition_ok`: `lock_min_ok`), which the async prewrite
        // raised with its minimum: `ts` at or above it
        replay(log).lock_min.dom().contains(cfg.c[t].primary) && replay(log).lock_min[cfg.c[t].primary] <= ts,
        forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> replay(log).locks.dom().contains(k) && replay(log).locks[k] == t && replay(log).mins.dom().contains(k),
        forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> replay(log).mins[k] <= ts,
        exists|k: int| #[trigger] cfg.c[t].keys.contains(k) && replay(log).mins[k] == ts,
    ensures
        store_composed(cfg, si, action_seg(cfg, log, decide_label(t, ts)), env, others, sched.push(0)),
        store_inv(cfg, si, action_seg(cfg, log, decide_label(t, ts)), v),
        replay(action_seg(cfg, log, decide_label(t, ts))) == (Proj { commits: replay(log).commits.insert(t, ts), decided: replay(log).decided.insert(t, ts), commit_auth: replay(log).commit_auth.insert(t, ts), ..replay(log) }),
        authorized(action_seg(cfg, log, decide_label(t, ts)), t, ts), // [T3b-4 step 2b] the decision is its own authority
        !replay(log).commit_auth.dom().contains(t), // [T3b-4 step 2b] (`store_facts`: an authority is a commit's, and `t` is uncommitted)
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    let s = replay(log);
    let label = decide_label(t, ts);
    let a = Action::DecideAsync { txn: t, ts };
    assert(!is_env(cfg, si));
    assert(local_guard(cfg, si, s, label.ev, a));
    lemma_action_seg(cfg, si, log, label);
    let s_ = local_apply(cfg, s, label.ev, a);
    assert(replay(action_seg(cfg, log, label)) == s_);
    assert(s_ == (Proj { commits: s.commits.insert(t, ts), decided: s.decided.insert(t, ts), commit_auth: s.commit_auth.insert(t, ts), ..s }));
    assert(!s.commit_auth.dom().contains(t)); // [T3b-4 step 2b] `store_facts`: an authority is a commit's
    // the Couple: the commit clause admits the decision; the store's facts: the decided transaction holds its primary
    assert(cfg.c[t].keys.contains(cfg.c[t].primary));
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == si implies
        (#[trigger] s_.commits.dom().contains(t2) <==> s_.installed.dom().contains((t2, cfg.c[t2].primary)) || s_.decided.dom().contains(t2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == si && #[trigger] s_.commits.dom().contains(t2) && s_.installed.dom().contains((t2, cfg.c[t2].primary)) implies
        s_.commits[t2] == s_.installed[(t2, cfg.c[t2].primary)] by {
        if t2 == t { assert(!s.installed.dom().contains((t, cfg.c[t].primary))); }
    }
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {}
    assert(couple(cfg, si, v, s_));
    assert(store_facts(cfg, si, s_));
    // the evidence, at the composed state
    lemma_run_state(cfg, si, log, env, others, sched);
    let g = global(cfg, run_state(cfg, si, log, env, others, sched));
    assert forall|k: int| #![auto] cfg.c[t].keys.contains(k) implies owns(g, t, k) && g.mins.dom().contains(k) && g.mins[k] == replay(log).mins[k] by {
        // [MS-1b] the key is this store's (its lock is here), so the composed fields are this store's
        assert(replay(log).locks.dom().contains(k) && replay(log).mins.dom().contains(k));
        assert(mine(cfg, si, k));
        assert(g.locks.dom().contains(k) && g.locks[k] == replay(log).locks[k]);
        assert(g.mins.dom().contains(k) && g.mins[k] == replay(log).mins[k]);
    }
    assert(all_locked(cfg.c, g, t));
    assert(all_mins(cfg.c, g, t));
    assert(crate::protocol::TiKV::model::max_min(cfg.c, g, t, ts)) by {
        let k0 = choose|k: int| #[trigger] cfg.c[t].keys.contains(k) && replay(log).mins[k] == ts;
        assert(g.mins[k0] == ts);
    }
    // [T3b-4 step 2b] the floor: the primary's lock floor is `lower[t]` (`partition_ok`'s `lock_min_ok`)
    reveal(store_composed);
    crate::protocol::TiKV::compose_ext::lemma_final_inv(cfg, run_logs(cfg, si, log, env, others), sched_idx(cfg, si, sched));
    assert(crate::protocol::TiKV::compose::partition_ok(cfg, run_state(cfg, si, log, env, others, sched)));
    assert(crate::protocol::TiKV::compose::lock_min_ok(cfg, run_state(cfg, si, log, env, others, sched), si, cfg.c[t].primary));
    assert(g.lower[t] == crate::protocol::TiKV::compose::lower_of(cfg, run_state(cfg, si, log, env, others, sched), t));
    assert(g.lower[t] <= ts);
    assert(ev_ok(cfg, g, label));
    lemma_store_segment(cfg, si, log, env, others, sched, label);
}

/// [MS-1b] The other stores' empty logs.
pub open spec fn empty_others(cfg: TCfg) -> Seq<Seq<Entry>> { Seq::new((cfg.n - 1) as nat, |i: int| Seq::<Entry>::empty()) }

/// The empty run is composed.
pub proof fn lemma_store_composed_init(cfg: TCfg, si: int)
    requires tcfg_ok(cfg), 0 <= si < cfg.n, // [MS-2] any store
    ensures store_composed(cfg, si, Seq::<Entry>::empty(), Seq::<Entry>::empty(), empty_others(cfg), Seq::<int>::empty()),
{
    reveal(store_composed);
    lemma_composed_init(cfg);
    let rl = run_logs(cfg, si, Seq::<Entry>::empty(), Seq::<Entry>::empty(), empty_others(cfg));
    assert(rl.len() == cfg.n + 1);
    assert forall|j: int| 0 <= j < cfg.n + 1 implies rl[j] == Seq::<Entry>::empty() by {
        assert(rl[j] == node_log(cfg, si, Seq::<Entry>::empty(), Seq::<Entry>::empty(), empty_others(cfg), j));
    }
    assert(Seq::new((cfg.n + 1) as nat, |i: int| Seq::<Entry>::empty()) =~= rl);
    assert(sched_idx(cfg, si, Seq::<int>::empty()) =~= Seq::<int>::empty());
    assert(replay(Seq::<Entry>::empty()) == proj_init()); // [T3b-4] no decision at the start
}

} // verus!

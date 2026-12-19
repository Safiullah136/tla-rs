//! [T-slice] The drivers: the interleavings of roadmap §5 as verified runs of the slice's commands on the store
//! contract (`store.rs`). Each driver takes the verbatim commands' `process_write` through a snapshot, folds the
//! certificate into the history (`segments.rs`), composes the new segments with the environment's log
//! (`compose_bridge.rs`: the run stays a behaviour of the spec) and hands the batch to the store's effect event;
//! the store's invariant holds throughout and the history only grows. (i) another key commits between a
//! command's snapshot and its effect (`drive_commit_commit`); (ii) a read whose snapshot falls between a batch's
//! effect and its receipt (`drive_read_after_effect`); (iii) a multi-key latch acquired partially, the command
//! parked, woken by the holder's release and completed (`drive_latch_parked`, on the verbatim `latch.rs` in
//! `verus!`), with the fact the latches yield: two commands holding their latches have disjoint keys
//! (`lemma_latched_disjoint`); (iv) a duplicate commit completing without a write while another key's command is
//! in flight (`drive_duplicate_in_flight`); and the run of the slice (`drive_run`): a transaction prewrites its
//! keys, the client checks the locks and asks the TSO for a commit timestamp, commits the primary, learns the
//! status, commits the secondaries — every step composed, so the whole run is a behaviour of the spec
//! (`theorem_run`).

use vstd::prelude::*;
use crate::protocol::TiKV::model::{inv, behavior};
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay, action_seg, primary_home};
use crate::protocol::TiKV::compose::{tx_known, global, spec_states, spec_actions, theorem_compose_tikv};
use crate::protocol::TiKV::compose_ext::final_state;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, key_hash, axiom_kid, axiom_kof};
use crate::ports::tikv::surface::views::{MvccView, lock_at, view_ok, cf_of, opt_bytes_eq};
use crate::ports::tikv::surface::couple::{mine, lock_txn, fresh_at, fresh_start, view_after, untouched, lemma_untouched, commit_chain, commit_keys_cost,
    commit_outcome, installs, batch_held};
use crate::ports::tikv::surface::views::{slice_of, key_same, lemma_slice_frame};
use crate::ports::tikv::surface::segments::{keys_hosted, muts_hosted, outside, floor_of, extends, commit_log, prewrite_log,
    lemma_commit_segments, lemma_prewrite_segments, lemma_commit_chain_stable, lemma_commit_chain_untouched, lemma_commit_chain_stable_same, lemma_commit_chain_held,
    lemma_commit_log_extends, lemma_prewrite_log_extends, lemma_extends_trans, lemma_extends_refl, lemma_kid_distinct,
    lemma_muts_optimistic, lemma_muts_hosted_perm, commit_outcome_at, prewrite_writes};
use crate::ports::tikv::surface::store::{Engine, Receipt, store_inv, read_admitted, read_log, lets_through_unbypassed,
    lemma_read_log_inv, lemma_lets_through_unbypassed};
use crate::ports::tikv::surface::compose_bridge::{store_composed, run_logs, run_state, begun, ticketed, snapshotted, authorized, lemma_env_cert,
    commit_sched, prewrite_sched, lemma_commit_log_composed, lemma_prewrite_log_composed, lemma_read_log_composed,
    lemma_observe_composed, lemma_env_issue_commit, lemma_run_state, observe_label, issue_label, single, read_sched};
use crate::ports::tikv::storage::kv::{Snapshot, WriteData, Modify};
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock};
use crate::ports::tikv::storage::mvcc::reader::{PointGetterBuilder, pg_gate, read_lock_ok, read_value_ok};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::txn::commands::{Command, Commit, Prewrite, Cleanup, CheckTxnStatus, Rollback, ResolveLockLite, ResolveLock, WriteCommand, WriteContext, WriteResult, CheckSecondaryLocks};
use crate::ports::tikv::storage::txn::commands::check_secondary_locks::{csl_gate, csl_chain, csl_status_ok, SecondaryLockStatus}; // [T3b-3]
use crate::ports::tikv::surface::abort::{csl_log, csl_sched, lemma_csl_chain_segments};
use crate::ports::tikv::surface::compose_bridge::lemma_csl_chain_composed;
use crate::ports::tikv::surface::compose_bridge::commit_evidence_at; // [T3b-4 step 2b]
use crate::ports::tikv::surface::segments::{prewrite_log_async, lemma_prewrite_segments_async, lemma_prewrite_log_async_extends, async_view, async_writes}; // [T3b-4 step 2b]
use crate::ports::tikv::surface::compose_bridge::{prewrite_sched_async, lemma_prewrite_log_async_composed, lemma_decide_composed, decide_label, decide_fresh, lemma_run_wf}; // [T3b-4 step 2b]
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain_async, fmax}; // [T3b-4 step 2b]
use crate::ports::tikv::surface::couple::{lock_floor, is_data_lock}; // [T3b-4 step 2b], [T3b-6]
use crate::ports::tikv::shims::concurrency_manager::{ConcurrencyManager, cm_peek_key, lock_min}; // [T3b-6]
use crate::ports::tikv::storage::txn::commands::prewrite::guards_of; // [T3b-6]
use crate::ports::tikv::surface::codec::lock_of; // [T3b-6]
use crate::ports::tikv::txn_types::{TsSet, check_ts_conflict};
use crate::ports::tikv::shims::tikv_util::Either;
use std::borrow::Cow;
use crate::protocol::TiKV::model::Read; // [T3b-4 step 2b]
use crate::ports::tikv::surface::ready::csl_ready;
use crate::ports::tikv::storage::txn::commands::resolve_lock::{resolve_gate, known_ok};
use crate::ports::tikv::storage::txn::commands::resolve_lock_lite::lite_gate;
use crate::ports::tikv::storage::txn::commands::rollback::rollback_gate;
use crate::ports::tikv::storage::txn::commands::check_txn_status::check_gate;
use crate::ports::tikv::storage::{TxnStatus, ProcessResult};
use crate::ports::tikv::storage::txn::commands::commit::commit_gate;
use crate::ports::tikv::storage::txn::commands::cleanup::cleanup_gate;
use crate::ports::tikv::surface::abort::{lock_consistent, cleanup_outcome, cleanup_log, cleanup_sched, cu_stages, rollback_cost, lemma_cleanup_segments,
    lemma_cleanup_batch_view, lemma_lock_consistent_of, check_outcome, ck_log, ck_stages, push_cost, lemma_check_segments,
    lemma_check_batch_view, rollback_chain, rollback_log, rollback_sched, rollback_keys_cost, rb_run_view, lemma_rollback_chain_segments,
    lemma_rollback_chain_view,
    resolve_chain, resolve_log, resolve_sched, rl_hosted, rl_fresh, lemma_rl_fresh_of, rl_key, rl_txn, rl_cts, resolve_keys_cost,
    lemma_resolve_chain_segments, lemma_resolve_chain_view,
    lemma_rollback_chain_stable};
use crate::ports::tikv::surface::compose_bridge::{lemma_cleanup_log_composed, lemma_check_log_composed, lemma_rollback_chain_composed, abort_evidence_keys,
    resolve_evidence, lemma_resolve_chain_composed};
use crate::ports::tikv::txn_types::LockType;
use crate::ports::tikv::storage::txn::commands::prewrite::{prewriter_gate, prewriter_cert, prewrite_chain, permuted, muts, Optimistic};
use crate::ports::tikv::storage::txn::commands::prewrite::PrewriteKind; // [T4c-H3g]
use crate::ports::tikv::storage::txn::Result;
use crate::ports::tikv::storage::lock_manager::LockManager;
use crate::ports::tikv::txn_types::{Key, Lock, Mutation, OldValue, TimeStamp, Value};
use crate::ports::tikv::storage::txn::{Latches, Lock as LatchLock, Toks, hash_set, lock_for_keys, lemma_first_none, lemma_tokens_disjoint};
use crate::ports::tikv::shims::engine_traits::CF_LOCK;
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain_1pc, records_of_pending, guards_of_1pc}; // [1PC-4b]
use crate::ports::tikv::surface::onepc::{onepc_muts_ok, onepc_req_cover, prim_not_async, onepc_log, onepc_sched, onepc_chain_pre,
    pend_entry_ok, lemma_onepc_chain_to, lemma_onepc_write, lemma_onepc_log_extends, lemma_onepc_perm}; // [1PC-4b]
use crate::ports::tikv::surface::onepc_fb::{onepc_fb_log, onepc_fb_sched, lemma_onepc_fb_write, lemma_onepc_fb_log_extends}; // [1PC-4b]
use crate::ports::tikv::surface::effects::{prewrite_1pc_fallback_wrote, lemma_1pc_fallback_wrote}; // [1PC-4b]

verus! {

broadcast use axiom_kid, axiom_kof, crate::ports::tikv::surface::state_match::lemma_couple_format;

// ---------------------------------------------------------------------------------------------------
// What a request needs of the store it runs on
// ---------------------------------------------------------------------------------------------------

/// A commit request the store can run: its keys hosted here and the transaction's, the two timestamps a TSO pair
/// with room in the byte counter, the commit timestamp fresh at each key (the evidence and the `wf` facts,
/// `coupling.md` §5).
pub open spec fn commit_ready(cfg: TCfg, i: int, log: Seq<Entry>, c: Commit) -> bool {
    &&& commit_ready_core(cfg, i, log, c)
    // [PL-2] the client contract: no commit of a transaction its client gave up (pessimistic.md §5.9)
    &&& !replay(log).gave_up.contains(c.lock_ts.0 as int)
}

/// [PL-2] `commit_ready` without the client contract: what the scheduler hosts keep from the arrival (the contract is read at
/// the effect, `ready::premise_not_given_up`).
pub open spec fn commit_ready_core(cfg: TCfg, i: int, log: Seq<Entry>, c: Commit) -> bool {
    &&& keys_hosted(cfg, i, c.keys@, c.lock_ts.0 as int) && tx_known(cfg, c.lock_ts.0 as int)
    &&& c.lock_ts.0 < c.commit_ts.0
    &&& commit_keys_cost(c.keys@) <= usize::MAX
    &&& forall|j: int| 0 <= j < c.keys@.len() ==> fresh_at(replay(log), kid((#[trigger] c.keys@[j]).0@), c.commit_ts.0 as int)
}

/// A prewrite request the store can run: its mutations hosted here with the client contract (`muts_hosted`), the
/// start timestamp fresh at each key.
pub open spec fn prewrite_ready(cfg: TCfg, i: int, log: Seq<Entry>, p: Prewrite) -> bool {
    &&& muts_hosted(cfg, i, p.mutations@, p.start_ts.0 as int) && tx_known(cfg, p.start_ts.0 as int)
    &&& floor_of(p.start_ts, p.min_commit_ts) == cfg.c[p.start_ts.0 as int].initial_floor
    // [T3b-5 step 3c (C)] the client contract: the request's primary is the transaction's (the lock on it names the key)
    &&& kid(crate::ports::tikv::surface::codec::enc_key(p.spec_prewriter(arbitrary()).primary@)) == cfg.c[p.start_ts.0 as int].primary
    &&& forall|j: int| 0 <= j < p.mutations@.len() ==>
        fresh_start(replay(log), kid((#[trigger] p.mutations@[j]).spec_key().0@), p.start_ts.0 as int)
    &&& !cfg.one_pc.contains(p.start_ts.0 as int) // [1PC-3] the client contract on the protocol (no one-phase request here)
    &&& !cfg.pessimistic.contains(p.start_ts.0 as int) // [T4c] the client contract: an optimistic request is an optimistic transaction's
}

/// [1PC-4b] A one-phase prewrite request the store can run: its mutations hosted here with the client contract
/// (`muts_hosted`), the request's primary and floor the transaction's, and the one-phase client contracts — the
/// transaction a one-phase one, the request all of it (`onepc_req_cover`), no `CheckNotExists` (`onepc_muts_ok`).
pub open spec fn prewrite_ready_1pc(cfg: TCfg, i: int, p: Prewrite) -> bool {
    let t = p.start_ts.0 as int;
    &&& muts_hosted(cfg, i, p.mutations@, t) && tx_known(cfg, t)
    &&& floor_of(p.start_ts, p.min_commit_ts) == cfg.c[t].initial_floor
    &&& kid(crate::ports::tikv::surface::codec::enc_key(p.spec_prewriter(arbitrary()).primary@)) == cfg.c[t].primary
    &&& cfg.one_pc.contains(t) && onepc_req_cover(cfg, p.mutations@, t) && onepc_muts_ok(p.mutations@)
    &&& !cfg.pessimistic.contains(t) // [T4c] the client contract: an optimistic request is an optimistic transaction's
}

/// [T1c] The premises of a cleanup the run must establish: the request names a hosted key of a known transaction,
/// fresh for its start timestamp (the composition's `fresh_start`), with room in the byte counter.
pub open spec fn cleanup_ready(cfg: TCfg, i: int, log: Seq<Entry>, c: Cleanup) -> bool {
    let t = c.start_ts.0 as int;
    let k = kid(c.key.0@);
    &&& is_encoded(c.key.0@) && mine(cfg, i, k) && tx_known(cfg, t) && cfg.c[t].keys.contains(k) && c.start_ts.0 > 0
    &&& rollback_cost(c.key.0@) <= usize::MAX
}

/// [T1c] The evidence a cleanup carries, held by the run: at the primary the transaction begun by the environment;
/// elsewhere the decision against it (the primary's abort observed into the store's history, or the client's
/// cancellation in the environment's).
pub open spec fn abort_evidence(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, c: Cleanup) -> bool {
    let t = c.start_ts.0 as int;
    let k = kid(c.key.0@);
    &&& k == cfg.c[t].primary ==> begun(env, t)
    &&& k != cfg.c[t].primary ==> crate::ports::tikv::surface::compose_bridge::prim_abort_auth(cfg, si, log, env, others, t) || replay(env).cancelled.contains(t)
}

/// [T1c] The premises of a check the run must establish: the request names the primary of a known transaction,
/// hosted here and fresh for its start timestamp ([RP] resolving a pessimistic lock or not), and room in the byte counter for the
/// rollback and the pushed record; its evidence: the transaction begun.
pub open spec fn check_ready(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, env: Seq<Entry>, c: CheckTxnStatus) -> bool {
    check_ready_log(cfg, i, log, env, c) && check_view_ok(c, v)
}
/// [T2-3d] The check's premises that read the history and the evidence (the log-dependent part).
pub open spec fn check_ready_log(cfg: TCfg, i: int, log: Seq<Entry>, env: Seq<Entry>, c: CheckTxnStatus) -> bool {
    let t = c.lock_ts.0 as int;
    let k = kid(c.primary_key.0@);
    &&& is_encoded(c.primary_key.0@) && mine(cfg, i, k) && tx_known(cfg, t) && k == cfg.c[t].primary && c.lock_ts.0 > 0
    &&& rollback_cost(c.primary_key.0@) <= usize::MAX
    &&& begun(env, t)
}
/// [T2-3d] The check's premise on the view: the pushed record fits the byte counter; [T3b-5 step 3c-ii] so does the
/// rollback record with the mark of another transaction's async lock.
pub open spec fn check_view_ok(c: CheckTxnStatus, v: MvccView) -> bool {
    &&& lock_at(v, c.primary_key.0@) is Some ==> push_cost(c.primary_key.0@, lock_at(v, c.primary_key.0@).unwrap()) <= usize::MAX
    &&& lock_at(v, c.primary_key.0@) is Some ==> rollback_cost(c.primary_key.0@) + crate::ports::tikv::surface::abort::mark_cost(c.primary_key.0@, lock_at(v, c.primary_key.0@).unwrap()) <= usize::MAX
}

/// [T1c] The premises of a rollback the run must establish: hosted, distinct keys of a known transaction, each
/// fresh for its start timestamp; room in the byte counter for every key's rollback.
pub open spec fn rollback_ready(cfg: TCfg, i: int, log: Seq<Entry>, c: Rollback) -> bool {
    let t = c.start_ts.0 as int;
    &&& keys_hosted(cfg, i, c.keys@, t) && tx_known(cfg, t) && c.start_ts.0 > 0
    &&& rollback_keys_cost(c.keys@) <= usize::MAX
}

/// [T4c-H3f] The premises of an acquire the run must establish: `acq_premises` at the run's history (a pessimistic
/// transaction's request, on keys it may lock, hosted, encoded, distinct; a TSO start, a bounded TTL, the request's primary
/// the transaction's, the feature switch off; P-1, the client's protocol: it acquires only while its transaction is
/// pending at the store, which TiKV does not check, findings T-3); no shared lock requested.
pub open spec fn acq_ready(cfg: TCfg, i: int, log: Seq<Entry>, c: crate::ports::tikv::storage::txn::commands::AcquirePessimisticLock) -> bool {
    &&& crate::ports::tikv::surface::segments::acq_premises(cfg, i, log, c.keys@, c.start_ts, c.primary@, c.lock_ttl, c.for_update_ts, c.min_commit_ts)
    &&& forall|j: int| 0 <= j < c.keys@.len() ==> !(#[trigger] c.keys@[j]).2
}

/// [T4c-H3f] The premises of a pessimistic rollback the run must establish: the keys form (no read phase), the keys hosted
/// here, encoded and distinct, room in the byte counter. No evidence: the action reads the store's own fields.
pub open spec fn pr_ready(cfg: TCfg, i: int, c: crate::ports::tikv::storage::txn::commands::PessimisticRollback) -> bool {
    &&& crate::ports::tikv::surface::segments::pr_hosted(cfg, i, c.keys@)
    &&& crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_keys_cost(c.keys@) <= usize::MAX
    &&& c.scan_key is None
}

/// [T1c] The premises of a lite resolve the run must establish: with a commit timestamp, the commit's premises and
/// evidence over the keys (begun, ticketed; a secondary's commit authorized by the primary's reply); without one,
/// the rollback's premises and evidence.
pub open spec fn lite_ready(cfg: TCfg, i: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, c: ResolveLockLite) -> bool {
    &&& lite_ready_core(cfg, i, log, env, others, c)
    // [PL-2] the resolver's status is a commit: never a given-up transaction's
    &&& (c.commit_ts.0 != 0 ==> !replay(log).gave_up.contains(c.start_ts.0 as int))
}

/// [PL-2] `lite_ready` without the contract (the scheduler hosts read it at the effect).
pub open spec fn lite_ready_core(cfg: TCfg, i: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, c: ResolveLockLite) -> bool {
    let t = c.start_ts.0 as int;
    let cts = c.commit_ts.0 as int;
    &&& keys_hosted(cfg, i, c.resolve_keys@, t) && tx_known(cfg, t) && c.start_ts.0 > 0
    &&& if c.commit_ts.0 != 0 {
        &&& c.start_ts.0 < c.commit_ts.0
        &&& commit_keys_cost(c.resolve_keys@) <= usize::MAX
        &&& forall|j: int| 0 <= j < c.resolve_keys@.len() ==> fresh_at(replay(log), kid((#[trigger] c.resolve_keys@[j]).0@), cts)
        &&& begun(env, t) && commit_evidence_at(cfg, i, log, env, others, t, cts) // [T3b-4 step 2b]
        &&& forall|j: int| 0 <= j < c.resolve_keys@.len() && kid((#[trigger] c.resolve_keys@[j]).0@) != cfg.c[t].primary ==> crate::ports::tikv::surface::compose_bridge::prim_authorized(cfg, i, log, env, others, t, cts)
    } else {
        &&& rollback_keys_cost(c.resolve_keys@) <= usize::MAX
        &&& crate::ports::tikv::surface::compose_bridge::resolver_abort_evidence_keys(cfg, i, log, env, others, c.resolve_keys@, t) // [T3b-4 step 2b-3]
    }
}

/// [T1c] The premises of a resolve the run must establish: the locks' keys hosted and distinct, each lock's
/// transaction known with a status in the map (a commit status above the start timestamp), no pessimistic lock,
/// each key fresh for its action, room in the byte counter; the evidence per lock.
pub open spec fn resolve_ready(cfg: TCfg, i: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, c: ResolveLock) -> bool {
    &&& resolve_ready_core(cfg, i, log, env, others, c)
    &&& crate::ports::tikv::surface::ready::rl_not_given_up(replay(log), c.key_locks@, c.txn_status@) // [PL-2]
}

/// [PL-2] `resolve_ready` without the contract (the scheduler hosts read it at the effect).
pub open spec fn resolve_ready_core(cfg: TCfg, i: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, c: ResolveLock) -> bool {
    &&& rl_hosted(cfg, i, c.key_locks@, c.txn_status@)
    &&& forall|j: int| 0 <= j < c.key_locks@.len() ==> (#[trigger] c.key_locks@[j]).1.lock_type != LockType::Pessimistic
    &&& rl_fresh(replay(log), c.key_locks@, c.txn_status@, 0)
    &&& resolve_keys_cost(c.key_locks@, c.txn_status@, c.key_locks@.len() as int) <= usize::MAX
    &&& resolve_evidence(cfg, i, log, env, others, c.key_locks@, c.txn_status@, c.key_locks@.len() as int)
}

/// Two requests on disjoint keys (what the latches of T2 will give).
pub open spec fn disjoint_keys(a: Seq<Key>, b: Seq<Key>) -> bool {
    forall|j: int, j2: int| 0 <= j < a.len() && 0 <= j2 < b.len() ==> (#[trigger] a[j]).0@ != (#[trigger] b[j2]).0@
}

/// The store's state the drivers keep: the single store of the configuration, its invariant, and its run composed
/// with the environment's log under the schedule (the run is a behaviour of the spec: `theorem_run`).
pub open spec fn run_ok<E: Engine>(e: &E) -> bool {
    &&& store_inv(e.cfg(), e.id(), e.log(), e.view()) // [MS-2] the store at its index (`store_composed`: `0 <= id < n`)
    &&& store_composed(e.cfg(), e.id(), e.log(), e.env(), e.others(), e.sched())
}

/// The evidence a commit request carries, held by the run: the transaction begun and ticketed at the request's
/// commit timestamp by the environment; for a secondary, the primary's reply in the store's history.
pub open spec fn commit_evidence(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, c: Commit) -> bool {
    &&& begun(env, c.lock_ts.0 as int) && commit_evidence_at(cfg, si, log, env, others, c.lock_ts.0 as int, c.commit_ts.0 as int) // [T3b-4 step 2b]
    &&& forall|j: int| 0 <= j < c.keys@.len() && kid((#[trigger] c.keys@[j]).0@) != cfg.c[c.lock_ts.0 as int].primary ==>
        crate::ports::tikv::surface::compose_bridge::prim_authorized(cfg, si, log, env, others, c.lock_ts.0 as int, c.commit_ts.0 as int) // [MS-1c] the primary's store's authority
}

/// A composed run is a behaviour of the spec with the invariant at every state (the composition theorem applied).
pub proof fn theorem_run<E: Engine>(e: &E)
    requires run_ok(e),
    ensures
        behavior(e.cfg().c, spec_states(e.cfg(), run_logs(e.cfg(), e.id(), e.log(), e.env(), e.others()), crate::ports::tikv::surface::compose_bridge::sched_idx(e.cfg(), e.id(), e.sched())), spec_actions(e.cfg(), run_logs(e.cfg(), e.id(), e.log(), e.env(), e.others()), crate::ports::tikv::surface::compose_bridge::sched_idx(e.cfg(), e.id(), e.sched()))),
        forall|k: int| 0 <= k <= crate::ports::tikv::surface::compose_bridge::sched_idx(e.cfg(), e.id(), e.sched()).len() ==> inv(e.cfg().c, #[trigger] spec_states(e.cfg(), run_logs(e.cfg(), e.id(), e.log(), e.env(), e.others()), crate::ports::tikv::surface::compose_bridge::sched_idx(e.cfg(), e.id(), e.sched()))[k]),
{
    reveal(store_composed);
    reveal(crate::protocol::TiKV::compose_ext::composed);
    theorem_compose_tikv(e.cfg(), run_logs(e.cfg(), e.id(), e.log(), e.env(), e.others()), crate::ports::tikv::surface::compose_bridge::sched_idx(e.cfg(), e.id(), e.sched()));
}

/// A ready commit passes the command's gate at any well-formed view.
pub proof fn lemma_commit_gate(cfg: TCfg, i: int, log: Seq<Entry>, c: Commit, v: MvccView)
    requires commit_ready(cfg, i, log, c), view_ok(v),
    ensures commit_gate(c.keys@, v),
{
}

/// The keys of two disjoint requests have distinct ids: the other request's keys are `outside` this one's.
pub proof fn lemma_disjoint_outside(cfg: TCfg, i: int, a: Seq<Key>, b: Seq<Key>, ta: int, tb: int)
    requires keys_hosted(cfg, i, a, ta), keys_hosted(cfg, i, b, tb), disjoint_keys(a, b),
    ensures forall|j: int| 0 <= j < a.len() ==> outside(b, kid((#[trigger] a[j]).0@)),
{
    assert forall|j: int| 0 <= j < a.len() implies outside(b, kid((#[trigger] a[j]).0@)) by {
        assert forall|j2: int| 0 <= j2 < b.len() implies kid(#[trigger] b[j2].0@) != kid(a[j].0@) by {
            lemma_kid_distinct(b[j2].0@, a[j].0@);
        }
    }
}

/// A commit whose keys are all unlocked at the view writes nothing: every outcome is the duplicate's.
pub proof fn lemma_commit_chain_unlocked(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int)
    requires
        commit_chain(v, keys, start_ts, cts, states, outs),
        forall|j2: int| 0 <= j2 < keys.len() ==> lock_at(v, (#[trigger] keys[j2]).0@) is None,
        0 <= j <= keys.len(),
    ensures states[j] == states[0],
    decreases j,
{
    if j > 0 {
        lemma_commit_chain_unlocked(v, keys, start_ts, cts, states, outs, j - 1);
        assert(commit_outcome_at(v, keys, start_ts, cts, states, outs, j - 1));
        assert(outs[j - 1] is None);
    }
}

// ---------------------------------------------------------------------------------------------------
// (i) another key commits between a command's snapshot and its effect
// ---------------------------------------------------------------------------------------------------

/// `a` and `b` commit disjoint keys; `a` takes its snapshot first, `b` runs to its effect, then `a` takes effect:
/// `a`'s certificate, made at the earlier snapshot, is re-read at the later history (certificate stability).
pub fn drive_commit_commit<E: Engine, L: LockManager>(e: &mut E, a: Commit, b: Commit, ca: WriteContext<'_, L>, cb: WriteContext<'_, L>)
    -> (r: Result<()>)
    requires
        run_ok(old(e)),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), a), commit_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), a),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), b), commit_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), b),
        disjoint_keys(a.keys@, b.keys@),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost ag = a;
    let ghost bg = b;
    let ghost ak = a.keys@;
    let ghost bk = b.keys@;
    proof {
        lemma_commit_gate(cfg, i, h0, a, v0);
        lemma_commit_gate(cfg, i, h0, b, v0);
        lemma_extends_refl(h0);
    }
    // a's snapshot, then b's: b runs to its effect first
    let snap_a = e.snapshot();
    let snap_b = e.snapshot();
    let ghost sa = snap_a;
    let ghost sb = snap_b;
    let rb = <Commit as WriteCommand<E::Snap, L>>::process_write(b, snap_b, cb);
    let ghost rbg = rb;
    let wb = match rb { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, bk, bg.lock_ts, bg.commit_ts, states, outs) && wb.to_be_write.modifies@ == states.last().modifies@;
    let ghost nb = bk.len() as int;
    let ghost log1 = commit_log(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
    let ghost sch1 = commit_sched(sch0, oB, nb);
    proof {
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, h0, env0, oth, sch0, bg.lock_ts.0 as int, bg.commit_ts.0 as int); // [T3b-4 step 2b] the evidence's decision, if any
        lemma_commit_segments(cfg, i, h0, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_commit_log_extends(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
        lemma_commit_log_composed(cfg, si, h0, env0, oth, sch0, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        assert(sB.last() == sB[nb]);
    }
    let WriteResult { to_be_write: batch_b, .. } = wb;
    let _receipt_b = e.write(batch_b, Ghost(log1), Ghost(sch1));
    let ghost v1 = e.view();
    let ghost delta = sB[nb].modifies@;
    // a's effect: its chain, certified at v0, holds at v1 (b's batch does not concern a's keys)
    let ra = <Commit as WriteCommand<E::Snap, L>>::process_write(a, snap_a, ca);
    let ghost rag = ra;
    let wa = match ra { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sA, oA) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, ak, ag.lock_ts, ag.commit_ts, states, outs) && wa.to_be_write.modifies@ == states.last().modifies@;
    let ghost na = ak.len() as int;
    let ghost log2 = commit_log(cfg, log1, ak, ag.lock_ts.0 as int, ag.commit_ts.0 as int, oA, na);
    let ghost sch2 = commit_sched(sch1, oA, na);
    proof {
        assert forall|j: int| 0 <= j < ak.len() implies untouched(delta, (#[trigger] ak[j]).0@) by {
            lemma_commit_chain_untouched(v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, ak[j].0@, nb);
        }
        lemma_commit_chain_stable(v0, delta, ak, ag.lock_ts, ag.commit_ts, sA, oA);
        assert(v1 == view_after(v0, delta));
        lemma_disjoint_outside(cfg, i, ak, bk, ag.lock_ts.0 as int, bg.lock_ts.0 as int);
        assert forall|j: int| 0 <= j < ak.len() implies fresh_at(replay(log1), kid((#[trigger] ak[j]).0@), ag.commit_ts.0 as int) by {
            assert(outside(bk, kid(ak[j].0@)));
            assert(fresh_at(replay(h0), kid(ak[j].0@), ag.commit_ts.0 as int));
        }
        assert(replay(log1).commit_auth == replay(h0).commit_auth);
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, log1, env0, oth, sch1, ag.lock_ts.0 as int, ag.commit_ts.0 as int); // [T3b-4 step 2b]
        lemma_commit_segments(cfg, i, log1, v1, ak, ag.lock_ts, ag.commit_ts, sA, oA, na);
        lemma_commit_log_extends(cfg, log1, ak, ag.lock_ts.0 as int, ag.commit_ts.0 as int, oA, na);
        lemma_commit_log_composed(cfg, si, log1, env0, oth, sch1, v1, ak, ag.lock_ts, ag.commit_ts, sA, oA, na);
        lemma_extends_trans(h0, log1, log2);
        assert(sA.last() == sA[na]);
    }
    let WriteResult { to_be_write: batch_a, .. } = wa;
    let _receipt_a = e.write(batch_a, Ghost(log2), Ghost(sch2));
    Ok(())
}

/// [T2-2] Interleaving (i) under the latches: `a` and `b` each acquire their latches, and with them their keys'
/// tokens; `b` takes effect first; `a`'s certificate, computed at the shared snapshot's view, is carried to the new
/// view by its tokens alone (`Engine::agree` before and after, `lemma_slice_frame`, `lemma_commit_chain_stable_same`):
/// the proof reads nothing of `b`'s batch, and the keys' disjointness is the tokens' (`lemma_tokens_disjoint_keys`).
/// If `b` shares a hash with `a` it is parked; the driver then releases `a` and stops (`b` stays queued).
#[verifier::rlimit(100)] // [T3b-4 step 2b] the evidence disjunction
pub fn drive_commit_commit_latched<E: Engine, L: LockManager>(e: &mut E, latches: &mut Latches, a: Commit, b: Commit,
    ca: WriteContext<'_, L>, cb: WriteContext<'_, L>, cid_a: u64, cid_b: u64) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), a), commit_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), a),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), b), commit_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), b),
        old(latches).wf(), old(latches).tok_id@ == old(e).toks_id(), cid_a != cid_b,
        forall|j: int| 0 <= j < a.keys@.len() ==> old(latches).owner(key_hash((#[trigger] a.keys@[j]).0@)) is None,
        forall|j: int| 0 <= j < b.keys@.len() ==> old(latches).owner(key_hash((#[trigger] b.keys@[j]).0@)) is None,
        forall|h: u64| !(#[trigger] old(latches).queued(h, cid_a)),
        forall|h: u64| !(#[trigger] old(latches).queued(h, cid_b)),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
        e.toks_id() == old(e).toks_id(),
        latches.wf(), latches.tok_id == old(latches).tok_id,
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost ag = a;
    let ghost bg = b;
    let ghost ak = a.keys@;
    let ghost bk = b.keys@;
    proof {
        lemma_commit_gate(cfg, i, h0, a, v0);
        lemma_commit_gate(cfg, i, h0, b, v0);
        lemma_extends_refl(h0);
    }
    let mut la = lock_for_keys(&a.keys);
    let mut lb = lock_for_keys(&b.keys);
    let ghost la0 = la;
    let ghost lb0 = lb;
    let ghost s0 = *latches;
    proof {
        assert forall|j: int| 0 <= j < la0.hashes().len() implies s0.owner(#[trigger] la0.hashes()[j]) is None by {
            assert(la0.hashes().contains(la0.hashes()[j]));
            let m = choose|m: int| 0 <= m < ak.len() && #[trigger] key_hash(ak[m].0@) == la0.hashes()[j];
            assert(s0.owner(key_hash(ak[m].0@)) is None);
        }
        assert forall|j: int| 0 <= j < lb0.hashes().len() implies s0.owner(#[trigger] lb0.hashes()[j]) is None by {
            assert(lb0.hashes().contains(lb0.hashes()[j]));
            let m = choose|m: int| 0 <= m < bk.len() && #[trigger] key_hash(bk[m].0@) == lb0.hashes()[j];
            assert(s0.owner(key_hash(bk[m].0@)) is None);
        }
        lemma_fresh_lock_ready(s0, la0, cid_a);
    }
    let Tracked(mut ta) = latches.empty_toks();
    let Tracked(mut tb) = latches.empty_toks();
    proof { lemma_empty_holds(s0, ta, la0); }
    // a acquires all its latches (they are free)
    let ok_a = latches.acquire(&mut la, cid_a, Tracked(&mut ta));
    let ghost s1 = *latches;
    proof {
        if !ok_a {
            let hp = la.hashes()[la.owned_count as int];
            assert(s1.owner(hp) != Some(cid_a));
            assert(s0.owner(hp) is None);
            assert(Latches::pushed_upto(la0, la.owned_count + 1, s0, cid_a, hp));
            assert(s1.owner(hp) == Some(cid_a));
        }
        assert(la.owned_count == la.hashes().len());
        assert forall|h: u64| !(#[trigger] s1.queued(h, cid_b)) by { assert(!s0.queued(h, cid_b)); }
        lemma_fresh_lock_ready(s1, lb0, cid_b);
        lemma_empty_holds(s1, tb, lb0);
    }
    // b acquires: parked if it shares a hash with a
    let ok_b = latches.acquire(&mut lb, cid_b, Tracked(&mut tb));
    let ghost s2 = *latches;
    proof {
        // a's holdings are as acquired: b's acquire touches none of a's fronts, and a's hashes stay collected
        assert forall|j: int| 0 <= j < la.owned_count implies s2.owner(#[trigger] la.hashes()[j]) == Some(cid_a) && s2.collected(la.hashes()[j]) by {
            assert(s1.owner(la.hashes()[j]) == Some(cid_a));
            assert(la.owned()[j] == la.hashes()[j]);
            assert(hash_set(la.owned()).contains(la.hashes()[j]));
            assert(s1.collected(la.hashes()[j]));
        }
    }
    if !ok_b {
        // b is parked behind a: a gives its latches back and the driver stops (b stays queued; nothing ran)
        let _ = latches.release(&la, cid_a, None, Tracked(ta));
        return Ok(());
    }
    // both hold all their latches: their keys are disjoint, by the tokens alone
    let ghost ta_dom = ta@.dom();
    proof {
        assert(lb.owned_count == lb.hashes().len());
        lemma_tokens_disjoint_keys(s2, &mut ta, la, &tb, lb, ak, bk);
        lemma_tokens_disjoint(&mut ta, &tb);
        assert(la.owned() =~= la.hashes());
        assert(lb.owned() =~= lb.hashes());
    }
    // the tokens agree with the view both snapshots are taken at
    e.agree(Tracked(&ta));
    e.agree(Tracked(&tb));
    let snap_a = e.snapshot();
    let snap_b = e.snapshot();
    let ghost sa = snap_a;
    let ghost sb = snap_b;
    // b runs to its effect first
    let rb = <Commit as WriteCommand<E::Snap, L>>::process_write(b, snap_b, cb);
    let ghost rbg = rb;
    let wb = match rb { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, bk, bg.lock_ts, bg.commit_ts, states, outs) && wb.to_be_write.modifies@ == states.last().modifies@;
    let ghost nb = bk.len() as int;
    let ghost log1 = commit_log(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
    let ghost sch1 = commit_sched(sch0, oB, nb);
    proof {
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, h0, env0, oth, sch0, bg.lock_ts.0 as int, bg.commit_ts.0 as int); // [T3b-4 step 2b] the evidence's decision, if any
        lemma_commit_segments(cfg, i, h0, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_commit_log_extends(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
        lemma_commit_log_composed(cfg, si, h0, env0, oth, sch0, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        assert(sB.last() == sB[nb]);
        // b's batch writes b's hashes alone, which b holds
        assert forall|j: int| 0 <= j < bk.len() implies tb@.dom().contains(key_hash((#[trigger] bk[j]).0@)) by {
            assert(lb.hashes().contains(key_hash(bk[j].0@)));
        }
        lemma_commit_chain_held(v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, tb@.dom(), nb);
    }
    let WriteResult { to_be_write: batch_b, .. } = wb;
    let _receipt_b = e.write_held(batch_b, Ghost(log1), Ghost(sch1), Tracked(&mut tb));
    let ghost v1 = e.view();
    // a's tokens still say what its keys look like: the new view agrees with them, so a's chain holds there
    e.agree(Tracked(&ta));
    let ra = <Commit as WriteCommand<E::Snap, L>>::process_write(a, snap_a, ca);
    let ghost rag = ra;
    let wa = match ra { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sA, oA) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, ak, ag.lock_ts, ag.commit_ts, states, outs) && wa.to_be_write.modifies@ == states.last().modifies@;
    let ghost na = ak.len() as int;
    let ghost log2 = commit_log(cfg, log1, ak, ag.lock_ts.0 as int, ag.commit_ts.0 as int, oA, na);
    let ghost sch2 = commit_sched(sch1, oA, na);
    proof {
        assert forall|j: int| 0 <= j < ak.len() implies ta@.dom().contains(key_hash((#[trigger] ak[j]).0@)) by {
            assert(la.hashes().contains(key_hash(ak[j].0@)));
        }
        assert forall|j: int| 0 <= j < ak.len() implies key_same(v0, v1, (#[trigger] ak[j]).0@) by {
            let h = key_hash(ak[j].0@);
            assert(slice_of(v0, h) == ta@[h]);
            assert(slice_of(v1, h) == ta@[h]);
            lemma_slice_frame(v0, v1, ak[j].0@);
        }
        lemma_commit_chain_stable_same(v0, v1, ak, ag.lock_ts, ag.commit_ts, sA, oA);
        lemma_disjoint_outside(cfg, i, ak, bk, ag.lock_ts.0 as int, bg.lock_ts.0 as int);
        assert forall|j: int| 0 <= j < ak.len() implies fresh_at(replay(log1), kid((#[trigger] ak[j]).0@), ag.commit_ts.0 as int) by {
            assert(outside(bk, kid(ak[j].0@)));
            assert(fresh_at(replay(h0), kid(ak[j].0@), ag.commit_ts.0 as int));
        }
        assert(replay(log1).commit_auth == replay(h0).commit_auth);
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, log1, env0, oth, sch1, ag.lock_ts.0 as int, ag.commit_ts.0 as int); // [T3b-4 step 2b]
        lemma_commit_segments(cfg, i, log1, v1, ak, ag.lock_ts, ag.commit_ts, sA, oA, na);
        lemma_commit_log_extends(cfg, log1, ak, ag.lock_ts.0 as int, ag.commit_ts.0 as int, oA, na);
        lemma_commit_log_composed(cfg, si, log1, env0, oth, sch1, v1, ak, ag.lock_ts, ag.commit_ts, sA, oA, na);
        lemma_extends_trans(h0, log1, log2);
        assert(sA.last() == sA[na]);
        lemma_commit_chain_held(v0, ak, ag.lock_ts, ag.commit_ts, sA, oA, ta@.dom(), na);
    }
    let WriteResult { to_be_write: batch_a, .. } = wa;
    let _receipt_a = e.write_held(batch_a, Ghost(log2), Ghost(sch2), Tracked(&mut ta));
    // both release; a's release touches none of b's hashes (the token maps are disjoint)
    let _ = latches.release(&la, cid_a, None, Tracked(ta));
    let ghost s4 = *latches;
    proof {
        assert(Latches::untouched_ok(s2, s4, la, la.owned_count as int));
        assert(la.hashes().take(la.owned_count as int) == la.owned());
        assert forall|j: int| 0 <= j < lb.owned_count implies s4.owner(#[trigger] lb.hashes()[j]) == Some(cid_b) && s4.collected(lb.hashes()[j]) by {
            let h = lb.hashes()[j];
            assert(lb.owned()[j] == h);
            assert(hash_set(lb.owned()).contains(h));
            assert(tb@.dom().contains(h));
            assert(!ta_dom.contains(h));
            assert(!hash_set(la.owned()).contains(h));
            assert(!la.owned().contains(h));
            assert(s4.owner(h) == s2.owner(h));
            assert(s2.owner(h) == Some(cid_b));
            assert(s2.collected(h));
        }
    }
    let _ = latches.release(&lb, cid_b, None, Tracked(tb));
    Ok(())
}

// ---------------------------------------------------------------------------------------------------
// (ii) a read whose snapshot falls between a batch's effect and its receipt
// ---------------------------------------------------------------------------------------------------

/// `b` commits and takes effect; before its receipt a point read of `key` at `ts` takes its snapshot and reads; then
/// the receipt. The value read is the one the read's certified segment names (`read_value_ok` at the store's view).
pub fn drive_read_after_effect<E: Engine, L: LockManager>(e: &mut E, b: Commit, cb: WriteContext<'_, L>, cm: &ConcurrencyManager, key: Key, ts: TimeStamp)
    -> (r: Result<Option<Value>>)
    requires
        run_ok(old(e)),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), b), commit_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), b),
        is_encoded(key.0@), mine(old(e).cfg(), old(e).id(), kid(key.0@)), ts.0 < u64::MAX,
        snapshotted(old(e).env(), ts.0 as int),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
        r is Ok ==> crate::ports::tikv::surface::store::read_out(e.view(), key, ts, r.unwrap()), // [CS-2] IOMatch's output half
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost bg = b;
    let ghost bk = b.keys@;
    proof {
        lemma_commit_gate(cfg, i, h0, b, v0);
        lemma_extends_refl(h0);
    }
    let snap_b = e.snapshot();
    let ghost sb = snap_b;
    let rb = <Commit as WriteCommand<E::Snap, L>>::process_write(b, snap_b, cb);
    let ghost rbg = rb;
    let wb = match rb { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, bk, bg.lock_ts, bg.commit_ts, states, outs) && wb.to_be_write.modifies@ == states.last().modifies@;
    let ghost nb = bk.len() as int;
    let ghost log1 = commit_log(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
    let ghost sch1 = commit_sched(sch0, oB, nb);
    proof {
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, h0, env0, oth, sch0, bg.lock_ts.0 as int, bg.commit_ts.0 as int); // [T3b-4 step 2b] the evidence's decision, if any
        lemma_commit_segments(cfg, i, h0, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_commit_log_extends(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
        lemma_commit_log_composed(cfg, si, h0, env0, oth, sch0, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        assert(sB.last() == sB[nb]);
    }
    let WriteResult { to_be_write: batch_b, .. } = wb;
    let receipt_b = e.write(batch_b, Ghost(log1), Ghost(sch1));
    let ghost v1 = e.view();
    // the read's snapshot, between the effect and the receipt; [T3b-6] through the manager first: `max_ts` pushed to `ts`,
    // the memory lock found (if any) checked as the record in CF_LOCK is (`check_ts_conflict`), the fence token taken
    let (seen, fence) = cm_peek_key(cm, &key, ts);
    let ghost seen0 = seen;
    let bypass0 = TsSet::default();
    if let Some(l) = seen {
        let chk = check_ts_conflict(Cow::Owned(Either::Left(l)), &key, ts, &bypass0, crate::ports::tikv::shims::kvproto::kvrpcpb::IsolationLevel::Si);
        if let Err(err) = chk {
            return Err(crate::ports::tikv::storage::txn::Error::from(crate::ports::tikv::storage::mvcc::Error::from(err))); // `KeyIsLocked`: the memory lock blocks the read
        }
        proof { lemma_lets_through_unbypassed(l, key, ts, bypass0); assert(lets_through_unbypassed(l, key, ts)); }
    }
    proof { assert(seen0 is Some ==> lets_through_unbypassed(seen0.unwrap(), key, ts)); }
    let rs = e.read_snapshot(&key, ts, fence);
    let ghost log_r = e.log();
    let builder = PointGetterBuilder::new(rs, ts);
    let ghost bypass = builder.bypass_locks;
    proof {
        lemma_read_log_inv(cfg, i, log1, v1, key, ts, bypass);
        lemma_read_log_composed(cfg, si, log1, env0, oth, sch1, v1, key, ts, bypass);
        lemma_extends_trans(h0, log1, log_r);
    }
    let mut getter = builder.build()?;
    let val = getter.get(&key)?;
    e.applied(receipt_b);
    proof {
        if lock_at(v1, key.0@) is Some {
            lemma_lets_through_unbypassed(lock_at(v1, key.0@).unwrap(), key, ts, getter.bypass_locks);
        }
        assert(read_admitted(v1, key, ts));
    }
    Ok(val)
}

/// [T3b-6] A point read on the store through the manager: `max_ts` pushed to `ts` and the memory lock table checked
/// before the snapshot (`cm_peek_key`, then `check_ts_conflict` on the lock found: `KeyIsLocked` when it blocks), the
/// fence token handed to the store with the read's segment (what the async prewrite's fence reads, `fenced`).
pub fn drive_read<E: Engine>(e: &mut E, cm: &ConcurrencyManager, key: Key, ts: TimeStamp) -> (r: Result<Option<Value>>)
    requires
        run_ok(old(e)),
        is_encoded(key.0@), mine(old(e).cfg(), old(e).id(), kid(key.0@)), ts.0 < u64::MAX,
        snapshotted(old(e).env(), ts.0 as int),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
        r is Ok ==> crate::ports::tikv::surface::store::read_out(old(e).view(), key, ts, r.unwrap()), // [CS-2] IOMatch's output half
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    proof { lemma_extends_refl(h0); }
    let (seen, fence) = cm_peek_key(cm, &key, ts);
    let ghost seen0 = seen;
    let bypass0 = TsSet::default();
    if let Some(l) = seen {
        let chk = check_ts_conflict(Cow::Owned(Either::Left(l)), &key, ts, &bypass0, crate::ports::tikv::shims::kvproto::kvrpcpb::IsolationLevel::Si);
        if let Err(err) = chk {
            return Err(crate::ports::tikv::storage::txn::Error::from(crate::ports::tikv::storage::mvcc::Error::from(err))); // `KeyIsLocked`: the memory lock blocks the read
        }
        proof { lemma_lets_through_unbypassed(l, key, ts, bypass0); assert(lets_through_unbypassed(l, key, ts)); }
    }
    proof { assert(seen0 is Some ==> lets_through_unbypassed(seen0.unwrap(), key, ts)); }
    let rs = e.read_snapshot(&key, ts, fence);
    let ghost log_r = e.log();
    let builder = PointGetterBuilder::new(rs, ts);
    let ghost bypass = builder.bypass_locks;
    proof {
        lemma_read_log_inv(cfg, i, h0, v0, key, ts, bypass);
        lemma_read_log_composed(cfg, si, h0, env0, oth, sch0, v0, key, ts, bypass);
    }
    let mut getter = builder.build()?;
    let val = getter.get(&key)?;
    proof {
        if lock_at(v0, key.0@) is Some {
            lemma_lets_through_unbypassed(lock_at(v0, key.0@).unwrap(), key, ts, getter.bypass_locks);
        }
        assert(read_admitted(v0, key, ts));
    }
    Ok(val)
}

// ---------------------------------------------------------------------------------------------------
// (iv) a duplicate commit completes without a write while another key's command is in flight
// ---------------------------------------------------------------------------------------------------

/// `b` takes its snapshot; `d`, whose keys are all unlocked (its records installed already), runs and completes
/// without a write; then `b` takes effect.
pub fn drive_duplicate_in_flight<E: Engine, L: LockManager>(e: &mut E, d: Commit, b: Commit, cd: WriteContext<'_, L>, cb: WriteContext<'_, L>)
    -> (r: Result<()>)
    requires
        run_ok(old(e)),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), d), commit_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), d),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), b), commit_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), b),
        disjoint_keys(d.keys@, b.keys@),
        forall|j: int| 0 <= j < d.keys@.len() ==> lock_at(old(e).view(), (#[trigger] d.keys@[j]).0@) is None,
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost dg = d;
    let ghost bg = b;
    let ghost dk = d.keys@;
    let ghost bk = b.keys@;
    proof {
        lemma_commit_gate(cfg, i, h0, d, v0);
        lemma_commit_gate(cfg, i, h0, b, v0);
        lemma_extends_refl(h0);
    }
    let snap_b = e.snapshot();
    let snap_d = e.snapshot();
    let ghost sd = snap_d;
    let rd = <Commit as WriteCommand<E::Snap, L>>::process_write(d, snap_d, cd);
    let ghost rdg = rd;
    let wd = match rd { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sD, oD) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, dk, dg.lock_ts, dg.commit_ts, states, outs) && wd.to_be_write.modifies@ == states.last().modifies@;
    let ghost nd = dk.len() as int;
    let ghost log1 = commit_log(cfg, h0, dk, dg.lock_ts.0 as int, dg.commit_ts.0 as int, oD, nd);
    let ghost sch1 = commit_sched(sch0, oD, nd);
    proof {
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, h0, env0, oth, sch0, dg.lock_ts.0 as int, dg.commit_ts.0 as int); // [T3b-4 step 2b] the evidence's decision, if any
        lemma_commit_segments(cfg, i, h0, v0, dk, dg.lock_ts, dg.commit_ts, sD, oD, nd);
        lemma_commit_log_extends(cfg, h0, dk, dg.lock_ts.0 as int, dg.commit_ts.0 as int, oD, nd);
        lemma_commit_log_composed(cfg, si, h0, env0, oth, sch0, v0, dk, dg.lock_ts, dg.commit_ts, sD, oD, nd);
        lemma_commit_chain_unlocked(v0, dk, dg.lock_ts, dg.commit_ts, sD, oD, nd);
        assert(sD[nd].modifies@.len() == 0);
        assert(view_after(v0, sD[nd].modifies@) == v0);
    }
    // nothing to write: the completion appends the (empty) segments alone
    e.complete(Ghost(log1), Ghost(sch1));
    // b takes effect: its chain was certified at v0, which is still the view
    let ghost sb = snap_b;
    let rb = <Commit as WriteCommand<E::Snap, L>>::process_write(b, snap_b, cb);
    let ghost rbg = rb;
    let wb = match rb { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, bk, bg.lock_ts, bg.commit_ts, states, outs) && wb.to_be_write.modifies@ == states.last().modifies@;
    let ghost nb = bk.len() as int;
    let ghost log2 = commit_log(cfg, log1, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
    let ghost sch2 = commit_sched(sch1, oB, nb);
    proof {
        lemma_disjoint_outside(cfg, i, bk, dk, bg.lock_ts.0 as int, dg.lock_ts.0 as int);
        assert forall|j: int| 0 <= j < bk.len() implies fresh_at(replay(log1), kid((#[trigger] bk[j]).0@), bg.commit_ts.0 as int) by {
            assert(outside(dk, kid(bk[j].0@)));
            assert(fresh_at(replay(h0), kid(bk[j].0@), bg.commit_ts.0 as int));
        }
        assert(replay(log1).commit_auth == replay(h0).commit_auth);
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, log1, env0, oth, sch1, bg.lock_ts.0 as int, bg.commit_ts.0 as int); // [T3b-4 step 2b]
        lemma_commit_segments(cfg, i, log1, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_commit_log_extends(cfg, log1, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
        lemma_commit_log_composed(cfg, si, log1, env0, oth, sch1, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_extends_trans(h0, log1, log2);
        assert(sB.last() == sB[nb]);
    }
    let WriteResult { to_be_write: batch_b, .. } = wb;
    let _receipt_b = e.write(batch_b, Ghost(log2), Ghost(sch2));
    Ok(())
}

// ---------------------------------------------------------------------------------------------------
// The run of the slice: a transaction prewrites, the TSO issues its commit timestamp, it commits
// ---------------------------------------------------------------------------------------------------

/// The client's check after a prewrite: every key of the transaction carries its lock (the snapshot's view).
fn locks_held<S: Snapshot>(snap: &S, keys: &Vec<Key>, t: TimeStamp) -> (r: bool)
    ensures r ==> forall|j: int| 0 <= j < keys@.len() ==>
        lock_at(snap.mvcc_view(), (#[trigger] keys@[j]).0@) is Some && lock_at(snap.mvcc_view(), keys@[j].0@).unwrap().ts == t,
{
    let ghost v = snap.mvcc_view();
    let mut j: usize = 0;
    while j < keys.len()
        invariant
            j <= keys@.len(), v == snap.mvcc_view(),
            forall|m: int| 0 <= m < j ==> lock_at(v, (#[trigger] keys@[m]).0@) is Some && lock_at(v, keys@[m].0@).unwrap().ts == t,
        decreases keys@.len() - j,
    {
        let got = snap.get_cf(CF_LOCK, &keys[j]);
        match got {
            Ok(Some(bytes)) => {
                proof { assert(v.lock.dom().contains(keys@[j as int].0@) && bytes@ == v.lock[keys@[j as int].0@]); }
                match Lock::parse(bytes.as_slice()) {
                    Ok(l) => { if l.ts != t { return false; } },
                    Err(_) => { return false; },
                }
            },
            _ => { return false; },
        }
        j += 1;
    }
    true
}

/// The keys of transaction `t`, as the client holds them: encoded, hosted here, exactly the configuration's.
pub open spec fn keys_of_txn(cfg: TCfg, si: int, tkeys: Seq<Key>, t: int) -> bool {
    &&& forall|j: int| 0 <= j < tkeys.len() ==> is_encoded((#[trigger] tkeys[j]).0@) && mine(cfg, si, kid(tkeys[j].0@))
    &&& forall|k: int| #[trigger] cfg.c[t].keys.contains(k) <==> exists|j: int| 0 <= j < tkeys.len() && kid((#[trigger] tkeys[j]).0@) == k
}

/// Transaction `t`: `p` prewrites its mutations and takes effect; the client checks every key of `t` carries its
/// lock and asks the TSO for `t`'s commit timestamp (`issue_commit`); `cp` commits the primary and takes effect,
/// the store replies (`observe`); `cs` commits the secondaries and takes effect. Every step composed: the run
/// is a behaviour of the spec (`theorem_run`).
#[verifier::rlimit(30)] // [PL-2] the client contract's frame across the run
pub fn drive_run<E: Engine, L: LockManager>(e: &mut E, p: Prewrite, cp_: WriteContext<'_, L>, tkeys: Vec<Key>,
    cp: Commit, ccp: WriteContext<'_, L>, cs: Commit, ccs: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        // the prewrite
        prewriter_gate(p.spec_prewriter(arbitrary()), old(e).view(), cp_.facts()),
        p.spec_prewriter(arbitrary()).secondary_keys is None, // [T3b-2] the classic driver: a classic request
        !p.spec_prewriter(arbitrary()).try_one_pc, // [1PC-2] two-phase (the one-phase request has its own driver)
        forall|k: int| !(#[trigger] replay(old(e).log()).mins.dom().contains(k)), // [T3b-2] no async lock in the classic run
        prewrite_ready(old(e).cfg(), old(e).id(), old(e).log(), p),
        begun(old(e).env(), p.start_ts.0 as int),
        keys_of_txn(old(e).cfg(), old(e).id(), tkeys@, p.start_ts.0 as int),
        crate::ports::tikv::surface::compose_bridge::txn_local(old(e).cfg(), old(e).id(), old(e).others(), p.start_ts.0 as int), // [MS-1b] a transaction of this store's keys: no lock of it elsewhere
        // the transaction's status: not yet decided, no ticket, no push
        !replay(old(e).log()).commits.dom().contains(p.start_ts.0 as int), !replay(old(e).log()).aborted.contains(p.start_ts.0 as int),
        !replay(old(e).log()).pushed.dom().contains(p.start_ts.0 as int),
        !replay(old(e).env()).tickets.dom().contains(p.start_ts.0 as int), !replay(old(e).env()).cancelled.contains(p.start_ts.0 as int),
        primary_home(old(e).cfg(), p.start_ts.0 as int) == old(e).id(),
        // the commit timestamp the TSO will issue: above its clock and the transaction's floor
        cp.commit_ts.0 as int > replay(old(e).env()).clock, cp.commit_ts.0 as int >= replay(old(e).env()).initial_floor[p.start_ts.0 as int],
        // the two commit requests: the primary alone, then the secondaries, both of `t` at that timestamp
        cp.lock_ts == p.start_ts, cs.lock_ts == p.start_ts, cs.commit_ts == cp.commit_ts,
        cp.keys@.len() == 1, kid(cp.keys@[0].0@) == old(e).cfg().c[p.start_ts.0 as int].primary,
        forall|j: int| 0 <= j < cs.keys@.len() ==> kid((#[trigger] cs.keys@[j]).0@) != old(e).cfg().c[p.start_ts.0 as int].primary,
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), cp), commit_ready(old(e).cfg(), old(e).id(), old(e).log(), cs),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost pg = p;
    let ghost pp = p.spec_prewriter(arbitrary());
    let ghost t = p.start_ts;
    let ghost tt = t.0 as int;
    let ghost cts = cp.commit_ts;
    let ghost cpg = cp;
    let ghost csg = cs;
    let ghost cpk = cp.keys@;
    let ghost csk = cs.keys@;
    let start_ts = p.start_ts;
    proof { lemma_extends_refl(h0); }
    // ---- the prewrite
    let snap_p = e.snapshot();
    let ghost sp = snap_p;
    let rp = <Prewrite as WriteCommand<E::Snap, L>>::process_write(p, snap_p, cp_);
    let ghost rpg = rp;
    let wp = match rp { Ok(w) => w, Err(err) => { return Err(err); } };
    if wp.to_be_write.modifies.len() == 0 {
        // nothing written (roadmap §3.5, the second branch)
        e.complete(Ghost(h0), Ghost(sch0));
    } else {
        proof {
            // [T3b-2] the classic request's certificate (the classic disjunct: no secondaries; [1PC-2] no 1PC either)
            assert(pp.secondary_keys is None);
            assert(!pp.try_one_pc);
            assert(prewriter_cert(pp, v0, rpg));
            assert(wp.to_be_write.modifies@.len() > 0);
            assert(exists|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                #[trigger] prewrite_chain(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, states, outs)
                && ms.to_multiset() == pp.mutations@.to_multiset()
                && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
                && wp.to_be_write.modifies@ == states.last());
        }
        let ghost (ms, sP, oP) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
            #[trigger] prewrite_chain(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, states, outs)
            && ms.to_multiset() == pp.mutations@.to_multiset()
            && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
            && wp.to_be_write.modifies@ == states.last();
        let ghost perm = choose|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm);
        let ghost np = ms.len() as int;
        let ghost log1 = prewrite_log(cfg, h0, v0, ms, t, oP, np);
        let ghost sch1 = prewrite_sched(sch0, v0, ms, t, oP, np);
        proof {
            lemma_muts_optimistic(ms);
            lemma_muts_hosted_perm(cfg, i, pp.mutations@, ms, perm, tt);
            assert forall|j: int| 0 <= j < ms.len() implies fresh_start(replay(h0), kid((#[trigger] ms[j]).spec_key().0@), tt) by {
                assert(ms[j] == pp.mutations@[perm[j]]);
            }
            lemma_prewrite_segments(cfg, i, h0, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sP, oP, np);
            lemma_prewrite_log_extends(cfg, h0, v0, ms, t, oP, np);
            lemma_prewrite_log_composed(cfg, si, h0, env0, oth, sch0, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sP, oP, np);
            assert(sP.last() == sP[np]);
        }
        let WriteResult { to_be_write: batch_p, .. } = wp;
        let _receipt_p = e.write(batch_p, Ghost(log1), Ghost(sch1));
    }
    let ghost log1 = e.log();
    let ghost v1 = e.view();
    let ghost sch1 = e.sched();
    proof {
        assert(run_ok(e));
        assert(extends(h0, log1));
        // the prewrite installs and rolls back nothing, decides nothing
        assert(replay(log1).installed == replay(h0).installed && replay(log1).rollback == replay(h0).rollback);
        assert(replay(log1).commits == replay(h0).commits && replay(log1).aborted == replay(h0).aborted && replay(log1).pushed == replay(h0).pushed);
        assert(replay(log1).gave_up == replay(h0).gave_up); // [PL-2]
        assert(replay(log1).commit_auth == replay(h0).commit_auth);
    }
    // ---- the client checks the locks, then asks the TSO for the commit timestamp
    let snap_c = e.snapshot();
    if !locks_held(&snap_c, &tkeys, start_ts) {
        return Ok(());
    }
    proof {
        assert forall|k: int| cfg.c[tt].keys.contains(k) implies replay(log1).locks.dom().contains(k) && #[trigger] replay(log1).locks[k] == tt by {
            let j = choose|j: int| 0 <= j < tkeys@.len() && kid((#[trigger] tkeys@[j]).0@) == k;
            let kb = tkeys@[j].0@;
            assert(lock_at(v1, kb) is Some && lock_at(v1, kb).unwrap().ts == t);
            assert(kof(k) == kb);
            assert(mine(cfg, si, k));
            assert(replay(log1).locks.dom().contains(k));
            assert(replay(log1).locks[k] == lock_txn(lock_at(v1, kof(k)).unwrap()));
        }
        assert(replay(env0).clock == replay(e.env()).clock);
        // [MS-1b] the client's claims by home: the transaction's keys are all this store's (`keys_of_txn`), its primary among
        // them; no lock of it at another store (`txn_local`); no async lock in the classic run (none before, none from the
        // classic prewrite)
        assert(replay(log1).mins == replay(h0).mins);
        crate::ports::tikv::surface::compose_bridge::lemma_env_cert(cfg, si, log1, env0, oth, sch1); // `tcfg_ok`: the keys are hosted
        assert(cfg.c[tt].keys.contains(cfg.c[tt].primary));
        assert(mine(cfg, si, cfg.c[tt].primary)) by {
            let j = choose|j: int| 0 <= j < tkeys@.len() && kid((#[trigger] tkeys@[j]).0@) == cfg.c[tt].primary;
            assert(mine(cfg, si, kid(tkeys@[j].0@)));
        }
        assert(primary_home(cfg, tt) == si);
        assert(crate::ports::tikv::surface::compose_bridge::prim_proj(cfg, si, log1, env0, oth, tt) == replay(log1));
        assert forall|k: int| #[trigger] cfg.c[tt].keys.contains(k) implies crate::ports::tikv::surface::compose_bridge::home_proj(cfg, si, log1, env0, oth, k) == replay(log1) by {
            let j = choose|j: int| 0 <= j < tkeys@.len() && kid((#[trigger] tkeys@[j]).0@) == k;
            assert(mine(cfg, si, kid(tkeys@[j].0@)));
        }
        assert forall|k: int| (cfg.c[tt].keys.contains(k) || cfg.c[tt].lockable.contains(k))
            && #[trigger] crate::ports::tikv::surface::compose_bridge::home_proj(cfg, si, log1, env0, oth, k).locks.dom().contains(k)
            && crate::ports::tikv::surface::compose_bridge::home_proj(cfg, si, log1, env0, oth, k).locks[k] == tt
            implies !crate::ports::tikv::surface::compose_bridge::home_proj(cfg, si, log1, env0, oth, k).mins.dom().contains(k) by {
            let hm = crate::protocol::TiKV::ghost_log::home_of(cfg, k);
            assert(0 <= hm < cfg.n); // `tcfg_ok`: the keys and the lockable keys are hosted
            if hm == si {
                assert(crate::ports::tikv::surface::compose_bridge::home_proj(cfg, si, log1, env0, oth, k) == replay(log1));
                assert(!replay(h0).mins.dom().contains(k));
            } else {
                let q = if hm < si { hm } else { hm - 1 }; // [MS-2] the other store's position in `others`
                assert(crate::ports::tikv::surface::compose_bridge::home_proj(cfg, si, log1, env0, oth, k) == replay(oth[q]));
                assert(replay(oth[q]).locks[k] != tt); // `txn_local`
            }
        }
        assert(crate::ports::tikv::surface::compose_bridge::no_async_lock(cfg, si, log1, env0, oth, tt));
        assert(crate::ports::tikv::surface::compose_bridge::issue_premises(cfg, si, log1, env0, oth, tt, cts.0 as int));
    }
    e.issue_commit(Ghost(tt), Ghost(cts.0 as int));
    let ghost env1 = e.env();
    let ghost sch1b = e.sched();
    proof {
        // [T3b-2] no async lock in the classic run: none before (the premise), none from the classic prewrite
        assert(replay(log1).mins == replay(h0).mins);
        assert forall|k: int| replay(log1).locks.dom().contains(k) && replay(log1).locks[k] == tt implies !(#[trigger] replay(log1).mins.dom().contains(k)) by {
            assert(!replay(h0).mins.dom().contains(k));
        }
        lemma_env_issue_commit(cfg, si, log1, env0, oth, sch1, tt, cts.0 as int);
        assert(env1 == action_seg(cfg, env0, crate::ports::tikv::surface::compose_bridge::issue_label_c(cfg, tt, cts.0 as int)));
        assert(run_ok(e));
        assert(ticketed(env1, tt, cts.0 as int));
        assert(begun(env1, tt));
    }
    // ---- the primary's commit
    proof {
        assert forall|j: int| 0 <= j < cpk.len() implies fresh_at(replay(log1), kid((#[trigger] cpk[j]).0@), cts.0 as int) by {
            assert(fresh_at(replay(h0), kid(cpk[j].0@), cts.0 as int));
        }
        assert(commit_ready(cfg, si, log1, cpg));
        lemma_commit_gate(cfg, si, log1, cpg, v1);
    }
    let snap_cp = e.snapshot();
    let ghost scp = snap_cp;
    let rcp = <Commit as WriteCommand<E::Snap, L>>::process_write(cp, snap_cp, ccp);
    let ghost rcpg = rcp;
    let wcp = match rcp { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sC, oC) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v1, cpk, cpg.lock_ts, cpg.commit_ts, states, outs) && wcp.to_be_write.modifies@ == states.last().modifies@;
    let ghost log2 = commit_log(cfg, log1, cpk, tt, cts.0 as int, oC, 1);
    let ghost sch2 = commit_sched(sch1b, oC, 1);
    proof {
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, log1, env1, oth, sch1b, tt, cts.0 as int); // [T3b-4 step 2b] the evidence's decision, if any
        lemma_commit_segments(cfg, i, log1, v1, cpk, cpg.lock_ts, cpg.commit_ts, sC, oC, 1);
        lemma_commit_log_extends(cfg, log1, cpk, tt, cts.0 as int, oC, 1);
        lemma_commit_log_composed(cfg, si, log1, env1, oth, sch1b, v1, cpk, cpg.lock_ts, cpg.commit_ts, sC, oC, 1);
        lemma_extends_trans(h0, log1, log2);
        assert(sC.last() == sC[1]);
        // the primary's outcome is a write (the transaction is not committed, so no record of it is installed)
        assert(commit_outcome_at(v1, cpk, cpg.lock_ts, cpg.commit_ts, sC, oC, 0));
        if oC[0] is None {
            let c = choose|c: int| #[trigger] installs(v1, cpk[0].0@, tt, c);
            assert(replay(log1).installed.dom().contains((tt, kid(cpk[0].0@))));
            assert(replay(log1).commits.dom().contains(tt));
            assert(false);
        }
        // [T4c] the primary's lock is a prewrite lock (an optimistic transaction's): its commit, not a pessimistic rollback
        crate::ports::tikv::surface::couple::lemma_no_pess_lock(cfg, i, v1, replay(log1), cpk[0].0@);
        assert(oC[0].unwrap().commit_ts == cts);
        assert(replay(log2).commits.dom().contains(tt) && replay(log2).commits[tt] == cts.0 as int);
    }
    let WriteResult { to_be_write: batch_cp, .. } = wcp;
    let receipt_cp = e.write(batch_cp, Ghost(log2), Ghost(sch2));
    let ghost v2 = e.view();
    e.applied(receipt_cp);
    // ---- the reply: the client learns the primary committed
    e.observe(Ghost(tt));
    let ghost log3 = e.log();
    let ghost sch3 = e.sched();
    proof {
        lemma_observe_composed(cfg, si, log2, env1, oth, sch2, v2, tt);
        assert(log3 == action_seg(cfg, log2, observe_label(tt)));
        assert(run_ok(e));
        assert(authorized(log3, tt, cts.0 as int));
        assert(crate::ports::tikv::surface::compose_bridge::prim_log(cfg, si, log3, env1, oth, tt) == log3); // [MS-1c] the primary is here
        assert(crate::ports::tikv::surface::compose_bridge::prim_authorized(cfg, si, log3, env1, oth, tt, cts.0 as int));
        crate::ports::tikv::surface::segments::lemma_action_seg_extends(cfg, log2, observe_label(tt));
        lemma_extends_trans(h0, log2, log3);
    }
    // ---- the secondaries' commit
    proof {
        assert forall|j: int| 0 <= j < csk.len() implies fresh_at(replay(log3), kid((#[trigger] csk[j]).0@), cts.0 as int) by {
            let k = kid(csk[j].0@);
            assert(fresh_at(replay(h0), k, cts.0 as int));
            assert(fresh_at(replay(log1), k, cts.0 as int));
            assert(outside(cpk, k));
            assert(fresh_at(replay(log2), k, cts.0 as int));
            assert(replay(log3).installed == replay(log2).installed && replay(log3).rollback == replay(log2).rollback);
        }
        // [PL-2] the give-ups as they were: the prewrite, the primary's commit and the reply touch none
        assert(replay(log2).gave_up == replay(log1).gave_up);
        assert(replay(log3).gave_up == replay(log2).gave_up);
        assert(commit_ready(cfg, si, log3, csg));
        lemma_commit_gate(cfg, si, log3, csg, v2);
    }
    let snap_cs = e.snapshot();
    let ghost scs = snap_cs;
    let rcs = <Commit as WriteCommand<E::Snap, L>>::process_write(cs, snap_cs, ccs);
    let ghost rcsg = rcs;
    let wcs = match rcs { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sS, oS) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v2, csk, csg.lock_ts, csg.commit_ts, states, outs) && wcs.to_be_write.modifies@ == states.last().modifies@;
    let ghost ns = csk.len() as int;
    let ghost log4 = commit_log(cfg, log3, csk, tt, cts.0 as int, oS, ns);
    let ghost sch4 = commit_sched(sch3, oS, ns);
    proof {
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, log3, env1, oth, sch3, tt, cts.0 as int); // [T3b-4 step 2b] the evidence's decision, if any
        lemma_commit_segments(cfg, i, log3, v2, csk, csg.lock_ts, csg.commit_ts, sS, oS, ns);
        lemma_commit_log_extends(cfg, log3, csk, tt, cts.0 as int, oS, ns);
        lemma_commit_log_composed(cfg, si, log3, env1, oth, sch3, v2, csk, csg.lock_ts, csg.commit_ts, sS, oS, ns);
        lemma_extends_trans(h0, log3, log4);
        assert(sS.last() == sS[ns]);
    }
    let WriteResult { to_be_write: batch_cs, .. } = wcs;
    let receipt_cs = e.write(batch_cs, Ghost(log4), Ghost(sch4));
    e.applied(receipt_cs);
    Ok(())
}

// ---------------------------------------------------------------------------------------------------
// (iii) a multi-key latch acquired partially, the command parked, woken, completed
// ---------------------------------------------------------------------------------------------------

/// Two commands that hold all their latches hold disjoint hashes, hence disjoint keys: what the latches yield for
/// the drivers' `disjoint_keys` premise (roadmap §3.5).
pub proof fn lemma_latched_disjoint(latches: Latches, la: LatchLock, ca: u64, lb: LatchLock, cb: u64, ka: Seq<Key>, kb: Seq<Key>)
    requires
        ca != cb,
        la.owned_count == la.hashes().len(), lb.owned_count == lb.hashes().len(),
        latches.lock_ok(la, ca), latches.lock_ok(lb, cb),
        forall|j: int| 0 <= j < ka.len() ==> la.hashes().contains(key_hash((#[trigger] ka[j]).0@)),
        forall|j: int| 0 <= j < kb.len() ==> lb.hashes().contains(key_hash((#[trigger] kb[j]).0@)),
    ensures disjoint_keys(ka, kb),
{
    assert forall|j: int, j2: int| 0 <= j < ka.len() && 0 <= j2 < kb.len() implies (#[trigger] ka[j]).0@ != (#[trigger] kb[j2]).0@ by {
        if ka[j].0@ == kb[j2].0@ {
            let h = key_hash(ka[j].0@);
            let ia = choose|i: int| 0 <= i < la.hashes().len() && la.hashes()[i] == h;
            let ib = choose|i: int| 0 <= i < lb.hashes().len() && lb.hashes()[i] == h;
            assert(latches.owner(la.hashes()[ia]) == Some(ca));
            assert(latches.owner(lb.hashes()[ib]) == Some(cb));
        }
    }
}

/// [T2] The same from the tokens alone (roadmap §3.5): two commands holding the tokens of all their hashes hold
/// disjoint hashes (`lemma_tokens_disjoint`: two submaps of one store's map are disjoint), hence disjoint keys. No
/// queue fact is read.
pub proof fn lemma_tokens_disjoint_keys(latches: Latches, tracked ta: &mut Toks, la: LatchLock, tracked tb: &Toks, lb: LatchLock, ka: Seq<Key>, kb: Seq<Key>)
    requires
        la.owned_count == la.hashes().len(), lb.owned_count == lb.hashes().len(),
        latches.holds(*old(ta), la), latches.holds(*tb, lb),
        forall|j: int| 0 <= j < ka.len() ==> la.hashes().contains(key_hash((#[trigger] ka[j]).0@)),
        forall|j: int| 0 <= j < kb.len() ==> lb.hashes().contains(key_hash((#[trigger] kb[j]).0@)),
    ensures ta@ == old(ta)@, ta.id() == old(ta).id(), disjoint_keys(ka, kb),
{
    broadcast use vstd::iset::group_iset_lemmas;
    lemma_tokens_disjoint(ta, tb);
    assert(la.owned() =~= la.hashes());
    assert(lb.owned() =~= lb.hashes());
    assert forall|j: int, j2: int| 0 <= j < ka.len() && 0 <= j2 < kb.len() implies (#[trigger] ka[j]).0@ != (#[trigger] kb[j2]).0@ by {
        if ka[j].0@ == kb[j2].0@ {
            let h = key_hash(ka[j].0@);
            assert(ta@.dom().contains(h));
            assert(tb@.dom().contains(h));
        }
    }
}

/// A lock fresh from `lock_for_keys` on latches where its command is queued nowhere is ready to acquire.
pub proof fn lemma_fresh_lock_ready(latches: Latches, l: LatchLock, c: u64)
    requires l.owned_count == 0, forall|h: u64| !(#[trigger] latches.queued(h, c)),
    ensures latches.lock_ready(l, c),
{
}

/// [T2] An empty token map is the holdings of a fresh lock.
pub proof fn lemma_empty_holds(latches: Latches, t: Toks, l: LatchLock)
    requires l.owned_count == 0, t.id() == latches.tok_id@, t@ == vstd::imap::IMap::<u64, crate::ports::tikv::surface::views::HashSlice>::empty(),
    ensures latches.holds(t, l),
{
    broadcast use vstd::iset::group_iset_lemmas, vstd::imap::group_imap_lemmas;
    assert(l.owned() =~= Seq::<u64>::empty());
    assert(hash_set(l.owned()) =~= vstd::iset::ISet::<u64>::empty());
}

/// A hash nobody is at the front of has nobody queued.
pub proof fn lemma_free_unqueued(latches: Latches, h: u64)
    requires latches.owner(h) is None,
    ensures forall|c: u64| !(#[trigger] latches.queued(h, c)),
{
    crate::ports::tikv::storage::txn::lemma_first_none(latches.queue(h), h);
}

/// `a` acquires its latches and runs; `b` acquires its latches partially (it shares a key with `a`), is parked; `a`
/// takes effect and releases, waking `b`; `b` re-acquires, runs at the store as `a` left it, takes effect and
/// releases. The latches order the two commands: `b`'s snapshot is taken after `a`'s effect, so `b` can commit
/// keys `a` committed (at a different commit timestamp) with no stability argument.
#[verifier::rlimit(350)] // [T1c] the module grew ([T3b] again: the Couple's minima clauses, the async certificate) (the T1c drivers' specifications in scope; [T2-3d] the readiness frames): the latch driver's proof needs more than the default
pub fn drive_latch_parked<E: Engine, L: LockManager>(e: &mut E, latches: &mut Latches, a: Commit, b: Commit,
    ca: WriteContext<'_, L>, cb: WriteContext<'_, L>, cid_a: u64, cid_b: u64) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), a), commit_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), a),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), b), commit_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), b),
        a.commit_ts != b.commit_ts,
        old(latches).wf(), cid_a != cid_b,
        // the two commands' hashes are free and the commands are queued nowhere
        forall|j: int| 0 <= j < a.keys@.len() ==> old(latches).owner(key_hash((#[trigger] a.keys@[j]).0@)) is None,
        forall|j: int| 0 <= j < b.keys@.len() ==> old(latches).owner(key_hash((#[trigger] b.keys@[j]).0@)) is None,
        forall|h: u64| !(#[trigger] old(latches).queued(h, cid_a)),
        forall|h: u64| !(#[trigger] old(latches).queued(h, cid_b)),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
        latches.wf(),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost ag = a;
    let ghost bg = b;
    let ghost ak = a.keys@;
    let ghost bk = b.keys@;
    proof { lemma_extends_refl(h0); }
    let mut la = lock_for_keys(&a.keys);
    let mut lb = lock_for_keys(&b.keys);
    let ghost la0 = la;
    let ghost lb0 = lb;
    let ghost s0 = *latches;
    proof {
        // the hashes of the two locks are free at the start
        assert forall|j: int| 0 <= j < la0.hashes().len() implies s0.owner(#[trigger] la0.hashes()[j]) is None by {
            assert(la0.hashes().contains(la0.hashes()[j]));
            let m = choose|m: int| 0 <= m < ak.len() && #[trigger] key_hash(ak[m].0@) == la0.hashes()[j];
            assert(s0.owner(key_hash(ak[m].0@)) is None);
        }
        assert forall|j: int| 0 <= j < lb0.hashes().len() implies s0.owner(#[trigger] lb0.hashes()[j]) is None by {
            assert(lb0.hashes().contains(lb0.hashes()[j]));
            let m = choose|m: int| 0 <= m < bk.len() && #[trigger] key_hash(bk[m].0@) == lb0.hashes()[j];
            assert(s0.owner(key_hash(bk[m].0@)) is None);
        }
        lemma_fresh_lock_ready(s0, la0, cid_a);
    }
    // [T2] the two commands start with no tokens
    let Tracked(mut ta) = latches.empty_toks();
    let Tracked(mut tb) = latches.empty_toks();
    proof { lemma_empty_holds(s0, ta, la0); }
    // a acquires all its latches (they are free)
    let ok_a = latches.acquire(&mut la, cid_a, Tracked(&mut ta));
    let ghost s1 = *latches;
    proof {
        if !ok_a {
            let hp = la.hashes()[la.owned_count as int];
            assert(s1.owner(hp) != Some(cid_a));
            assert(s0.owner(hp) is None);
            assert(Latches::pushed_upto(la0, la.owned_count + 1, s0, cid_a, hp));
            assert(s1.owner(hp) == Some(cid_a));
        }
        assert(la.owned_count == la.hashes().len());
        assert forall|h: u64| !(#[trigger] s1.queued(h, cid_b)) by { assert(!s0.queued(h, cid_b)); }
        lemma_fresh_lock_ready(s1, lb0, cid_b);
        lemma_empty_holds(s1, tb, lb0);
    }
    // b acquires: parked if it shares a hash with a
    let ok_b = latches.acquire(&mut lb, cid_b, Tracked(&mut tb));
    let ghost s2 = *latches;
    let ghost lb1 = lb;
    // a runs to its effect
    proof { lemma_commit_gate(cfg, i, h0, a, v0); }
    let snap_a = e.snapshot();
    let ghost sa = snap_a;
    let ra = <Commit as WriteCommand<E::Snap, L>>::process_write(a, snap_a, ca);
    let ghost rag = ra;
    let wa = match ra { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sA, oA) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, ak, ag.lock_ts, ag.commit_ts, states, outs) && wa.to_be_write.modifies@ == states.last().modifies@;
    let ghost na = ak.len() as int;
    let ghost log1 = commit_log(cfg, h0, ak, ag.lock_ts.0 as int, ag.commit_ts.0 as int, oA, na);
    let ghost sch1 = commit_sched(sch0, oA, na);
    proof {
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, h0, env0, oth, sch0, ag.lock_ts.0 as int, ag.commit_ts.0 as int); // [T3b-4 step 2b] the evidence's decision, if any
        lemma_commit_segments(cfg, i, h0, v0, ak, ag.lock_ts, ag.commit_ts, sA, oA, na);
        lemma_commit_log_extends(cfg, h0, ak, ag.lock_ts.0 as int, ag.commit_ts.0 as int, oA, na);
        lemma_commit_log_composed(cfg, si, h0, env0, oth, sch0, v0, ak, ag.lock_ts, ag.commit_ts, sA, oA, na);
        assert(sA.last() == sA[na]);
    }
    let WriteResult { to_be_write: batch_a, .. } = wa;
    let receipt_a = e.write(batch_a, Ghost(log1), Ghost(sch1));
    let ghost v1 = e.view();
    e.applied(receipt_a);
    // a releases its latches: if b was parked, b is at the front of its pending hash now and in the wake-up list
    proof {
        assert forall|j: int| 0 <= j < la.owned_count implies s2.owner(#[trigger] la.hashes()[j]) == Some(cid_a) by {
            assert(s1.owner(la.hashes()[j]) == Some(cid_a));
        }
        // [T2] a holds the tokens of its hashes
        assert forall|j: int| 0 <= j < la.owned_count implies s2.collected(#[trigger] la.hashes()[j]) by {
            assert(la.owned()[j] == la.hashes()[j]);
            assert(hash_set(la.owned()).contains(la.hashes()[j]));
            assert(s1.collected(la.hashes()[j]));
        }
    }
    let wakeup = latches.release(&la, cid_a, None, Tracked(ta));
    let ghost s3 = *latches;
    let ghost keep = Latches::keep_view(Option::<(u64, &LatchLock)>::None);
    proof {
        assert(keep is None);
        assert(Latches::processed_ok(s2, s3, la, keep, cid_a, la.owned_count as int));
        assert(Latches::untouched_ok(s2, s3, la, la.owned_count as int));
        assert(Latches::wakeup_ok(s3, la, keep, wakeup@, la.owned_count as int));
        assert(la.hashes().take(la.owned_count as int) == la.owned());
        // a hash of b's: free at the start; if it became a's, it is one of a's owned hashes
        assert forall|j: int| 0 <= j < lb.hashes().len() && s1.owner(#[trigger] lb.hashes()[j]) is Some implies
            la.owned().contains(lb.hashes()[j]) && s1.owner(lb.hashes()[j]) == Some(cid_a) by {
            let h = lb.hashes()[j];
            assert(s0.owner(h) is None);
            assert(Latches::pushed_upto(la0, la.owned_count as int, s0, cid_a, h));
            let ja = choose|ja: int| la0.owned_count <= ja < la.owned_count && ja < la0.hashes().len() && #[trigger] la0.hashes()[ja] == h && s0.owner(h) != Some(cid_a);
            assert(la.owned()[ja] == h);
        }
        if !ok_b {
            let hp = lb.hashes()[lb.owned_count as int];
            assert(s2.lock_waiting(lb, cid_b));
            assert(s2.queued(hp, cid_b) && s2.owner(hp) != Some(cid_b));
            assert(Latches::pushed_upto(lb0, lb.owned_count + 1, s1, cid_b, hp));
            assert(s1.owner(hp) is Some);
            assert(la.owned().contains(hp));
            let jj = choose|jj: int| 0 <= jj < la.owned().len() && la.owned()[jj] == hp;
            assert(la.hashes()[jj] == hp);
            assert(Latches::released(s2, s3, keep, cid_a, hp));
            assert(s3.queued(hp, cid_b));
            assert(s3.owner(hp) is Some);
            let c = s3.owner(hp).unwrap();
            assert(s3.queued(hp, c));
            assert(s2.queued(hp, c) && c != cid_a);
            lemma_free_unqueued(s0, hp);
            assert(c == cid_b);
            assert(s3.owner(hp) == Some(cid_b));
        }
        // b is ready to (re-)acquire: its owned hashes are still its own, the rest not queued for it
        assert forall|j: int| 0 <= j < lb.owned_count implies s3.owner(#[trigger] lb.hashes()[j]) == Some(cid_b) by {
            let h = lb.hashes()[j];
            assert(s2.owner(h) == Some(cid_b));
            if la.owned().contains(h) { assert(s2.owner(h) == Some(cid_a)); }
        }
        assert forall|j: int| lb.owned_count < j < lb.hashes().len() implies !s3.queued(#[trigger] lb.hashes()[j], cid_b) by {
            let h = lb.hashes()[j];
            assert(!s2.queued(h, cid_b));
            if la.owned().contains(h) {
                let jj = choose|jj: int| 0 <= jj < la.owned().len() && la.owned()[jj] == h;
                assert(la.hashes()[jj] == h);
                assert(Latches::released(s2, s3, keep, cid_a, h));
            }
        }
        // [T2] b still holds the tokens of its owned hashes (a released none of them: they are b's, not a's), and the
        // pending hash's token is back in its slot (it was a's)
        assert forall|j: int| 0 <= j < lb.owned_count implies s3.collected(#[trigger] lb.hashes()[j]) by {
            let h = lb.hashes()[j];
            assert(lb.owned()[j] == h);
            assert(hash_set(lb.owned()).contains(h));
            assert(s2.collected(h));
            assert(s2.owner(h) == Some(cid_b));
            if la.owned().contains(h) { assert(s2.owner(h) == Some(cid_a)); }
        }
        if !ok_b {
            let hp = lb.hashes()[lb.owned_count as int];
            assert(la.owned().contains(hp));
            assert(!s3.collected(hp));
        }
        assert(s3.lock_ready(lb, cid_b));
        assert(s3.holds(tb, lb));
        // and every hash of b's is free or b's own now
        assert forall|j: int| 0 <= j < lb.hashes().len() implies s3.owner(#[trigger] lb.hashes()[j]) is None || s3.owner(lb.hashes()[j]) == Some(cid_b) by {
            let h = lb.hashes()[j];
            if la.owned().contains(h) {
                let jj = choose|jj: int| 0 <= jj < la.owned().len() && la.owned()[jj] == h;
                assert(la.hashes()[jj] == h);
                assert(Latches::released(s2, s3, keep, cid_a, h));
                if s3.owner(h) is Some {
                    let c = s3.owner(h).unwrap();
                    assert(s3.queued(h, c));
                    assert(s2.queued(h, c) && c != cid_a);
                    lemma_free_unqueued(s0, h);
                    assert(c == cid_b);
                }
            } else {
                assert(s3.owner(h) == s2.owner(h));
                assert(s1.owner(h) is None);
            }
        }
    }
    let ghost lb2 = lb;
    let ok_b2 = latches.acquire(&mut lb, cid_b, Tracked(&mut tb));
    let ghost s4 = *latches;
    proof {
        if !ok_b2 {
            let hp = lb.hashes()[lb.owned_count as int];
            assert(s4.owner(hp) != Some(cid_b));
            assert(Latches::pushed_upto(lb2, lb.owned_count + 1, s3, cid_b, hp));
            assert(s3.owner(hp) is Some);
            assert(s3.owner(hp) == Some(cid_b));
        }
        assert(lb.owned_count == lb.hashes().len());
        assert(s4.lock_ok(lb, cid_b));
    }
    // b runs to its effect, at the store as a left it
    let ghost log1b = e.log();
    proof {
        assert forall|j: int| 0 <= j < bk.len() implies fresh_at(replay(log1b), kid((#[trigger] bk[j]).0@), bg.commit_ts.0 as int) by {
            assert(fresh_at(replay(h0), kid(bk[j].0@), bg.commit_ts.0 as int));
        }
        assert(commit_ready(cfg, i, log1b, bg));
        lemma_commit_gate(cfg, i, log1b, bg, v1);
    }
    let snap_b = e.snapshot();
    let ghost sb = snap_b;
    let rb = <Commit as WriteCommand<E::Snap, L>>::process_write(b, snap_b, cb);
    let ghost rbg = rb;
    let wb = match rb { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v1, bk, bg.lock_ts, bg.commit_ts, states, outs) && wb.to_be_write.modifies@ == states.last().modifies@;
    let ghost nb = bk.len() as int;
    let ghost log2 = commit_log(cfg, log1b, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
    let ghost sch1b = e.sched();
    let ghost sch2 = commit_sched(sch1b, oB, nb);
    proof {
        assert(replay(log1b).commit_auth == replay(h0).commit_auth);
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, log1b, env0, oth, sch1b, bg.lock_ts.0 as int, bg.commit_ts.0 as int); // [T3b-4 step 2b]
        lemma_commit_segments(cfg, i, log1b, v1, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_commit_log_extends(cfg, log1b, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
        lemma_commit_log_composed(cfg, si, log1b, env0, oth, sch1b, v1, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_extends_trans(h0, log1b, log2);
        assert(sB.last() == sB[nb]);
    }
    let WriteResult { to_be_write: batch_b, .. } = wb;
    let receipt_b = e.write(batch_b, Ghost(log2), Ghost(sch2));
    e.applied(receipt_b);
    let _ = latches.release(&lb, cid_b, None, Tracked(tb));
    Ok(())
}


/// [T3b-3] A check of secondary locks runs on the store: its gate from the Couple (the slot at the start timestamp free
/// on each key), its chain folded into the history as each fenced key's segments.
pub fn drive_csl<E: Engine, L: LockManager>(e: &mut E, c: CheckSecondaryLocks, ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        csl_ready(old(e).cfg(), old(e).id(), old(e).log(), c), begun(old(e).env(), c.start_ts.0 as int),
        // [T3b-5 step 3c-ii] room for the marks of the keys' async locks
        crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_keys_cost(c.keys@) + crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_marks_cost(c.keys@, old(e).view()) <= usize::MAX,
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost cg = c;
    let ghost ks = c.keys@;
    let ghost ts = c.start_ts;
    proof {
        // [T4c] the store fact at each key (the Couple and `store_facts`)
        assert forall|j: int| 0 <= j < ks.len() implies
            crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_pess_clean(v0, #[trigger] ks[j].0@, ts) by {
            crate::ports::tikv::surface::abort::lemma_csl_pess_clean_of(cfg, si, v0, replay(h0), ks[j].0@, ts);
        }
        assert(csl_gate(ks, ts, v0));
    }
    let snap = e.snapshot();
    let rc = <CheckSecondaryLocks as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let ghost rcg = rc;
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sR, tR, done) = choose|states: Seq<MvccTxn>, sts: Seq<SecondaryLockStatus>, done: int|
        #[trigger] csl_chain(v0, ks, ts, states, sts, done)
        && wr.to_be_write.modifies@ == states.last().modifies@
        && csl_status_ok(wr.pr->SecondaryLocksStatus_status, sts, done);
    let ghost log1 = csl_log(cfg, h0, v0, ks, ts, sR, done);
    let ghost sch1 = csl_sched(sch0, v0, ks, ts, sR, done);
    proof {
        lemma_csl_chain_segments(cfg, si, h0, v0, ks, ts, sR, tR, done, done);
        lemma_csl_chain_composed(cfg, si, h0, env0, oth, sch0, v0, ks, ts, sR, tR, done, done);
        assert(sR.last() == sR[done]);
        assert(view_after(v0, wr.to_be_write.modifies@) == rb_run_view(v0, sR, done));
    }
    let WriteResult { to_be_write: batch, .. } = wr;
    let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    Ok(())
}

/// [T1c] A cleanup runs on the store: its gate from the Couple (the store's facts in view terms), its outcome folded
/// into the history as the rollback's segment and, if the batch collapsed an earlier rollback, the collapse's.
pub fn drive_cleanup<E: Engine, L: LockManager>(e: &mut E, c: Cleanup, ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        cleanup_ready(old(e).cfg(), old(e).id(), old(e).log(), c), abort_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), c),
        crate::ports::tikv::surface::views::classic_lock(old(e).view(), c.key.0@), // [T3b-2] a classic lock (until T3b-4)
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost cg = c;
    let ghost kb = c.key.0@;
    let ghost ts = c.start_ts;
    proof {
        // the gate: the store's facts, in the view's terms
        lemma_lock_consistent_of(cfg, si, v0, replay(h0), kb);
        assert(cleanup_gate(cg.key, cg.start_ts, v0));
    }
    let snap = e.snapshot();
    let rc = <Cleanup as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let ghost rcg = rc;
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (o, n, rel) = choose|old: MvccTxn, new: MvccTxn, rel: Option<ReleasedLock>|
        #[trigger] cleanup_outcome(v0, kb, ts, true, old, new, rel)
        && old.modifies@.len() == 0 && old.start_ts == ts && wr.to_be_write.modifies@ == new.modifies@;
    let ghost st = cu_stages(v0, kb, ts, true, o, n);
    let ghost log1 = cleanup_log(cfg, h0, v0, kb, ts, true, o, n, st);
    let ghost sch1 = cleanup_sched(sch0, crate::ports::tikv::surface::abort::cu_segs(v0, kb, ts, true, o, n)); // [T3b-5 step 3c (C)] segments
    proof {
        lemma_cleanup_segments(cfg, si, h0, v0, kb, ts, true, o, n, rel, st);
        lemma_cleanup_batch_view(v0, kb, ts, true, o, n, rel);
        lemma_cleanup_log_composed(cfg, si, h0, env0, oth, sch0, v0, kb, ts, true, o, n, rel, st);
        assert(view_after(v0, wr.to_be_write.modifies@) == view_after(v0, n.modifies@));
    }
    let WriteResult { to_be_write: batch, .. } = wr;
    let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    Ok(())
}


/// [T1c] A check of a transaction's status runs on the store: its gate from the Couple, its outcome folded into the
/// history as the TTL rollback's segment(s), the push's segment, or none.
pub fn drive_check<E: Engine, L: LockManager>(e: &mut E, c: CheckTxnStatus, ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        check_ready(old(e).cfg(), old(e).id(), old(e).log(), old(e).view(), old(e).env(), c),
        c.force_sync_commit ==> crate::ports::tikv::surface::views::classic_lock(old(e).view(), c.primary_key.0@), // the fallback's premise
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost cg = c;
    let ghost kb = c.primary_key.0@;
    let ghost ts = c.lock_ts;
    proof {
        lemma_lock_consistent_of(cfg, si, v0, replay(h0), kb);
        crate::ports::tikv::surface::abort::lemma_pess_primary_named(cfg, si, v0, replay(h0), kb, ts); // [T4c]
        assert(check_gate(cg.primary_key, cg.lock_ts, cg.resolving_pessimistic_lock, cg.force_sync_commit, v0));
    }
    let snap = e.snapshot();
    let rc = <CheckTxnStatus as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let ghost rcg = rc;
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (o, n, st, rel) = choose|old: MvccTxn, new: MvccTxn, status: TxnStatus, rel: Option<ReleasedLock>|
        #[trigger] check_outcome(v0, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, cg.resolving_pessimistic_lock, old, new, (status, rel))
        && old.modifies@.len() == 0 && old.start_ts == ts && wr.to_be_write.modifies@ == new.modifies@
        && wr.pr == (ProcessResult::TxnStatus { txn_status: status })
        && wr.known_txn_status@ == crate::ports::tikv::storage::txn::commands::check_txn_status::check_known(ts, status);
    let ghost r0 = (st, rel);
    let ghost stg = ck_stages(v0, kb, ts, cg.caller_start_ts, o, n, r0);
    let ghost log1 = ck_log(cfg, h0, v0, kb, ts, cg.caller_start_ts, o, n, r0, stg);
    let ghost sch1 = cleanup_sched(sch0, stg);
    proof {
        lemma_env_cert(cfg, si, h0, env0, oth, sch0);
        lemma_check_segments(cfg, si, h0, v0, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, cg.resolving_pessimistic_lock, o, n, r0, stg);
        lemma_check_batch_view(v0, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, cg.resolving_pessimistic_lock, o, n, r0);
        lemma_check_log_composed(cfg, si, h0, env0, oth, sch0, v0, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, cg.resolving_pessimistic_lock, o, n, r0, stg);
        assert(view_after(v0, wr.to_be_write.modifies@) == view_after(v0, n.modifies@));
    }
    let WriteResult { to_be_write: batch, .. } = wr;
    let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    Ok(())
}


/// [T1c] A rollback runs on the store: its gate from the Couple (the store's facts for each key), its chain folded
/// into the history key by key (each key's rollback and, if the batch collapsed an earlier rollback, the collapse).
pub fn drive_rollback<E: Engine, L: LockManager>(e: &mut E, c: Rollback, ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        rollback_ready(old(e).cfg(), old(e).id(), old(e).log(), c),
        forall|j: int| 0 <= j < c.keys@.len() ==> crate::ports::tikv::surface::views::classic_lock(old(e).view(), (#[trigger] c.keys@[j]).0@), // [T3b-2] classic locks (until T3b-4)
        abort_evidence_keys(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), c.keys@, c.start_ts.0 as int),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost cg = c;
    let ghost ks = c.keys@;
    let ghost ts = c.start_ts;
    proof {
        // the gate: the store's facts for each key, in the view's terms
        assert forall|j: int| 0 <= j < ks.len() implies lock_consistent(v0, #[trigger] ks[j].0@) by {
            lemma_lock_consistent_of(cfg, si, v0, replay(h0), ks[j].0@);
        }
        assert(rollback_gate(ks, ts, v0));
    }
    let snap = e.snapshot();
    let rc = <Rollback as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let ghost rcg = rc;
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sR, oR) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] rollback_chain(v0, ks, ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
    let ghost nk = ks.len() as int;
    let ghost log1 = rollback_log(cfg, h0, v0, ks, ts, sR, nk);
    let ghost sch1 = rollback_sched(sch0, v0, ks, ts, sR, nk);
    proof {
        // [T3b-4 step 2b-3] the chains' premises in the resolver's form
        crate::ports::tikv::surface::compose_bridge::lemma_run_wf(cfg, si, h0, env0, oth, sch0);
        crate::ports::tikv::surface::compose_bridge::lemma_resolver_evidence_of_client(cfg, si, h0, env0, oth, v0, ks, ts.0 as int);
        crate::ports::tikv::surface::compose_bridge::lemma_rollback_keys_premises(cfg, si, h0, env0, oth, sch0, v0, ks, ts.0 as int);
        lemma_rollback_chain_segments(cfg, si, h0, v0, ks, ts, sR, oR, nk);
        lemma_rollback_chain_view(v0, ks, ts, sR, oR);
        lemma_rollback_chain_composed(cfg, si, h0, env0, oth, sch0, v0, ks, ts, sR, oR, nk);
        assert(view_after(v0, wr.to_be_write.modifies@) == rb_run_view(v0, sR, nk));
    }
    let WriteResult { to_be_write: batch, .. } = wr;
    let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    Ok(())
}


/// [T4c-H3f] An acquire runs on the store: its gate from the view and the request; a lock met leaves the batch empty;
/// otherwise its chain is folded into the history key by key (an `AcquirePessimistic` per lock written).
pub fn drive_acquire<E: Engine, L: LockManager>(e: &mut E, c: crate::ports::tikv::storage::txn::commands::AcquirePessimisticLock, ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        acq_ready(old(e).cfg(), old(e).id(), old(e).log(), c),
        begun(old(e).env(), c.start_ts.0 as int),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost ks = c.keys@;
    let ghost ts = c.start_ts;
    let ghost pr = c.primary@;
    let ghost ttl = c.lock_ttl;
    let ghost fut = c.for_update_ts;
    let ghost mts = c.min_commit_ts;
    let ghost allow = c.allow_lock_with_conflict;
    proof { assert(crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_gate(ks, ts, fut, v0)); }
    let snap = e.snapshot();
    let rc = <crate::ports::tikv::storage::txn::commands::AcquirePessimisticLock as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost empty = wr.to_be_write.modifies@.len() == 0;
    let ghost (sA, oA) = choose|states: Seq<Seq<crate::ports::tikv::storage::kv::Modify>>,
        outs: Seq<crate::ports::tikv::storage::mvcc::Result<(crate::ports::tikv::storage::PessimisticLockKeyResult, crate::ports::tikv::txn_types::OldValue)>>|
        !empty ==> #[trigger] crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_chain(v0, ks, ts, pr, ttl, fut, mts, allow, states, outs) && wr.to_be_write.modifies@ == states.last();
    let ghost nk = ks.len() as int;
    let ghost log1 = if empty { h0 } else { crate::ports::tikv::surface::segments::acq_log(cfg, h0, ks, ts.0 as int, sA, nk) };
    let ghost sch1 = if empty { sch0 } else { crate::ports::tikv::surface::segments::acq_sched(sch0, sA, nk) };
    proof {
        if empty {
            lemma_extends_refl(h0);
            assert(wr.to_be_write.modifies@ =~= Seq::<crate::ports::tikv::storage::kv::Modify>::empty());
            assert(view_after(v0, wr.to_be_write.modifies@) == v0);
        } else {
            crate::ports::tikv::surface::segments::lemma_acq_segments(cfg, si, h0, v0, ks, ts, pr, ttl, fut, mts, allow, sA, oA, nk);
            crate::ports::tikv::surface::compose_bridge::lemma_acq_log_composed(cfg, si, h0, env0, oth, sch0, v0, ks, ts, pr, ttl, fut, mts, allow, sA, oA, nk);
            assert(sA.last() == sA[nk]);
        }
    }
    let WriteResult { to_be_write: batch, .. } = wr;
    let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    Ok(())
}

/// [T4c-H3h] The client asks the TSO for `t`'s commit timestamp once its prewrites took effect (every key of `t` locked by
/// `t`, none an async lock; a pessimistic transaction's conversion claim, `pess_issue_ok`): `IssueCommit{t, ts}` on the
/// environment's log, by the transaction's kind. The run continues with `t` ticketed at `ts`.
pub fn drive_issue_commit<E: Engine>(e: &mut E, Ghost(t): Ghost<int>, Ghost(ts): Ghost<int>)
    requires
        run_ok(old(e)), old(e).cfg().c.dom().contains(t),
        ts > replay(old(e).env()).clock, begun(old(e).env(), t), ts >= replay(old(e).env()).initial_floor[t],
        !replay(old(e).env()).tickets.dom().contains(t), !replay(old(e).env()).cancelled.contains(t),
        // [MS-1b] the client's claims at the stores, by home
        crate::ports::tikv::surface::compose_bridge::issue_premises(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), t, ts),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.log() == old(e).log(), e.view() == old(e).view(),
        ticketed(e.env(), t, ts), begun(e.env(), t),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    e.issue_commit(Ghost(t), Ghost(ts));
    proof {
        lemma_env_issue_commit(cfg, si, h0, env0, oth, sch0, t, ts);
        assert(run_ok(e));
    }
}

/// [MS-3] Another store's step, relayed: the run stays composed (`lemma_other_segment`); this store's history and view
/// are untouched.
pub fn drive_other_step<E: Engine>(e: &mut E, Ghost(j): Ghost<int>, Ghost(label): Ghost<crate::protocol::TiKV::ghost_log::TLabel>)
    requires
        run_ok(old(e)),
        crate::ports::tikv::surface::compose_bridge::other_step_ok(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), old(e).sched(), j, label),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.id() == old(e).id(), e.log() == old(e).log(), e.view() == old(e).view(), e.env() == old(e).env(),
        e.others() == crate::ports::tikv::surface::compose_bridge::others_after(old(e).cfg(), old(e).id(), old(e).others(), j, label),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    e.other_step(Ghost(j), Ghost(label));
    proof { crate::ports::tikv::surface::compose_bridge::lemma_other_segment(cfg, si, h0, env0, oth, sch0, j, label); }
}

/// [T4c-H3g] A pessimistic transaction's two-phase prewrite runs on the store: its gate and the fold's premises of the
/// prewriter it becomes (`matches_p`); a key locked by another transaction leaves the batch empty; otherwise its chain is
/// folded into the history mutation by mutation (the conversion's or the amend's segments).
pub fn drive_prewrite_pess<E: Engine, L: LockManager>(e: &mut E, c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic,
    ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        crate::ports::tikv::storage::txn::commands::prewrite::constraints_in_range(c), // [PL-5] (was: no constraint)
        c.secondary_keys is None, // [T4d-2] two-phase until T4d-4
        !c.try_one_pc, // [T4d-5b] (`drive_prewrite_pess_1pc` runs a one-phase request, T4d-5e)
        forall|pw: crate::ports::tikv::storage::txn::commands::prewrite::Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>| #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::matches_p(c, pw) ==>
            crate::ports::tikv::storage::txn::commands::prewrite::prewriter_gate(pw, old(e).view(), ctx.facts())
            && crate::ports::tikv::surface::segments::pp_premises(old(e).cfg(), old(e).id(), muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(pw.mutations@), c.start_ts, c.primary@,
                c.lock_ttl, c.min_commit_ts, c.for_update_ts),
        begun(old(e).env(), c.start_ts.0 as int),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost cg = c;
    let ghost t = c.start_ts.0 as int;
    let snap = e.snapshot();
    let rc = <crate::ports::tikv::storage::txn::commands::PrewritePessimistic as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let ghost rcg = rc;
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost pw = choose|pw: crate::ports::tikv::storage::txn::commands::prewrite::Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>| #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::matches_p(cg, pw) && crate::ports::tikv::storage::txn::commands::prewrite::prewriter_cert(pw, v0, rcg);
    let ghost empty = wr.to_be_write.modifies@.len() == 0;
    let ghost (ms, sP, oP) = choose|ms: Seq<crate::ports::tikv::storage::txn::commands::prewrite::PessimisticMutation>, states: Seq<Seq<crate::ports::tikv::storage::kv::Modify>>,
        outs: Seq<crate::ports::tikv::storage::mvcc::Result<(TimeStamp, crate::ports::tikv::txn_types::OldValue)>>|
        !empty ==> #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_pess(v0, muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size,
            pw.min_commit_ts, pw.ctx.txn_source, pw.kind.pess_fut(), states, outs)
            && ms.to_multiset() == pw.mutations@.to_multiset()
            && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
            && wr.to_be_write.modifies@ == states.last();
    let ghost mts = muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms);
    let ghost np = ms.len() as int;
    let ghost log1 = if empty { h0 } else { crate::ports::tikv::surface::segments::pp_log(cfg, h0, v0, mts, t, sP, np) };
    let ghost sch1 = if empty { sch0 } else { crate::ports::tikv::surface::segments::pp_sched(sch0, cfg, v0, mts, sP, np) };
    proof {
        if empty {
            lemma_extends_refl(h0);
            assert(wr.to_be_write.modifies@ =~= Seq::<crate::ports::tikv::storage::kv::Modify>::empty());
            assert(view_after(v0, wr.to_be_write.modifies@) == v0);
        } else {
            // the pessimistic chain (the prewriter is a pessimistic two-phase one: no other disjunct applies)
            assert(crate::ports::tikv::storage::txn::commands::prewrite::prewriter_gate(pw, v0, ctx.facts()));
            assert(pw.secondary_keys == cg.secondary_keys); // [T4d-2] the two-phase request (`matches_p`)
            assert(!pw.kind.optimistic() && !pw.try_one_pc && pw.secondary_keys is None);
            let perm = choose|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm);
            crate::ports::tikv::surface::segments::lemma_pp_premises_perm(cfg, si, pw.mutations@, ms, perm, cg.start_ts, cg.primary@, cg.lock_ttl, cg.min_commit_ts, cg.for_update_ts);
            assert(pw.kind.pess_fut() == cg.for_update_ts);
            crate::ports::tikv::surface::segments::lemma_pp_segments(cfg, si, h0, v0, mts, cg.start_ts, cg.primary@, cg.lock_ttl, cg.txn_size, cg.min_commit_ts, pw.ctx.txn_source,
                cg.for_update_ts, sP, oP, np);
            crate::ports::tikv::surface::compose_bridge::lemma_pp_log_composed(cfg, si, h0, env0, oth, sch0, v0, mts, cg.start_ts, cg.primary@, cg.lock_ttl,
                cg.txn_size, cg.min_commit_ts, pw.ctx.txn_source, cg.for_update_ts, sP, oP, np);
            assert(sP.last() == sP[np]);
        }
    }
    let WriteResult { to_be_write: batch, .. } = wr;
    let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    Ok(())
}

/// [T4d-4] A pessimistic transaction's async-commit prewrite runs on the store (`drive_prewrite_async`'s run for a pessimistic
/// request): its chain folded into the history (`lemma_pa_segments`) and composed (`lemma_pa_log_composed`); a fallback (the
/// reply's minimum zero) ends the run before the write. Beyond the two-phase driver's premises: the transaction is not a
/// one-phase one ([fix T-4] no client contract P-3: the step's minimum is above the converted lock's `for_update_ts`, whose
/// bound below the maximum the gate carries, `own_futs_ok`). The manager's facts come through the key guards: the reads below each async
/// minimum (`Engine::fenced`), no protected rollback at or above it (`Engine::rb_fenced`).
pub fn drive_prewrite_pess_async<E: Engine, L: LockManager>(e: &mut E, c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic, ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        crate::ports::tikv::storage::txn::commands::prewrite::constraints_in_range(c), // [PL-5] (was: no constraint)
        c.secondary_keys is Some,
        forall|pw: crate::ports::tikv::storage::txn::commands::prewrite::Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>| #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::matches_p(c, pw) ==>
            prewriter_gate(pw, old(e).view(), ctx.facts())
            && crate::ports::tikv::surface::segments::pp_premises(old(e).cfg(), old(e).id(), muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(pw.mutations@), c.start_ts, c.primary@,
                c.lock_ttl, c.min_commit_ts, c.for_update_ts),
        begun(old(e).env(), c.start_ts.0 as int),
        !old(e).cfg().one_pc.contains(c.start_ts.0 as int),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost cg = c;
    let ghost t = c.start_ts.0 as int;
    proof { lemma_extends_refl(h0); }
    let snap = e.snapshot();
    let rc = <crate::ports::tikv::storage::txn::commands::PrewritePessimistic as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let ghost rcg = rc;
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    if wr.to_be_write.modifies.len() == 0 {
        e.complete(Ghost(h0), Ghost(sch0));
        return Ok(());
    }
    let ghost pw = choose|pw: crate::ports::tikv::storage::txn::commands::prewrite::Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>| #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::matches_p(cg, pw) && prewriter_cert(pw, v0, rcg);
    proof {
        assert(prewriter_gate(pw, v0, ctx.facts()));
        assert(pw.secondary_keys == cg.secondary_keys);
        assert(!pw.kind.optimistic() && !pw.try_one_pc && pw.secondary_keys is Some);
        assert(wr.to_be_write.modifies@.len() > 0);
        assert(exists|ms: Seq<crate::ports::tikv::storage::txn::commands::prewrite::PessimisticMutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
            #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_pess_async(v0, muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size,
                pw.min_commit_ts, pw.ctx.txn_source, pw.kind.pess_fut(), pw.secondary_keys, fb, states, outs)
            && ms.to_multiset() == pw.mutations@.to_multiset()
            && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
            && wr.to_be_write.modifies@ == states.last()
            && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
            && guards_of(wr.lock_guards@, muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms), states, outs, fb));
    }
    let ghost (ms, sP, oP, fb) = choose|ms: Seq<crate::ports::tikv::storage::txn::commands::prewrite::PessimisticMutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_pess_async(v0, muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size,
            pw.min_commit_ts, pw.ctx.txn_source, pw.kind.pess_fut(), pw.secondary_keys, fb, states, outs)
        && ms.to_multiset() == pw.mutations@.to_multiset()
        && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
        && wr.to_be_write.modifies@ == states.last()
        && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
        && guards_of(wr.lock_guards@, muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms), states, outs, fb);
    // the reply: a fallback (the minimum zero) ends the run here
    let fell_back = match &wr.pr { ProcessResult::PrewriteResult { result } => result.min_commit_ts.is_zero(), _ => true };
    if fell_back {
        e.complete(Ghost(h0), Ghost(sch0));
        return Ok(());
    }
    let ghost mts = muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms);
    let ghost np = ms.len() as int;
    let ghost fut = cg.for_update_ts;
    let ghost sk = pw.secondary_keys;
    let ghost log1 = crate::ports::tikv::surface::pess_async::pa_log(cfg, h0, v0, mts, cg.start_ts, cg.primary@, sk, fb, sP, oP, np);
    let ghost sch1 = crate::ports::tikv::surface::pess_async::pa_sched(sch0, cfg, v0, mts, cg.start_ts, cg.primary@, sk, fb, sP, oP, np);
    proof {
        assert(fb >= ms.len()); // no fallback: the reply's minimum is the maximum of the minima
        assert(pw.kind.pess_fut() == cg.for_update_ts && pw.start_ts == cg.start_ts && pw.primary == cg.primary);
        let perm = choose|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm);
        crate::ports::tikv::surface::segments::lemma_pp_premises_perm(cfg, si, pw.mutations@, ms, perm, cg.start_ts, cg.primary@, cg.lock_ttl, cg.min_commit_ts, cg.for_update_ts);
        // the manager's facts through the key guards (`guards_of`): no protected rollback at or above an async minimum
        // (`rb_fenced`); the reads at a data key below it (`fenced`)
        assert forall|j2: int| 0 <= j2 < mts.len() && #[trigger] crate::ports::tikv::surface::pess_async::pa_writes(v0, mts, cg.start_ts, cg.primary@, sk, fb, oP, j2) implies
            crate::ports::tikv::surface::couple::no_protected_rb_from(v0, mts[j2].spec_key().0@, oP[j2].unwrap().0.0 as int) by {
            crate::ports::tikv::surface::pess_async::lemma_pa_written_lock(v0, mts, cg.start_ts, cg.primary@, cg.lock_ttl, cg.txn_size, cg.min_commit_ts, pw.ctx.txn_source, fut, sk, fb, sP, oP, j2);
            let kb = mts[j2].spec_key().0@;
            let g = choose|g: int| 0 <= g < wr.lock_guards@.len() && (#[trigger] wr.lock_guards@[g]).key@ == kb
                && wr.lock_guards@[g].published@ == lock_of(sP[j2 + 1].last()->Put_2@);
            let ghost gg = wr.lock_guards@[g];
            e.rb_fenced(&gg);
        }
        assert forall|j2: int, r: Read| 0 <= j2 < mts.len() && crate::ports::tikv::surface::pess_async::pa_writes(v0, mts, cg.start_ts, cg.primary@, sk, fb, oP, j2)
            && cfg.c[t].data_keys.contains(kid(mts[j2].spec_key().0@))
            && #[trigger] replay(h0).reads.contains(r) && r.key == kid((#[trigger] mts[j2]).spec_key().0@) implies oP[j2].unwrap().0.0 as int > r.ts by {
            crate::ports::tikv::surface::pess_async::lemma_pa_written_lock(v0, mts, cg.start_ts, cg.primary@, cg.lock_ttl, cg.txn_size, cg.min_commit_ts, pw.ctx.txn_source, fut, sk, fb, sP, oP, j2);
            let kb = mts[j2].spec_key().0@;
            let g = choose|g: int| 0 <= g < wr.lock_guards@.len() && (#[trigger] wr.lock_guards@[g]).key@ == kb
                && wr.lock_guards@[g].published@ == lock_of(sP[j2 + 1].last()->Put_2@);
            let l = lock_of(sP[j2 + 1].last()->Put_2@).unwrap();
            assert(crate::ports::tikv::surface::segments::is_data_mutation(mts[j2]));
            assert(is_data_lock(l));
            let ghost gg = wr.lock_guards@[g];
            e.fenced(&gg);
            assert(lock_min(l) == oP[j2].unwrap().0.0 as int);
        }
        crate::ports::tikv::surface::pess_async::lemma_pa_segments(cfg, si, h0, v0, mts, cg.start_ts, cg.primary@, cg.lock_ttl, cg.txn_size, cg.min_commit_ts, pw.ctx.txn_source, fut, sk, fb, sP, oP, np);
        crate::ports::tikv::surface::pess_async::lemma_pa_log_composed(cfg, si, h0, env0, oth, sch0, v0, mts, cg.start_ts, cg.primary@, cg.lock_ttl, cg.txn_size, cg.min_commit_ts,
            pw.ctx.txn_source, fut, sk, fb, sP, oP, np);
        assert(sP.last() == sP[np]);
        assert(async_view(v0, mts, fb, sP, np) == view_after(v0, sP[np]));
    }
    let WriteResult { to_be_write: batch, .. } = wr;
    let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    proof { assert(run_ok(e)); }
    Ok(())
}

/// [T4c-H3f] A pessimistic rollback runs on the store: its gate from the view, its chain folded into the history key by key
/// (a `PessimisticRollback` per lock it removed).
pub fn drive_pess_rollback<E: Engine, L: LockManager>(e: &mut E, c: crate::ports::tikv::storage::txn::commands::PessimisticRollback,
    ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        pr_ready(old(e).cfg(), old(e).id(), c),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost ks = c.keys@;
    let ghost ts = c.start_ts;
    let ghost fut = c.for_update_ts;
    proof { assert(crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_gate(ks, v0)); }
    let snap = e.snapshot();
    let rc = <crate::ports::tikv::storage::txn::commands::PessimisticRollback as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost sR = choose|states: Seq<MvccTxn>|
        #[trigger] crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_chain(v0, ks, ts, fut, states)
        && wr.to_be_write.modifies@ == states.last().modifies@;
    let ghost nk = ks.len() as int;
    let ghost log1 = crate::ports::tikv::surface::segments::pr_log(cfg, h0, v0, ks, ts, fut, nk);
    let ghost sch1 = crate::ports::tikv::surface::segments::pr_sched(sch0, v0, ks, ts, fut, nk);
    proof {
        crate::ports::tikv::surface::segments::lemma_pr_segments(cfg, si, h0, v0, ks, ts, fut, sR, nk);
        crate::ports::tikv::surface::compose_bridge::lemma_pr_log_composed(cfg, si, h0, env0, oth, sch0, v0, ks, ts, fut, sR, nk);
        assert(sR.last() == sR[nk]);
    }
    let WriteResult { to_be_write: batch, .. } = wr;
    let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    Ok(())
}

/// [PL-8c] The peer's in-memory table lost (a step-down): each lost lock is its transaction's pessimistic rollback at the
/// key (`mem_table.rs`), and the run stays a behaviour of the spec.
pub fn drive_lose_mem_locks<E: Engine>(e: &mut E)
    requires run_ok(old(e)),
    ensures run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    proof { e.table_facts(); }
    let ghost keys = e.mem_seq();
    let ghost n = keys.len() as int;
    let ghost log1 = crate::ports::tikv::surface::mem_table::lose_log(cfg, h0, v0, keys, n);
    let ghost sch1 = crate::ports::tikv::surface::mem_table::lose_sched(sch0, n);
    proof {
        crate::ports::tikv::surface::mem_table::lemma_lose_segments(cfg, si, h0, v0, keys, n);
        crate::ports::tikv::surface::mem_table::lemma_lose_composed(cfg, si, h0, env0, oth, sch0, v0, keys, n);
        crate::ports::tikv::surface::mem_table::lemma_lose_view(v0, keys, n);
        assert(keys.take(n) =~= keys);
        assert(crate::ports::tikv::surface::mem_table::lose_view(v0, keys, n) == crate::ports::tikv::surface::mem_table::lost_view(v0, keys));
    }
    e.lose_mem_locks(Ghost(log1), Ghost(sch1));
}

/// [T1c] A lite resolve runs on the store: the keys committed (the commit chain, as `Commit`) or rolled back (the
/// rollback chain, as `Rollback`), by the status the resolver carries.
pub fn drive_resolve_lite<E: Engine, L: LockManager>(e: &mut E, c: ResolveLockLite, ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        lite_ready(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), c),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost cg = c;
    let ghost ks = c.resolve_keys@;
    let ghost ts = c.start_ts;
    let ghost cts = c.commit_ts;
    let committing = !c.commit_ts.is_zero();
    proof {
        if !committing {
            assert forall|j: int| 0 <= j < ks.len() implies lock_consistent(v0, #[trigger] ks[j].0@) by {
                lemma_lock_consistent_of(cfg, si, v0, replay(h0), ks[j].0@);
            }
            assert(crate::ports::tikv::storage::txn::commands::rollback::rollback_gate_resolver(ks, ts, v0)); // [T3b-4 step 2b-3]
        }
        assert(lite_gate(ks, ts, cts, v0));
    }
    let snap = e.snapshot();
    let rc = <ResolveLockLite as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let ghost rcg = rc;
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    if committing {
        let ghost (sC, oC) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
            #[trigger] commit_chain(v0, ks, ts, cts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
        let ghost nk = ks.len() as int;
        let ghost log1 = commit_log(cfg, h0, ks, ts.0 as int, cts.0 as int, oC, nk);
        let ghost sch1 = commit_sched(sch0, oC, nk);
        proof {
            crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, h0, env0, oth, sch0, ts.0 as int, cts.0 as int); // [T3b-4 step 2b] the evidence's decision, if any
            lemma_commit_segments(cfg, si, h0, v0, ks, ts, cts, sC, oC, nk);
            lemma_commit_log_extends(cfg, h0, ks, ts.0 as int, cts.0 as int, oC, nk);
            lemma_commit_log_composed(cfg, si, h0, env0, oth, sch0, v0, ks, ts, cts, sC, oC, nk);
            assert(sC.last() == sC[nk]);
        }
        let WriteResult { to_be_write: batch, .. } = wr;
        let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    } else {
        let ghost (sR, oR) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
            #[trigger] rollback_chain(v0, ks, ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
        let ghost nk = ks.len() as int;
        let ghost log1 = rollback_log(cfg, h0, v0, ks, ts, sR, nk);
        let ghost sch1 = rollback_sched(sch0, v0, ks, ts, sR, nk);
        proof {
            crate::ports::tikv::surface::compose_bridge::lemma_run_wf(cfg, si, h0, env0, oth, sch0);
            crate::ports::tikv::surface::compose_bridge::lemma_chain_premise_of_resolver(cfg, si, h0, env0, oth, ks, ts.0 as int); // [C-2]
            crate::ports::tikv::surface::compose_bridge::lemma_rollback_keys_premises(cfg, si, h0, env0, oth, sch0, v0, ks, ts.0 as int);
            lemma_rollback_chain_segments(cfg, si, h0, v0, ks, ts, sR, oR, nk);
            lemma_rollback_chain_view(v0, ks, ts, sR, oR);
            lemma_rollback_chain_composed(cfg, si, h0, env0, oth, sch0, v0, ks, ts, sR, oR, nk);
            assert(view_after(v0, wr.to_be_write.modifies@) == rb_run_view(v0, sR, nk));
        }
        let WriteResult { to_be_write: batch, .. } = wr;
        let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    }
    Ok(())
}


/// [T1c] A resolve runs on the store: its gate from the Couple (the store's facts for each lock's key), its chain
/// over the locks it resolved folded into the history lock by lock.
pub fn drive_resolve<E: Engine, L: LockManager>(e: &mut E, c: ResolveLock, ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        resolve_ready(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), c),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost cg = c;
    let ghost kl = c.key_locks@;
    let ghost st = c.txn_status@;
    proof {
        assert forall|j: int| 0 <= j < kl.len() && rl_cts(st, kl, j).0 == 0 implies
            lock_consistent(v0, #[trigger] rl_key(kl, j)) by {
            lemma_lock_consistent_of(cfg, si, v0, replay(h0), rl_key(kl, j));
        }
        // [T3b-2] the gate assembled lock by lock
        assert(crate::ports::tikv::surface::abort::rl_hosted(cfg, si, kl, st));
        crate::ports::tikv::storage::txn::commands::resolve_lock::lemma_resolve_gate_of(cfg, si, kl, st, v0);
        assert(resolve_gate(kl, st, v0));
    }
    let snap = e.snapshot();
    let rc = <ResolveLock as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let ghost rcg = rc;
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (done, sR, oR) = choose|done: int, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] resolve_chain(v0, kl, st, states, outs, done) && wr.to_be_write.modifies@ == states.last().modifies@
        && known_ok(wr.known_txn_status@, kl, st, done);
    let ghost log1 = resolve_log(cfg, h0, v0, kl, st, sR, oR, done);
    let ghost sch1 = resolve_sched(sch0, v0, kl, st, sR, oR, done);
    proof {
        lemma_rl_fresh_of(replay(h0), kl, st, oR); // [T2-4e]
        crate::ports::tikv::surface::abort::lemma_rl_key_ok_of_fresh(cfg, si, v0, replay(h0), kl, st, oR); // [PL-9] as a commit needs it
        // [T3b-4 step 2b] a committed lock's transaction, if decided, is decided and committed at the status (`resolve_evidence_at`, `run_wf`)
        assert forall|j: int| 0 <= j < kl.len() && rl_cts(st, kl, j).0 != 0 implies
            crate::ports::tikv::surface::couple::decided_commit(replay(h0), (#[trigger] rl_txn(kl, j)).0 as int, rl_cts(st, kl, j).0 as int) by {
            assert(crate::ports::tikv::surface::compose_bridge::resolve_evidence_at(cfg, si, h0, env0, oth, kl, st, j));
            crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, h0, env0, oth, sch0, rl_txn(kl, j).0 as int, rl_cts(st, kl, j).0 as int);
        }
        crate::ports::tikv::surface::compose_bridge::lemma_run_wf(cfg, si, h0, env0, oth, sch0); // [T3b-4 step 2b-3]
        crate::ports::tikv::surface::compose_bridge::lemma_resolve_locks_premises(cfg, si, h0, env0, oth, sch0, v0, kl, st);
        lemma_resolve_chain_segments(cfg, si, h0, v0, kl, st, sR, oR, done, done);
        lemma_resolve_chain_view(v0, kl, st, sR, oR, done);
        lemma_resolve_chain_composed(cfg, si, h0, env0, oth, sch0, v0, kl, st, sR, oR, done, done);
        assert(view_after(v0, wr.to_be_write.modifies@) == rb_run_view(v0, sR, done));
    }
    let WriteResult { to_be_write: batch, .. } = wr;
    let _receipt = e.write(batch, Ghost(log1), Ghost(sch1));
    Ok(())
}


/// [T1c] Interleaving (i) with a rollback: `a` (a rollback) snapshots, `b` (a commit on other keys) runs to its effect
/// first, `a` takes effect: `a`'s chain, certified at its snapshot, holds at `b`'s effect (its keys untouched), and
/// its keys stay fresh for it (a commit installs nothing on them).
pub fn drive_rollback_commit<E: Engine, L: LockManager>(e: &mut E, a: Rollback, b: Commit, ca: WriteContext<'_, L>, cb: WriteContext<'_, L>)
    -> (r: Result<()>)
    requires
        run_ok(old(e)),
        rollback_ready(old(e).cfg(), old(e).id(), old(e).log(), a),
        forall|j: int| 0 <= j < a.keys@.len() ==> crate::ports::tikv::surface::views::classic_lock(old(e).view(), (#[trigger] a.keys@[j]).0@), // [T3b-2] classic locks (until T3b-4)
        abort_evidence_keys(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), a.keys@, a.start_ts.0 as int),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), b), commit_evidence(old(e).cfg(), old(e).id(), old(e).log(), old(e).env(), old(e).others(), b),
        disjoint_keys(a.keys@, b.keys@),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost ag = a;
    let ghost bg = b;
    let ghost ak = a.keys@;
    let ghost bk = b.keys@;
    let ghost ts = a.start_ts;
    proof {
        lemma_commit_gate(cfg, i, h0, b, v0);
        assert forall|j: int| 0 <= j < ak.len() implies lock_consistent(v0, #[trigger] ak[j].0@) by {
            lemma_lock_consistent_of(cfg, si, v0, replay(h0), ak[j].0@);
        }
        assert(rollback_gate(ak, ts, v0));
        lemma_extends_refl(h0);
    }
    // a's snapshot, then b's: b runs to its effect first
    let snap_a = e.snapshot();
    let snap_b = e.snapshot();
    let rb = <Commit as WriteCommand<E::Snap, L>>::process_write(b, snap_b, cb);
    let ghost rbg = rb;
    let wb = match rb { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, bk, bg.lock_ts, bg.commit_ts, states, outs) && wb.to_be_write.modifies@ == states.last().modifies@;
    let ghost nb = bk.len() as int;
    let ghost log1 = commit_log(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
    let ghost sch1 = commit_sched(sch0, oB, nb);
    proof {
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, h0, env0, oth, sch0, bg.lock_ts.0 as int, bg.commit_ts.0 as int); // [T3b-4 step 2b] the evidence's decision, if any
        lemma_commit_segments(cfg, i, h0, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_commit_log_extends(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
        lemma_commit_log_composed(cfg, si, h0, env0, oth, sch0, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        assert(sB.last() == sB[nb]);
    }
    let WriteResult { to_be_write: batch_b, .. } = wb;
    let _receipt_b = e.write(batch_b, Ghost(log1), Ghost(sch1));
    let ghost v1 = e.view();
    let ghost delta = sB[nb].modifies@;
    // a's effect: its chain, certified at v0, holds at v1 (b's batch does not concern a's keys)
    let ra = <Rollback as WriteCommand<E::Snap, L>>::process_write(a, snap_a, ca);
    let ghost rag = ra;
    let wa = match ra { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sA, oA) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] rollback_chain(v0, ak, ts, states, outs) && wa.to_be_write.modifies@ == states.last().modifies@;
    let ghost na = ak.len() as int;
    let ghost log2 = rollback_log(cfg, log1, v1, ak, ts, sA, na);
    let ghost sch2 = rollback_sched(sch1, v1, ak, ts, sA, na);
    proof {
        assert forall|j: int| 0 <= j < ak.len() implies untouched(delta, (#[trigger] ak[j]).0@) by {
            lemma_commit_chain_untouched(v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, ak[j].0@, nb);
        }
        lemma_rollback_chain_stable(v0, delta, ak, ts, sA, oA);
        assert(v1 == view_after(v0, delta));
        lemma_disjoint_outside(cfg, i, ak, bk, ts.0 as int, bg.lock_ts.0 as int);
        assert(replay(log1).abort_auth == replay(h0).abort_auth);
        assert(abort_evidence_keys(cfg, si, log1, env0, oth, ak, ts.0 as int));
        assert forall|j: int| 0 <= j < ak.len() implies crate::ports::tikv::surface::views::classic_lock(v1, (#[trigger] ak[j]).0@) by { lemma_untouched(v0, delta, ak[j].0@); } // [T3b-2]
        // [T3b-4 step 2b-3] the chains' premises in the resolver's form
        crate::ports::tikv::surface::compose_bridge::lemma_run_wf(cfg, si, log1, env0, oth, sch1);
        crate::ports::tikv::surface::compose_bridge::lemma_resolver_evidence_of_client(cfg, si, log1, env0, oth, v1, ak, ts.0 as int);
        crate::ports::tikv::surface::compose_bridge::lemma_rollback_keys_premises(cfg, si, log1, env0, oth, sch1, v1, ak, ts.0 as int);
        lemma_rollback_chain_segments(cfg, i, log1, v1, ak, ts, sA, oA, na);
        lemma_rollback_chain_view(v1, ak, ts, sA, oA);
        lemma_rollback_chain_composed(cfg, si, log1, env0, oth, sch1, v1, ak, ts, sA, oA, na);
        lemma_extends_trans(h0, log1, log2);
        assert(view_after(v1, wa.to_be_write.modifies@) == rb_run_view(v1, sA, na));
    }
    let WriteResult { to_be_write: batch_a, .. } = wa;
    let _receipt_a = e.write(batch_a, Ghost(log2), Ghost(sch2));
    Ok(())
}


// ---------------------------------------------------------------------------------------------------
// [T3b-4 step 2b] The async run: an async prewrite, the client's decision, the commits under it
// ---------------------------------------------------------------------------------------------------

/// [T3b-4 step 2b] The client's read of the prewrite replies, off the locks: every key of the transaction carries its
/// async lock, and the maximum of their minima is the commit timestamp the client decides (`Some`), else `None`.
fn async_max_min<S: Snapshot>(snap: &S, keys: &Vec<Key>, t: TimeStamp) -> (r: Option<TimeStamp>)
    requires keys@.len() > 0,
    ensures r is Some ==> {
        &&& forall|j: int| 0 <= j < keys@.len() ==> lock_at(snap.mvcc_view(), (#[trigger] keys@[j]).0@) is Some
            && lock_at(snap.mvcc_view(), keys@[j].0@).unwrap().ts == t
            && lock_at(snap.mvcc_view(), keys@[j].0@).unwrap().use_async_commit
            && lock_at(snap.mvcc_view(), keys@[j].0@).unwrap().min_commit_ts.0 <= r.unwrap().0
        &&& exists|j: int| 0 <= j < keys@.len() && lock_at(snap.mvcc_view(), (#[trigger] keys@[j]).0@).unwrap().min_commit_ts == r.unwrap()
    },
{
    let ghost v = snap.mvcc_view();
    let mut j: usize = 0;
    let mut r = TimeStamp::zero();
    while j < keys.len()
        invariant
            j <= keys@.len(), v == snap.mvcc_view(),
            forall|m: int| 0 <= m < j ==> lock_at(v, (#[trigger] keys@[m]).0@) is Some && lock_at(v, keys@[m].0@).unwrap().ts == t
                && lock_at(v, keys@[m].0@).unwrap().use_async_commit && lock_at(v, keys@[m].0@).unwrap().min_commit_ts.0 <= r.0,
            j > 0 ==> exists|m: int| 0 <= m < j && lock_at(v, (#[trigger] keys@[m]).0@).unwrap().min_commit_ts == r,
        decreases keys@.len() - j,
    {
        let got = snap.get_cf(CF_LOCK, &keys[j]);
        match got {
            Ok(Some(bytes)) => {
                proof { assert(v.lock.dom().contains(keys@[j as int].0@) && bytes@ == v.lock[keys@[j as int].0@]); }
                match Lock::parse(bytes.as_slice()) {
                    Ok(l) => {
                        if l.ts != t || !l.use_async_commit { return None; }
                        if j == 0 || l.min_commit_ts.0 > r.0 { r = l.min_commit_ts; }
                        proof {
                            assert(lock_at(v, keys@[j as int].0@) == Some(l));
                        }
                    },
                    Err(_) => { return None; },
                }
            },
            _ => { return None; },
        }
        j += 1;
    }
    Some(r)
}


/// [T3b-5 step 4] An async prewrite alone on the store (the first leg of `drive_async_run`, for a history where the
/// transaction is then left to the resolver): `p` prewrites its mutations asynchronously and takes effect, composed;
/// a fallback (the reply's minimum zero) ends the run before the write, as in the async run. The secondaries listed
/// need not be prewritten: a lost prewrite is what `check_secondary_locks` then fences.
pub fn drive_prewrite_async<E: Engine, L: LockManager>(e: &mut E, p: Prewrite, cp_: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        prewriter_gate(p.spec_prewriter(arbitrary()), old(e).view(), cp_.facts()),
        p.spec_prewriter(arbitrary()).secondary_keys is Some,
        prewrite_ready(old(e).cfg(), old(e).id(), old(e).log(), p),
        begun(old(e).env(), p.start_ts.0 as int),
        primary_home(old(e).cfg(), p.start_ts.0 as int) == old(e).id(),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost pg = p;
    let ghost pp = p.spec_prewriter(arbitrary());
    let ghost t = p.start_ts;
    let ghost tt = t.0 as int;
    proof { lemma_extends_refl(h0); }
    let snap_p = e.snapshot();
    let ghost sp = snap_p;
    let rp = <Prewrite as WriteCommand<E::Snap, L>>::process_write(p, snap_p, cp_);
    let ghost rpg = rp;
    let wp = match rp { Ok(w) => w, Err(err) => { return Err(err); } };
    if wp.to_be_write.modifies.len() == 0 {
        e.complete(Ghost(h0), Ghost(sch0));
        return Ok(());
    }
    proof {
        assert(pp.secondary_keys is Some);
        assert(prewriter_cert(pp, v0, rpg));
        assert(wp.to_be_write.modifies@.len() > 0);
        assert(exists|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
            #[trigger] prewrite_chain_async(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, states, outs)
            && ms.to_multiset() == pp.mutations@.to_multiset()
            && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
            && wp.to_be_write.modifies@ == states.last()
            && wp.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
            && guards_of(wp.lock_guards@, muts::<Optimistic>(ms), states, outs, fb)); // [T3b-6] the key guards handed to the write
    }
    let ghost (ms, sP, oP, fb) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_async(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, states, outs)
        && ms.to_multiset() == pp.mutations@.to_multiset()
        && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
        && wp.to_be_write.modifies@ == states.last()
        && wp.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
        && guards_of(wp.lock_guards@, muts::<Optimistic>(ms), states, outs, fb); // [T3b-6]
    let ghost perm = choose|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm);
    let ghost np = ms.len() as int;
    // the reply: a fallback (the minimum zero) ends the run here
    let fell_back = match &wp.pr { ProcessResult::PrewriteResult { result } => result.min_commit_ts.is_zero(), _ => true };
    if fell_back {
        e.complete(Ghost(h0), Ghost(sch0));
        return Ok(());
    }
    let ghost log1 = prewrite_log_async(cfg, h0, v0, ms, t, pp.primary@, pp.secondary_keys, fb, sP, oP, np);
    let ghost sch1 = prewrite_sched_async(sch0, v0, ms, t, pp.primary@, pp.secondary_keys, fb, sP, oP, np);
    proof {
        assert(fb >= ms.len()); // no fallback: the reply's minimum is the maximum of the minima
        lemma_muts_optimistic(ms);
        lemma_muts_hosted_perm(cfg, i, pp.mutations@, ms, perm, tt);
        // [T3b-6] the manager's fence: each async record's key guard holds the published lock (`guards_of`), and the store's
        // recorded reads at a data key are below that lock's minimum (`fenced`: the tokens the reads deposited)
        assert(guards_of(wp.lock_guards@, ms, sP, oP, fb));
        assert forall|j2: int, r: Read| 0 <= j2 < ms.len() && async_writes(v0, ms, t, pp.primary@, pp.secondary_keys, fb, oP, j2)
            && cfg.c[tt].data_keys.contains(kid(ms[j2].spec_key().0@))
            && #[trigger] replay(h0).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) implies oP[j2].unwrap().0.0 as int > r.ts by {
            crate::ports::tikv::surface::segments::lemma_async_written_lock(v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, sP, oP, j2);
            let kb = ms[j2].spec_key().0@;
            let g = choose|g: int| 0 <= g < wp.lock_guards@.len() && (#[trigger] wp.lock_guards@[g]).key@ == kb
                && wp.lock_guards@[g].published@ == lock_of(sP[j2 + 1].last()->Put_2@);
            let l = lock_of(sP[j2 + 1].last()->Put_2@).unwrap();
            assert(crate::ports::tikv::surface::segments::is_data_mutation(ms[j2]));
            assert(is_data_lock(l));
            let ghost gg = wp.lock_guards@[g];
            e.fenced(&gg);
            assert(lock_min(l) == oP[j2].unwrap().0.0 as int);
        }
        lemma_prewrite_segments_async(cfg, i, h0, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, sP, oP, np);
        lemma_prewrite_log_async_extends(cfg, h0, v0, ms, t, pp.primary@, pp.secondary_keys, fb, sP, oP, np);
        lemma_prewrite_log_async_composed(cfg, si, h0, env0, oth, sch0, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, sP, oP, np);
        assert(sP.last() == sP[np]);
        assert(async_view(v0, ms, fb, sP, np) == view_after(v0, sP[np]));
    }
    let WriteResult { to_be_write: batch_p, .. } = wp;
    let _receipt_p = e.write(batch_p, Ghost(log1), Ghost(sch1));
    proof { assert(run_ok(e)); assert(extends(h0, e.log())); }
    Ok(())
}

/// [1PC-4b] A one-phase prewrite alone on the store: `p` prewrites its mutations in one phase and takes effect, composed
/// — committed by the store at the maximum of the minima (`PrewriteAsync` per pending key over the virtual view, the
/// store's `DecideAsync`, `ResolveCommit` per pending key), or fallen back (the classic records, the raised secondaries
/// `PrewriteAsync` with `fallen_back`). The premises: the client began the transaction and has not given up on it (the
/// decision is the server's), and no async record of the transaction stands at its primary (`prim_not_async`).
pub fn drive_prewrite_1pc<E: Engine, L: LockManager>(e: &mut E, p: Prewrite, cp_: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        prewriter_gate(p.spec_prewriter(arbitrary()), old(e).view(), cp_.facts()),
        p.spec_prewriter(arbitrary()).try_one_pc,
        prewrite_ready_1pc(old(e).cfg(), old(e).id(), p),
        begun(old(e).env(), p.start_ts.0 as int), !replay(old(e).env()).cancelled.contains(p.start_ts.0 as int),
        prim_not_async(old(e).cfg(), old(e).view(), p.start_ts.0 as int),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost pp = p.spec_prewriter(arbitrary());
    let ghost t = p.start_ts;
    let ghost tt = t.0 as int;
    proof { lemma_extends_refl(h0); }
    let snap_p = e.snapshot();
    let rp = <Prewrite as WriteCommand<E::Snap, L>>::process_write(p, snap_p, cp_);
    let ghost rpg = rp;
    let wp = match rp { Ok(w) => w, Err(err) => { return Err(err); } };
    if wp.to_be_write.modifies.len() == 0 {
        e.complete(Ghost(h0), Ghost(sch0));
        return Ok(());
    }
    proof {
        assert(prewriter_cert(pp, v0, rpg));
        assert(pp.try_one_pc && pp.secondary_keys is None);
    }
    let ghost (ms, sP, pP, oP, fb) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_1pc(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, fb, states, pends, outs)
        && ms.to_multiset() == pp.mutations@.to_multiset()
        && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
        && (fb >= ms.len() ==> records_of_pending(states.last(), wp.to_be_write.modifies@, pends.last(), pp.start_ts, fmax(outs, ms.len() as int))
            && fmax(outs, ms.len() as int) > pp.start_ts.0 as int
            && wp.pr->PrewriteResult_result.one_pc_commit_ts.0 as int == fmax(outs, ms.len() as int)
            && wp.known_txn_status@ == seq![(pp.start_ts, wp.pr->PrewriteResult_result.one_pc_commit_ts)]
            && guards_of_1pc(wp.lock_guards@, pends.last(), false))
        && (fb < ms.len() ==> wp.to_be_write.modifies@ == states.last()
            && wp.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0 && wp.lock_guards@.len() == 0);
    let ghost perm = choose|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm);
    let ghost np = ms.len() as int;
    let ghost batch = wp.to_be_write.modifies@;
    let ghost pend = pP.last();
    let ghost c = fmax(oP, np);
    let ghost log1 = if fb >= np { onepc_log(cfg, h0, pend, tt, c) } else { onepc_fb_log(cfg, h0, batch, tt) };
    let ghost sch1 = if fb >= np { onepc_sched(onepc_sched(sch0, pend.len() as int).push(0), pend.len() as int) }
        else { onepc_fb_sched(cfg, sch0, batch, tt) };
    proof {
        lemma_muts_optimistic(ms);
        lemma_muts_hosted_perm(cfg, si, pp.mutations@, ms, perm, tt);
        lemma_onepc_perm(cfg, pp.mutations@, ms, perm, tt);
        assert(ms.len() == pp.mutations@.len());
        assert(onepc_chain_pre(cfg, si, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, fb, sP, pP, oP));
        if fb >= np {
            // the fence: each pending lock's key guard publishes it, and the store's recorded reads at a data key are below
            // its minimum (`fenced`)
            assert(pP.len() == np + 1 && pend == pP[np]);
            lemma_onepc_chain_to(cfg, si, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, fb, sP, pP, oP, np);
            assert forall|q: int, r: Read| 0 <= q < pend.len() && cfg.c[tt].data_keys.contains(kid(pend[q].0.0@))
                && #[trigger] replay(h0).reads.contains(r) && r.key == kid((#[trigger] pend[q]).0.0@) implies lock_floor(pend[q].1) > r.ts by {
                assert(pend_entry_ok(cfg, si, v0, pend[q], t, pp.primary@));
                let g = choose|g: int| 0 <= g < wp.lock_guards@.len() && (#[trigger] wp.lock_guards@[g]).key@ == pend[q].0.0@
                    && wp.lock_guards@[g].published@ == Some(pend[q].1);
                assert(is_data_lock(pend[q].1));
                let ghost gg = wp.lock_guards@[g];
                e.fenced(&gg);
                assert(lock_min(pend[q].1) == lock_floor(pend[q].1));
            }
            lemma_onepc_write(cfg, si, h0, env0, oth, sch0, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source,
                fb, sP, pP, oP, batch);
            lemma_onepc_log_extends(cfg, h0, pend, tt, c);
        } else {
            lemma_1pc_fallback_wrote(pp, v0, wp);
            assert(prewrite_1pc_fallback_wrote(pp, v0, wp));
            lemma_onepc_fb_write(cfg, si, h0, env0, oth, sch0, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source,
                fb, sP, pP, oP);
            assert(sP.last() == batch);
            lemma_onepc_fb_log_extends(cfg, h0, batch, tt);
        }
    }
    let WriteResult { to_be_write: batch_p, .. } = wp;
    let _receipt_p = e.write(batch_p, Ghost(log1), Ghost(sch1));
    proof { assert(run_ok(e)); }
    Ok(())
}

/// [T3b-4 step 2b] An async transaction `t` end to end (the async line's `drive_run`): `p` prewrites its mutations
/// asynchronously and takes effect (no fallback: the reply carries the maximum of the minima); the client reads the
/// minima off the locks and decides their maximum (`decide_async`: the decision is its own authority); `cp` commits
/// the primary and `cs` the secondaries at the decided timestamp, both `ResolveCommit` under the decision — no reply
/// of the primary in between, no TSO ticket at all. Every step composed: the run is a behaviour of the spec
/// (`theorem_run`). A fallback (`CommitTsTooLarge`: the reply's minimum is zero) ends the run before the write: the
/// classic driver's line from there.
#[verifier::rlimit(30)] // [MS-2] the store index in every readiness
pub fn drive_async_run<E: Engine, L: LockManager>(e: &mut E, p: Prewrite, cp_: WriteContext<'_, L>, tkeys: Vec<Key>,
    cp: Commit, ccp: WriteContext<'_, L>, cs: Commit, ccs: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        // the prewrite: an async request
        prewriter_gate(p.spec_prewriter(arbitrary()), old(e).view(), cp_.facts()),
        p.spec_prewriter(arbitrary()).secondary_keys is Some,
        prewrite_ready(old(e).cfg(), old(e).id(), old(e).log(), p),
        begun(old(e).env(), p.start_ts.0 as int),
        keys_of_txn(old(e).cfg(), old(e).id(), tkeys@, p.start_ts.0 as int), tkeys@.len() > 0,
        // the transaction's status: not yet committed, aborted, ticketed or cancelled
        !replay(old(e).log()).commits.dom().contains(p.start_ts.0 as int), !replay(old(e).log()).aborted.contains(p.start_ts.0 as int),
        !replay(old(e).env()).tickets.dom().contains(p.start_ts.0 as int), !replay(old(e).env()).cancelled.contains(p.start_ts.0 as int),
        !replay(old(e).log()).gave_up.contains(p.start_ts.0 as int), // [PL-2] the client contract (the commits below)
        primary_home(old(e).cfg(), p.start_ts.0 as int) == old(e).id(),
        // a fresh run: no rollback or fence record at a key of `t` (the commits' freshness is then the lock order's)
        forall|c: int, k: int| #![trigger replay(old(e).log()).rollback.contains((c, k))] #![trigger replay(old(e).log()).fence.contains((c, k))]
            old(e).cfg().c[p.start_ts.0 as int].keys.contains(k) ==>
            !replay(old(e).log()).rollback.contains((c, k)) && !replay(old(e).log()).fence.contains((c, k)),
        // the two commit requests: the primary alone, then the secondaries, both of `t`; their commit timestamps are the decision's
        cp.lock_ts == p.start_ts, cs.lock_ts == p.start_ts,
        cp.keys@.len() == 1, kid(cp.keys@[0].0@) == old(e).cfg().c[p.start_ts.0 as int].primary,
        forall|j: int| 0 <= j < cs.keys@.len() ==> kid((#[trigger] cs.keys@[j]).0@) != old(e).cfg().c[p.start_ts.0 as int].primary,
        keys_hosted(old(e).cfg(), old(e).id(), cp.keys@, p.start_ts.0 as int), keys_hosted(old(e).cfg(), old(e).id(), cs.keys@, p.start_ts.0 as int),
        commit_keys_cost(cp.keys@) <= usize::MAX, commit_keys_cost(cs.keys@) <= usize::MAX,
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost env0 = e.env();
    let ghost oth = e.others();
    let ghost sch0 = e.sched();
    let ghost pg = p;
    let ghost pp = p.spec_prewriter(arbitrary());
    let ghost t = p.start_ts;
    let ghost tt = t.0 as int;
    let ghost cpk = cp.keys@;
    let ghost csk = cs.keys@;
    let start_ts = p.start_ts;
    proof { lemma_extends_refl(h0); }
    // ---- the async prewrite
    let snap_p = e.snapshot();
    let ghost sp = snap_p;
    let rp = <Prewrite as WriteCommand<E::Snap, L>>::process_write(p, snap_p, cp_);
    let ghost rpg = rp;
    let wp = match rp { Ok(w) => w, Err(err) => { return Err(err); } };
    if wp.to_be_write.modifies.len() == 0 {
        e.complete(Ghost(h0), Ghost(sch0));
        return Ok(());
    }
    proof {
        assert(pp.secondary_keys is Some);
        assert(prewriter_cert(pp, v0, rpg));
        assert(wp.to_be_write.modifies@.len() > 0);
        assert(exists|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
            #[trigger] prewrite_chain_async(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, states, outs)
            && ms.to_multiset() == pp.mutations@.to_multiset()
            && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
            && wp.to_be_write.modifies@ == states.last()
            && wp.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
            && guards_of(wp.lock_guards@, muts::<Optimistic>(ms), states, outs, fb)); // [T3b-6] the key guards handed to the write
    }
    let ghost (ms, sP, oP, fb) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_async(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, states, outs)
        && ms.to_multiset() == pp.mutations@.to_multiset()
        && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
        && wp.to_be_write.modifies@ == states.last()
        && wp.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
        && guards_of(wp.lock_guards@, muts::<Optimistic>(ms), states, outs, fb); // [T3b-6]
    let ghost perm = choose|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm);
    let ghost np = ms.len() as int;
    // the reply: a fallback (the minimum zero) ends the async run here
    let fell_back = match &wp.pr { ProcessResult::PrewriteResult { result } => result.min_commit_ts.is_zero(), _ => true };
    if fell_back {
        e.complete(Ghost(h0), Ghost(sch0));
        return Ok(());
    }
    let ghost log1 = prewrite_log_async(cfg, h0, v0, ms, t, pp.primary@, pp.secondary_keys, fb, sP, oP, np);
    let ghost sch1 = prewrite_sched_async(sch0, v0, ms, t, pp.primary@, pp.secondary_keys, fb, sP, oP, np);
    proof {
        assert(fb >= ms.len()); // no fallback: the reply's minimum is the maximum of the minima
        lemma_muts_optimistic(ms);
        lemma_muts_hosted_perm(cfg, i, pp.mutations@, ms, perm, tt);
        // [T3b-6] the manager's fence: each async record's key guard holds the published lock (`guards_of`), and the store's
        // recorded reads at a data key are below that lock's minimum (`fenced`: the tokens the reads deposited)
        assert(guards_of(wp.lock_guards@, ms, sP, oP, fb));
        assert forall|j2: int, r: Read| 0 <= j2 < ms.len() && async_writes(v0, ms, t, pp.primary@, pp.secondary_keys, fb, oP, j2)
            && cfg.c[tt].data_keys.contains(kid(ms[j2].spec_key().0@))
            && #[trigger] replay(h0).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) implies oP[j2].unwrap().0.0 as int > r.ts by {
            crate::ports::tikv::surface::segments::lemma_async_written_lock(v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, sP, oP, j2);
            let kb = ms[j2].spec_key().0@;
            let g = choose|g: int| 0 <= g < wp.lock_guards@.len() && (#[trigger] wp.lock_guards@[g]).key@ == kb
                && wp.lock_guards@[g].published@ == lock_of(sP[j2 + 1].last()->Put_2@);
            let l = lock_of(sP[j2 + 1].last()->Put_2@).unwrap();
            assert(crate::ports::tikv::surface::segments::is_data_mutation(ms[j2]));
            assert(is_data_lock(l));
            let ghost gg = wp.lock_guards@[g];
            e.fenced(&gg);
            assert(lock_min(l) == oP[j2].unwrap().0.0 as int);
        }
        lemma_prewrite_segments_async(cfg, i, h0, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, sP, oP, np);
        lemma_prewrite_log_async_extends(cfg, h0, v0, ms, t, pp.primary@, pp.secondary_keys, fb, sP, oP, np);
        lemma_prewrite_log_async_composed(cfg, si, h0, env0, oth, sch0, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, sP, oP, np);
        assert(sP.last() == sP[np]);
        assert(async_view(v0, ms, fb, sP, np) == view_after(v0, sP[np]));
    }
    let WriteResult { to_be_write: batch_p, .. } = wp;
    let _receipt_p = e.write(batch_p, Ghost(log1), Ghost(sch1));
    let ghost log1 = e.log();
    let ghost v1 = e.view();
    let ghost sch1 = e.sched();
    proof {
        assert(run_ok(e));
        assert(extends(h0, log1));
        // the prewrite installs, rolls back, decides and commits nothing
        assert(replay(log1).installed == replay(h0).installed && replay(log1).rollback == replay(h0).rollback && replay(log1).fence == replay(h0).fence);
        assert(replay(log1).commits == replay(h0).commits && replay(log1).aborted == replay(h0).aborted && replay(log1).decided == replay(h0).decided);
        assert(replay(log1).gave_up == replay(h0).gave_up); // [PL-2]
    }
    // ---- the client reads the minima off the locks and decides their maximum
    let snap_c = e.snapshot();
    let rmax = async_max_min(&snap_c, &tkeys, start_ts);
    let r = match rmax { Some(r) => r, None => { return Ok(()); } };
    let ghost rr = r.0 as int;
    proof {
        assert(snap_c.mvcc_view() == v1);
        // the locks, through the Couple: every key of `t` is locked by `t` with its minimum (the lock's, async), at most `rr`, one equal
        assert forall|k: int| #[trigger] cfg.c[tt].keys.contains(k) implies
            replay(log1).locks.dom().contains(k) && replay(log1).locks[k] == tt && replay(log1).mins.dom().contains(k) && replay(log1).mins[k] <= rr by {
            let j = choose|j: int| 0 <= j < tkeys@.len() && kid((#[trigger] tkeys@[j]).0@) == k;
            let kb = tkeys@[j].0@;
            let l = lock_at(v1, kb).unwrap();
            assert(kof(k) == kb);
            assert(mine(cfg, si, k));
            assert(replay(log1).locks.dom().contains(k));
            assert(replay(log1).locks[k] == lock_txn(l));
            assert(replay(log1).mins.dom().contains(k));
            assert(replay(log1).mins[k] == lock_floor(l));
            assert(l.min_commit_ts.0 > l.ts.0); // `view_ok`: an async lock's minimum is above its start
            assert(lock_floor(l) == l.min_commit_ts.0 as int);
        }
        assert(exists|k: int| #[trigger] cfg.c[tt].keys.contains(k) && replay(log1).mins[k] == rr) by {
            let j = choose|j: int| 0 <= j < tkeys@.len() && lock_at(v1, (#[trigger] tkeys@[j]).0@).unwrap().min_commit_ts == r;
            let kb = tkeys@[j].0@;
            let k = kid(kb);
            let l = lock_at(v1, kb).unwrap();
            assert(cfg.c[tt].keys.contains(k));
            assert(kof(k) == kb);
            assert(replay(log1).mins[k] == lock_floor(l));
            assert(l.min_commit_ts.0 > l.ts.0);
        }
        // the floor: the primary's lock floor
        let pk = cfg.c[tt].primary;
        assert(cfg.c[tt].keys.contains(pk));
        assert(replay(log1).lock_min.dom().contains(pk) && replay(log1).lock_min[pk] == replay(log1).mins[pk]) by {
            let j = choose|j: int| 0 <= j < tkeys@.len() && kid((#[trigger] tkeys@[j]).0@) == pk;
            let kb = tkeys@[j].0@;
            assert(kof(pk) == kb);
            assert(mine(cfg, si, pk));
            assert(replay(log1).locks.dom().contains(pk));
        }
        assert(decide_fresh(cfg, log1, env0, tt, rr));
        // not decided: the Couple (no record of `t` installed on its primary, which `t` locks)
        assert(!replay(log1).decided.dom().contains(tt));
    }
    e.decide_async(Ghost(tt), Ghost(rr));
    let ghost log2 = e.log();
    let ghost sch2 = e.sched();
    proof {
        assert(log2 == action_seg(cfg, log1, decide_label(tt, rr)));
        assert(sch2 == sch1.push(0));
        lemma_decide_composed(cfg, si, log1, env0, oth, sch1, v1, tt, rr);
        assert(run_ok(e));
        crate::ports::tikv::surface::segments::lemma_action_seg_extends(cfg, log1, decide_label(tt, rr));
        lemma_extends_trans(h0, log1, log2);
        assert(authorized(log2, tt, rr));
        assert(crate::ports::tikv::surface::couple::decided_at(replay(log2), tt, rr));
        assert(crate::ports::tikv::surface::compose_bridge::prim_log(cfg, si, log2, env0, oth, tt) == log2); // [MS-1c] the primary is here
        assert(crate::ports::tikv::surface::compose_bridge::prim_authorized(cfg, si, log2, env0, oth, tt, rr) && crate::ports::tikv::surface::compose_bridge::prim_decided_at(cfg, si, log2, env0, oth, tt, rr));
        assert(commit_evidence_at(cfg, si, log2, env0, oth, tt, rr));
        assert(tt < rr); // the decision is above the start: the minima are (`view_ok`)
    }
    // ---- the commits at the decided timestamp: the primary, then the secondaries
    let mut cpm = cp;
    cpm.commit_ts = r;
    let mut csm = cs;
    csm.commit_ts = r;
    let ghost cpg = cpm;
    let ghost csg = csm;
    proof {
        lemma_run_wf(cfg, si, log2, env0, oth, sch2);
        // the keys' freshness at the decision: no installed version at it (the lock order), no rollback or fence (the fresh run)
        crate::ports::tikv::surface::compose_bridge::lemma_run_wf_cp(cfg, si, log2, env0, oth, sch2); // [T4c]
        assert forall|k: int| #[trigger] cfg.c[tt].keys.contains(k) implies fresh_at(replay(log2), k, rr) by {
            assert(replay(log2).locks.dom().contains(k) && replay(log2).locks[k] == tt);
            // [T4c] the lock order at the conflict point, below the decision
            crate::ports::tikv::surface::ready::lemma_installed_below_commit(cfg, si, log2, v1, env0, oth, k, tt, rr);
            assert(replay(log2).rollback == replay(h0).rollback && replay(log2).fence == replay(h0).fence);
            assert(!replay(h0).rollback.contains((rr, k)) && !replay(h0).fence.contains((rr, k)));
        }
        assert forall|j: int| 0 <= j < cpk.len() implies fresh_at(replay(log2), kid((#[trigger] cpk[j]).0@), rr) by {
            assert(cfg.c[tt].keys.contains(kid(cpk[j].0@)));
        }
        assert(commit_ready(cfg, si, log2, cpg));
        lemma_commit_gate(cfg, si, log2, cpg, v1);
    }
    let snap_cp = e.snapshot();
    let rcp = <Commit as WriteCommand<E::Snap, L>>::process_write(cpm, snap_cp, ccp);
    let ghost rcpg = rcp;
    let wcp = match rcp { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sC, oC) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v1, cpk, cpg.lock_ts, cpg.commit_ts, states, outs) && wcp.to_be_write.modifies@ == states.last().modifies@;
    let ghost log3 = commit_log(cfg, log2, cpk, tt, rr, oC, 1);
    let ghost sch3 = commit_sched(sch2, oC, 1);
    proof {
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, log2, env0, oth, sch2, tt, rr);
        lemma_commit_segments(cfg, i, log2, v1, cpk, cpg.lock_ts, cpg.commit_ts, sC, oC, 1);
        lemma_commit_log_extends(cfg, log2, cpk, tt, rr, oC, 1);
        lemma_commit_log_composed(cfg, si, log2, env0, oth, sch2, v1, cpk, cpg.lock_ts, cpg.commit_ts, sC, oC, 1);
        lemma_extends_trans(h0, log2, log3);
        assert(sC.last() == sC[1]);
    }
    let WriteResult { to_be_write: batch_cp, .. } = wcp;
    let receipt_cp = e.write(batch_cp, Ghost(log3), Ghost(sch3));
    let ghost v2 = e.view();
    e.applied(receipt_cp);
    // ---- the secondaries' commit, under the same decision
    proof {
        assert(run_ok(e));
        assert forall|j: int| 0 <= j < csk.len() implies fresh_at(replay(log3), kid((#[trigger] csk[j]).0@), rr) by {
            let k = kid(csk[j].0@);
            assert(cfg.c[tt].keys.contains(k));
            assert(fresh_at(replay(log2), k, rr));
            assert(outside(cpk, k)) by {
                assert forall|j2: int| 0 <= j2 < cpk.len() implies kid(#[trigger] cpk[j2].0@) != k by { assert(j2 == 0); }
            }
        }
        assert(authorized(log3, tt, rr));
        assert(crate::ports::tikv::surface::compose_bridge::prim_log(cfg, si, log3, env0, oth, tt) == log3); // [MS-1c]
        assert(crate::ports::tikv::surface::compose_bridge::prim_authorized(cfg, si, log3, env0, oth, tt, rr));
        assert(commit_evidence_at(cfg, si, log3, env0, oth, tt, rr));
        assert(commit_ready(cfg, si, log3, csg));
        lemma_commit_gate(cfg, si, log3, csg, v2);
    }
    let snap_cs = e.snapshot();
    let rcs = <Commit as WriteCommand<E::Snap, L>>::process_write(csm, snap_cs, ccs);
    let ghost rcsg = rcs;
    let wcs = match rcs { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sS, oS) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v2, csk, csg.lock_ts, csg.commit_ts, states, outs) && wcs.to_be_write.modifies@ == states.last().modifies@;
    let ghost ns = csk.len() as int;
    let ghost log4 = commit_log(cfg, log3, csk, tt, rr, oS, ns);
    let ghost sch4 = commit_sched(sch3, oS, ns);
    proof {
        crate::ports::tikv::surface::compose_bridge::lemma_decided_commit_of_evidence(cfg, si, log3, env0, oth, sch3, tt, rr);
        lemma_commit_segments(cfg, i, log3, v2, csk, csg.lock_ts, csg.commit_ts, sS, oS, ns);
        lemma_commit_log_extends(cfg, log3, csk, tt, rr, oS, ns);
        lemma_commit_log_composed(cfg, si, log3, env0, oth, sch3, v2, csk, csg.lock_ts, csg.commit_ts, sS, oS, ns);
        lemma_extends_trans(h0, log3, log4);
        assert(sS.last() == sS[ns]);
    }
    let WriteResult { to_be_write: batch_cs, .. } = wcs;
    let receipt_cs = e.write(batch_cs, Ghost(log4), Ghost(sch4));
    e.applied(receipt_cs);
    Ok(())
}

} // verus!

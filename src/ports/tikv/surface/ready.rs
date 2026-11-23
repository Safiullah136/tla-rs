//! [T2-3d] The readiness of a gated command of any kind, and what one command's effect leaves of another's
//! readiness: the host's steps (`storage/txn/scheduler.rs`, `Host`) keep every live command ready across every
//! other live command's effect. A command's readiness reads the history through its keys' freshness facts at its
//! own timestamps (`fresh_at` at its commit timestamp, `fresh_start` at its start timestamp) and the evidence
//! fields; an effect writes freshness only at its own timestamps (`eff_ex_at`, `eff_ex_start`: the segment lemmas'
//! frame clauses, `segments.rs` / `abort.rs`); the spec's well-formedness at the run's state (`run_wf`: the tickets
//! injective and never a begun transaction's timestamp) keeps the two apart when the commands act for distinct
//! transactions (`txns_disjoint`). Prewrites are not admitted yet (their readiness is the transaction's status).

use crate::ports::tikv::surface::state_match::coupled;
use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, Proj, replay};
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, axiom_kid, lock_of};
use crate::ports::tikv::surface::views::MvccView;
use crate::ports::tikv::surface::couple::{fresh_at, fresh_start, couple, store_facts, commit_chain, commit_outcome, mine, lock_txn, rolls_back};
use crate::ports::tikv::surface::views::{lock_at, key_same, has_version, write_at, view_ok};
use crate::ports::tikv::surface::segments::keys_hosted;
use crate::ports::tikv::txn_types::{Key, TimeStamp};
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock};
use crate::ports::tikv::surface::abort::{rl_excluded_at, rl_excluded_start, rl_fresh, rl_key, rl_txn, rl_cts, resolve_keys_cost};
use crate::ports::tikv::surface::compose_bridge::{run_wf, begun, ticketed, authorized, prim_authorized, prim_abort_auth, prim_decided_at, prim_proj, prim_log, fenced_any, store_log, lemma_prim_evidence_kept, lemma_fenced_any_grows, resolve_evidence, resolve_evidence_at, abort_evidence_keys, lemma_resolve_evidence_frame};
use crate::ports::tikv::surface::compose_bridge::commit_evidence_at; // [T3b-4 step 2b]
use crate::ports::tikv::surface::compose_bridge::{run_wf_cp, proj_cpt}; // [T4c]
use crate::ports::tikv::surface::compose_bridge::{fenced_at, async_own_proj, resolver_abort_evidence_keys}; // [T3b-4 step 2b-3]
use crate::ports::tikv::surface::couple::decided_at; // [T3b-4 step 2b]
use crate::ports::tikv::surface::drivers::{commit_ready, commit_evidence, cleanup_ready, abort_evidence, rollback_ready, check_ready_log, check_view_ok, lite_ready, resolve_ready,
    commit_ready_core, lite_ready_core, resolve_ready_core}; // [PL-2]
use crate::ports::tikv::storage::txn::commands::{Command, Commit, Cleanup, Rollback, CheckTxnStatus, ResolveLockLite, ResolveLock, Prewrite, CheckSecondaryLocks};
use crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_keys_cost; // [T3b-3]
use crate::ports::tikv::surface::abort::csl_hosted;
use crate::ports::tikv::storage::txn::commands::prewrite::{muts, Optimistic, prewrite_keys_cost, MutationLock, PrewriteKind};
use crate::ports::tikv::surface::segments::{muts_hosted, floor_of};
use crate::ports::tikv::surface::views::TTL_BOUND;
use crate::ports::tikv::surface::host_types::features_enabled;
use crate::ports::tikv::txn_types::Mutation;
use crate::ports::tikv::shims::kvproto::kvrpcpb::{AssertionLevel, PrewriteRequestPessimisticAction};
use crate::ports::tikv::txn_types::{Lock, LockType};
use crate::ports::tikv::surface::abort::{rl_fresh_of, rl_hosted, rl_old, resolve_chain, resolve_outcome_at, lemma_rl_fresh_of};
use crate::ports::tikv::surface::couple::commit_keys_cost;
use crate::ports::tikv::surface::abort::{rollback_cost, rollback_keys_cost};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::onepc::{onepc_req_cover, onepc_muts_ok, onepc_prims_ok}; // [1PC-4c]
use crate::ports::tikv::storage::txn::commands::prewrite::prewrite_keys_cost_1pc; // [1PC-4c]

verus! {

broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM] `coupled` is `view_ok` and the Couple

// ---------------------------------------------------------------------------------------------------
// [T2-3d] Readiness of a gated command of any kind, and what one command's effect leaves of another's
// ---------------------------------------------------------------------------------------------------

/// The log-dependent readiness of a gated command: the kind's premises and evidence (a check's byte-counter clause
/// on the lock is `cmd_view_ok`, read at its snapshot). Prewrites are not admitted here (a prewrite's readiness is
/// the transaction's status at the store, to be framed per transaction: a follow-up), nor the kinds outside the gate.
pub open spec fn cmd_ready(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, cmd: Command) -> bool {
    match cmd {
        Command::Commit(c) => commit_ready_core(cfg, si, log, c) && commit_evidence(cfg, si, log, env, others, c), // [PL-2] the contract at the effect
        Command::Cleanup(c) => cleanup_ready(cfg, si, log, c) && abort_evidence(cfg, si, log, env, others, c),
        Command::CheckSecondaryLocks(c) => csl_ready(cfg, si, log, c) && begun(env, c.start_ts.0 as int), // [T3b-3]
        Command::PessimisticRollback(c) => crate::ports::tikv::surface::drivers::pr_ready(cfg, si, c), // [T4c-H3f] no evidence
        Command::TxnHeartBeat(c) => crate::ports::tikv::surface::heartbeat::hb_ready(cfg, si, c), // [HB-4] no evidence
        // [T4c-H3j] the acquire: its request contract and P-1 at the history, the transaction begun
        Command::AcquirePessimisticLock(c) => crate::ports::tikv::surface::drivers::acq_ready(cfg, si, log, c) && begun(env, c.start_ts.0 as int),
        // [PL-6c] the resumed acquire: every item's request contract, the keys distinct, every item's transaction begun
        Command::AcquirePessimisticLockResumed(c) => crate::ports::tikv::surface::resumed::res_static(cfg, si, c.items@)
            && crate::ports::tikv::surface::resumed::res_begun(env, c.items@),
        Command::Rollback(c) => rollback_ready(cfg, si, log, c) && abort_evidence_keys(cfg, si, log, env, others, c.keys@, c.start_ts.0 as int),
        Command::CheckTxnStatus(c) => check_ready_log(cfg, si, log, env, c),
        Command::ResolveLockLite(c) => lite_ready_core(cfg, si, log, env, others, c), // [PL-2]
        // a resolve within the write-size bound (`MAX_TXN_WRITE_SIZE`): it resolves every lock and chains no read phase
        Command::ResolveLock(c) => resolve_ready_core(cfg, si, log, env, others, c) && c.scan_key is None // [PL-2]
            && resolve_keys_cost(c.key_locks@, c.txn_status@, c.key_locks@.len() as int) < crate::ports::tikv::storage::mvcc::MAX_TXN_WRITE_SIZE as int,
        _ => false,
    }
}

/// The keys a command's latch lock covers (`gen_lock`: `Lock::new` over them).
pub open spec fn cmd_keys(cmd: Command) -> Seq<crate::ports::tikv::txn_types::Key> {
    match cmd {
        Command::Commit(c) => c.keys@,
        Command::Cleanup(c) => seq![c.key],
        Command::CheckSecondaryLocks(c) => c.keys@, // [T3b-3]
        Command::PessimisticRollback(c) => c.keys@, // [T4c-H3f] (`gen_lock!(keys: multiple)`)
        Command::TxnHeartBeat(c) => seq![c.primary_key], // [HB-4] (`gen_lock!(primary_key)`)
        Command::AcquirePessimisticLock(c) => Seq::new(c.keys@.len(), |j: int| c.keys@[j].0), // [T4c-H3j] (`gen_lock!(keys: multiple(|x| &x.0))`)
        Command::AcquirePessimisticLockResumed(c) => Seq::new(c.items@.len(), |j: int| c.items@[j].key), // [PL-6c] (`gen_lock!(items: multiple(|x| &x.key))`)
        Command::Rollback(c) => c.keys@,
        Command::CheckTxnStatus(c) => seq![c.primary_key],
        Command::ResolveLockLite(c) => c.resolve_keys@,
        Command::ResolveLock(c) => Seq::new(c.key_locks@.len(), |j: int| c.key_locks@[j].0),
        // [T2-4g] a prewrite's mutations' keys (`gen_lock!(mutations: multiple(|x| x.key()))`)
        Command::Prewrite(c) => Seq::new(c.mutations@.len(), |j: int| c.mutations@[j].spec_key()),
        // [T4c-H3k] (`gen_lock!(mutations: multiple(|(x, _)| x.key()))`)
        Command::PrewritePessimistic(c) => Seq::new(c.mutations@.len(), |j: int| c.mutations@[j].0.spec_key()),
        _ => Seq::empty(),
    }
}

/// The view-dependent premise of a gated command (read at its snapshot).
pub open spec fn cmd_view_ok(cmd: Command, v: MvccView) -> bool {
    &&& cmd_view_bounds(cmd, v)
    &&& cmd_classic(cmd, v)
    &&& cmd_overlap_free(cmd, v) // [T3b-5]
}

/// [PL-9] What the concurrent host still takes of `cmd_view_ok` at a snapshot (host-contract.md §3): the resource bounds
/// and the classic premise, and the overlap freedom of every command but a ticketed commit, whose overlap freedom is
/// proved (`lemma_commit_overlap_free`).
pub open spec fn view_premise(env: Seq<Entry>, cmd: Command, v: MvccView) -> bool {
    &&& cmd_view_bounds(cmd, v)
    &&& cmd_classic(cmd, v)
    &&& (ticketed_commit(env, cmd) || cmd_overlap_free(cmd, v))
}

/// [PL-9] A commit whose commit timestamp is its transaction's TSO ticket (not an async decision).
pub open spec fn ticketed_commit(env: Seq<Entry>, cmd: Command) -> bool {
    cmd is Commit && ticketed(env, cmd->Commit_0.lock_ts.0 as int, cmd->Commit_0.commit_ts.0 as int)
}

/// [PL-9] A ticketed commit's keys hold no rollback record at its commit timestamp: a record there is a spec rollback or
/// a fence of the transaction begun at that timestamp (the Couple; `run_wf`), and a TSO ticket is never a begun
/// transaction's start.
pub proof fn lemma_commit_overlap_free(cfg: TCfg, si: int, h: Seq<Entry>, v: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>, c: Commit)
    requires
        crate::ports::tikv::surface::store::store_inv(cfg, si, h, v),
        crate::ports::tikv::surface::compose_bridge::store_composed(cfg, si, h, env, others, sch),
        crate::ports::tikv::surface::segments::keys_hosted(cfg, si, c.keys@, c.lock_ts.0 as int),
        ticketed(env, c.lock_ts.0 as int, c.commit_ts.0 as int),
    ensures cmd_overlap_free(Command::Commit(c), v),
{
    crate::ports::tikv::surface::compose_bridge::lemma_run_wf(cfg, si, h, env, others, sch);
    let s = replay(h);
    let ev = replay(env);
    let t = c.lock_ts.0 as int;
    let cts = c.commit_ts.0 as int;
    assert forall|j: int| 0 <= j < c.keys@.len() implies !rolls_back(v, (#[trigger] c.keys@[j]).0@, cts) by {
        let kb = c.keys@[j].0@;
        let k = kid(kb);
        assert(is_encoded(kb) && mine(cfg, si, k));
        crate::ports::tikv::surface::codec::axiom_kid(kb);
        if rolls_back(v, kb, cts) {
            assert(rolls_back(v, kof(k), cts));
            assert(s.rollback.contains((cts, k)) || s.fence.contains((cts, k))); // the Couple
            assert(ev.initial_floor.dom().contains(cts)); // `run_wf`: a rollback's or a fence's transaction began
            assert(ev.tickets.dom().contains(t) && ev.tickets[t] == cts);
            assert(false); // `run_wf`: a ticket is never a begun transaction's start
        }
    }
}

/// [PL-9] The snapshot premise from the narrowed one: a ticketed commit's overlap freedom from the store's facts.
pub proof fn lemma_view_ok_of_premise(cfg: TCfg, si: int, h: Seq<Entry>, v: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>, cmd: Command)
    requires
        crate::ports::tikv::surface::store::store_inv(cfg, si, h, v),
        crate::ports::tikv::surface::compose_bridge::store_composed(cfg, si, h, env, others, sch),
        cmd_stable(cfg, si, h, env, others, cmd),
        view_premise(env, cmd, v),
    ensures cmd_view_ok(cmd, v),
{
    if ticketed_commit(env, cmd) {
        let c = cmd->Commit_0;
        assert(commit_static(cfg, si, c));
        lemma_commit_overlap_free(cfg, si, h, v, env, others, sch, c);
        assert(cmd == Command::Commit(c));
    }
}

/// The resource bounds of a gated command at its snapshot.
pub open spec fn cmd_view_bounds(cmd: Command, v: MvccView) -> bool {
    match cmd {
        Command::CheckTxnStatus(c) => check_view_ok(c, v),
        // [T3b-5 step 3c-ii] room in the byte counter for the marks of the keys' async locks (a resource bound, like the check's)
        Command::CheckSecondaryLocks(c) => csl_keys_cost(c.keys@) + crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_marks_cost(c.keys@, v) <= usize::MAX,
        Command::PrewritePessimistic(c) => pp_futs(c, v), // [fix T-4] the own locks' `for_update_ts` below the maximum (was the client contract P-3)
        Command::TxnHeartBeat(c) => crate::ports::tikv::surface::heartbeat::hb_view_ok(c, v), // [HB-4] room for the rewritten lock (a resource bound, like the check's)
        _ => true,
    }
}

/// [fix T-4] A pessimistic request's view premise at its snapshot: its transaction's locks sit at a `for_update_ts` below the
/// maximum (TSO values; the conversion's minimum is computed above the lock's `for_update_ts`, `.next()`). An arithmetic
/// bound, read at the snapshot as the check's byte bound. Until the fix this was the client contract P-3 (findings.md T-4):
/// the request's `for_update_ts` at least each own lock's, because TiKV computed the minimum from the request's alone.
pub open spec fn pp_futs(c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic, v: MvccView) -> bool {
    crate::ports::tikv::storage::txn::own_futs_ok(v, c.start_ts)
}

/// [T3b-5] The overlapped-rollback premises of a command at its snapshot, pending step 3 (the commit's flag path, the
/// abort side's overlapped arms): a commit writes at a version holding no rollback of that timestamp's transaction
/// (`!rolls_back`: TiKV would carry it as the record's flag), a rollback writes at a version holding no commit record
/// (`slot_free`: TiKV would write it as a flag on that record). A host premise (host-contract.md §3), like the byte
/// bound: the readiness proofs read the freshness facts off them and the lock order, no longer off the TSO tickets'
/// uniqueness, which a decided timestamp (T3b-4) breaks.
pub open spec fn cmd_overlap_free(cmd: Command, v: MvccView) -> bool {
    match cmd {
        // [PL-9] narrowed: where the commit writes, a rollback at its timestamp is a protected one over an async lock
        Command::Commit(c) => forall|j: int| 0 <= j < c.keys@.len() ==> commit_overlap_ok(v, (#[trigger] c.keys@[j]).0@, c.lock_ts.0 as int, c.commit_ts.0 as int),
        // [T3b-5 step 3c (C)] the abort side carries no premise: a protected rollback over another transaction's record is the
        // flag, an unprotected one writes nothing
        Command::ResolveLockLite(c) => forall|j: int| 0 <= j < c.resolve_keys@.len() ==> {
            let kb = (#[trigger] c.resolve_keys@[j]).0@;
            if c.commit_ts.0 != 0 { commit_overlap_ok(v, kb, c.start_ts.0 as int, c.commit_ts.0 as int) } else { true } // [PL-9]
        },
        Command::ResolveLock(c) => rl_overlap_free(v, c.key_locks@, c.txn_status@),
        _ => true,
    }
}

/// [PL-9] What a commit still asks of the view at its timestamp: where it writes (its transaction's prewrite lock, the
/// minimum at or below the timestamp), a rollback record at the timestamp is a protected one, over an async lock — the
/// lock's marks then name it (`lock_marks_ok`'s M2') and the commit flags its record. An unprotected record there is what
/// remains assumed: TiKV overwrites it ("a non-protected rollback record is ok to be overwritten", `mvcc/txn.rs`).
pub open spec fn commit_overlap_ok(v: MvccView, kb: Seq<u8>, t: int, cts: int) -> bool {
    lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t
        && !crate::ports::tikv::surface::couple::is_pess_lock(lock_at(v, kb).unwrap())
        && lock_at(v, kb).unwrap().min_commit_ts.0 <= cts && rolls_back(v, kb, cts)
        ==> !crate::ports::tikv::surface::views::plain_rollback(v, kb, cts) && lock_at(v, kb).unwrap().use_async_commit
}

/// [PL-9] The committed keys as a commit's fold needs them (`commit_key_ok`), from the view: no installed record at the
/// commit timestamp (the lock order), and a rollback there marked on the lock (`commit_overlap_ok`, M2').
pub proof fn lemma_commit_marked_from_view(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>,
    keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>)
    requires
        coupled(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)), run_wf(cfg, i, log, env, others),
        start_ts.0 < cts.0,
        commit_chain(v, keys, start_ts, cts, states, outs),
        keys_hosted(cfg, i, keys, start_ts.0 as int),
        run_wf_cp(cfg, i, log, env, others), tx_known(cfg, start_ts.0 as int), commit_evidence_at(cfg, i, log, env, others, start_ts.0 as int, cts.0 as int),
        forall|j: int| 0 <= j < keys.len() && kid((#[trigger] keys[j]).0@) != cfg.c[start_ts.0 as int].primary ==>
            prim_authorized(cfg, i, log, env, others, start_ts.0 as int, cts.0 as int), // [MS-1c]
        forall|j: int| 0 <= j < keys.len() ==> commit_overlap_ok(v, (#[trigger] keys[j]).0@, start_ts.0 as int, cts.0 as int),
        !replay(log).gave_up.contains(start_ts.0 as int), // [PL-2] the client contract
    ensures
        forall|j: int| 0 <= j < keys.len() && outs[j] is Some ==>
            crate::ports::tikv::surface::segments::commit_key_ok(replay(log), v, (#[trigger] keys[j]).0@, cts.0 as int),
{
    let s = replay(log);
    let t = start_ts.0 as int;
    let c = cts.0 as int;
    assert forall|j: int| 0 <= j < keys.len() && outs[j] is Some implies
        crate::ports::tikv::surface::segments::commit_key_ok(s, v, (#[trigger] keys[j]).0@, c) by {
        let kb = keys[j].0@;
        let k = kid(kb);
        assert(commit_outcome(v, kb, start_ts, cts, states[j], states[j + 1], outs[j]));
        let lock = lock_at(v, kb).unwrap();
        assert(lock_at(v, kb) is Some && lock.ts == start_ts && lock.min_commit_ts.0 <= c);
        assert(mine(cfg, i, k) && is_encoded(kb));
        axiom_kid(kb);
        assert(kof(k) == kb);
        assert(lock_at(v, kof(k)) is Some);
        assert(s.locks.dom().contains(k) <==> lock_at(v, kof(k)) is Some);
        assert(s.locks.dom().contains(k));
        assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
        assert(lock_txn(lock) == t);
        assert(s.locks[k] == t);
        assert(!s.installed.dom().contains((t, k)));
        assert(cfg.c[t].keys.contains(k));
        lemma_installed_below_commit(cfg, i, log, v, env, others, k, t, c);
        assert(crate::ports::tikv::surface::couple::fresh_installed(s, k, c));
        if !crate::ports::tikv::surface::couple::is_pess_lock(lock) && rolls_back(v, kb, c) {
            assert(commit_overlap_ok(v, kb, t, c));
            assert(!crate::ports::tikv::surface::views::plain_rollback(v, kb, c) && lock.use_async_commit);
            // the record at `c` is a rollback record: a commit record there would be an installed version at `c`
            let w = write_at(v, kb, c).unwrap();
            if w.write_type != crate::ports::tikv::txn_types::WriteType::Rollback {
                let u = w.start_ts.0 as int;
                assert(crate::ports::tikv::surface::couple::installs(v, kof(k), u, c));
                assert(s.installed.dom().contains((u, k)) && s.installed[(u, k)] == c); // the Couple
                assert(false); // `fresh_installed`
            }
            assert(crate::ports::tikv::txn_types::protected_write(w));
            // M2': a protected rollback at or above an async lock's minimum is marked on it
            assert(v.lock.dom().contains(kb));
            assert(lock == lock_of(v.lock[kb]).unwrap());
            assert(crate::ports::tikv::surface::views::lock_marks_ok(v, kb));
            assert(has_version(v, kb, c) && c >= lock.min_commit_ts.0);
            let jj = choose|jj: int| 0 <= jj < lock.rollback_ts@.len() && (#[trigger] lock.rollback_ts@[jj]).0 as int == c;
            assert(crate::ports::tikv::surface::views::rb_marked(lock.rollback_ts@, c));
        }
    }
}
/// [T3b-5] The resolve's, lock by lock: a commit's key holds no rollback at the commit timestamp, a rollback's key no
/// commit record at the start timestamp.
pub open spec fn rl_overlap_free(v: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>) -> bool {
    forall|j: int| 0 <= j < key_locks.len() ==> {
        let kb = #[trigger] rl_key(key_locks, j);
        if rl_cts(statuses, key_locks, j).0 != 0 { commit_overlap_ok(v, kb, rl_txn(key_locks, j).0 as int, rl_cts(statuses, key_locks, j).0 as int) } // [PL-9]
        else { true } // [T3b-5 step 3c (C)]
    }
}
/// [PL-9] `commit_overlap_ok` reads the key alone.
pub proof fn lemma_commit_overlap_ok_same(v0: MvccView, v1: MvccView, kb: Seq<u8>, t: int, cts: int)
    requires commit_overlap_ok(v0, kb, t, cts), key_same(v0, v1, kb),
    ensures commit_overlap_ok(v1, kb, t, cts),
{
    assert(lock_at(v1, kb) == lock_at(v0, kb));
    assert(has_version(v1, kb, cts) == has_version(v0, kb, cts) && write_at(v1, kb, cts) == write_at(v0, kb, cts));
    assert(rolls_back(v1, kb, cts) == rolls_back(v0, kb, cts));
    assert(crate::ports::tikv::surface::views::plain_rollback(v1, kb, cts) == crate::ports::tikv::surface::views::plain_rollback(v0, kb, cts));
}

/// [T3b-5] The premise reads the command's keys alone: the same at a view agreeing on them.
pub proof fn lemma_overlap_free_same(cmd: Command, v0: MvccView, v1: MvccView)
    requires cmd_overlap_free(cmd, v0), forall|j: int| 0 <= j < cmd_keys(cmd).len() ==> key_same(v0, v1, (#[trigger] cmd_keys(cmd)[j]).0@),
    ensures cmd_overlap_free(cmd, v1),
{
    match cmd {
        Command::Commit(c) => {
            assert forall|j: int| 0 <= j < c.keys@.len() implies commit_overlap_ok(v1, (#[trigger] c.keys@[j]).0@, c.lock_ts.0 as int, c.commit_ts.0 as int) by {
                assert(cmd_keys(cmd)[j] == c.keys@[j]);
                lemma_commit_overlap_ok_same(v0, v1, c.keys@[j].0@, c.lock_ts.0 as int, c.commit_ts.0 as int);
            }
        },
        Command::ResolveLockLite(c) => {
            assert forall|j: int| 0 <= j < c.resolve_keys@.len() implies ({
                let kb = (#[trigger] c.resolve_keys@[j]).0@;
                if c.commit_ts.0 != 0 { commit_overlap_ok(v1, kb, c.start_ts.0 as int, c.commit_ts.0 as int) } else { true }
            }) by {
                assert(cmd_keys(cmd)[j] == c.resolve_keys@[j]);
                if c.commit_ts.0 != 0 { lemma_commit_overlap_ok_same(v0, v1, c.resolve_keys@[j].0@, c.start_ts.0 as int, c.commit_ts.0 as int); }
            }
        },
        Command::ResolveLock(c) => {
            let kl = c.key_locks@;
            let st = c.txn_status@;
            assert forall|j: int| 0 <= j < kl.len() implies ({
                let kb = #[trigger] rl_key(kl, j);
                if rl_cts(st, kl, j).0 != 0 { commit_overlap_ok(v1, kb, rl_txn(kl, j).0 as int, rl_cts(st, kl, j).0 as int) } else { true }
            }) by {
                assert(cmd_keys(cmd)[j] == kl[j].0);
                assert(rl_key(kl, j) == kl[j].0.0@);
                if rl_cts(st, kl, j).0 != 0 { lemma_commit_overlap_ok_same(v0, v1, rl_key(kl, j), rl_txn(kl, j).0 as int, rl_cts(st, kl, j).0 as int); }
            }
        },
        _ => {},
    }
}

/// [T3b-2] The abort side acts on classic locks only, until T3b-4 (`check_txn_status` never rolls back an async lock):
/// the lock at every key a command may roll back is a classic one. Implied by the command's gate (`lemma_classic_of_gate`).
pub open spec fn cmd_classic(cmd: Command, v: MvccView) -> bool {
    match cmd {
        // [T3b-4 step 2b-3] the check: its own async lock stutters unless the client forces the classic path (after its fallback);
        // [T3b-5 step 3c-ii] another transaction's async lock at the key is marked, no premise
        Command::CheckTxnStatus(c) => c.force_sync_commit ==> crate::ports::tikv::surface::views::classic_lock(v, c.primary_key.0@),
        // the client's own cleanup / rollback act on classic locks (its fallback rule, host-contract.md)
        Command::Cleanup(c) => crate::ports::tikv::surface::views::classic_lock(v, c.key.0@),
        Command::Rollback(c) => forall|j: int| 0 <= j < c.keys@.len() ==> crate::ports::tikv::surface::views::classic_lock(v, (#[trigger] c.keys@[j]).0@),
        // [T3b-3, T3b-4 step 2b-3, T3b-5 step 3c-ii] the fence and the resolver's rollbacks: no classic premise (the fence marks a
        // mismatching async lock; the resolver rolls back the transaction's own async locks under the fence, and an unprotected
        // rollback owes no mark)
        _ => true,
    }
}


/// The transactions a command acts for.
pub open spec fn cmd_has_txn(cmd: Command, t: int) -> bool {
    match cmd {
        Command::Commit(c) => t == c.lock_ts.0 as int,
        Command::Cleanup(c) => t == c.start_ts.0 as int,
        Command::CheckSecondaryLocks(c) => t == c.start_ts.0 as int, // [T3b-3]
        Command::PessimisticRollback(c) => t == c.start_ts.0 as int, // [T4c-H3f]
        Command::TxnHeartBeat(c) => t == c.start_ts.0 as int, // [HB-4]
        Command::AcquirePessimisticLock(c) => t == c.start_ts.0 as int, // [T4c-H3j]
        Command::AcquirePessimisticLockResumed(c) => exists|j: int| 0 <= j < c.items@.len() && (#[trigger] c.items@[j]).params.start_ts.0 as int == t, // [PL-6c]
        Command::Rollback(c) => t == c.start_ts.0 as int,
        Command::CheckTxnStatus(c) => t == c.lock_ts.0 as int,
        Command::ResolveLockLite(c) => t == c.start_ts.0 as int,
        Command::ResolveLock(c) => exists|j: int| 0 <= j < c.key_locks@.len() && (#[trigger] rl_txn(c.key_locks@, j)).0 as int == t,
        Command::Prewrite(c) => t == c.start_ts.0 as int, // [T2-4g]
        Command::PrewritePessimistic(c) => t == c.start_ts.0 as int, // [T4c-H3k]
        _ => false,
    }
}
/// Two commands acting for no common transaction (what keeps one's effect out of the other's readiness).
pub open spec fn txns_disjoint(a: Command, b: Command) -> bool {
    forall|t: int| !((#[trigger] cmd_has_txn(a, t)) && cmd_has_txn(b, t))
}

/// [T3b-6c-2] An async-commit prewrite (its secondaries listed), [1PC-4c] or a one-phase one (the fallback's raised
/// records), [T4d-4b] or a pessimistic async one, [T4d-5e] or a pessimistic one-phase one: the effects that install new
/// minima, their own transaction's.
pub open spec fn async_prewrite(cmd: Command) -> bool {
    ||| cmd is Prewrite && (cmd->Prewrite_0.secondary_keys is Some || cmd->Prewrite_0.try_one_pc)
    ||| cmd is PrewritePessimistic && (cmd->PrewritePessimistic_0.secondary_keys is Some || cmd->PrewritePessimistic_0.try_one_pc)
}

/// [1PC-4c] A one-phase prewrite ([T4d-5e] a pessimistic transaction's too).
pub open spec fn onepc_prewrite(cmd: Command) -> bool {
    ||| cmd is Prewrite && cmd->Prewrite_0.try_one_pc
    ||| cmd is PrewritePessimistic && cmd->PrewritePessimistic_0.try_one_pc
}

/// [1PC-4c] The one-phase invariant is kept by a step whose new minima are each its own transaction's
/// (`mins_frame`), when that transaction, if a one-phase one, holds no minimum at its primary afterwards.
pub proof fn lemma_prims_kept(cfg: TCfg, s0: Proj, s1: Proj, e: Command)
    requires
        onepc_prims_ok(cfg, s0), mins_frame(s0, s1, e),
        forall|t: int| #[trigger] cfg.one_pc.contains(t) && tx_known(cfg, t) && async_prewrite(e) && cmd_has_txn(e, t)
            && s1.locks.dom().contains(cfg.c[t].primary) && s1.locks[cfg.c[t].primary] == t ==> !s1.mins.dom().contains(cfg.c[t].primary),
    ensures onepc_prims_ok(cfg, s1),
{
    assert forall|t: int| #[trigger] cfg.one_pc.contains(t) && tx_known(cfg, t) && s1.locks.dom().contains(cfg.c[t].primary)
        && s1.locks[cfg.c[t].primary] == t implies !s1.mins.dom().contains(cfg.c[t].primary) by {
        let p = cfg.c[t].primary;
        if s1.mins.dom().contains(p) {
            if !(async_prewrite(e) && cmd_has_txn(e, s1.locks[p])) {
                assert(s0.mins.dom().contains(p) && s0.locks.dom().contains(p) && s0.locks[p] == t);
            }
        }
    }
}

/// [T3b-6c-2] The minima's frame under an effect: an async lock after was one before, with the same owner
/// (`mins_shrink`: what every chain but one keeps), or it is an async prewrite's own — the effect's transaction's.
/// What keeps the resolvers' fence evidence across the other transactions' effects (`lemma_stable_kept`,
/// `lemma_ready_kept`: the resolver's transaction is not the prewrite's).
pub open spec fn mins_frame(s0: Proj, s1: Proj, e: Command) -> bool {
    forall|k: int| #[trigger] s1.mins.dom().contains(k) && s1.locks.dom().contains(k) ==>
        (s0.mins.dom().contains(k) && s0.locks.dom().contains(k) && s1.locks[k] == s0.locks[k])
        || (async_prewrite(e) && cmd_has_txn(e, s1.locks[k]))
}

pub proof fn lemma_mins_frame_of_shrink(s0: Proj, s1: Proj, e: Command)
    requires crate::ports::tikv::surface::couple::mins_shrink(s0, s1),
    ensures mins_frame(s0, s1, e),
{
}

/// The timestamps an effect of `cmd` writes: the commit timestamps it installs and the transactions it rolls back
/// (`eff_ex_at`: what a `fresh_at` fact must avoid), the commit timestamps it installs (`eff_ex_start`: what a
/// `fresh_start` fact must avoid). An empty request writes nothing.
pub open spec fn eff_ex_at(cmd: Command, x: int) -> bool {
    match cmd {
        Command::Prewrite(c) => c.try_one_pc, // [1PC-4c] a one-phase write commits at the maximum of the minima, unnamed
        Command::PrewritePessimistic(c) => c.try_one_pc, // [T4d-5e]
        Command::Commit(c) => x == c.commit_ts.0 as int,
        Command::Cleanup(c) => x == c.start_ts.0 as int,
        Command::CheckSecondaryLocks(c) => c.keys@.len() > 0 && x == c.start_ts.0 as int, // [T3b-3] the fences at the start timestamp
        Command::Rollback(c) => c.keys@.len() > 0 && x == c.start_ts.0 as int,
        Command::CheckTxnStatus(c) => x == c.lock_ts.0 as int,
        Command::ResolveLockLite(c) => c.resolve_keys@.len() > 0 && (if c.commit_ts.0 != 0 { x == c.commit_ts.0 as int } else { x == c.start_ts.0 as int }),
        Command::ResolveLock(c) => rl_excluded_at(c.key_locks@, c.txn_status@, c.key_locks@.len() as int, x),
        _ => false,
    }
}
pub open spec fn eff_ex_start(cmd: Command, x: int) -> bool {
    match cmd {
        Command::Prewrite(c) => c.try_one_pc, // [1PC-4c]
        Command::PrewritePessimistic(c) => c.try_one_pc, // [T4d-5e]
        Command::Commit(c) => x == c.commit_ts.0 as int,
        Command::ResolveLockLite(c) => c.resolve_keys@.len() > 0 && c.commit_ts.0 != 0 && x == c.commit_ts.0 as int,
        Command::ResolveLock(c) => rl_excluded_start(c.key_locks@, c.txn_status@, c.key_locks@.len() as int, x),
        _ => false,
    }
}

/// [PL-2] A resolve's committed locks are not of transactions their clients gave up (the resolver's status is a commit,
/// which a given-up transaction never has).
pub open spec fn rl_not_given_up(s: Proj, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>) -> bool {
    forall|j: int| 0 <= j < key_locks.len() && crate::ports::tikv::surface::abort::rl_cts(statuses, key_locks, j).0 != 0 ==>
        !s.gave_up.contains((#[trigger] crate::ports::tikv::surface::abort::rl_txn(key_locks, j)).0 as int)
}

/// [PL-2] The client contract at a command's effect (pessimistic.md §5.9): a commit, a resolver's commit and a one-phase
/// write are not of a transaction its client gave up (`BatchRollback` with the primary's lock missing). TiKV's stated
/// assumption ("Rollback is called only if the transaction is known to fail"); the client does not commit after its own
/// rollback, and a resolver commits only on a commit status.
pub open spec fn cmd_not_given_up(cmd: Command, s: Proj) -> bool {
    match cmd {
        Command::Commit(c) => !s.gave_up.contains(c.lock_ts.0 as int),
        Command::ResolveLockLite(c) => c.commit_ts.0 != 0 ==> !s.gave_up.contains(c.start_ts.0 as int),
        Command::ResolveLock(c) => rl_not_given_up(s, c.key_locks@, c.txn_status@),
        Command::Prewrite(c) => c.try_one_pc ==> !s.gave_up.contains(c.start_ts.0 as int),
        Command::PrewritePessimistic(c) => c.try_one_pc ==> !s.gave_up.contains(c.start_ts.0 as int),
        _ => true,
    }
}

/// [PL-2] The client contract at an effect (host-contract.md §4; pessimistic.md §5.9), read by both scheduler hosts as
/// the T9 premises are (`premise_pess_1pc_fresh`): TiKV's stated assumption that a client does not commit a transaction
/// after its own rollback ("Rollback is called only if the transaction is known to fail"), and that a resolver commits
/// only on a commit status. Category 2: the client's to keep.
#[verifier::external_body]
pub proof fn premise_not_given_up(cmd: Command, s: Proj)
    ensures cmd_not_given_up(cmd, s),
{
}

/// [T4c-H3i] A transaction's status and records as an effect leaves them: no commit, no abort and no installed record of `t`
/// appears.
pub open spec fn txn_kept(s0: Proj, s1: Proj, t: int) -> bool {
    &&& s1.commits.dom().contains(t) ==> s0.commits.dom().contains(t)
    &&& s1.aborted.contains(t) ==> s0.aborted.contains(t)
    &&& forall|k: int| #[trigger] s1.installed.dom().contains((t, k)) ==> s0.installed.dom().contains((t, k))
}

/// [T4c-H3i] The transaction frame from the effect's own frames: a commit, an abort or a record appears for the effect's
/// transactions alone.
pub proof fn lemma_txn_kept_of(s0: Proj, s1: Proj, e: Command)
    requires
        forall|t: int| #[trigger] s1.commits.dom().contains(t) && !cmd_has_txn(e, t) ==> s0.commits.dom().contains(t),
        forall|t: int| #[trigger] s1.aborted.contains(t) && !cmd_has_txn(e, t) ==> s0.aborted.contains(t),
        forall|p: (int, int)| #[trigger] s1.installed.dom().contains(p) && !cmd_has_txn(e, p.0) ==> s0.installed.dom().contains(p),
    ensures forall|t: int| !(#[trigger] cmd_has_txn(e, t)) ==> txn_kept(s0, s1, t),
{
    assert forall|t: int| !(#[trigger] cmd_has_txn(e, t)) implies txn_kept(s0, s1, t) by {
        assert forall|k: int| #[trigger] s1.installed.dom().contains((t, k)) implies s0.installed.dom().contains((t, k)) by {
            assert(s1.installed.dom().contains((t, k)) && !cmd_has_txn(e, (t, k).0));
        }
    }
}

/// What an effect of `e` leaves of the log facts a readiness reads: every key's freshness at the timestamps it did
/// not write, and the evidence fields (the segment lemmas' frame clauses, `segments.rs` / `abort.rs`).
pub open spec fn log_frame(s0: Proj, s1: Proj, e: Command) -> bool {
    &&& forall|k2: int, c2: int| !eff_ex_at(e, c2) && #[trigger] fresh_at(s0, k2, c2) ==> fresh_at(s1, k2, c2)
    &&& forall|k2: int, t2: int| !eff_ex_start(e, t2) && #[trigger] fresh_start(s0, k2, t2) ==> fresh_start(s1, k2, t2)
    &&& s1.abort_auth == s0.abort_auth
    // [T3b-4 step 2b] the decision evidence; [1PC-4c] a one-phase write adds its own (the store decides), every other
    // effect leaves it
    &&& forall|t: int| #[trigger] s0.commit_auth.dom().contains(t) ==> s1.commit_auth.dom().contains(t) && s1.commit_auth[t] == s0.commit_auth[t]
    &&& forall|t: int| #[trigger] s0.decided.dom().contains(t) ==> s1.decided.dom().contains(t) && s1.decided[t] == s0.decided[t]
    &&& !onepc_prewrite(e) ==> s1.commit_auth == s0.commit_auth && s1.decided == s0.decided
    // [T3b-4 step 2b-3] the fences only grow; [T3b-6c-2] no async lock appears but an async prewrite's own: what keeps
    // the resolver's fence evidence
    &&& forall|p: (int, int)| #[trigger] s0.fence.contains(p) ==> s1.fence.contains(p)
    &&& mins_frame(s0, s1, e)
    // [T4c-H3i] the transactions the effect does not act for keep their status and records
    &&& forall|t: int| !(#[trigger] cmd_has_txn(e, t)) ==> txn_kept(s0, s1, t)
}

/// [T3b-4 step 2b] A command whose commits are the TSO's tickets (the classic host's live commands): what the
/// kept-readiness proofs need, since a decided timestamp may coincide with another transaction's commit timestamp
/// (the exclusions of `log_frame` are by timestamp).
pub open spec fn cmd_ticketed(env: Seq<Entry>, cmd: Command) -> bool {
    match cmd {
        Command::Commit(c) => ticketed(env, c.lock_ts.0 as int, c.commit_ts.0 as int),
        Command::ResolveLockLite(c) => c.commit_ts.0 != 0 ==> ticketed(env, c.start_ts.0 as int, c.commit_ts.0 as int),
        Command::ResolveLock(c) => forall|j: int| 0 <= j < c.key_locks@.len() && (#[trigger] rl_cts(c.txn_status@, c.key_locks@, j)).0 != 0 ==>
            ticketed(env, rl_txn(c.key_locks@, j).0 as int, rl_cts(c.txn_status@, c.key_locks@, j).0 as int),
        _ => true,
    }
}

/// A decided-against transaction began (the TSO's `Begin`; [GC] not necessarily above the safe point, which is what
/// `begun` now also says): the evidence of a rollback at a key (`abort_evidence_keys`' clause).
proof fn lemma_abort_key_begun(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, k: int, t: int)
    requires
        run_wf(cfg, si, log, env, others), tx_known(cfg, t),
        k == cfg.c[t].primary ==> begun(env, t),
        // [T3b-4 step 2b-3] or fenced; [MS-1c] the authority at the primary's store, a fence at any store
        k != cfg.c[t].primary ==> prim_abort_auth(cfg, si, log, env, others, t) || replay(env).cancelled.contains(t) || fenced_any(cfg, si, log, env, others, t),
    ensures replay(env).initial_floor.dom().contains(t),
{
    if k != cfg.c[t].primary {
        if prim_abort_auth(cfg, si, log, env, others, t) {
            let j = crate::protocol::TiKV::ghost_log::primary_home(cfg, t);
            assert(cfg.c[t].keys.contains(cfg.c[t].primary)); // `config_ok`
            assert(0 <= j < cfg.n); // `tcfg_ok` (`run_wf`)
            assert(replay(store_log(cfg, si, log, others, j)).abort_auth.contains(t));
        } else if fenced_any(cfg, si, log, env, others, t) {
            let j = choose|j: int| 0 <= j < cfg.n && fenced_at(#[trigger] store_log(cfg, si, log, others, j), t);
            let k2 = choose|k2: int| #[trigger] replay(store_log(cfg, si, log, others, j)).fence.contains((t, k2));
        }
    }
}

/// [MS-1c] Under an effect's frame (`log_frame`: the abort authority as it was, the commit authority and the decisions
/// growing, the fences growing) the evidence of a transaction is kept, wherever its primary is.
pub proof fn lemma_evidence_kept_frame(cfg: TCfg, si: int, log0: Seq<Entry>, log1: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, t: int, cts: int)
    requires
        replay(log1).abort_auth == replay(log0).abort_auth,
        forall|u: int| #[trigger] replay(log0).commit_auth.dom().contains(u) ==> replay(log1).commit_auth.dom().contains(u) && replay(log1).commit_auth[u] == replay(log0).commit_auth[u],
        forall|u: int| #[trigger] replay(log0).decided.dom().contains(u) ==> replay(log1).decided.dom().contains(u) && replay(log1).decided[u] == replay(log0).decided[u],
        forall|p: (int, int)| #[trigger] replay(log0).fence.contains(p) ==> replay(log1).fence.contains(p),
    ensures
        prim_authorized(cfg, si, log0, env, others, t, cts) ==> prim_authorized(cfg, si, log1, env, others, t, cts),
        prim_abort_auth(cfg, si, log1, env, others, t) == prim_abort_auth(cfg, si, log0, env, others, t),
        prim_decided_at(cfg, si, log0, env, others, t, cts) ==> prim_decided_at(cfg, si, log1, env, others, t, cts),
        crate::ports::tikv::surface::compose_bridge::commit_evidence_at(cfg, si, log0, env, others, t, cts) ==> crate::ports::tikv::surface::compose_bridge::commit_evidence_at(cfg, si, log1, env, others, t, cts),
        fenced_any(cfg, si, log0, env, others, t) ==> fenced_any(cfg, si, log1, env, others, t),
{
    assert forall|u: int, c: int| #[trigger] authorized(log0, u, c) implies authorized(log1, u, c) by {}
    assert forall|u: int, c: int| #[trigger] crate::ports::tikv::surface::couple::decided_at(replay(log0), u, c) implies crate::ports::tikv::surface::couple::decided_at(replay(log1), u, c) by {}
    lemma_prim_evidence_kept(cfg, si, log0, log1, env, others, t, cts);
    lemma_fenced_any_grows(cfg, si, log0, log1, env, others, t);
}

/// A begun transaction's ticket (`cts`) is not what `e` writes as a timestamp of another transaction: not a commit
/// timestamp `e` installs (the tickets are injective, and `e` acts for other transactions) and not a transaction `e`
/// rolls back (a ticket is never a begun transaction's timestamp, and `e`'s transactions began).
pub proof fn lemma_not_excluded_at(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, e: Command, t: int, cts: int)
    requires run_wf(cfg, si, log, env, others), cmd_ready(cfg, si, log, env, others, e), cmd_ticketed(env, e), !cmd_has_txn(e, t), ticketed(env, t, cts), // [T3b-4 step 2b] `e`'s commits ticketed
    ensures !eff_ex_at(e, cts),
{
    let ev = replay(env);
    if eff_ex_at(e, cts) {
        match e {
            Command::Commit(c) => {
                let te = c.lock_ts.0 as int;
                assert(ticketed(env, te, c.commit_ts.0 as int));
                assert(te == t);
            },
            Command::Cleanup(c) => {
                let te = c.start_ts.0 as int;
                lemma_abort_key_begun(cfg, si, log, env, others, kid(c.key.0@), te);
                assert(ev.tickets[t] != te);
            },
            Command::CheckSecondaryLocks(c) => { // [T3b-3]
                let te = c.start_ts.0 as int;
                assert(begun(env, te));
                assert(ev.tickets[t] != te);
            },
            Command::Rollback(c) => {
                let te = c.start_ts.0 as int;
                lemma_abort_key_begun(cfg, si, log, env, others, kid(c.keys@[0].0@), te);
                assert(ev.tickets[t] != te);
            },
            Command::CheckTxnStatus(c) => {
                let te = c.lock_ts.0 as int;
                assert(ev.tickets[t] != te);
            },
            Command::ResolveLockLite(c) => {
                let te = c.start_ts.0 as int;
                if c.commit_ts.0 != 0 {
                    assert(ticketed(env, te, c.commit_ts.0 as int));
                    assert(te == t);
                } else {
                    lemma_abort_key_begun(cfg, si, log, env, others, kid(c.resolve_keys@[0].0@), te);
                    assert(ev.tickets[t] != te);
                }
            },
            Command::ResolveLock(c) => {
                let kl = c.key_locks@;
                let st = c.txn_status@;
                let j = choose|j: int| 0 <= j < kl.len() && ((#[trigger] rl_cts(st, kl, j)).0 != 0 && rl_cts(st, kl, j).0 as int == cts
                    || rl_cts(st, kl, j).0 == 0 && rl_txn(kl, j).0 as int == cts);
                let tj = rl_txn(kl, j).0 as int;
                assert(rl_key(kl, j) == kl[j].0.0@);
                assert(resolve_evidence_at(cfg, si, log, env, others, kl, st, j));
                if rl_cts(st, kl, j).0 != 0 {
                    assert(ticketed(env, tj, rl_cts(st, kl, j).0 as int));
                    assert(tj == t);
                    assert(cmd_has_txn(e, t));
                } else {
                    lemma_abort_key_begun(cfg, si, log, env, others, kid(rl_key(kl, j)), tj);
                    assert(ev.tickets[t] != tj);
                }
            },
            _ => {},
        }
    }
}

/// A begun transaction's timestamp is not a commit timestamp `e` installs.
pub proof fn lemma_not_excluded_start(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, e: Command, t: int)
    requires run_wf(cfg, si, log, env, others), cmd_ready(cfg, si, log, env, others, e), cmd_ticketed(env, e), replay(env).initial_floor.dom().contains(t), // [T3b-4 step 2b] [GC] began
    ensures !eff_ex_start(e, t),
{
    let ev = replay(env);
    if eff_ex_start(e, t) {
        match e {
            Command::Commit(c) => { assert(ticketed(env, c.lock_ts.0 as int, c.commit_ts.0 as int)); },
            Command::ResolveLockLite(c) => { assert(ticketed(env, c.start_ts.0 as int, c.commit_ts.0 as int)); },
            Command::ResolveLock(c) => {
                let kl = c.key_locks@;
                let st = c.txn_status@;
                let j = choose|j: int| 0 <= j < kl.len() && (#[trigger] rl_cts(st, kl, j)).0 != 0 && rl_cts(st, kl, j).0 as int == t;
                assert(rl_key(kl, j) == kl[j].0.0@);
                assert(resolve_evidence_at(cfg, si, log, env, others, kl, st, j));
                assert(ticketed(env, rl_txn(kl, j).0 as int, rl_cts(st, kl, j).0 as int));
            },
            _ => {},
        }
    }
}

/// The readiness of a live command `x` survives the effect of another live command `e` acting for other
/// transactions: its freshness facts are at its own timestamps, which `e` does not write; its evidence fields are
/// untouched.
pub proof fn lemma_ready_kept(cfg: TCfg, si: int, log0: Seq<Entry>, log1: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, x: Command, e: Command)
    requires
        run_wf(cfg, si, log0, env, others), cmd_ready(cfg, si, log0, env, others, x), cmd_ready(cfg, si, log0, env, others, e), txns_disjoint(x, e),
        cmd_ticketed(env, x), cmd_ticketed(env, e), // [T3b-4 step 2b] the classic host: both commands' commits are TSO tickets
        log_frame(replay(log0), replay(log1), e),
    ensures cmd_ready(cfg, si, log1, env, others, x),
{
    let s0 = replay(log0);
    let s1 = replay(log1);
    match x {
        Command::Commit(c) => {
            let t = c.lock_ts.0 as int;
            let cts = c.commit_ts.0 as int;
            assert(cmd_has_txn(x, t));
            assert(ticketed(env, t, cts)); // [T3b-4 step 2b] `cmd_ticketed`
            lemma_not_excluded_at(cfg, si, log0, env, others, e, t, cts);
            assert forall|j: int| 0 <= j < c.keys@.len() implies fresh_at(s1, kid((#[trigger] c.keys@[j]).0@), cts) by {
                assert(fresh_at(s0, kid(c.keys@[j].0@), cts));
            }
            assert(commit_ready_core(cfg, si, log1, c));
            assert(commit_evidence(cfg, si, log1, env, others, c));
        },
        Command::Cleanup(c) => {
            assert(cleanup_ready(cfg, si, log1, c)); // [T3b-5 step 3c-i] no freshness of the projection to keep
            assert(abort_evidence(cfg, si, log1, env, others, c));
        },
        Command::CheckSecondaryLocks(c) => { // [T3b-3]
            assert(csl_ready(cfg, si, log1, c));
        },
        // [T4c-H3j] P-1 kept: the effect acts for another transaction (the transaction frame, `txn_kept`)
        Command::AcquirePessimisticLock(c) => {
            let t = c.start_ts.0 as int;
            assert(cmd_has_txn(x, t));
            assert(!cmd_has_txn(e, t));
            assert(txn_kept(s0, s1, t));
            assert(crate::ports::tikv::surface::drivers::acq_ready(cfg, si, log1, c));
        },
        Command::Rollback(c) => {
            let t = c.start_ts.0 as int;
            assert(rollback_ready(cfg, si, log1, c));
            lemma_evidence_kept_frame(cfg, si, log0, log1, env, others, t, 0); // [MS-1c]
            assert(abort_evidence_keys(cfg, si, log1, env, others, c.keys@, t));
        },
        Command::CheckTxnStatus(c) => {
            assert(check_ready_log(cfg, si, log1, env, c));
        },
        Command::ResolveLockLite(c) => {
            let t = c.start_ts.0 as int;
            let cts = c.commit_ts.0 as int;
            assert(cmd_has_txn(x, t));
            if c.commit_ts.0 != 0 {
                assert(ticketed(env, t, cts)); // [T3b-4 step 2b] `cmd_ticketed`
                lemma_not_excluded_at(cfg, si, log0, env, others, e, t, cts);
                assert forall|j: int| 0 <= j < c.resolve_keys@.len() implies fresh_at(s1, kid((#[trigger] c.resolve_keys@[j]).0@), cts) by {
                    assert(fresh_at(s0, kid(c.resolve_keys@[j].0@), cts));
                }
            } else {
                // [T3b-4 step 2b-3] [C-2] the resolver's evidence is kept: the authority is untouched, a fence stays
                lemma_evidence_kept_frame(cfg, si, log0, log1, env, others, t, 0); // [MS-1c]
                assert(resolver_abort_evidence_keys(cfg, si, log1, env, others, c.resolve_keys@, t));
            }
            assert(lite_ready_core(cfg, si, log1, env, others, c));
        },
        Command::ResolveLock(c) => {
            let kl = c.key_locks@;
            let st = c.txn_status@;
            assert forall|j: int| 0 <= j < kl.len() implies ({
                let k = kid(#[trigger] rl_key(kl, j));
                if rl_cts(st, kl, j).0 != 0 { fresh_at(s1, k, rl_cts(st, kl, j).0 as int) }
                else { true }
            }) by {
                let k = kid(rl_key(kl, j));
                let tj = rl_txn(kl, j).0 as int;
                assert(cmd_has_txn(x, tj));
                assert(resolve_evidence_at(cfg, si, log0, env, others, kl, st, j));
                if rl_cts(st, kl, j).0 != 0 {
                    let cj = rl_cts(st, kl, j).0 as int;
                    assert(ticketed(env, tj, cj));
                    lemma_not_excluded_at(cfg, si, log0, env, others, e, tj, cj);
                    assert(fresh_at(s0, k, cj));
                } else {
                    lemma_abort_key_begun(cfg, si, log0, env, others, k, tj);
                    lemma_not_excluded_start(cfg, si, log0, env, others, e, tj);
                }
            }
            assert(rl_fresh(s1, kl, st, 0));
            // [T3b-6c-2] no async lock of the resolved transactions appears (an async prewrite's is its own transaction's)
            assert forall|j: int, k2: int| 0 <= j < kl.len() && #[trigger] async_own_proj(log1, k2, rl_txn(kl, j).0 as int) implies
                async_own_proj(log0, k2, rl_txn(kl, j).0 as int) by {
                let tj = rl_txn(kl, j).0 as int;
                assert(cmd_has_txn(x, tj));
                assert(!cmd_has_txn(e, tj));
            }
            lemma_resolve_evidence_frame(cfg, si, log0, log1, env, others, kl, st, kl.len() as int);
            assert(resolve_evidence(cfg, si, log1, env, others, kl, st, kl.len() as int));
            assert(resolve_ready_core(cfg, si, log1, env, others, c));
        },
        _ => {},
    }
}


// ---------------------------------------------------------------------------------------------------
// [T2-4e] Freshness as a current check: what the view the code checked says of the history
// ---------------------------------------------------------------------------------------------------

/// [T4c] An installed version of a key the transaction locks sits below the transaction's commit timestamp: at or below
/// the lock's conflict point (`run_wf`'s lock order), which is the start or, for a converted pessimistic lock, below the
/// ticket or the decision (`run_wf_cp`; the transaction is not aborted: the Couple at its primary, the commit
/// authority at a secondary).
pub proof fn lemma_installed_below_commit(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, k: int, t: int, c: int)
    requires
        couple(cfg, i, v, replay(log)), run_wf(cfg, i, log, env, others), run_wf_cp(cfg, i, log, env, others),
        mine(cfg, i, k), tx_known(cfg, t), cfg.c[t].keys.contains(k),
        replay(log).locks.dom().contains(k), replay(log).locks[k] == t, t < c,
        commit_evidence_at(cfg, i, log, env, others, t, c),
        k != cfg.c[t].primary ==> prim_authorized(cfg, i, log, env, others, t, c), // [MS-1c] the primary's store's authority
        k == cfg.c[t].primary ==> !replay(log).gave_up.contains(t), // [PL-2] the client contract
    ensures forall|u: int| #[trigger] replay(log).installed.dom().contains((u, k)) ==> replay(log).installed[(u, k)] < c,
{
    let s = replay(log);
    let pp = prim_proj(cfg, i, log, env, others, t);
    if k == cfg.c[t].primary {
        assert(crate::protocol::TiKV::ghost_log::primary_home(cfg, t) == i);
        assert(prim_log(cfg, i, log, env, others, t) == log);
        assert(s.locks.dom().contains(cfg.c[t].primary) && s.locks[cfg.c[t].primary] == t);
        // [PL-2] the Couple: the lock on an aborted transaction's primary is a given-up transaction's; the contract excludes it
        assert(!s.gave_up.contains(t));
        assert(!s.aborted.contains(t));
        assert(!pp.aborted.contains(t));
    } else {
        assert(pp.commit_auth.dom().contains(t)); // `prim_authorized`
        assert(!pp.aborted.contains(t)); // `run_wf_cp`: the authority is a committed transaction's
    }
    assert forall|u: int| #[trigger] s.installed.dom().contains((u, k)) implies s.installed[(u, k)] < c by {
        assert(s.installed[(u, k)] <= proj_cpt(s, s.locks[k], k));
        if s.cp.dom().contains((t, k)) {
            if ticketed(env, t, c) {
                assert(replay(env).tickets.dom().contains(t));
                assert(s.cp[(t, k)] < replay(env).tickets[t]);
            } else {
                assert(prim_decided_at(cfg, i, log, env, others, t, c));
                assert(pp.decided.dom().contains(t) && pp.decided[t] == c);
                assert(s.cp[(t, k)] < pp.decided[t]);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// [T2-4e] The stable part of readiness: what travels from the arrival (the kind's static premises and its
// evidence; nothing another command's effect can spend), and the freshness derived at the effect
// ---------------------------------------------------------------------------------------------------

/// The commit's premises without the keys' freshness.
pub open spec fn commit_static(cfg: TCfg, i: int, c: Commit) -> bool {
    &&& keys_hosted(cfg, i, c.keys@, c.lock_ts.0 as int) && tx_known(cfg, c.lock_ts.0 as int)
    &&& c.lock_ts.0 < c.commit_ts.0
    &&& commit_keys_cost(c.keys@) <= usize::MAX
}
/// The cleanup's, without the key's freshness.
/// [T3b-3] The stable part of a check-secondary-locks request: its keys hosted secondaries of a known transaction, the
/// start timestamp a TSO one, the byte counter's room.
pub open spec fn csl_static(cfg: TCfg, i: int, c: CheckSecondaryLocks) -> bool {
    let t = c.start_ts.0 as int;
    &&& csl_hosted(cfg, i, c.keys@, t) && tx_known(cfg, t) && c.start_ts.0 > 0
    &&& csl_keys_cost(c.keys@) <= usize::MAX
}
/// [T3b-3] Its readiness: the stable part and each key's freshness for the start timestamp.
pub open spec fn csl_ready(cfg: TCfg, i: int, log: Seq<Entry>, c: CheckSecondaryLocks) -> bool {
    &&& csl_static(cfg, i, c) // [T3b-5 step 3c-i] no freshness of the projection: the overlapped write is admitted
}

pub open spec fn cleanup_static(cfg: TCfg, i: int, c: Cleanup) -> bool {
    let t = c.start_ts.0 as int;
    let k = kid(c.key.0@);
    &&& is_encoded(c.key.0@) && mine(cfg, i, k) && tx_known(cfg, t) && cfg.c[t].keys.contains(k) && c.start_ts.0 > 0
    &&& rollback_cost(c.key.0@) <= usize::MAX
}
/// The rollback's, without the keys' freshness.
pub open spec fn rollback_static(cfg: TCfg, i: int, c: Rollback) -> bool {
    let t = c.start_ts.0 as int;
    &&& keys_hosted(cfg, i, c.keys@, t) && tx_known(cfg, t) && c.start_ts.0 > 0
    &&& rollback_keys_cost(c.keys@) <= usize::MAX
}
/// The check's, without the primary's freshness.
pub open spec fn check_static(cfg: TCfg, i: int, env: Seq<Entry>, c: CheckTxnStatus) -> bool {
    let t = c.lock_ts.0 as int;
    let k = kid(c.primary_key.0@);
    &&& is_encoded(c.primary_key.0@) && mine(cfg, i, k) && tx_known(cfg, t) && k == cfg.c[t].primary && c.lock_ts.0 > 0
    &&& rollback_cost(c.primary_key.0@) <= usize::MAX
    &&& begun(env, t)
}

/// [T2-4e] The lite resolve's premises without the keys' freshness (`lite_ready` minus its `fresh_at` / `fresh_start`).
pub open spec fn lite_static(cfg: TCfg, i: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, c: ResolveLockLite) -> bool {
    let t = c.start_ts.0 as int;
    let cts = c.commit_ts.0 as int;
    &&& keys_hosted(cfg, i, c.resolve_keys@, t) && tx_known(cfg, t) && c.start_ts.0 > 0
    &&& if c.commit_ts.0 != 0 {
        &&& c.start_ts.0 < c.commit_ts.0
        &&& commit_keys_cost(c.resolve_keys@) <= usize::MAX
        &&& begun(env, t) && commit_evidence_at(cfg, i, log, env, others, t, cts) // [T3b-4 step 2b]
        &&& forall|j: int| 0 <= j < c.resolve_keys@.len() && kid((#[trigger] c.resolve_keys@[j]).0@) != cfg.c[t].primary ==> prim_authorized(cfg, i, log, env, others, t, cts) // [MS-1c]
    } else {
        &&& rollback_keys_cost(c.resolve_keys@) <= usize::MAX
        &&& resolver_abort_evidence_keys(cfg, i, log, env, others, c.resolve_keys@, t) // [T3b-4 step 2b-3] the resolver's: the fence admitted
    }
}

/// [T2-4e] The resolve's premises without the locks' freshness (`resolve_ready` minus `rl_fresh`).
pub open spec fn resolve_static(cfg: TCfg, i: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, c: ResolveLock) -> bool {
    &&& rl_hosted(cfg, i, c.key_locks@, c.txn_status@)
    &&& forall|j: int| 0 <= j < c.key_locks@.len() ==> (#[trigger] c.key_locks@[j]).1.lock_type != LockType::Pessimistic
    &&& resolve_keys_cost(c.key_locks@, c.txn_status@, c.key_locks@.len() as int) <= usize::MAX
    &&& resolve_evidence(cfg, i, log, env, others, c.key_locks@, c.txn_status@, c.key_locks@.len() as int)
}

/// [1PC-4c] A one-phase prewrite's premises without freshness: `prewrite_static`'s, but one-phase (no secondaries,
/// at least one mutation, the byte counter's room for the commit records too) and of a one-phase transaction whose
/// request is all of it (`onepc_req_cover`) without a `CheckNotExists` (`onepc_muts_ok`).
pub open spec fn prewrite_static_1pc(cfg: TCfg, i: int, c: Prewrite) -> bool {
    let p = c.spec_prewriter(arbitrary());
    let t = c.start_ts.0 as int;
    &&& muts_hosted(cfg, i, c.mutations@, t) && tx_known(cfg, t)
    &&& floor_of(c.start_ts, c.min_commit_ts) == cfg.c[t].initial_floor
    &&& kid(crate::ports::tikv::surface::codec::enc_key(p.primary@)) == cfg.c[t].primary
    &&& c.start_ts.0 > 0 && c.start_ts.0 < u64::MAX && c.lock_ttl < TTL_BOUND
    &&& p.kind.optimistic() && !p.kind.skips()
    &&& p.try_one_pc && p.secondary_keys is None && p.mutations@.len() > 0 && p.assertion_level == AssertionLevel::Off
    &&& cfg.one_pc.contains(t) && onepc_req_cover(cfg, c.mutations@, t) && onepc_muts_ok(c.mutations@)
    &&& !cfg.pessimistic.contains(t) // [T4c] the client contract: an optimistic request is an optimistic transaction's
    &&& !features_enabled()
    &&& forall|j: int| 0 <= j < p.mutations@.len() ==> is_encoded((#[trigger] p.mutations@[j]).spec_mutation().spec_key().0@)
        && !(p.mutations@[j].spec_mutation() is SharedLock)
    &&& forall|j: int, j2: int| 0 <= j < j2 < p.mutations@.len() ==>
        (#[trigger] p.mutations@[j]).spec_mutation().spec_key().0@ != (#[trigger] p.mutations@[j2]).spec_mutation().spec_key().0@
    &&& forall|j: int| 0 <= j < p.mutations@.len() ==>
        (#[trigger] p.mutations@[j]).spec_action() == PrewriteRequestPessimisticAction::SkipPessimisticCheck
        && p.mutations@[j].spec_expected_for_update_ts() is None
    &&& forall|ms: Seq<Mutation>| #[trigger] ms.to_multiset() == p.mutations@.to_multiset() ==>
        prewrite_keys_cost(muts::<Optimistic>(ms), p.primary@, p.secondary_keys) <= usize::MAX
        && prewrite_keys_cost_1pc(muts::<Optimistic>(ms), p.primary@) <= usize::MAX
}

/// [T2-4g] The prewrite's premises without the keys' freshness: the request's shape (`prewriter_gate`'s static
/// clauses: optimistic, [T3b-6c-2] secondaries admitted, no 1PC, the mutations encoded, distinct, plain, within the
/// byte counter in any order), the mutations hosted for a known transaction, the floor, the TTL bound.
pub open spec fn prewrite_static(cfg: TCfg, i: int, c: Prewrite) -> bool {
    let p = c.spec_prewriter(arbitrary());
    &&& muts_hosted(cfg, i, c.mutations@, c.start_ts.0 as int) && tx_known(cfg, c.start_ts.0 as int)
    &&& floor_of(c.start_ts, c.min_commit_ts) == cfg.c[c.start_ts.0 as int].initial_floor
    // [T3b-5 step 3c (C)] the client contract: the request's primary is the transaction's (the lock on it names the key)
    &&& kid(crate::ports::tikv::surface::codec::enc_key(p.primary@)) == cfg.c[c.start_ts.0 as int].primary
    &&& c.start_ts.0 > 0 && c.start_ts.0 < u64::MAX && c.lock_ttl < TTL_BOUND
    &&& p.kind.optimistic() && !p.kind.skips()
    &&& !p.try_one_pc && p.assertion_level == AssertionLevel::Off // [T3b-6c-2] secondaries admitted (an async-commit request)
    // [1PC-3] the client contract on the protocol: a one-phase transaction's requests are one-phase ones
    &&& !cfg.one_pc.contains(c.start_ts.0 as int)
    &&& !cfg.pessimistic.contains(c.start_ts.0 as int) // [T4c] the client contract: an optimistic request is an optimistic transaction's
    &&& !features_enabled()
    &&& forall|j: int| 0 <= j < p.mutations@.len() ==> is_encoded((#[trigger] p.mutations@[j]).spec_mutation().spec_key().0@)
        && !(p.mutations@[j].spec_mutation() is SharedLock)
    &&& forall|j: int, j2: int| 0 <= j < j2 < p.mutations@.len() ==>
        (#[trigger] p.mutations@[j]).spec_mutation().spec_key().0@ != (#[trigger] p.mutations@[j2]).spec_mutation().spec_key().0@
    &&& forall|j: int| 0 <= j < p.mutations@.len() ==>
        (#[trigger] p.mutations@[j]).spec_action() == PrewriteRequestPessimisticAction::SkipPessimisticCheck
        && p.mutations@[j].spec_expected_for_update_ts() is None
    &&& forall|ms: Seq<Mutation>| #[trigger] ms.to_multiset() == p.mutations@.to_multiset() ==>
        prewrite_keys_cost(muts::<Optimistic>(ms), p.primary@, p.secondary_keys) <= usize::MAX
}

/// A command's readiness with its freshness facts dropped: the kind's static premises and its evidence. Stable
/// under every effect (`log_frame` keeps the evidence fields) and every environment event (they only grow).
pub open spec fn cmd_stable(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, cmd: Command) -> bool {
    match cmd {
        Command::Commit(c) => commit_static(cfg, si, c) && commit_evidence(cfg, si, log, env, others, c),
        Command::Cleanup(c) => cleanup_static(cfg, si, c) && abort_evidence(cfg, si, log, env, others, c),
        Command::CheckSecondaryLocks(c) => csl_static(cfg, si, c) && begun(env, c.start_ts.0 as int), // [T3b-3]
        Command::PessimisticRollback(c) => crate::ports::tikv::surface::drivers::pr_ready(cfg, si, c), // [T4c-H3f] static: it reads no history
        Command::TxnHeartBeat(c) => crate::ports::tikv::surface::heartbeat::hb_ready(cfg, si, c), // [HB-4] static: it reads no history
        // [T4c-H3j] the acquire's static premises ([PL-2] all its readiness: P-1 is withdrawn)
        Command::AcquirePessimisticLock(c) => crate::ports::tikv::surface::segments::acq_static(cfg, si, c.keys@, c.start_ts, c.primary@, c.lock_ttl, c.for_update_ts,
            c.min_commit_ts) && begun(env, c.start_ts.0 as int),
        // [PL-6c] the resumed acquire's static premises (all its readiness, as the acquire's)
        Command::AcquirePessimisticLockResumed(c) => crate::ports::tikv::surface::resumed::res_static(cfg, si, c.items@)
            && crate::ports::tikv::surface::resumed::res_begun(env, c.items@),
        Command::Rollback(c) => rollback_static(cfg, si, c) && abort_evidence_keys(cfg, si, log, env, others, c.keys@, c.start_ts.0 as int),
        Command::CheckTxnStatus(c) => check_static(cfg, si, env, c),
        Command::ResolveLockLite(c) => lite_static(cfg, si, log, env, others, c),
        // [T2-4g]; [1PC-4c] or a one-phase request, its transaction not given up on (the store decides it)
        Command::Prewrite(c) => (prewrite_static(cfg, si, c) || (prewrite_static_1pc(cfg, si, c) && !replay(env).cancelled.contains(c.start_ts.0 as int)))
            && begun(env, c.start_ts.0 as int),
        // [T4c-H3k] a pessimistic prewrite: its static premises (it reads no history), the transaction begun
        Command::PrewritePessimistic(c) => pp_ready(cfg, si, c) && begun(env, c.start_ts.0 as int)
            && (c.try_one_pc ==> !replay(env).cancelled.contains(c.start_ts.0 as int)), // [T4d-5e] (`prewrite_static_1pc`'s)
        Command::ResolveLock(c) => resolve_static(cfg, si, log, env, others, c) && c.scan_key is None
            && resolve_keys_cost(c.key_locks@, c.txn_status@, c.key_locks@.len() as int) < crate::ports::tikv::storage::mvcc::MAX_TXN_WRITE_SIZE as int,
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------------
// [CS-2] The paper's IOMatch (§4.2, "network correspondence"), the input half
// ---------------------------------------------------------------------------------------------------

/// [CS-2] IOMatch, the input half: a request's claims are records of the run. TiKV's RPC layer is outside the port: a
/// request arrives as a `Command` value, and the paper's "every `Recv` has its message" becomes "every request the host
/// executes has its evidence in the run's logs" — the client's and the TSO's actions in the environment node's log
/// (the transaction begun, its commit ticket, its cancellation), the primary's reply or decision in its store's log for
/// a secondary's commit or a resolver's rollback. The pessimistic rollback and the heartbeat carry none (they read the
/// store's own fields). The output half is `store::read_out` / `store::status_out`.
pub open spec fn io_in(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, cmd: Command) -> bool {
    match cmd {
        Command::Commit(c) => commit_evidence(cfg, si, log, env, others, c),
        Command::Cleanup(c) => abort_evidence(cfg, si, log, env, others, c),
        Command::Rollback(c) => abort_evidence_keys(cfg, si, log, env, others, c.keys@, c.start_ts.0 as int),
        Command::CheckSecondaryLocks(c) => begun(env, c.start_ts.0 as int),
        Command::AcquirePessimisticLock(c) => begun(env, c.start_ts.0 as int),
        Command::AcquirePessimisticLockResumed(c) => crate::ports::tikv::surface::resumed::res_begun(env, c.items@), // [PL-6c]
        Command::CheckTxnStatus(c) => begun(env, c.lock_ts.0 as int),
        Command::ResolveLockLite(c) => {
            let t = c.start_ts.0 as int;
            let cts = c.commit_ts.0 as int;
            if c.commit_ts.0 != 0 {
                &&& begun(env, t) && commit_evidence_at(cfg, si, log, env, others, t, cts)
                &&& forall|j: int| 0 <= j < c.resolve_keys@.len() && kid((#[trigger] c.resolve_keys@[j]).0@) != cfg.c[t].primary ==>
                    prim_authorized(cfg, si, log, env, others, t, cts)
            } else {
                resolver_abort_evidence_keys(cfg, si, log, env, others, c.resolve_keys@, t)
            }
        },
        Command::ResolveLock(c) => resolve_evidence(cfg, si, log, env, others, c.key_locks@, c.txn_status@, c.key_locks@.len() as int),
        Command::Prewrite(c) => begun(env, c.start_ts.0 as int),
        Command::PrewritePessimistic(c) => begun(env, c.start_ts.0 as int),
        _ => true,
    }
}

/// [CS-2] Every request a host admits has its input records: `io_in` from the stable part of its readiness (what a
/// command carries from its arrival to its effect in both hosts).
pub proof fn lemma_io_in_of_stable(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, cmd: Command)
    requires cmd_stable(cfg, si, log, env, others, cmd),
    ensures io_in(cfg, si, log, env, others, cmd),
{
}

/// [T4c-H3k] The mutations of a pessimistic prewrite request.
pub open spec fn pp_muts(c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic) -> Seq<Mutation> {
    Seq::new(c.mutations@.len(), |j: int| c.mutations@[j].0)
}

/// [T4c-H3k] The write context's facts the hosts run with.
pub open spec fn noop_facts() -> crate::ports::tikv::storage::txn::commands::ContextFacts {
    crate::ports::tikv::storage::txn::commands::ContextFacts { extra_op: crate::ports::tikv::shims::kvproto::kvrpcpb::ExtraOp::Noop, async_apply_prewrite: false }
}

/// [T4c-H3k] A pessimistic prewrite's readiness — it reads no history: no `for_update_ts` constraint; [T4d-4b] an async
/// request not a one-phase transaction's; [T4d-5e] a one-phase request's client contracts; the drivers'
/// premises (`pp_premises`: [T4c-H3l] no view clause, the secondaries' pessimistic floor is the Couple's); and of the
/// prewriter the request becomes (`matches_p`), the gate at every well-formed view (the gate reads the view's `view_ok`
/// alone).
pub open spec fn pp_ready(cfg: TCfg, i: int, c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic) -> bool {
    &&& crate::ports::tikv::storage::txn::commands::prewrite::constraints_in_range(c) // [PL-5] (was: no constraint)
    // [T4d-4b] an async request (its secondaries listed) is not a one-phase transaction's (the client contract, as
    // `prewrite_static`'s)
    &&& c.secondary_keys is Some ==> !cfg.one_pc.contains(c.start_ts.0 as int)
    // [T4d-5e] a one-phase request: the one-phase client contracts (`prewrite_static_1pc`'s): a one-phase transaction's, the
    // whole transaction in the request, no `CheckNotExists`
    &&& c.try_one_pc ==> cfg.one_pc.contains(c.start_ts.0 as int) && onepc_req_cover(cfg, pp_muts(c), c.start_ts.0 as int)
        && onepc_muts_ok(pp_muts(c))
    &&& crate::ports::tikv::surface::segments::pp_premises(cfg, i, pp_muts(c), c.start_ts, c.primary@, c.lock_ttl, c.min_commit_ts, c.for_update_ts)
    &&& forall|pw: crate::ports::tikv::storage::txn::commands::prewrite::Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>, v: MvccView| #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::matches_p(c, pw) && crate::ports::tikv::surface::views::view_ok(v)
        && crate::ports::tikv::storage::txn::own_futs_ok(v, c.start_ts) ==> // [fix T-4] the view's bound (`pp_futs`, at the snapshot)
        #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::prewriter_gate(pw, v, noop_facts())
}

/// [T4c-H3k] The prewriter a pessimistic request becomes has the request's mutations.
pub proof fn lemma_pp_muts(c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic, pw: crate::ports::tikv::storage::txn::commands::prewrite::Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>)
    requires crate::ports::tikv::storage::txn::commands::prewrite::matches_p(c, pw),
    ensures muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(pw.mutations@) == pp_muts(c),
{
    assert forall|j: int| 0 <= j < c.mutations@.len() implies #[trigger] muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(pw.mutations@)[j] == pp_muts(c)[j] by {
        assert(pw.mutations@[j] == (crate::ports::tikv::storage::txn::commands::prewrite::PessimisticMutation { mutation: c.mutations@[j].0, pessimistic_action: c.mutations@[j].1, expected_for_update_ts: crate::ports::tikv::storage::txn::commands::prewrite::expected_of(c.for_update_ts_constraints@, j) })); // [PL-5]
    }
    assert(muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(pw.mutations@) =~= pp_muts(c));
}

/// The abort kinds' readiness from the stable part: [T3b-5] the freshness for the start timestamp is read off the view
/// (`cmd_overlap_free`: a free slot at the start timestamp) through the Couple.
pub proof fn lemma_ready_of_stable(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, v: MvccView, cmd: Command)
    requires
        run_wf(cfg, si, log, env, others), cmd_stable(cfg, si, log, env, others, cmd), cmd is Cleanup || cmd is Rollback || cmd is CheckTxnStatus || cmd is CheckSecondaryLocks
            || cmd is AcquirePessimisticLock // [PL-3] the acquire's too, with P-1 gone
            || cmd is AcquirePessimisticLockResumed, // [PL-6c] the resumed acquire's (static, as the acquire's)
    ensures cmd_ready(cfg, si, log, env, others, cmd),
{
    // [T3b-5 step 3c-i] the abort kinds' readiness is their stable part: no freshness of the projection (the overlapped
    // write is admitted; the view premise `cmd_overlap_free` is read at the effect); [PL-3] the acquire's is its static
    // premises and `begun` (`acq_premises` is `acq_static` since PL-2)
}

/// [MS-3] The stable part of readiness is kept across another store's step: it reads the other stores' evidence alone,
/// which only grows.
pub proof fn lemma_stable_others(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others0: Seq<Seq<Entry>>, others1: Seq<Seq<Entry>>, cmd: Command)
    requires cmd_stable(cfg, si, log, env, others0, cmd), crate::ports::tikv::surface::compose_bridge::others_grow(cfg, si, others0, others1),
    ensures cmd_stable(cfg, si, log, env, others1, cmd),
{
    lemma_evidence_others_cmd(cfg, si, log, env, others0, others1, cmd);
}

/// [MS-3] Readiness is kept across another store's step (this store's history, hence its freshness facts, untouched).
pub proof fn lemma_ready_others(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others0: Seq<Seq<Entry>>, others1: Seq<Seq<Entry>>, cmd: Command)
    requires cmd_ready(cfg, si, log, env, others0, cmd), crate::ports::tikv::surface::compose_bridge::others_grow(cfg, si, others0, others1),
    ensures cmd_ready(cfg, si, log, env, others1, cmd),
{
    lemma_stable_of_ready(cfg, si, log, env, others0, cmd);
    lemma_evidence_others_cmd(cfg, si, log, env, others0, others1, cmd);
}

/// [MS-3] Every evidence predicate a command's readiness reads is kept when the other stores' evidence grows (its
/// transactions known: the stable part).
proof fn lemma_evidence_others_cmd(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others0: Seq<Seq<Entry>>, others1: Seq<Seq<Entry>>, cmd: Command)
    requires cmd_stable(cfg, si, log, env, others0, cmd), crate::ports::tikv::surface::compose_bridge::others_grow(cfg, si, others0, others1),
    ensures
        match cmd {
            Command::Commit(c) => commit_evidence(cfg, si, log, env, others0, c) ==> commit_evidence(cfg, si, log, env, others1, c),
            Command::Cleanup(c) => abort_evidence(cfg, si, log, env, others0, c) ==> abort_evidence(cfg, si, log, env, others1, c),
            Command::Rollback(c) => abort_evidence_keys(cfg, si, log, env, others0, c.keys@, c.start_ts.0 as int)
                ==> abort_evidence_keys(cfg, si, log, env, others1, c.keys@, c.start_ts.0 as int),
            Command::ResolveLockLite(c) => (lite_ready(cfg, si, log, env, others0, c) ==> lite_ready(cfg, si, log, env, others1, c))
                && (lite_static(cfg, si, log, env, others0, c) ==> lite_static(cfg, si, log, env, others1, c)),
            Command::ResolveLock(c) => (resolve_ready(cfg, si, log, env, others0, c) ==> resolve_ready(cfg, si, log, env, others1, c))
                && (resolve_static(cfg, si, log, env, others0, c) ==> resolve_static(cfg, si, log, env, others1, c)),
            _ => true,
        },
{
    match cmd {
        Command::Commit(c) => { crate::ports::tikv::surface::compose_bridge::lemma_evidence_kept_others(cfg, si, log, env, others0, others1, c.lock_ts.0 as int, c.commit_ts.0 as int); }
        Command::Cleanup(c) => { crate::ports::tikv::surface::compose_bridge::lemma_evidence_kept_others(cfg, si, log, env, others0, others1, c.start_ts.0 as int, 0); }
        Command::Rollback(c) => { crate::ports::tikv::surface::compose_bridge::lemma_evidence_kept_others(cfg, si, log, env, others0, others1, c.start_ts.0 as int, 0); }
        Command::ResolveLockLite(c) => { crate::ports::tikv::surface::compose_bridge::lemma_evidence_kept_others(cfg, si, log, env, others0, others1, c.start_ts.0 as int, c.commit_ts.0 as int); }
        Command::ResolveLock(c) => {
            let kl = c.key_locks@;
            let st = c.txn_status@;
            assert forall|j: int| 0 <= j < kl.len() && resolve_evidence_at(cfg, si, log, env, others0, kl, st, j)
                implies #[trigger] resolve_evidence_at(cfg, si, log, env, others1, kl, st, j) by {
                let kb = rl_key(kl, j); // the lock's transaction is known (`rl_hosted`)
                crate::ports::tikv::surface::compose_bridge::lemma_evidence_kept_others(cfg, si, log, env, others0, others1, rl_txn(kl, j).0 as int, rl_cts(st, kl, j).0 as int);
            }
        }
        _ => {}
    }
}

/// Readiness implies its stable part.
pub proof fn lemma_stable_of_ready(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, cmd: Command)
    requires cmd_ready(cfg, si, log, env, others, cmd),
    ensures cmd_stable(cfg, si, log, env, others, cmd),
{
}



/// [T2-4e] The resolve's locks' freshness (`rl_fresh_of`): a lock the chain commits has its transaction's lock on
/// the key at the view (as the commit's), a lock rolled back has a transaction that began (`resolve_evidence_at`).
pub proof fn lemma_resolve_fresh_from_view(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>,
    key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, done: int)
    requires
        couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)), run_wf(cfg, i, log, env, others),
        run_wf_cp(cfg, i, log, env, others), // [T4c]
        resolve_chain(v, key_locks, statuses, states, outs, done), done == key_locks.len(),
        rl_hosted(cfg, i, key_locks, statuses),
        resolve_evidence(cfg, i, log, env, others, key_locks, statuses, key_locks.len() as int),
        rl_overlap_free(v, key_locks, statuses), crate::ports::tikv::surface::views::view_ok(v), // [T3b-5]
        rl_not_given_up(replay(log), key_locks, statuses), // [PL-2]
    ensures crate::ports::tikv::surface::abort::rl_key_ok_of(replay(log), v, key_locks, statuses, outs, 0), // [PL-9]
{
    let s = replay(log);
    let e = replay(env);
    assert forall|j: int| 0 <= j < key_locks.len() implies ({
        let kb = #[trigger] rl_key(key_locks, j);
        rl_cts(statuses, key_locks, j).0 != 0 && outs[j] is Some ==>
            crate::ports::tikv::surface::segments::commit_key_ok(s, v, kb, rl_cts(statuses, key_locks, j).0 as int)
    }) by {
        let kb = rl_key(key_locks, j);
        let k = kid(kb);
        let t = rl_txn(key_locks, j).0 as int;
        let cts = rl_cts(statuses, key_locks, j);
        let c = cts.0 as int;
        assert(resolve_evidence_at(cfg, i, log, env, others, key_locks, statuses, j));
        assert(resolve_outcome_at(v, key_locks, statuses, states, outs, j));
        assert(is_encoded(kb) && mine(cfg, i, k));
        axiom_kid(kb);
        assert(kof(k) == kb);
        if cts.0 != 0 {
            if outs[j] is Some {
                assert(commit_outcome(v, kb, rl_txn(key_locks, j), cts, rl_old(key_locks, states, j), states[j + 1], outs[j]));
                let lock = lock_at(v, kb).unwrap();
                assert(lock_at(v, kb) is Some && lock.ts == rl_txn(key_locks, j));
                assert(lock_at(v, kof(k)) is Some);
                assert(s.locks.dom().contains(k) <==> lock_at(v, kof(k)) is Some);
                assert(s.locks.dom().contains(k));
                assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
                assert(s.locks[k] == t);
                assert(!s.installed.dom().contains((t, k)));
                // [T3b-4 step 2b] `t < c`: a ticket is above its transaction, a decision too (`run_wf`)
                if ticketed(env, t, c) { assert(t < c); } else { assert(prim_decided_at(cfg, i, log, env, others, t, c)); assert(t < c); } // [MS-1c] at the primary's store (`run_wf`)
                // [T3b-5] the lock order ([T4c] at the conflict point), and no rollback at the commit timestamp (`rl_overlap_free`)
                assert(tx_known(cfg, t) && cfg.c[t].keys.contains(k));
                lemma_installed_below_commit(cfg, i, log, v, env, others, k, t, c);
                assert(crate::ports::tikv::surface::couple::fresh_installed(s, k, c));
                // [PL-9] a rollback at `c` where the resolve commits: protected, over an async lock (`commit_overlap_ok`),
                // so marked on it (M2'); a commit record there would be an installed version at `c`
                if !crate::ports::tikv::surface::couple::is_pess_lock(lock) && rolls_back(v, kb, c) {
                    assert(commit_overlap_ok(v, kb, t, c));
                    let w = write_at(v, kb, c).unwrap();
                    if w.write_type != crate::ports::tikv::txn_types::WriteType::Rollback {
                        let u = w.start_ts.0 as int;
                        assert(crate::ports::tikv::surface::couple::installs(v, kof(k), u, c));
                        assert(s.installed.dom().contains((u, k)) && s.installed[(u, k)] == c);
                        assert(false);
                    }
                    assert(v.lock.dom().contains(kb));
                    assert(lock == lock_of(v.lock[kb]).unwrap());
                    assert(crate::ports::tikv::surface::views::lock_marks_ok(v, kb));
                    assert(has_version(v, kb, c) && c >= lock.min_commit_ts.0);
                    let jj = choose|jj: int| 0 <= jj < lock.rollback_ts@.len() && (#[trigger] lock.rollback_ts@[jj]).0 as int == c;
                    assert(crate::ports::tikv::surface::views::rb_marked(lock.rollback_ts@, c));
                }
            }
        } else {
            // [T3b-5 step 3c-i] a rollback needs no freshness of the projection
        }
    }
}


} // verus!

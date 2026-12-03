//! [T2-3d] The effect of a gated command of any kind at a view later than its snapshot: the host's `effect` step
//! (`storage/txn/scheduler.rs`) runs `run_effect` for the command it holds in flight. The certificate is computed
//! at the snapshot (`process_write`); the command's keys look the same at the current view (`key_same`: what its
//! held tokens give), so the certificate holds there (`lemma_*_stable_same`); its segments are folded into the
//! current history and composed (the drivers' bodies, `drivers.rs`, generalized over the view); its batch writes
//! its keys' hashes alone (`batch_held`); and what it leaves of the other commands' readiness is `log_frame`
//! (`ready.rs`). Prewrites and the kinds outside the gate are not admitted (`cmd_ready` is false of them).

use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay};
use crate::ports::tikv::surface::codec::{kid, key_hash};
use crate::ports::tikv::surface::views::{MvccView, view_ok, key_same, lock_at};
use crate::ports::tikv::surface::couple::{fresh_at, fresh_start, view_after, commit_chain, batch_held, rolls_back};
use crate::ports::tikv::surface::segments::{extends, commit_log, lemma_commit_segments, lemma_commit_chain_stable_same, lemma_commit_chain_held,
    lemma_commit_log_extends, lemma_extends_refl};
use crate::ports::tikv::surface::store::{store_inv, Engine};
use crate::ports::tikv::surface::compose_bridge::{store_composed, commit_sched, lemma_commit_log_composed, lemma_cleanup_log_composed,
    lemma_check_log_composed, lemma_rollback_chain_composed, lemma_resolve_chain_composed, lemma_env_cert};
use crate::ports::tikv::storage::txn::commands::resolve_lock::{resolve_gate, known_ok};
use crate::ports::tikv::storage::mvcc::MAX_TXN_WRITE_SIZE;
use crate::ports::tikv::surface::drivers::{lemma_commit_gate, commit_ready, commit_evidence, cleanup_ready, abort_evidence, rollback_ready,
    check_ready_log, check_view_ok, lite_ready};
use crate::ports::tikv::storage::txn::commands::check_secondary_locks::{csl_gate, csl_chain, csl_status_ok, csl_known, SecondaryLockStatus}; // [T3b-3]
use crate::ports::tikv::surface::abort::{csl_log, csl_sched, lemma_csl_chain_segments, lemma_csl_chain_stable_same, lemma_csl_chain_held};
use crate::ports::tikv::surface::compose_bridge::lemma_csl_chain_composed;
use crate::ports::tikv::surface::ready::{cmd_ready, cmd_stable, cmd_view_ok, cmd_classic, cmd_overlap_free, lemma_overlap_free_same, cmd_keys, log_frame, eff_ex_at, eff_ex_start, lemma_ready_of_stable, lemma_resolve_fresh_from_view};
use crate::ports::tikv::surface::compose_bridge::{lemma_run_wf, resolve_evidence_at, lemma_decided_commit_of_evidence};
use crate::ports::tikv::surface::abort::{resolve_chain, resolve_log, resolve_sched, lemma_resolve_chain_segments, lemma_resolve_chain_view,
    lemma_resolve_chain_stable_same, lemma_resolve_chain_held, rl_key, rl_txn, rl_cts, resolve_keys_cost,
    lock_consistent, cleanup_outcome, cleanup_log, cleanup_sched, cu_stages, lemma_cleanup_segments,
    lemma_cleanup_batch_view, lemma_lock_consistent_of, check_outcome, ck_log, ck_stages, lemma_check_segments,
    lemma_check_batch_view, rollback_chain, rollback_log, rollback_sched, rb_run_view, lemma_rollback_chain_segments, lemma_rollback_chain_view,
    lemma_cleanup_outcome_stable_same, lemma_check_outcome_stable_same, lemma_rollback_chain_stable_same,
    lemma_cleanup_outcome_held, lemma_check_outcome_held, lemma_rollback_chain_held, lemma_lock_consistent_same};
use crate::ports::tikv::storage::kv::Snapshot;
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock};
use crate::ports::tikv::storage::{TxnStatus, ProcessResult};
use crate::ports::tikv::storage::txn::commands::{Command, Commit, Cleanup, CheckTxnStatus, Rollback, ResolveLockLite, ResolveLock, Prewrite, PrewritePessimistic, CheckSecondaryLocks,
    WriteCommand, WriteContext, WriteResult};
use crate::ports::tikv::storage::txn::commands::commit::commit_gate;
use crate::ports::tikv::storage::txn::commands::cleanup::cleanup_gate;
use crate::ports::tikv::storage::txn::commands::rollback::rollback_gate;
use crate::ports::tikv::storage::txn::commands::check_txn_status::{check_gate, check_known};
use crate::ports::tikv::storage::txn::commands::resolve_lock_lite::{lite_gate, lite_known};
use crate::ports::tikv::storage::txn::commands::prewrite::{prewriter_gate, prewriter_cert, prewrite_chain, permuted, muts, Optimistic};
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain_async, guards_of, fmax, sec_at, Prewriter}; // [T3b-6c-2]
use crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_1pc; // [1PC-4b]
use crate::ports::tikv::surface::onepc_fb::onepc_fb_wrote; // [1PC-4b]
use crate::ports::tikv::surface::onepc::{onepc_prims_ok, onepc_log, onepc_sched, onepc_chain_pre, onepc_end_frame, locks_frame, pend_entry_ok,
    lemma_onepc_chain_to, lemma_onepc_write, lemma_onepc_log_extends, lemma_onepc_perm, lemma_prim_not_async_of, pinv_frame, onepc_req_cover}; // [1PC-4c]
use crate::ports::tikv::surface::onepc_fb::{onepc_fb_log, onepc_fb_sched, lemma_onepc_fb_write, lemma_onepc_fb_log_extends, prim_held}; // [1PC-4c]
use crate::ports::tikv::surface::onepc_host::{lemma_prewrite_chain_1pc_stable_same, lemma_prewrite_chain_1pc_held, lemma_records_held}; // [1PC-4c]
use crate::ports::tikv::surface::ready::{lemma_prims_kept, prewrite_static_1pc, onepc_prewrite}; // [1PC-4c]
use crate::ports::tikv::storage::txn::commands::prewrite::{records_of_pending, guards_of_1pc}; // [1PC-4c]
use crate::ports::tikv::surface::compose_bridge::begun; // [1PC-4c]
use crate::ports::tikv::surface::couple::lock_floor; // [1PC-4c]
use crate::ports::tikv::txn_types::{Key, Lock};
use crate::ports::tikv::surface::segments::{prewrite_log_async, lemma_prewrite_segments_async, lemma_prewrite_log_async_extends, async_chain_inv,
    lemma_prewrite_chain_async_stable_same, lemma_prewrite_chain_async_held, lemma_prewrite_chain_async_untouched, async_writes, classic_writes,
    fb_witness, async_framed, locks_agree_at, lemma_async_framed_at, lemma_async_written_lock, prewrite_writes, is_data_mutation, async_view}; // [T3b-6c-2]
use crate::ports::tikv::surface::compose_bridge::{prewrite_sched_async, lemma_prewrite_log_async_composed}; // [T3b-6c-2]
use crate::ports::tikv::surface::couple::{is_data_lock, lemma_untouched, couple, mine, untouched};
use crate::ports::tikv::surface::codec::{kof, axiom_kid, is_encoded, lock_of};
use crate::ports::tikv::shims::concurrency_manager::{lock_min, KeyHandleGuard};
use crate::ports::tikv::storage::txn::{too_large, prewrite_step};
use crate::ports::tikv::surface::ready::{mins_frame, lemma_mins_frame_of_shrink, cmd_has_txn, async_prewrite};
use crate::ports::tikv::surface::ready::lemma_txn_kept_of; // [T4c-H3i]
use crate::protocol::TiKV::model::Read;
use crate::ports::tikv::storage::txn::commands::ContextFacts;
use crate::ports::tikv::storage::txn::commands::prewrite::PrewriteKind; // [T4c-H3k] the kind's spec methods
use crate::ports::tikv::shims::kvproto::kvrpcpb::ExtraOp;
use crate::ports::tikv::surface::segments::{prewrite_log, lemma_prewrite_segments, lemma_prewrite_log_extends, lemma_prewrite_chain_stable_same, lemma_prewrite_chain_held, lemma_muts_optimistic, lemma_muts_hosted_perm};
use crate::ports::tikv::surface::compose_bridge::{prewrite_sched, lemma_prewrite_log_composed};
use crate::ports::tikv::txn_types::Mutation;
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::txn_types::OldValue;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::storage::txn::{Result, Error, ErrorInner};
use crate::ports::tikv::storage::lock_manager::LockManager;
use crate::ports::tikv::txn_types::TimeStamp;
use vstd::iset::ISet;

verus! {

broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM] `coupled` is `view_ok` and the Couple

/// What the effect of `cmd`, certified at the snapshot's view `v0` and taken at the current history `h` / view `vn`,
/// hands the store: the batch, the history extended by the command's segments, the schedule extended — with the
/// store's invariant at the new history and view, the composition, the batch held by the command's tokens, and the
/// frame on the other commands' readiness.
pub open spec fn effect_ok(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>, dom: ISet<u64>, cmd: Command,
    wr: WriteResult, log1: Seq<Entry>, sch1: Seq<int>) -> bool
{
    &&& extends(h, log1)
    &&& store_inv(cfg, si, log1, view_after(vn, wr.to_be_write.modifies@))
    &&& store_composed(cfg, si, log1, env, others, sch1)
    &&& batch_held(wr.to_be_write.modifies@, dom)
    &&& log_frame(replay(h), replay(log1), cmd)
    &&& onepc_prims_ok(cfg, replay(log1)) // [1PC-4c]
    // [T2-4g] (the `new_acquired_locks` clause gone: the lock-wait queues are the gate's empty shim, so the scheduler's
    // pessimistic finish returns at once whatever the list — and a prewrite's list is its new locks)
    &&& !(wr.pr is NextCommand)
    // [TIO-5c] the receive half per segment: a classic commit (of a ticketed transaction) or prewrite adds only segments
    // that claim facts the command carries
    &&& (crate::ports::tikv::surface::run_model::slice_eff(env, cmd) ==> crate::ports::tikv::surface::run_model::segs_claim(cfg, h, log1, cmd))
    // [DS-W3] the receive record per request, for every command: a segment the effect adds that answers a request answers
    // one the command asks for
    &&& crate::ports::tikv::surface::asks::segs_ask(cfg, h, log1, cmd)
}

/// The command's keys look the same at the two views and their hashes are held.
pub open spec fn keys_carried(cmd: Command, v0: MvccView, vn: MvccView, dom: ISet<u64>) -> bool {
    forall|j: int| 0 <= j < cmd_keys(cmd).len() ==>
        key_same(v0, vn, (#[trigger] cmd_keys(cmd)[j]).0@) && dom.contains(key_hash(cmd_keys(cmd)[j].0@))
}

/// [T3b-6c-2] The store's fence for the key guards an async prewrite hands the write: every read the history records
/// at a guard's data key is below the published lock's minimum (`Engine::fenced`, read off the engine under its lock).
pub open spec fn guards_fenced(h: Seq<Entry>, guards: Seq<KeyHandleGuard>) -> bool {
    forall|g: int, r: Read| 0 <= g < guards.len() && (#[trigger] guards[g]).published@ is Some && is_data_lock(guards[g].published@.unwrap())
        && #[trigger] replay(h).reads.contains(r) && r.key == kid(guards[g].key@) ==> r.ts < lock_min(guards[g].published@.unwrap())
}

/// [T3b-6c-2] The fallback step of an async chain wrote its classic record (`write_lock` puts the record, then returns
/// `CommitTsTooLarge`), stated of every chain the certificate exhibits for the batch.
pub open spec fn prewrite_fallback_wrote(p: Prewriter<Optimistic>, v: MvccView, wr: WriteResult) -> bool {
    forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_async(v, ms, p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source, p.secondary_keys, fb, states, outs)
        && wr.to_be_write.modifies@ == states.last()
        && fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len()
}

/// [T3b-6c-2, F-WR] The fallback wrote (host-contract.md §3.z; a T9-premise until F-WR). The port's `prewrite` action
/// ensures of every error that nothing was written and the error is not `CommitTsTooLarge`, or that the fallback's
/// classic record was (`prewrite_step`): `write_lock` puts the record before returning that error, and the early error
/// paths (the reader's, the codec's, the manager's, the checks') carry their kinds (`ordinary_err`). So the step that
/// reports it wrote.
pub proof fn lemma_fallback_wrote(p: Prewriter<Optimistic>, v: MvccView, wr: WriteResult)
    ensures prewrite_fallback_wrote(p, v, wr),
{
    assert forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_async(v, ms, p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source, p.secondary_keys, fb, states, outs)
        && wr.to_be_write.modifies@ == states.last()
        && fb < ms.len() && too_large(outs[fb]) implies states[fb + 1].len() > states[fb].len() by {
        assert(prewrite_step(v, ms[fb].spec_key().0@, ms[fb], p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source,
            crate::ports::tikv::storage::txn::commands::prewrite::sec_at(p.secondary_keys, p.primary@, ms, fb, fb), states[fb], states[fb + 1], outs[fb]));
    }
}

/// [1PC-4b] The fallback step of a one-phase chain wrote its classic record, and no later step reports
/// `CommitTsTooLarge` (`onepc_fb_wrote`), stated of every chain the certificate exhibits for the batch.
pub open spec fn prewrite_1pc_fallback_wrote(p: Prewriter<Optimistic>, v: MvccView, wr: WriteResult) -> bool {
    forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_1pc(v, ms, p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source, fb, states, pends, outs)
        && wr.to_be_write.modifies@ == states.last() && fb < ms.len() ==> onepc_fb_wrote(ms, fb, states, pends, outs)
}

/// [1PC-4b, F-WR] As `lemma_fallback_wrote`, for a one-phase request (host-contract.md §3.u; a T9-premise until F-WR):
/// the fallback step's `CommitTsTooLarge` comes with its classic record, and a later (two-phase) step's error is never
/// that error (`prewrite_step` without secondaries).
pub proof fn lemma_1pc_fallback_wrote(p: Prewriter<Optimistic>, v: MvccView, wr: WriteResult)
    ensures prewrite_1pc_fallback_wrote(p, v, wr),
{
    assert forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_1pc(v, ms, p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source, fb, states, pends, outs)
        && wr.to_be_write.modifies@ == states.last() && fb < ms.len() implies onepc_fb_wrote(ms, fb, states, pends, outs) by {
        if too_large(outs[fb]) {
            let mid = choose|mid: Seq<Modify>| #[trigger] crate::ports::tikv::storage::txn::prewrite_step_1pc(v, ms[fb].spec_key().0@, ms[fb], p.start_ts, p.primary@, p.lock_ttl,
                p.txn_size, p.min_commit_ts, p.ctx.txn_source, states[fb], mid, pends[fb], pends[fb], outs[fb])
                && crate::ports::tikv::storage::txn::commands::prewrite::classic_of_pending(mid, states[fb + 1], pends[fb]);
        }
        assert forall|j: int| fb < j < ms.len() implies !too_large(#[trigger] outs[j]) by {
            assert(prewrite_step(v, ms[j].spec_key().0@, ms[j], p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source,
                None, states[j], states[j + 1], outs[j]));
        }
    }
}

/// [port, T2-3d, T9-call] a kind the host does not admit: unreachable (`cmd_ready` is false of it); the error value
/// is a commit's own (`InvalidTxnTso` at zero), never returned
fn unreachable_kind_error() -> (r: Error)
    requires false,
{
    Error::from(ErrorInner::InvalidTxnTso { start_ts: TimeStamp::zero(), commit_ts: TimeStamp::zero() })
}

/// [T2-4f] The gate of a command at a view (the kinds' `WriteCommand::gate`): what the decision core asks of the
/// snapshot it decides over.
pub open spec fn cmd_gate(cmd: Command, v: MvccView) -> bool {
    match cmd {
        Command::Commit(c) => commit_gate(c.keys@, v),
        Command::Cleanup(c) => cleanup_gate(c.key, c.start_ts, v),
        Command::CheckSecondaryLocks(c) => csl_gate(c.keys@, c.start_ts, v), // [T3b-3]
        Command::PessimisticRollback(c) => crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_gate(c.keys@, v) && c.scan_key is None, // [T4c-H3f]
        Command::TxnHeartBeat(c) => crate::ports::tikv::storage::txn::commands::txn_heart_beat::hb_gate(c.primary_key, c.start_ts, c.advise_ttl, v), // [HB-4]
        Command::AcquirePessimisticLock(c) => crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_gate(c.keys@, c.start_ts, c.for_update_ts, v), // [T4c-H3j]
        Command::AcquirePessimisticLockResumed(c) => crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock_resumed::res_gate(c.items@, v), // [PL-6c]
        Command::Rollback(c) => rollback_gate(c.keys@, c.start_ts, v),
        Command::CheckTxnStatus(c) => check_gate(c.primary_key, c.lock_ts, c.resolving_pessimistic_lock, c.force_sync_commit, v),
        Command::ResolveLockLite(c) => lite_gate(c.resolve_keys@, c.start_ts, c.commit_ts, v),
        Command::ResolveLock(c) => resolve_gate(c.key_locks@, c.txn_status@, v),
        // [T2-4g] the prewrite's gate, with the write context's facts the hosts use (`ExtraOp::Noop`; the gate reads nothing else of them)
        Command::Prewrite(c) => prewriter_gate(c.spec_prewriter(arbitrary()), v, ContextFacts { extra_op: ExtraOp::Noop, async_apply_prewrite: false }),
        // [T4c-H3k] the pessimistic prewrite's: [PL-5] the constraints name its mutations, the gate of the prewriter it becomes
        Command::PrewritePessimistic(c) => crate::ports::tikv::storage::txn::commands::prewrite::constraints_in_range(c)
            && (forall|pw: Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>| #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::matches_p(c, pw) ==>
                prewriter_gate(pw, v, ContextFacts { extra_op: ExtraOp::Noop, async_apply_prewrite: false })),
        _ => false,
    }
}

/// [T3b-2] The gate of each abort-side kind carries the classic-lock premise.
pub proof fn lemma_classic_of_gate(cmd: Command, v: MvccView)
    requires cmd_gate(cmd, v),
    ensures cmd_classic(cmd, v),
{
    match cmd {
        Command::CheckTxnStatus(c) => { assert(check_gate(c.primary_key, c.lock_ts, c.resolving_pessimistic_lock, c.force_sync_commit, v)); },
        Command::Cleanup(c) => { assert(cleanup_gate(c.key, c.start_ts, v)); },
        Command::CheckSecondaryLocks(c) => { assert(csl_gate(c.keys@, c.start_ts, v)); }, // [T3b-3]
        Command::Rollback(c) => { assert(rollback_gate(c.keys@, c.start_ts, v)); },
        Command::ResolveLockLite(c) => { if c.commit_ts.0 == 0 { assert(crate::ports::tikv::storage::txn::commands::rollback::rollback_gate_resolver(c.resolve_keys@, c.start_ts, v)); } }, // [T3b-4 step 2b-3]
        _ => {},
    }
}

/// [T2-4f] The certificate of a result at the snapshot's view (the kinds' `WriteCommand::cert`, `Ok` side): what the
/// decision core promises of the batch and the reply, in the terms of the Couple.
pub open spec fn effect_cert(cmd: Command, v0: MvccView, wr: WriteResult) -> bool {
    match cmd {
        Command::Commit(c) => {
            &&& c.lock_ts.0 < c.commit_ts.0
            &&& exists|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                #[trigger] commit_chain(v0, c.keys@, c.lock_ts, c.commit_ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@
            &&& wr.pr == (ProcessResult::TxnStatus { txn_status: TxnStatus::Committed { commit_ts: c.commit_ts } })
            &&& wr.known_txn_status@ == seq![(c.lock_ts, c.commit_ts)]
            &&& wr.new_acquired_locks@.len() == 0
        },
        Command::Cleanup(c) => {
            &&& exists|old: MvccTxn, new: MvccTxn, rel: Option<ReleasedLock>|
                #[trigger] cleanup_outcome(v0, c.key.0@, c.start_ts, true, old, new, rel)
                && old.modifies@.len() == 0 && old.start_ts == c.start_ts && wr.to_be_write.modifies@ == new.modifies@
            &&& wr.pr == ProcessResult::Res
            &&& wr.new_acquired_locks@.len() == 0
        },
        // [T3b-3] the chain to the first determined status; the reply the chain's; the status cache's entry its commit
        Command::CheckSecondaryLocks(c) => {
            &&& wr.pr is SecondaryLocksStatus
            &&& exists|states: Seq<MvccTxn>, sts: Seq<SecondaryLockStatus>, done: int|
                #[trigger] csl_chain(v0, c.keys@, c.start_ts, states, sts, done)
                && wr.to_be_write.modifies@ == states.last().modifies@
                && csl_status_ok(wr.pr->SecondaryLocksStatus_status, sts, done)
            &&& wr.known_txn_status@ == csl_known(wr.pr->SecondaryLocksStatus_status, c.start_ts)
            &&& wr.new_acquired_locks@.len() == 0
        },
        Command::Rollback(c) => {
            &&& exists|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                #[trigger] rollback_chain(v0, c.keys@, c.start_ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@
            &&& wr.pr == ProcessResult::Res
            &&& wr.new_acquired_locks@.len() == 0
        },
        // [T4c-H3k] the prewriter's certificate, of the prewriter the request became
        Command::PrewritePessimistic(c) => exists|pw: Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>| #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::matches_p(c, pw) && prewriter_cert(pw, v0, Ok(wr)),
        // [T4c-H3j] an empty batch (a lock met) or the chain of every key's acquire; no status learnt
        Command::AcquirePessimisticLock(c) => {
            &&& wr.to_be_write.modifies@.len() == 0
                || exists|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(crate::ports::tikv::storage::PessimisticLockKeyResult, OldValue)>>|
                    #[trigger] crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_chain(v0, c.keys@, c.start_ts, c.primary@, c.lock_ttl, c.for_update_ts, c.min_commit_ts,
                        c.allow_lock_with_conflict, states, outs)
                    && wr.to_be_write.modifies@ == states.last()
            &&& wr.pr is PessimisticLockRes
            &&& wr.known_txn_status@.len() == 0
        },
        // [PL-6c] the chain of every item's acquire, the transactions' buffers in order; no status learnt
        Command::AcquirePessimisticLockResumed(c) => {
            &&& exists|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(crate::ports::tikv::storage::PessimisticLockKeyResult, OldValue)>>|
                #[trigger] crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock_resumed::res_chain(v0, c.items@, states, outs)
                && wr.to_be_write.modifies@ == states.last()
            &&& wr.pr is PessimisticLockRes
            &&& wr.known_txn_status@.len() == 0
        },
        // [HB-4] the transaction's lock at the primary, rewritten at the advised TTL when larger; the lock uncommitted
        Command::TxnHeartBeat(c) => {
            &&& lock_at(v0, c.primary_key.0@) is Some && lock_at(v0, c.primary_key.0@).unwrap().ts == c.start_ts
            &&& crate::ports::tikv::storage::txn::commands::txn_heart_beat::hb_batch(wr.to_be_write.modifies@, c.primary_key.0@, lock_at(v0, c.primary_key.0@).unwrap(), c.advise_ttl)
            &&& wr.pr is TxnStatus
            &&& wr.known_txn_status@.len() == 0
            &&& wr.new_acquired_locks@.len() == 0
        },
        // [T4c-H3f] the chain of the keys' pessimistic rollbacks; no status learnt
        Command::PessimisticRollback(c) => {
            &&& exists|states: Seq<MvccTxn>| #[trigger] crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_chain(v0, c.keys@, c.start_ts, c.for_update_ts, states)
                && wr.to_be_write.modifies@ == states.last().modifies@
            &&& wr.pr is MultiRes
            &&& wr.known_txn_status@.len() == 0
            &&& wr.new_acquired_locks@.len() == 0
        },
        Command::CheckTxnStatus(c) => {
            &&& exists|old: MvccTxn, new: MvccTxn, status: TxnStatus, rel: Option<ReleasedLock>|
                #[trigger] check_outcome(v0, c.primary_key.0@, c.lock_ts, c.current_ts, c.caller_start_ts, c.rollback_if_not_exist, c.resolving_pessimistic_lock, old, new, (status, rel))
                && old.modifies@.len() == 0 && old.start_ts == c.lock_ts && wr.to_be_write.modifies@ == new.modifies@
                && wr.pr == (ProcessResult::TxnStatus { txn_status: status })
                && wr.known_txn_status@ == check_known(c.lock_ts, status)
            &&& wr.new_acquired_locks@.len() == 0
        },
        Command::ResolveLockLite(c) => {
            &&& if c.commit_ts.0 != 0 {
                exists|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                    #[trigger] commit_chain(v0, c.resolve_keys@, c.start_ts, c.commit_ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@
            } else {
                exists|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                    #[trigger] rollback_chain(v0, c.resolve_keys@, c.start_ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@
            }
            &&& wr.pr == ProcessResult::Res
            &&& wr.known_txn_status@ == lite_known(c.start_ts, c.commit_ts)
            &&& wr.new_acquired_locks@.len() == 0
        },
        Command::ResolveLock(c) => {
            &&& exists|done: int, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                #[trigger] resolve_chain(v0, c.key_locks@, c.txn_status@, states, outs, done)
                && wr.to_be_write.modifies@ == states.last().modifies@
                && known_ok(wr.known_txn_status@, c.key_locks@, c.txn_status@, done)
                && (resolve_keys_cost(c.key_locks@, c.txn_status@, c.key_locks@.len() as int) < MAX_TXN_WRITE_SIZE as int
                    ==> done == c.key_locks@.len() && (c.scan_key is None ==> wr.pr == ProcessResult::Res))
            &&& wr.new_acquired_locks@.len() == 0
        },
        // [T3b-2] the command's certificate itself (the classic chain for a classic request; the async chain, the reported
        // minimum and the guards for an async one)
        Command::Prewrite(c) => prewriter_cert(c.spec_prewriter(arbitrary()), v0, Ok(wr)),
        _ => false,
    }
}

/// [T2-4f] The gate at the snapshot, from the store's facts at a view the snapshot agrees with on the command's keys
/// (the current view at the snapshot, or a later one) and the stable part of readiness; the check's byte bound is the
/// premise `cmd_view_ok`.
#[verifier::rlimit(120)] // [T3b-2] the module grew (the async prewrite step)
pub proof fn lemma_cmd_gate(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>, cmd: Command, v0: MvccView, dom: ISet<u64>)
    requires
        store_inv(cfg, si, h, vn), store_composed(cfg, si, h, env, others, sch),
        cmd_stable(cfg, si, h, env, others, cmd), cmd_view_ok(cmd, v0), view_ok(v0),
        keys_carried(cmd, v0, vn, dom),
    ensures cmd_gate(cmd, v0),
{
    let cmdg = cmd;
    lemma_extends_refl(h);
    lemma_run_wf(cfg, si, h, env, others, sch);
    lemma_overlap_free_same(cmdg, v0, vn); // [T3b-5] the premise carried to the current view (the keys are held)
    if cmdg is Cleanup || cmdg is Rollback || cmdg is CheckTxnStatus || cmdg is CheckSecondaryLocks { lemma_ready_of_stable(cfg, si, h, env, others, vn, cmdg); }
    match cmd {
        Command::Commit(c) => {
            let cg = c;
            let keys = c.keys@;
             assert(commit_gate(c.keys@, v0));
        },
        Command::CheckSecondaryLocks(c) => { // [T3b-3]
            let cg = c;
            let ks = c.keys@;
            let ts = c.start_ts;
            assert forall|j: int| 0 <= j < ks.len() implies key_same(v0, vn, (#[trigger] ks[j]).0@) && dom.contains(key_hash(ks[j].0@)) by {
                assert(cmd_keys(cmdg)[j] == ks[j]);
            }
            assert(crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_keys_cost(ks) + crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_marks_cost(ks, v0) <= usize::MAX); // [T3b-5 step 3c-ii] from `cmd_view_ok`
            // [T4c] the store fact at each key, read at the current view and carried to the snapshot (the keys agree)
            assert forall|j: int| 0 <= j < ks.len() implies
                crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_pess_clean(v0, #[trigger] ks[j].0@, ts) by {
                assert(cmd_keys(cmdg)[j] == ks[j]);
                crate::ports::tikv::surface::abort::lemma_csl_pess_clean_of(cfg, si, vn, replay(h), ks[j].0@, ts);
                crate::ports::tikv::surface::abort::lemma_csl_pess_clean_same(vn, v0, ks[j].0@, ts);
            }
            assert(csl_gate(ks, ts, v0));
        },
        Command::Cleanup(c) => {
            let cg = c;
            let kb = c.key.0@;
            let ts = c.start_ts;
                            assert(cmd_keys(cmdg)[0] == cg.key);
                assert(key_same(v0, vn, kb) && dom.contains(key_hash(kb)));
                // the gate at the snapshot: the store's facts at the current view, carried to the snapshot's (the key agrees)
                lemma_lock_consistent_of(cfg, si, vn, replay(h), kb);
                assert(key_same(vn, v0, kb));
                lemma_lock_consistent_same(vn, v0, kb);
                assert(crate::ports::tikv::surface::views::classic_lock(v0, kb)); // [T3b-2] from `cmd_view_ok`
                assert(cleanup_gate(cg.key, cg.start_ts, v0));
        },
        Command::Rollback(c) => {
            let cg = c;
            let ks = c.keys@;
            let ts = c.start_ts;
                            assert forall|j: int| 0 <= j < ks.len() implies key_same(v0, vn, (#[trigger] ks[j]).0@) && dom.contains(key_hash(ks[j].0@)) by {
                    assert(cmd_keys(cmdg)[j] == ks[j]);
                }
                assert forall|j: int| 0 <= j < ks.len() implies lock_consistent(v0, #[trigger] ks[j].0@) by {
                    lemma_lock_consistent_of(cfg, si, vn, replay(h), ks[j].0@);
                    assert(key_same(vn, v0, ks[j].0@));
                    lemma_lock_consistent_same(vn, v0, ks[j].0@);
                }
                assert(forall|j: int| 0 <= j < ks.len() ==> crate::ports::tikv::surface::views::classic_lock(v0, (#[trigger] ks[j]).0@)); // [T3b-2] from `cmd_view_ok`
                assert(rollback_gate(ks, ts, v0));
        },
        Command::CheckTxnStatus(c) => {
            let cg = c;
            let kb = c.primary_key.0@;
            let ts = c.lock_ts;
                            assert(cmd_keys(cmdg)[0] == cg.primary_key);
                assert(key_same(v0, vn, kb) && dom.contains(key_hash(kb)));
                lemma_lock_consistent_of(cfg, si, vn, replay(h), kb);
                assert(key_same(vn, v0, kb));
                lemma_lock_consistent_same(vn, v0, kb);
                crate::ports::tikv::surface::abort::lemma_pess_primary_named(cfg, si, vn, replay(h), kb, ts); // [T4c]
                assert(cg.force_sync_commit ==> crate::ports::tikv::surface::views::classic_lock(v0, kb)); // [T3b-4 step 2b-3] from `cmd_view_ok`
                assert(check_gate(cg.primary_key, cg.lock_ts, cg.resolving_pessimistic_lock, cg.force_sync_commit, v0));
        },
        Command::ResolveLockLite(c) => {
            let cg = c;
            let ks = c.resolve_keys@;
            let ts = c.start_ts;
            let cts = c.commit_ts;
            let committing = c.commit_ts.0 != 0;
                            assert forall|j: int| 0 <= j < ks.len() implies key_same(v0, vn, (#[trigger] ks[j]).0@) && dom.contains(key_hash(ks[j].0@)) by {
                    assert(cmd_keys(cmdg)[j] == ks[j]);
                }
                if !committing {
                    assert forall|j: int| 0 <= j < ks.len() implies lock_consistent(v0, #[trigger] ks[j].0@) by {
                        lemma_lock_consistent_of(cfg, si, vn, replay(h), ks[j].0@);
                        assert(key_same(vn, v0, ks[j].0@));
                        lemma_lock_consistent_same(vn, v0, ks[j].0@);
                    }
                    assert(crate::ports::tikv::storage::txn::commands::rollback::rollback_gate_resolver(ks, ts, v0));
                }
                assert(lite_gate(ks, ts, cts, v0));
        },
        Command::ResolveLock(c) => {
            let cg = c;
            let kl = c.key_locks@;
            let st = c.txn_status@;
                            assert forall|j: int| 0 <= j < kl.len() implies key_same(v0, vn, #[trigger] rl_key(kl, j)) && dom.contains(key_hash(rl_key(kl, j))) by {
                    assert(cmd_keys(cmdg)[j] == kl[j].0);
                    assert(rl_key(kl, j) == cmd_keys(cmdg)[j].0@);
                }
                assert forall|j: int| 0 <= j < kl.len() && rl_cts(st, kl, j).0 == 0 implies
                    lock_consistent(v0, #[trigger] rl_key(kl, j)) by {
                    assert(resolve_evidence_at(cfg, si, h, env, others, kl, st, j));
                    lemma_lock_consistent_of(cfg, si, vn, replay(h), rl_key(kl, j));
                    assert(key_same(vn, v0, rl_key(kl, j)));
                    lemma_lock_consistent_same(vn, v0, rl_key(kl, j));
                }
                // [T3b-2] the gate assembled lock by lock (`lemma_resolve_gate_of`: the stable part's facts, the two store facts)
                assert(crate::ports::tikv::surface::abort::rl_hosted(cfg, si, kl, st));
                crate::ports::tikv::storage::txn::commands::resolve_lock::lemma_resolve_gate_of(cfg, si, kl, st, v0);
                assert(resolve_gate(kl, st, v0));
        },
        Command::AcquirePessimisticLockResumed(c) => { // [PL-6c] the gate from the items' static premises at the well-formed view
            let its = c.items@;
            assert forall|j: int| 0 <= j < its.len() implies is_encoded((#[trigger] its[j]).key.0@)
                && its[j].params.for_update_ts.0 >= its[j].params.start_ts.0 by {
                assert(crate::ports::tikv::surface::resumed::item_static(cfg, si, its[j]));
            }
            assert(crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock_resumed::res_gate(its, v0));
        },
        Command::Prewrite(c) => {
            // [T2-4g] the request's shape is the stable part's; the view is well formed
            assert(cmd_gate(cmdg, v0));
        },
        Command::PrewritePessimistic(c) => { // [T4c-H3k] the gate from the stable part at the well-formed view
            assert forall|pw: Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>| #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::matches_p(c, pw) implies
                prewriter_gate(pw, v0, ContextFacts { extra_op: ExtraOp::Noop, async_apply_prewrite: false }) by {
                assert(prewriter_gate(pw, v0, crate::ports::tikv::surface::ready::noop_facts()));
            }
            assert(cmd_gate(cmdg, v0));
        },
        _ => {},
    }
}

/// [T2-4f] The decision core on the snapshot, off any lock (TiKV's `process_write` runs on the snapshot alone): the
/// certificate of its result at the snapshot's view.
pub fn run_effect_exec<S: Snapshot, L: LockManager>(cmd: Command, snap: S, ctx: WriteContext<'_, L>) -> (r: Result<WriteResult>)
    requires cmd_gate(cmd, snap.mvcc_view()), ctx.facts().extra_op == ExtraOp::Noop,
    ensures r is Ok ==> effect_cert(cmd, snap.mvcc_view(), r.unwrap()),
{
    let ghost v0 = snap.mvcc_view();
    let ghost cmdg = cmd;
    match cmd {
        Command::Commit(c) => {
            let rc = <Commit as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        Command::Cleanup(c) => {
            let rc = <Cleanup as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        Command::Rollback(c) => {
            let rc = <Rollback as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        Command::CheckTxnStatus(c) => {
            let rc = <CheckTxnStatus as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        Command::ResolveLockLite(c) => {
            let rc = <ResolveLockLite as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        Command::ResolveLock(c) => {
            let rc = <ResolveLock as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        // [T2-4g] the prewrite
        Command::Prewrite(c) => {
            proof {
                // [T3b-2] spelled out: the gate reads the context's extra-op only
                let p = c.spec_prewriter(arbitrary());
                assert(cmd_gate(cmdg, v0));
                assert(prewriter_gate(p, v0, ContextFacts { extra_op: ExtraOp::Noop, async_apply_prewrite: false }));
                assert(ctx.facts().extra_op == ExtraOp::Noop);
                crate::ports::tikv::storage::txn::commands::prewrite::lemma_prewriter_gate_ctx(p, v0, ContextFacts { extra_op: ExtraOp::Noop, async_apply_prewrite: false }, ctx.facts());
                assert(prewriter_gate(p, v0, ctx.facts()));
            }
            let rc = <Prewrite as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        Command::PrewritePessimistic(c) => { // [T4c-H3k]
            proof {
                // the gate reads the context's extra-op only
                assert forall|pw: Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>| #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::matches_p(c, pw) implies prewriter_gate(pw, v0, ctx.facts()) by {
                    crate::ports::tikv::storage::txn::commands::prewrite::lemma_prewriter_gate_ctx(pw, v0, ContextFacts { extra_op: ExtraOp::Noop, async_apply_prewrite: false }, ctx.facts());
                }
            }
            let rc = <PrewritePessimistic as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        // the kinds the host does not admit (`cmd_gate` is false of them): unreachable
        Command::ResolveLockReadPhase(c) => { proof { assert(false); } Err(unreachable_kind_error()) },
        // [T4b] the pessimistic commands; [T4c-H3f] [T4c-H3j] admitted (`CHost` admits no acquire, `fine_stable`)
        Command::AcquirePessimisticLock(c) => { // [T4c-H3j]
            let rc = <crate::ports::tikv::storage::txn::commands::AcquirePessimisticLock as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        Command::PessimisticRollback(c) => { // [T4c-H3f]
            let rc = <crate::ports::tikv::storage::txn::commands::PessimisticRollback as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        Command::PessimisticRollbackReadPhase(c) => { proof { assert(false); } Err(unreachable_kind_error()) },
        Command::AcquirePessimisticLockResumed(c) => { // [PL-6c]
            let rc = <crate::ports::tikv::storage::txn::commands::AcquirePessimisticLockResumed as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        Command::TxnHeartBeat(c) => { // [HB-4]
            let rc = <crate::ports::tikv::storage::txn::commands::TxnHeartBeat as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
        Command::CheckSecondaryLocks(c) => { // [T3b-3]
            let rc = <CheckSecondaryLocks as WriteCommand<S, L>>::process_write(c, snap, ctx);
            proof { if rc is Ok { assert(effect_cert(cmdg, v0, rc.unwrap())); } }
            rc
        },
    }
}

/// [T2-4f] The certificate carried to the write (under the engine's lock, at the then-current history `h` and view
/// `vn`, which agrees with the snapshot on the command's keys — the latches): the segments the batch explains, the
/// composed history, the frame — `effect_ok`. The re-basing of framework §9.6: whatever took effect between the
/// snapshot and the write wrote other keys, so the certificate computed at the snapshot explains the batch at `h`.
#[verifier::rlimit(250)] // [PL-2] was 80: the client contract's premise and its uses, the Couple's new clauses
pub proof fn lemma_effect_certify(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>, dom: ISet<u64>,
    cmd: Command, v0: MvccView, wr: WriteResult) -> (r: (Seq<Entry>, Seq<int>))
    requires
        store_inv(cfg, si, h, vn), store_composed(cfg, si, h, env, others, sch),
        cmd_stable(cfg, si, h, env, others, cmd), view_ok(v0),
        keys_carried(cmd, v0, vn, dom),
        effect_cert(cmd, v0, wr),
        cmd_classic(cmd, v0), // [T3b-2] the abort side's classic-lock premise (until T3b-4)
        cmd_overlap_free(cmd, v0), // [T3b-5] the overlapped-rollback premise (until T3b-5 step 3)
        // [T3b-6c-2] an async prewrite: the store's fence for its key guards, the fallback's record
        cmd is Prewrite ==> guards_fenced(h, wr.lock_guards@) && prewrite_fallback_wrote(cmd->Prewrite_0.spec_prewriter(arbitrary()), v0, wr)
            && prewrite_1pc_fallback_wrote(cmd->Prewrite_0.spec_prewriter(arbitrary()), v0, wr), // [1PC-4c]
        onepc_prims_ok(cfg, replay(h)), // [1PC-4c]
        cmd is AcquirePessimisticLock || cmd is AcquirePessimisticLockResumed ==> cmd_ready(cfg, si, h, env, others, cmd), // [T4c-H3j] the acquire's premises ([PL-2] P-1 gone: all static); [PL-6c] the resumed acquire's
        crate::ports::tikv::surface::ready::cmd_not_given_up(cmd, replay(h)), // [PL-2] the client contract at the effect
        // [T4d-4b] a pessimistic async prewrite: the store's fence for its key guards, the fallback's record, the fence over
        // the protected rollbacks ([fix T-4] no client contract P-3)
        cmd is PrewritePessimistic ==> crate::ports::tikv::surface::pess_async::pp_async_premises(h, cmd->PrewritePessimistic_0, v0, wr)
            && crate::ports::tikv::surface::onepc_pess_host::pp1_premises(cmd->PrewritePessimistic_0, v0, wr), // [T4d-5e] a one-phase request's
    ensures effect_ok(cfg, si, h, vn, env, others, sch, dom, cmd, wr, r.0, r.1),
{
    let cmdg = cmd;
    crate::ports::tikv::surface::asks::lemma_cmd_covers(cfg, cmdg); crate::ports::tikv::surface::asks::lemma_segs_ask_refl(cfg, h, cmdg); // [DS-W3]
    lemma_extends_refl(h);
    lemma_run_wf(cfg, si, h, env, others, sch);
    lemma_overlap_free_same(cmdg, v0, vn); // [T3b-5] the premise carried to the current view (the keys are held)
    if cmdg is Cleanup || cmdg is Rollback || cmdg is CheckTxnStatus { lemma_ready_of_stable(cfg, si, h, env, others, vn, cmdg); }
    match cmd {
        Command::Commit(c) => {
            let cg = c;
            let keys = c.keys@;
                    let (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                        #[trigger] commit_chain(v0, keys, cg.lock_ts, cg.commit_ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
                    let n = keys.len() as int;
                    let log1 = commit_log(cfg, h, keys, cg.lock_ts.0 as int, cg.commit_ts.0 as int, oB, n);
                    crate::ports::tikv::surface::asks::lemma_commit_log_asks(cfg, h, h, keys, cg.lock_ts.0 as int, cg.commit_ts.0 as int, oB, n, cmdg); // [DS-W3]
                    let sch1 = commit_sched(sch, oB, n);
                                            assert forall|j: int| 0 <= j < keys.len() implies key_same(v0, vn, (#[trigger] keys[j]).0@) && dom.contains(key_hash(keys[j].0@)) by {
                            assert(cmd_keys(cmdg)[j] == keys[j]);
                        }
                        lemma_commit_chain_stable_same(v0, vn, keys, cg.lock_ts, cg.commit_ts, sB, oB);
                        // [T2-4e] the committed keys are fresh: the transaction's lock is on them at the current view; [PL-9] as a
                        // commit needs them: a rollback at the commit timestamp marked on the lock (`commit_overlap_ok`, M2')
                        crate::ports::tikv::surface::compose_bridge::lemma_run_wf_cp(cfg, si, h, env, others, sch); // [T4c]
                        assert forall|j: int| 0 <= j < keys.len() implies crate::ports::tikv::surface::ready::commit_overlap_ok(vn, (#[trigger] keys[j]).0@, cg.lock_ts.0 as int, cg.commit_ts.0 as int) by {
                            assert(cmd_overlap_free(cmdg, vn));
                        }
                        crate::ports::tikv::surface::ready::lemma_commit_marked_from_view(cfg, si, h, vn, env, others, keys, cg.lock_ts, cg.commit_ts, sB, oB);
                        lemma_decided_commit_of_evidence(cfg, si, h, env, others, sch, cg.lock_ts.0 as int, cg.commit_ts.0 as int); // [T3b-4 step 2b]
                        crate::ports::tikv::surface::segments::lemma_commit_segments_m(cfg, si, h, vn, keys, cg.lock_ts, cg.commit_ts, sB, oB, n);
                        lemma_commit_log_extends(cfg, h, keys, cg.lock_ts.0 as int, cg.commit_ts.0 as int, oB, n);
                        crate::ports::tikv::surface::compose_bridge::lemma_commit_log_composed_m(cfg, si, h, env, others, sch, vn, keys, cg.lock_ts, cg.commit_ts, sB, oB, n);
                        if crate::ports::tikv::surface::run_model::slice_eff(env, cmdg) { // [TIO-5c]
                            crate::ports::tikv::surface::compose_bridge::lemma_commit_log_claims_eff(cfg, si, h, env, others, sch, vn, cg, sB, oB);
                        }
                        assert(sB.last() == sB[n]);
                        lemma_commit_chain_held(vn, keys, cg.lock_ts, cg.commit_ts, sB, oB, dom, n);
                        lemma_mins_frame_of_shrink(replay(h), replay(log1), cmdg); // [T3b-6c-2]
                        lemma_txn_kept_of(replay(h), replay(log1), cmdg); // [T4c-H3i] the transaction frame
                        assert(log_frame(replay(h), replay(log1), cmdg));
                lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
                    
                    (log1, sch1)
        },
        Command::CheckSecondaryLocks(c) => { // [T3b-3]
            let cg = c;
            let ks = c.keys@;
            let ts = c.start_ts;
            assert forall|j: int| 0 <= j < ks.len() implies key_same(v0, vn, (#[trigger] ks[j]).0@) && dom.contains(key_hash(ks[j].0@)) by {
                assert(cmd_keys(cmdg)[j] == ks[j]);
            }
            let (sR, tR, done) = choose|states: Seq<MvccTxn>, sts: Seq<SecondaryLockStatus>, done: int|
                #[trigger] csl_chain(v0, ks, ts, states, sts, done)
                && wr.to_be_write.modifies@ == states.last().modifies@
                && csl_status_ok(wr.pr->SecondaryLocksStatus_status, sts, done);
            let log1 = csl_log(cfg, h, vn, ks, ts, sR, done);
            crate::ports::tikv::surface::asks::lemma_csl_log_asks(cfg, h, h, vn, ks, ts, sR, done, cmdg); // [DS-W3]
            let sch1 = csl_sched(sch, vn, ks, ts, sR, done);
            lemma_csl_chain_stable_same(v0, vn, ks, ts, sR, tR, done);
            lemma_csl_chain_segments(cfg, si, h, vn, ks, ts, sR, tR, done, done);
            lemma_csl_chain_composed(cfg, si, h, env, others, sch, vn, ks, ts, sR, tR, done, done);
            assert(sR.last() == sR[done]);
            assert(view_after(vn, wr.to_be_write.modifies@) == rb_run_view(vn, sR, done));
            lemma_csl_chain_held(vn, ks, ts, sR, tR, dom, done);
            if ks.len() == 0 { assert(done == 0); assert(log1 == h); }
            lemma_mins_frame_of_shrink(replay(h), replay(log1), cmdg); // [T3b-6c-2] [T4c] the fences touch no lock; a pessimistic rollback removes one
            assert(log_frame(replay(h), replay(log1), cmdg));
                lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
            (log1, sch1)
        },
        Command::AcquirePessimisticLock(c) => { // [T4c-H3j] (its own lemma: the arm's size, MS-1)
            lemma_effect_certify_acq(cfg, si, h, vn, env, others, sch, dom, cmdg, v0, wr)
        },
        Command::AcquirePessimisticLockResumed(c) => { // [PL-6c] (its own lemma, `resumed.rs`)
            crate::ports::tikv::surface::resumed::lemma_effect_certify_res(cfg, si, h, vn, env, others, sch, dom, cmdg, v0, wr)
        },
        Command::PrewritePessimistic(c) => { // [T4c-H3k] (its own lemma)
            lemma_effect_certify_pp(cfg, si, h, vn, env, others, sch, dom, cmdg, v0, wr)
        },
        Command::TxnHeartBeat(c) => { // [HB-4] a stutter: the history and the schedule as they were
            let kb = c.primary_key.0@;
            assert(cmd_keys(cmdg)[0] == c.primary_key);
            assert(key_same(v0, vn, kb) && dom.contains(key_hash(kb)));
            crate::ports::tikv::surface::heartbeat::lemma_hb_write(cfg, si, h, vn, kb, c.start_ts, c.advise_ttl, v0, wr.to_be_write.modifies@, dom);
            assert(log_frame(replay(h), replay(h), cmdg));
            (h, sch)
        },
        Command::PessimisticRollback(c) => { // [T4c-H3f]
            let ks = c.keys@;
            let ts = c.start_ts;
            let fut = c.for_update_ts;
            assert forall|j: int| 0 <= j < ks.len() implies key_same(v0, vn, (#[trigger] ks[j]).0@) && dom.contains(key_hash(ks[j].0@)) by {
                assert(cmd_keys(cmdg)[j] == ks[j]);
            }
            let sR = choose|states: Seq<MvccTxn>| #[trigger] crate::ports::tikv::storage::txn::commands::pessimistic_rollback::pr_chain(v0, ks, ts, fut, states)
                && wr.to_be_write.modifies@ == states.last().modifies@;
            let nk = ks.len() as int;
            let log1 = crate::ports::tikv::surface::segments::pr_log(cfg, h, vn, ks, ts, fut, nk);
            crate::ports::tikv::surface::asks::lemma_pr_log_asks(cfg, h, h, vn, ks, ts, fut, nk, cmdg); // [DS-W3]
            let sch1 = crate::ports::tikv::surface::segments::pr_sched(sch, vn, ks, ts, fut, nk);
            crate::ports::tikv::surface::segments::lemma_pr_chain_stable_same(v0, vn, ks, ts, fut, sR);
            crate::ports::tikv::surface::segments::lemma_pr_segments(cfg, si, h, vn, ks, ts, fut, sR, nk);
            crate::ports::tikv::surface::compose_bridge::lemma_pr_log_composed(cfg, si, h, env, others, sch, vn, ks, ts, fut, sR, nk);
            assert(sR.last() == sR[nk]);
            crate::ports::tikv::surface::segments::lemma_pr_chain_held(vn, ks, ts, fut, sR, dom, nk);
            // the frame: the locks, their minima and the pessimistic marks alone
            assert forall|k2: int, c2: int| !eff_ex_at(cmdg, c2) && #[trigger] fresh_at(replay(h), k2, c2) implies fresh_at(replay(log1), k2, c2) by {}
            assert forall|k2: int, t2: int| !eff_ex_start(cmdg, t2) && #[trigger] fresh_start(replay(h), k2, t2) implies fresh_start(replay(log1), k2, t2) by {}
            lemma_mins_frame_of_shrink(replay(h), replay(log1), cmdg);
            assert(log_frame(replay(h), replay(log1), cmdg));
            lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
            (log1, sch1)
        },
        Command::Cleanup(c) => {
            let cg = c;
            let kb = c.key.0@;
            let ts = c.start_ts;
            assert(cmd_keys(cmdg)[0] == cg.key);
            assert(key_same(v0, vn, kb) && dom.contains(key_hash(kb)));
                    let (o, n, rel) = choose|old: MvccTxn, new: MvccTxn, rel: Option<ReleasedLock>|
                        #[trigger] cleanup_outcome(v0, kb, ts, true, old, new, rel)
                        && old.modifies@.len() == 0 && old.start_ts == ts && wr.to_be_write.modifies@ == new.modifies@;
                    let st = cu_stages(vn, kb, ts, true, o, n);
                    let log1 = cleanup_log(cfg, h, vn, kb, ts, true, o, n, st);
                    crate::ports::tikv::surface::asks::lemma_cleanup_log_asks(cfg, h, h, vn, kb, ts, true, o, n, st, cmdg); // [DS-W3]
                    let sch1 = cleanup_sched(sch, crate::ports::tikv::surface::abort::cu_segs(vn, kb, ts, true, o, n)); // [T3b-5 step 3c (C)] segments
                                            lemma_cleanup_outcome_stable_same(v0, vn, kb, ts, true, o, n, rel);
                        assert(crate::ports::tikv::surface::views::classic_lock(v0, kb)); assert(lock_at(vn, kb) == lock_at(v0, kb)); assert(crate::ports::tikv::surface::views::classic_lock(vn, kb)); // [T3b-2] from `cmd_classic` at v0, the key the same
                        lemma_cleanup_segments(cfg, si, h, vn, kb, ts, true, o, n, rel, st);
                        lemma_cleanup_batch_view(vn, kb, ts, true, o, n, rel);
                        lemma_cleanup_log_composed(cfg, si, h, env, others, sch, vn, kb, ts, true, o, n, rel, st);
                        assert(view_after(vn, wr.to_be_write.modifies@) == view_after(vn, n.modifies@));
                        assert(batch_held(o.modifies@, dom));
                        lemma_cleanup_outcome_held(vn, kb, ts, true, o, n, rel, dom);
                        lemma_mins_frame_of_shrink(replay(h), replay(log1), cmdg); // [T3b-6c-2]
                        lemma_txn_kept_of(replay(h), replay(log1), cmdg); // [T4c-H3i] the transaction frame
                        assert(log_frame(replay(h), replay(log1), cmdg));
                lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
                    
                    (log1, sch1)
        },
        Command::Rollback(c) => {
            let cg = c;
            let ks = c.keys@;
            let ts = c.start_ts;
            assert forall|j: int| 0 <= j < ks.len() implies key_same(v0, vn, (#[trigger] ks[j]).0@) && dom.contains(key_hash(ks[j].0@)) by {
                assert(cmd_keys(cmdg)[j] == ks[j]);
            }
                    let (sR, oR) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                        #[trigger] rollback_chain(v0, ks, ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
                    let nk = ks.len() as int;
                    let log1 = rollback_log(cfg, h, vn, ks, ts, sR, nk);
                    crate::ports::tikv::surface::asks::lemma_rollback_log_asks(cfg, h, h, vn, ks, ts, sR, nk, cmdg); // [DS-W3]
                    let sch1 = rollback_sched(sch, vn, ks, ts, sR, nk);
                                            lemma_rollback_chain_stable_same(v0, vn, ks, ts, sR, oR);
                        assert forall|j: int| 0 <= j < ks.len() implies crate::ports::tikv::surface::views::classic_lock(vn, (#[trigger] ks[j]).0@) by { assert(key_same(v0, vn, ks[j].0@)); assert(lock_at(vn, ks[j].0@) == lock_at(v0, ks[j].0@)); } // [T3b-2]
                        // [T3b-4 step 2b-3] the chains' premises in the resolver's form
                        crate::ports::tikv::surface::compose_bridge::lemma_resolver_evidence_of_client(cfg, si, h, env, others, vn, ks, ts.0 as int);
                        crate::ports::tikv::surface::compose_bridge::lemma_rollback_keys_premises(cfg, si, h, env, others, sch, vn, ks, ts.0 as int);
                        lemma_rollback_chain_segments(cfg, si, h, vn, ks, ts, sR, oR, nk);
                        lemma_rollback_chain_view(vn, ks, ts, sR, oR);
                        lemma_rollback_chain_composed(cfg, si, h, env, others, sch, vn, ks, ts, sR, oR, nk);
                        assert(view_after(vn, wr.to_be_write.modifies@) == rb_run_view(vn, sR, nk));
                        lemma_rollback_chain_held(vn, ks, ts, sR, oR, dom, nk);
                        if nk == 0 { assert(log1 == h); }
                        lemma_mins_frame_of_shrink(replay(h), replay(log1), cmdg); // [T3b-6c-2]
                        assert(log_frame(replay(h), replay(log1), cmdg));
                lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
                    
                    (log1, sch1)
        },
        Command::CheckTxnStatus(c) => {
            let cg = c;
            let kb = c.primary_key.0@;
            let ts = c.lock_ts;
            assert(cmd_keys(cmdg)[0] == cg.primary_key);
            assert(key_same(v0, vn, kb) && dom.contains(key_hash(kb)));
                    let (o, n, st, rel) = choose|old: MvccTxn, new: MvccTxn, status: TxnStatus, rel: Option<ReleasedLock>|
                        #[trigger] check_outcome(v0, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, cg.resolving_pessimistic_lock, old, new, (status, rel))
                        && old.modifies@.len() == 0 && old.start_ts == ts && wr.to_be_write.modifies@ == new.modifies@
                        && wr.pr == (ProcessResult::TxnStatus { txn_status: status })
                        && wr.known_txn_status@ == check_known(ts, status);
                    let r0 = (st, rel);
                    let stg = ck_stages(vn, kb, ts, cg.caller_start_ts, o, n, r0);
                    let log1 = ck_log(cfg, h, vn, kb, ts, cg.caller_start_ts, o, n, r0, stg);
                    crate::ports::tikv::surface::asks::lemma_ck_log_asks(cfg, h, h, vn, kb, ts, cg.caller_start_ts, o, n, r0, stg, cmdg); // [DS-W3]
                    let sch1 = cleanup_sched(sch, stg);
                                            lemma_check_outcome_stable_same(v0, vn, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, cg.resolving_pessimistic_lock, o, n, r0);
                        lemma_env_cert(cfg, si, h, env, others, sch);
                        assert(lock_at(vn, kb) == lock_at(v0, kb)); // the key the same
                        lemma_check_segments(cfg, si, h, vn, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, cg.resolving_pessimistic_lock, o, n, r0, stg);
                        lemma_check_batch_view(vn, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, cg.resolving_pessimistic_lock, o, n, r0);
                        lemma_check_log_composed(cfg, si, h, env, others, sch, vn, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, cg.resolving_pessimistic_lock, o, n, r0, stg);
                        assert(view_after(vn, wr.to_be_write.modifies@) == view_after(vn, n.modifies@));
                        assert(batch_held(o.modifies@, dom));
                        lemma_check_outcome_held(vn, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, cg.resolving_pessimistic_lock, o, n, r0, dom);
                        lemma_mins_frame_of_shrink(replay(h), replay(log1), cmdg); // [T3b-6c-2]
                        lemma_txn_kept_of(replay(h), replay(log1), cmdg); // [T4c-H3i] the transaction frame
                        assert(log_frame(replay(h), replay(log1), cmdg));
                lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
                    
                    (log1, sch1)
        },
        Command::ResolveLockLite(c) => {
            let committing = c.commit_ts.0 != 0;
            let ks = c.resolve_keys@;
            let ts = c.start_ts;
            let cts = c.commit_ts;
            let cg = c;
            assert forall|j: int| 0 <= j < ks.len() implies key_same(v0, vn, (#[trigger] ks[j]).0@) && dom.contains(key_hash(ks[j].0@)) by {
                assert(cmd_keys(cmdg)[j] == ks[j]);
            }
                    if committing {
                        let (sC, oC) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                            #[trigger] commit_chain(v0, ks, ts, cts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
                        let nk = ks.len() as int;
                        let log1 = commit_log(cfg, h, ks, ts.0 as int, cts.0 as int, oC, nk);
                        crate::ports::tikv::surface::asks::lemma_commit_log_asks(cfg, h, h, ks, ts.0 as int, cts.0 as int, oC, nk, cmdg); // [DS-W3]
                        let sch1 = commit_sched(sch, oC, nk);
                                                    lemma_commit_chain_stable_same(v0, vn, ks, ts, cts, sC, oC);
                            assert forall|j: int| 0 <= j < ks.len() implies crate::ports::tikv::surface::ready::commit_overlap_ok(vn, (#[trigger] ks[j]).0@, ts.0 as int, cts.0 as int) by {
                                assert(cmd_overlap_free(cmdg, vn));
                            } // [T3b-5] [PL-9]
                            crate::ports::tikv::surface::compose_bridge::lemma_run_wf_cp(cfg, si, h, env, others, sch); // [T4c]
                            crate::ports::tikv::surface::ready::lemma_commit_marked_from_view(cfg, si, h, vn, env, others, ks, ts, cts, sC, oC); // [T2-4e] [PL-9]
                            lemma_decided_commit_of_evidence(cfg, si, h, env, others, sch, ts.0 as int, cts.0 as int); // [T3b-4 step 2b]
                            crate::ports::tikv::surface::segments::lemma_commit_segments_m(cfg, si, h, vn, ks, ts, cts, sC, oC, nk);
                            lemma_commit_log_extends(cfg, h, ks, ts.0 as int, cts.0 as int, oC, nk);
                            crate::ports::tikv::surface::compose_bridge::lemma_commit_log_composed_m(cfg, si, h, env, others, sch, vn, ks, ts, cts, sC, oC, nk);
                            assert(sC.last() == sC[nk]);
                            lemma_commit_chain_held(vn, ks, ts, cts, sC, oC, dom, nk);
                            if nk == 0 { assert(log1 == h); }
                            lemma_mins_frame_of_shrink(replay(h), replay(log1), cmdg); // [T3b-6c-2]
                            lemma_txn_kept_of(replay(h), replay(log1), cmdg); // [T4c-H3i] the transaction frame
                            assert(log_frame(replay(h), replay(log1), cmdg));
                lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
                        
                        (log1, sch1)
                    } else {
                        let (sR, oR) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                            #[trigger] rollback_chain(v0, ks, ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
                        let nk = ks.len() as int;
                        let log1 = rollback_log(cfg, h, vn, ks, ts, sR, nk);
                        crate::ports::tikv::surface::asks::lemma_rollback_log_asks(cfg, h, h, vn, ks, ts, sR, nk, cmdg); // [DS-W3]
                        let sch1 = rollback_sched(sch, vn, ks, ts, sR, nk);
                                                    lemma_rollback_chain_stable_same(v0, vn, ks, ts, sR, oR);
                            crate::ports::tikv::surface::compose_bridge::lemma_chain_premise_of_resolver(cfg, si, h, env, others, ks, ts.0 as int); // [C-2]
                            crate::ports::tikv::surface::compose_bridge::lemma_rollback_keys_premises(cfg, si, h, env, others, sch, vn, ks, ts.0 as int);
                            lemma_rollback_chain_segments(cfg, si, h, vn, ks, ts, sR, oR, nk);
                            lemma_rollback_chain_view(vn, ks, ts, sR, oR);
                            lemma_rollback_chain_composed(cfg, si, h, env, others, sch, vn, ks, ts, sR, oR, nk);
                            assert(view_after(vn, wr.to_be_write.modifies@) == rb_run_view(vn, sR, nk));
                            lemma_rollback_chain_held(vn, ks, ts, sR, oR, dom, nk);
                            if nk == 0 { assert(log1 == h); }
                            lemma_mins_frame_of_shrink(replay(h), replay(log1), cmdg); // [T3b-6c-2]
                            lemma_txn_kept_of(replay(h), replay(log1), cmdg); // [T4c-H3i] the transaction frame
                            assert(log_frame(replay(h), replay(log1), cmdg));
                lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
                        
                        (log1, sch1)
                    }
        },
        Command::ResolveLock(c) => {
            let cg = c;
            let kl = c.key_locks@;
            let st = c.txn_status@;
            assert forall|j: int| 0 <= j < kl.len() implies key_same(v0, vn, #[trigger] rl_key(kl, j)) && dom.contains(key_hash(rl_key(kl, j))) by {
                assert(cmd_keys(cmdg)[j] == kl[j].0);
                assert(rl_key(kl, j) == cmd_keys(cmdg)[j].0@);
            }
                    let (done, sR, oR) = choose|done: int, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                        #[trigger] resolve_chain(v0, kl, st, states, outs, done) && wr.to_be_write.modifies@ == states.last().modifies@
                        && known_ok(wr.known_txn_status@, kl, st, done)
                        && (resolve_keys_cost(kl, st, kl.len() as int) < MAX_TXN_WRITE_SIZE as int ==> done == kl.len() && (cg.scan_key is None ==> wr.pr == ProcessResult::Res));
                    let log1 = resolve_log(cfg, h, vn, kl, st, sR, oR, done);
                    crate::ports::tikv::surface::asks::lemma_resolve_log_asks(cfg, h, h, vn, kl, st, sR, oR, done, cmdg); // [DS-W3]
                    let sch1 = resolve_sched(sch, vn, kl, st, sR, oR, done);
                                            assert(done == kl.len());
                        lemma_resolve_chain_stable_same(v0, vn, kl, st, sR, oR, done);
                        crate::ports::tikv::surface::compose_bridge::lemma_run_wf_cp(cfg, si, h, env, others, sch); // [T4c]
                        lemma_resolve_fresh_from_view(cfg, si, h, vn, env, others, kl, st, sR, oR, done); // [T2-4e]
                        // [T3b-4 step 2b] a committed lock's transaction, if decided, is decided and committed at the status (`resolve_evidence_at`, `run_wf`)
                        assert forall|j: int| 0 <= j < kl.len() && rl_cts(st, kl, j).0 != 0 implies
                            crate::ports::tikv::surface::couple::decided_commit(replay(h), (#[trigger] rl_txn(kl, j)).0 as int, rl_cts(st, kl, j).0 as int) by {
                            assert(resolve_evidence_at(cfg, si, h, env, others, kl, st, j));
                            lemma_decided_commit_of_evidence(cfg, si, h, env, others, sch, rl_txn(kl, j).0 as int, rl_cts(st, kl, j).0 as int);
                        }
                        crate::ports::tikv::surface::compose_bridge::lemma_resolve_locks_premises(cfg, si, h, env, others, sch, vn, kl, st); // [T3b-4 step 2b-3]
                        lemma_resolve_chain_segments(cfg, si, h, vn, kl, st, sR, oR, done, done);
                        lemma_resolve_chain_view(vn, kl, st, sR, oR, done);
                        lemma_resolve_chain_composed(cfg, si, h, env, others, sch, vn, kl, st, sR, oR, done, done);
                        assert(view_after(vn, wr.to_be_write.modifies@) == rb_run_view(vn, sR, done));
                        lemma_resolve_chain_held(vn, kl, st, sR, oR, done, dom, done);
                        if done == 0 { assert(log1 == h); }
                        lemma_mins_frame_of_shrink(replay(h), replay(log1), cmdg); // [T3b-6c-2]
                        lemma_txn_kept_of(replay(h), replay(log1), cmdg); // [T4c-H3i] the transaction frame
                        assert(log_frame(replay(h), replay(log1), cmdg));
                lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
                    
                    (log1, sch1)
        },
        Command::Prewrite(c) => {
            let cg = c;
            let pp = c.spec_prewriter(arbitrary());
            let t = c.start_ts;
            let tt = t.0 as int;
            assert forall|j: int| 0 <= j < cg.mutations@.len() implies
                key_same(v0, vn, (#[trigger] cg.mutations@[j]).spec_key().0@) && dom.contains(key_hash(cg.mutations@[j].spec_key().0@)) by {
                assert(cmd_keys(cmdg)[j] == cg.mutations@[j].spec_key());
            }
            if wr.to_be_write.modifies@.len() == 0 {
                // nothing written (roadmap §3.5, the second branch): the history and the view as they were
                assert(view_after(vn, wr.to_be_write.modifies@) == vn);
                assert(batch_held(wr.to_be_write.modifies@, dom));
                crate::ports::tikv::surface::run_model::lemma_segs_claim_refl(cfg, h, cmdg); // [TIO-5c]
                (h, sch)
            } else if pp.try_one_pc {
                // [1PC-4c] a one-phase request (`lemma_effect_certify_1pc`)
                lemma_effect_certify_1pc(cfg, si, h, vn, env, others, sch, dom, cmdg, v0, wr)
            } else if pp.secondary_keys is None {
                // [T3b-2] a classic request: the certificate's classic chain
                assert(prewriter_cert(pp, v0, Ok(wr)));
                assert(exists|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                    #[trigger] prewrite_chain(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, states, outs)
                    && ms.to_multiset() == pp.mutations@.to_multiset()
                    && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
                    && wr.to_be_write.modifies@ == states.last());
                let (ms, sP, oP) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                    #[trigger] prewrite_chain(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, states, outs)
                    && ms.to_multiset() == pp.mutations@.to_multiset()
                    && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
                    && wr.to_be_write.modifies@ == states.last();
                let perm = choose|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm);
                let np = ms.len() as int;
                lemma_muts_optimistic(ms);
                lemma_muts_hosted_perm(cfg, si, pp.mutations@, ms, perm, tt);
                // the mutations are the request's, permuted: their keys agree between the views and are held
                // ([T3b-5] no freshness for the start timestamp: a commit at it is an admitted overlapped write)
                assert forall|j: int| 0 <= j < ms.len() implies
                    key_same(v0, vn, (#[trigger] ms[j]).spec_key().0@) && dom.contains(key_hash(ms[j].spec_key().0@)) by {
                    assert(ms[j] == pp.mutations@[perm[j]]);
                }
                lemma_prewrite_chain_stable_same(v0, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sP, oP);
                lemma_prewrite_segments(cfg, si, h, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sP, oP, np);
                lemma_prewrite_log_extends(cfg, h, vn, ms, t, oP, np);
                lemma_prewrite_log_composed(cfg, si, h, env, others, sch, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sP, oP, np);
                lemma_prewrite_chain_held(vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sP, oP, dom, np);
                let log1 = prewrite_log(cfg, h, vn, ms, t, oP, np);
                crate::ports::tikv::surface::asks::lemma_prewrite_log_asks(cfg, h, h, vn, ms, t, oP, np, cmdg); // [DS-W3]
                let sch1 = prewrite_sched(sch, vn, ms, t, oP, np);
                crate::ports::tikv::surface::run_model::lemma_prewrite_log_claims(cfg, h, vn, ms, cg, oP, np); // [TIO-5c]
                assert(sP.last() == sP[np]);
                // the frame: a prewrite installs and rolls back nothing, the evidence fields are untouched
                lemma_mins_frame_of_shrink(replay(h), replay(log1), cmdg);
                assert(log_frame(replay(h), replay(log1), cmdg));
                lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
                (log1, sch1)
            } else {
                // [T3b-6c-2] an async-commit request: the certificate's async chain at the snapshot, re-based onto the
                // effect's view (its keys look as at the snapshot: the latches), its fence off the key guards it hands
                // the write (`guards_fenced`: the store's reads at its data keys are below the records' minima), the
                // fallback's record (`prewrite_fallback_wrote`); the segments and the composition as the async driver's
                assert(prewriter_cert(pp, v0, Ok(wr)));
                assert(exists|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_async(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, states, outs)
                    && ms.to_multiset() == pp.mutations@.to_multiset()
                    && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
                    && wr.to_be_write.modifies@ == states.last()
                    && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
                    && guards_of(wr.lock_guards@, muts::<Optimistic>(ms), states, outs, fb));
                let (ms, sP, oP, fb) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_async(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, pp.secondary_keys, fb, states, outs)
                    && ms.to_multiset() == pp.mutations@.to_multiset()
                    && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
                    && wr.to_be_write.modifies@ == states.last()
                    && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
                    && guards_of(wr.lock_guards@, muts::<Optimistic>(ms), states, outs, fb);
                let perm = choose|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm);
                let np = ms.len() as int;
                let sk = pp.secondary_keys;
                lemma_muts_optimistic(ms);
                lemma_muts_hosted_perm(cfg, si, pp.mutations@, ms, perm, tt);
                assert(prewrite_chain_async(v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sk, fb, sP, oP));
                assert(guards_of(wr.lock_guards@, ms, sP, oP, fb));
                // the fallback's record: the premise, at the chain the certificate exhibits
                assert(prewrite_fallback_wrote(pp, v0, wr));
                assert(fb < np && too_large(oP[fb]) ==> sP[fb + 1].len() > sP[fb].len());
                // the mutations are the request's, permuted: their keys agree between the views and are held
                assert forall|j: int| 0 <= j < ms.len() implies
                    key_same(v0, vn, (#[trigger] ms[j]).spec_key().0@) && dom.contains(key_hash(ms[j].spec_key().0@)) by {
                    assert(ms[j] == pp.mutations@[perm[j]]);
                }
                lemma_prewrite_chain_async_stable_same(v0, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sk, fb, sP, oP);
                // the fence: each async record's key guard holds the published lock (`guards_of`), and the store's recorded
                // reads at a data key are below that lock's minimum (`guards_fenced`)
                if fb >= np {
                    assert forall|j2: int, r: Read| 0 <= j2 < ms.len() && async_writes(vn, ms, t, pp.primary@, sk, fb, oP, j2)
                        && cfg.c[tt].data_keys.contains(kid(ms[j2].spec_key().0@))
                        && #[trigger] replay(h).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) implies oP[j2].unwrap().0.0 as int > r.ts by {
                        lemma_async_written_lock(vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sk, fb, sP, oP, j2);
                        let kb = ms[j2].spec_key().0@;
                        let g = choose|g: int| 0 <= g < wr.lock_guards@.len() && (#[trigger] wr.lock_guards@[g]).key@ == kb
                            && wr.lock_guards@[g].published@ == lock_of(sP[j2 + 1].last()->Put_2@);
                        let l = lock_of(sP[j2 + 1].last()->Put_2@).unwrap();
                        assert(is_data_mutation(ms[j2]));
                        assert(is_data_lock(l));
                        assert(wr.lock_guards@[g].published@ is Some && is_data_lock(wr.lock_guards@[g].published@.unwrap()));
                        assert(r.ts < lock_min(wr.lock_guards@[g].published@.unwrap()));
                        assert(lock_min(l) == oP[j2].unwrap().0.0 as int);
                    }
                }
                lemma_prewrite_segments_async(cfg, si, h, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sk, fb, sP, oP, np);
                lemma_prewrite_log_async_extends(cfg, h, vn, ms, t, pp.primary@, sk, fb, sP, oP, np);
                lemma_prewrite_log_async_composed(cfg, si, h, env, others, sch, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sk, fb, sP, oP, np);
                lemma_prewrite_chain_async_held(vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sk, fb, sP, oP, dom, np);
                let log1 = prewrite_log_async(cfg, h, vn, ms, t, pp.primary@, sk, fb, sP, oP, np);
                crate::ports::tikv::surface::asks::lemma_prewrite_log_async_asks(cfg, h, h, vn, ms, t, pp.primary@, sk, fb, sP, oP, np, cmdg); // [DS-W3]
                let sch1 = prewrite_sched_async(sch, vn, ms, t, pp.primary@, sk, fb, sP, oP, np);
                assert(async_chain_inv(cfg, si, h, vn, ms, t, pp.primary@, sk, fb, sP, oP, np));
                assert(sP.last() == sP[np]);
                assert(async_view(vn, ms, fb, sP, np) == view_after(vn, sP[np]));
                assert(store_inv(cfg, si, log1, view_after(vn, wr.to_be_write.modifies@)));
                assert(batch_held(wr.to_be_write.modifies@, dom));
                // the frame: a prewrite installs and rolls back nothing, the evidence fields are untouched; its new async
                // locks are its own transaction's (`mins_frame`): at a key a step wrote, the record is the transaction's
                // (an async record) or carries no minimum (a classic one, the fallback's); at a key its step left alone,
                // the batch is untouched, so the Couple at both ends reads the same lock; elsewhere the chain is framed
                let s0 = replay(h);
                let s1 = replay(log1);
                assert forall|k: int| #[trigger] s1.mins.dom().contains(k) && s1.locks.dom().contains(k) implies
                    (s0.mins.dom().contains(k) && s0.locks.dom().contains(k) && s1.locks[k] == s0.locks[k])
                    || (async_prewrite(cmdg) && cmd_has_txn(cmdg, s1.locks[k])) by {
                    if exists|j2: int| 0 <= j2 < ms.len() && (j2 < np || j2 == fb) && kid((#[trigger] ms[j2]).spec_key().0@) == k {
                        let j2 = choose|j2: int| 0 <= j2 < ms.len() && (j2 < np || j2 == fb) && kid((#[trigger] ms[j2]).spec_key().0@) == k;
                        let kb = ms[j2].spec_key().0@;
                        if fb < np && j2 == fb {
                            assert(fb_witness(s1, kid(ms[fb].spec_key().0@), tt));
                            assert(false);
                        } else if async_writes(vn, ms, t, pp.primary@, sk, fb, oP, j2) {
                            assert(s1.locks[k] == tt);
                            assert(async_prewrite(cmdg) && cmd_has_txn(cmdg, tt));
                        } else if classic_writes(vn, ms, t, pp.primary@, sk, fb, oP, j2) {
                            assert(false);
                        } else {
                            // the step wrote nothing: `Ok` on a duplicate or a `CheckNotExists`, or an error that is not the
                            // fallback's (before `fb` no step falls back; after it the steps are classic)
                            assert(!prewrite_writes(vn, kb, ms[j2], t, oP[j2]));
                            assert(prewrite_step(vn, kb, ms[j2], t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sec_at(sk, pp.primary@, ms, fb, j2), sP[j2], sP[j2 + 1], oP[j2]));
                            if oP[j2] is Err {
                                if j2 < fb { assert(!too_large(oP[j2])); } else { assert(sec_at(sk, pp.primary@, ms, fb, j2) is None); }
                            }
                            assert(sP[j2 + 1] == sP[j2]);
                            lemma_prewrite_chain_async_untouched(vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sk, fb, sP, oP, j2, np);
                            lemma_untouched(vn, sP[np], kb);
                            assert(is_encoded(kb) && mine(cfg, si, k));
                            axiom_kid(kb);
                            assert(kof(k) == kb);
                            assert(lock_at(view_after(vn, sP[np]), kb) == lock_at(vn, kb));
                            assert(couple(cfg, si, view_after(vn, sP[np]), s1));
                            assert(couple(cfg, si, vn, s0));
                            // the Couple's lock and minimum clauses at `k`, in steps (brittle as one)
                            assert(lock_at(vn, kof(k)) is Some);
                            assert(s0.locks.dom().contains(k));
                            assert(s0.mins.dom().contains(k));
                            assert(s1.locks[k] == s0.locks[k]);
                        }
                    } else {
                        assert(async_framed(h, log1, ms, fb, np));
                        lemma_async_framed_at(h, log1, ms, fb, np, k);
                        assert(locks_agree_at(replay(log1).locks, replay(h).locks, k) && locks_agree_at(replay(log1).mins, replay(h).mins, k));
                    }
                }
                assert(mins_frame(s0, s1, cmdg));
                assert(log_frame(replay(h), replay(log1), cmdg));
                lemma_prims_kept(cfg, replay(h), replay(log1), cmdg); // [1PC-4c]
                (log1, sch1)
            }
        },
        _ => { assert(false); (h, sch) },
    }
}

/// [T4c-H3j] The effect of an acquire (split out of `lemma_effect_certify` for its size, MS-1): an empty batch leaves the
/// history; otherwise the chain, re-read at the effect's view, folded, composed and framed; P-1 from the readiness.
#[verifier::spinoff_prover]
pub proof fn lemma_effect_certify_acq(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>, dom: ISet<u64>,
    cmd: Command, v0: MvccView, wr: WriteResult) -> (r: (Seq<Entry>, Seq<int>))
    requires
        store_inv(cfg, si, h, vn), store_composed(cfg, si, h, env, others, sch),
        cmd_stable(cfg, si, h, env, others, cmd), view_ok(v0),
        keys_carried(cmd, v0, vn, dom),
        effect_cert(cmd, v0, wr),
        onepc_prims_ok(cfg, replay(h)),
        cmd is AcquirePessimisticLock, cmd_ready(cfg, si, h, env, others, cmd),
    ensures effect_ok(cfg, si, h, vn, env, others, sch, dom, cmd, wr, r.0, r.1),
{
    let cmdg = cmd;
    crate::ports::tikv::surface::asks::lemma_cmd_covers(cfg, cmdg); crate::ports::tikv::surface::asks::lemma_segs_ask_refl(cfg, h, cmdg); // [DS-W3]
    let c = cmd->AcquirePessimisticLock_0;
        let ks = c.keys@;
        let ts = c.start_ts;
        let pr = c.primary@;
        let ttl = c.lock_ttl;
        let fut = c.for_update_ts;
        let mts = c.min_commit_ts;
        let allow = c.allow_lock_with_conflict;
        assert forall|j: int| 0 <= j < ks.len() implies key_same(v0, vn, (#[trigger] ks[j]).0.0@) && dom.contains(key_hash(ks[j].0.0@)) by {
            assert(cmd_keys(cmdg)[j] == ks[j].0);
        }
        assert(cmd_ready(cfg, si, h, env, others, cmdg));
        if wr.to_be_write.modifies@.len() == 0 {
            assert(wr.to_be_write.modifies@ =~= Seq::<Modify>::empty());
            assert(view_after(vn, wr.to_be_write.modifies@) == vn);
            assert forall|n: int| 0 <= n < wr.to_be_write.modifies@.len() implies crate::ports::tikv::surface::couple::held(#[trigger] wr.to_be_write.modifies@[n], dom) by {}
            assert(crate::ports::tikv::surface::couple::mins_shrink(replay(h), replay(h)));
            lemma_mins_frame_of_shrink(replay(h), replay(h), cmdg);
            lemma_txn_kept_of(replay(h), replay(h), cmdg);
            assert(log_frame(replay(h), replay(h), cmdg));
            (h, sch)
        } else {
            let (sA, oA) = choose|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(crate::ports::tikv::storage::PessimisticLockKeyResult, OldValue)>>|
                #[trigger] crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock::acq_chain(v0, ks, ts, pr, ttl, fut, mts, allow, states, outs)
                && wr.to_be_write.modifies@ == states.last();
            let nk = ks.len() as int;
            let log1 = crate::ports::tikv::surface::segments::acq_log(cfg, h, ks, ts.0 as int, sA, nk);
            crate::ports::tikv::surface::asks::lemma_acq_log_asks(cfg, h, h, ks, ts.0 as int, sA, nk, cmdg); // [DS-W3]
            let sch1 = crate::ports::tikv::surface::segments::acq_sched(sch, sA, nk);
            crate::ports::tikv::surface::segments::lemma_acq_chain_stable_same(v0, vn, ks, ts, pr, ttl, fut, mts, allow, sA, oA);
            crate::ports::tikv::surface::segments::lemma_acq_segments(cfg, si, h, vn, ks, ts, pr, ttl, fut, mts, allow, sA, oA, nk);
            crate::ports::tikv::surface::compose_bridge::lemma_acq_log_composed(cfg, si, h, env, others, sch, vn, ks, ts, pr, ttl, fut, mts, allow, sA, oA, nk);
            assert(sA.last() == sA[nk]);
            crate::ports::tikv::surface::segments::lemma_acq_chain_held(vn, ks, ts, pr, ttl, fut, mts, allow, sA, oA, dom, nk);
            // the frame: the locks, their minima, the pessimistic marks and the conflict points alone
            let s0 = replay(h);
            let s1 = replay(log1);
            assert forall|k2: int, c2: int| !eff_ex_at(cmdg, c2) && #[trigger] fresh_at(s0, k2, c2) implies fresh_at(s1, k2, c2) by {}
            assert forall|k2: int, t2: int| !eff_ex_start(cmdg, t2) && #[trigger] fresh_start(s0, k2, t2) implies fresh_start(s1, k2, t2) by {}
            assert(crate::ports::tikv::surface::couple::mins_shrink(s0, s1)) by {
                assert forall|k2: int| #[trigger] s1.mins.dom().contains(k2) && s1.locks.dom().contains(k2) implies
                    s0.mins.dom().contains(k2) && s0.locks.dom().contains(k2) && s1.locks[k2] == s0.locks[k2] by {
                    assert(s0.mins.dom().contains(k2));
                    assert(s0.locks.dom().contains(k2)); // a minimum is a lock's (`store_facts`)
                }
            }
            lemma_mins_frame_of_shrink(s0, s1, cmdg);
            lemma_txn_kept_of(s0, s1, cmdg);
            assert(log_frame(s0, s1, cmdg));
            lemma_prims_kept(cfg, s0, s1, cmdg); // [1PC-4c]
            (log1, sch1)
        }
    
}

/// [T4c-H3k] The effect of a pessimistic prewrite (split out of `lemma_effect_certify` for its size, MS-1): an empty
/// batch leaves the history; otherwise the pessimistic chain in the order processed, re-read at the effect's view,
/// folded, composed, held and framed.
#[verifier::spinoff_prover]
pub proof fn lemma_effect_certify_pp(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>, dom: ISet<u64>,
    cmd: Command, v0: MvccView, wr: WriteResult) -> (r: (Seq<Entry>, Seq<int>))
    requires
        store_inv(cfg, si, h, vn), store_composed(cfg, si, h, env, others, sch),
        cmd_stable(cfg, si, h, env, others, cmd), view_ok(v0),
        keys_carried(cmd, v0, vn, dom),
        effect_cert(cmd, v0, wr),
        onepc_prims_ok(cfg, replay(h)),
        cmd is PrewritePessimistic,
        crate::ports::tikv::surface::pess_async::pp_async_premises(h, cmd->PrewritePessimistic_0, v0, wr), // [T4d-4b]
        crate::ports::tikv::surface::onepc_pess_host::pp1_premises(cmd->PrewritePessimistic_0, v0, wr), // [T4d-5e]
        crate::ports::tikv::surface::ready::cmd_not_given_up(cmd, replay(h)), // [PL-2] the client contract at the effect
    ensures effect_ok(cfg, si, h, vn, env, others, sch, dom, cmd, wr, r.0, r.1),
{
    let cmdg = cmd;
    crate::ports::tikv::surface::asks::lemma_cmd_covers(cfg, cmdg); crate::ports::tikv::surface::asks::lemma_segs_ask_refl(cfg, h, cmdg); // [DS-W3]
    let c = cmd->PrewritePessimistic_0;
        let cg = c;
        let pw = choose|pw: Prewriter<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>| #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::matches_p(cg, pw) && prewriter_cert(pw, v0, Ok(wr));
        crate::ports::tikv::surface::ready::lemma_pp_muts(cg, pw);
        let ms0 = muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(pw.mutations@);
        assert forall|j: int| 0 <= j < ms0.len() implies key_same(v0, vn, (#[trigger] ms0[j]).spec_key().0@) && dom.contains(key_hash(ms0[j].spec_key().0@)) by {
            assert(cmd_keys(cmdg)[j] == cg.mutations@[j].0.spec_key());
            assert(ms0[j] == crate::ports::tikv::surface::ready::pp_muts(cg)[j]);
        }
        if wr.to_be_write.modifies@.len() == 0 {
            assert(wr.to_be_write.modifies@ =~= Seq::<Modify>::empty());
            assert(view_after(vn, wr.to_be_write.modifies@) == vn);
            assert forall|n: int| 0 <= n < wr.to_be_write.modifies@.len() implies crate::ports::tikv::surface::couple::held(#[trigger] wr.to_be_write.modifies@[n], dom) by {}
            assert(crate::ports::tikv::surface::couple::mins_shrink(replay(h), replay(h)));
            lemma_mins_frame_of_shrink(replay(h), replay(h), cmdg);
            lemma_txn_kept_of(replay(h), replay(h), cmdg);
            assert(log_frame(replay(h), replay(h), cmdg));
            (h, sch)
        } else if cg.try_one_pc {
            // [T4d-5e] a one-phase request (`lemma_pp1_effect`)
            crate::ports::tikv::surface::onepc_pess_host::lemma_pp1_effect(cfg, si, h, vn, env, others, sch, dom, cmdg, v0, wr)
        } else if cg.secondary_keys is Some {
            // [T4d-4b] an async request (`lemma_pa_effect`)
            crate::ports::tikv::surface::pess_async::lemma_pa_effect(cfg, si, h, vn, env, others, sch, dom, cmdg, v0, wr)
        } else {
            // the pessimistic chain (the prewriter is a pessimistic two-phase one: no other disjunct applies)
            assert(prewriter_gate(pw, v0, crate::ports::tikv::surface::ready::noop_facts()));
            assert(!pw.kind.optimistic() && !pw.try_one_pc && pw.secondary_keys is None);
            assert(pw.kind.pess_fut() == cg.for_update_ts);
            let (ms, sP, oP) = choose|ms: Seq<crate::ports::tikv::storage::txn::commands::prewrite::PessimisticMutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                #[trigger] crate::ports::tikv::storage::txn::commands::prewrite::prewrite_chain_pess(v0, muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size,
                    pw.min_commit_ts, pw.ctx.txn_source, pw.kind.pess_fut(), states, outs)
                && ms.to_multiset() == pw.mutations@.to_multiset()
                && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
                && wr.to_be_write.modifies@ == states.last();
            let perm = choose|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm);
            let mts = muts::<crate::ports::tikv::storage::txn::commands::prewrite::Pessimistic>(ms);
            let np = ms.len() as int;
            let ts = cg.start_ts;
            let pr = cg.primary@;
            let ttl = cg.lock_ttl;
            let mct = cg.min_commit_ts;
            let fut = cg.for_update_ts;
            let tsz = cg.txn_size;
            let src = pw.ctx.txn_source;
            // the premises in the order processed ([T4c-H3l] the secondaries' pessimistic floor is the Couple's)
            assert(cmd_stable(cfg, si, h, env, others, cmdg));
            crate::ports::tikv::surface::segments::lemma_pp_premises_perm(cfg, si, pw.mutations@, ms, perm, ts, pr, ttl, mct, fut);
            // the chain at the current view, its keys held
            assert forall|j: int| 0 <= j < mts.len() implies key_same(v0, vn, (#[trigger] mts[j]).spec_key().0@) && dom.contains(key_hash(mts[j].spec_key().0@)) by {
                assert(ms[j] == pw.mutations@[perm[j]]);
                assert(mts[j] == ms0[perm[j]]);
            }
            crate::ports::tikv::surface::segments::lemma_prewrite_chain_pess_stable_same(v0, vn, mts, ts, pr, ttl, tsz, mct, src, fut, sP, oP);
            let log1 = crate::ports::tikv::surface::segments::pp_log(cfg, h, vn, mts, ts.0 as int, sP, np);
            crate::ports::tikv::surface::asks::lemma_pp_log_asks(cfg, h, h, vn, mts, ts.0 as int, sP, np, cmdg); // [DS-W3]
            let sch1 = crate::ports::tikv::surface::segments::pp_sched(sch, cfg, vn, mts, sP, np);
            crate::ports::tikv::surface::segments::lemma_pp_segments(cfg, si, h, vn, mts, ts, pr, ttl, tsz, mct, src, fut, sP, oP, np);
            crate::ports::tikv::surface::compose_bridge::lemma_pp_log_composed(cfg, si, h, env, others, sch, vn, mts, ts, pr, ttl, tsz, mct, src, fut, sP, oP, np);
            assert(sP.last() == sP[np]);
            crate::ports::tikv::surface::segments::lemma_prewrite_chain_pess_held(vn, mts, ts, pr, ttl, tsz, mct, src, fut, sP, oP, dom, np);
            // the frame: the locks, their minima, the pessimistic marks, the conflict points and the pushed floors alone
            let s0 = replay(h);
            let s1 = replay(log1);
            assert forall|k2: int, c2: int| !eff_ex_at(cmdg, c2) && #[trigger] fresh_at(s0, k2, c2) implies fresh_at(s1, k2, c2) by {}
            assert forall|k2: int, t2: int| !eff_ex_start(cmdg, t2) && #[trigger] fresh_start(s0, k2, t2) implies fresh_start(s1, k2, t2) by {}
            assert(crate::ports::tikv::surface::couple::mins_shrink(s0, s1)) by {
                assert forall|k2: int| #[trigger] s1.mins.dom().contains(k2) && s1.locks.dom().contains(k2) implies
                    s0.mins.dom().contains(k2) && s0.locks.dom().contains(k2) && s1.locks[k2] == s0.locks[k2] by {
                    assert(s0.mins.dom().contains(k2));
                    assert(s0.locks.dom().contains(k2)); // a minimum is a lock's (`store_facts`)
                }
            }
            lemma_mins_frame_of_shrink(s0, s1, cmdg);
            lemma_txn_kept_of(s0, s1, cmdg);
            assert(log_frame(s0, s1, cmdg));
            lemma_prims_kept(cfg, s0, s1, cmdg); // [1PC-4c]
            (log1, sch1)
        }
    
}

/// [1PC-4c] The effect of a one-phase request: the certificate's one-phase chain at the snapshot, re-based onto the
/// effect's view (its keys look as at the snapshot: the latches); without a fallback the store decides
/// (`lemma_onepc_write`: its fence off the key guards, `guards_fenced`), after one the classic records
/// (`lemma_onepc_fb_write`: the fallback's record, `prewrite_1pc_fallback_wrote`).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)] // [PL-2] the Couple's new clauses
pub proof fn lemma_effect_certify_1pc(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>, dom: ISet<u64>,
    cmd: Command, v0: MvccView, wr: WriteResult) -> (r: (Seq<Entry>, Seq<int>))
    requires
        store_inv(cfg, si, h, vn), store_composed(cfg, si, h, env, others, sch),
        cmd_stable(cfg, si, h, env, others, cmd), view_ok(v0),
        keys_carried(cmd, v0, vn, dom),
        effect_cert(cmd, v0, wr),
        cmd is Prewrite && cmd->Prewrite_0.try_one_pc, wr.to_be_write.modifies@.len() > 0,
        guards_fenced(h, wr.lock_guards@), prewrite_1pc_fallback_wrote(cmd->Prewrite_0.spec_prewriter(arbitrary()), v0, wr),
        onepc_prims_ok(cfg, replay(h)),
    ensures effect_ok(cfg, si, h, vn, env, others, sch, dom, cmd, wr, r.0, r.1),
{
    let cmdg = cmd;
    crate::ports::tikv::surface::asks::lemma_cmd_covers(cfg, cmdg); crate::ports::tikv::surface::asks::lemma_segs_ask_refl(cfg, h, cmdg); // [DS-W3]
    let cg = cmd->Prewrite_0;
    let pp = cg.spec_prewriter(arbitrary());
    let t = cg.start_ts;
    let tt = t.0 as int;
    assert forall|j: int| 0 <= j < cg.mutations@.len() implies
        key_same(v0, vn, (#[trigger] cg.mutations@[j]).spec_key().0@) && dom.contains(key_hash(cg.mutations@[j].spec_key().0@)) by {
        assert(cmd_keys(cmdg)[j] == cg.mutations@[j].spec_key());
    }
    assert(prewriter_cert(pp, v0, Ok(wr)));
    assert(pp.secondary_keys is None);
    let (ms, sP, pP, oP, fb) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_1pc(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, fb, states, pends, outs)
        && ms.to_multiset() == pp.mutations@.to_multiset()
        && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
        && (fb >= ms.len() ==> records_of_pending(states.last(), wr.to_be_write.modifies@, pends.last(), pp.start_ts, fmax(outs, ms.len() as int))
            && fmax(outs, ms.len() as int) > pp.start_ts.0 as int
            && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 as int == fmax(outs, ms.len() as int)
            && wr.known_txn_status@ == seq![(pp.start_ts, wr.pr->PrewriteResult_result.one_pc_commit_ts)]
            && guards_of_1pc(wr.lock_guards@, pends.last(), false))
        && (fb < ms.len() ==> wr.to_be_write.modifies@ == states.last()
            && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0 && wr.lock_guards@.len() == 0);
    let perm = choose|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm);
    let np = ms.len() as int;
    let batch = wr.to_be_write.modifies@;
    let pend = pP.last();
    let c = fmax(oP, np);
    lemma_muts_optimistic(ms);
    assert(prewrite_static_1pc(cfg, si, cg) && !replay(env).cancelled.contains(tt) && begun(env, tt));
    lemma_muts_hosted_perm(cfg, si, pp.mutations@, ms, perm, tt);
    lemma_onepc_perm(cfg, pp.mutations@, ms, perm, tt);
    assert(ms.len() == pp.mutations@.len());
    // the mutations are the request's, permuted: their keys agree between the views and are held
    assert forall|j: int| 0 <= j < ms.len() implies
        key_same(v0, vn, (#[trigger] ms[j]).spec_key().0@) && dom.contains(key_hash(ms[j].spec_key().0@)) by {
        assert(ms[j] == pp.mutations@[perm[j]]);
    }
    lemma_prewrite_chain_1pc_stable_same(v0, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, fb, sP, pP, oP);
    // no async record of the transaction at its primary (the host's invariant, through the Couple)
    let p = cfg.c[tt].primary;
    assert(cfg.c[tt].keys.contains(p)) by { reveal(store_composed); assert(crate::protocol::TiKV::model::config_ok(cfg.c)); }
    assert(onepc_req_cover(cfg, ms, tt));
    let jp = choose|j: int| 0 <= j < ms.len() && kid((#[trigger] ms[j]).spec_key().0@) == p;
    assert(mine(cfg, si, p));
    lemma_prim_not_async_of(cfg, si, vn, replay(h), tt);
    assert(onepc_chain_pre(cfg, si, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, fb, sP, pP, oP));
    lemma_prewrite_chain_1pc_held(vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, fb, sP, pP, oP, dom, np);
    assert(sP.len() == np + 1 && pP.len() == np + 1 && sP.last() == sP[np] && pend == pP[np]);
    let s0 = replay(h);
    if fb >= np {
        // the fence: each pending lock's key guard publishes it, and the store's recorded reads at a data key are
        // below its minimum
        lemma_onepc_chain_to(cfg, si, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, fb, sP, pP, oP, np);
        assert forall|q: int, r: Read| 0 <= q < pend.len() && cfg.c[tt].data_keys.contains(kid(pend[q].0.0@))
            && #[trigger] replay(h).reads.contains(r) && r.key == kid((#[trigger] pend[q]).0.0@) implies lock_floor(pend[q].1) > r.ts by {
            assert(pend_entry_ok(cfg, si, vn, pend[q], t, pp.primary@));
            let g = choose|g: int| 0 <= g < wr.lock_guards@.len() && (#[trigger] wr.lock_guards@[g]).key@ == pend[q].0.0@
                && wr.lock_guards@[g].published@ == Some(pend[q].1);
            assert(is_data_lock(pend[q].1));
            assert(r.ts < lock_min(wr.lock_guards@[g].published@.unwrap()));
            assert(lock_min(pend[q].1) == lock_floor(pend[q].1));
        }
        lemma_onepc_write(cfg, si, h, env, others, sch, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source,
            fb, sP, pP, oP, batch);
        lemma_onepc_log_extends(cfg, h, pend, tt, c);
        lemma_records_held(sP[np], batch, pend, t, c, dom);
        let log1 = onepc_log(cfg, h, pend, tt, c);
        crate::ports::tikv::surface::asks::lemma_onepc_log_asks(cfg, h, h, pend, tt, c, cmdg); // [DS-W3]
        let sch1 = onepc_sched(onepc_sched(sch, pend.len() as int).push(0), pend.len() as int);
        let s1 = replay(log1);
        // the frame: the evidence grows by the decision alone (`onepc_end_frame`); the locks are framed, the new
        // ones the transaction's; its primary committed
        assert(onepc_end_frame(cfg, s0, s1, tt, c));
        assert(mins_frame(s0, s1, cmdg)) by {
            assert(locks_frame(s0, s1, tt));
            assert(async_prewrite(cmdg) && cmd_has_txn(cmdg, tt));
        }
        lemma_txn_kept_of(s0, s1, cmdg); // [T4c-H3i] the transaction frame
        assert(log_frame(s0, s1, cmdg));
        lemma_prims_kept(cfg, s0, s1, cmdg);
        (log1, sch1)
    } else {
        assert(prewrite_1pc_fallback_wrote(pp, v0, wr));
        assert(onepc_fb_wrote(ms, fb, sP, pP, oP));
        lemma_onepc_fb_write(cfg, si, h, env, others, sch, vn, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source,
            fb, sP, pP, oP);
        assert(sP.last() == batch);
        lemma_onepc_fb_log_extends(cfg, h, batch, tt);
        let log1 = onepc_fb_log(cfg, h, batch, tt);
        crate::ports::tikv::surface::asks::lemma_onepc_fb_log_asks(cfg, h, h, batch, tt, cmdg); // [DS-W3]
        let sch1 = onepc_fb_sched(cfg, sch, batch, tt);
        let s1 = replay(log1);
        // the frame: the evidence as it was; the locks framed, the raised ones the transaction's; its primary
        // held without a minimum
        assert(pinv_frame(s0, s1) && locks_frame(s0, s1, tt) && prim_held(cfg, s1, tt));
        assert(mins_frame(s0, s1, cmdg)) by {
            assert(async_prewrite(cmdg) && cmd_has_txn(cmdg, tt));
        }
        assert(log_frame(s0, s1, cmdg));
        lemma_prims_kept(cfg, s0, s1, cmdg);
        (log1, sch1)
    }
}

/// The effect of a gated command at a later view: the decision core on the snapshot, then its certificate at the
/// current history (the two halves `run_effect_exec` / `lemma_effect_certify`, which the concurrent host runs apart).
pub fn run_effect<E: Engine, L: LockManager>(e: &E, cmd: Command, snap: E::Snap, ctx: WriteContext<'_, L>,
    Ghost(cfg): Ghost<TCfg>, Ghost(h): Ghost<Seq<Entry>>, Ghost(vn): Ghost<MvccView>, Ghost(env): Ghost<Seq<Entry>>, Ghost(others): Ghost<Seq<Seq<Entry>>>, Ghost(sch): Ghost<Seq<int>>,
    Ghost(dom): Ghost<ISet<u64>>) -> (r: Result<(WriteResult, Ghost<Seq<Entry>>, Ghost<Seq<int>>)>)
    requires
        e.log() == h, // [T3b-6c-2] the engine whose history `h` is: an async prewrite's fence is read off it
        store_inv(cfg, e.id(), h, vn), store_composed(cfg, e.id(), h, env, others, sch),
        // [T2-4e] the stable part of readiness alone: the freshness is derived here, from the view the code checks
        cmd_stable(cfg, e.id(), h, env, others, cmd), cmd_view_ok(cmd, snap.mvcc_view()), view_ok(snap.mvcc_view()),
        keys_carried(cmd, snap.mvcc_view(), vn, dom),
        ctx.facts().extra_op == ExtraOp::Noop, // [T2-4g]
        onepc_prims_ok(cfg, replay(h)), // [1PC-4c]
        // [T4c-H3j] an acquire's P-1 at the current history (`Host`'s readiness: no code check gives it, findings T-3)
        cmd is AcquirePessimisticLock || cmd is AcquirePessimisticLockResumed ==> cmd_ready(cfg, e.id(), h, env, others, cmd), // [PL-6c] the resumed acquire's too
    ensures r is Ok ==> effect_ok(cfg, e.id(), h, vn, env, others, sch, dom, cmd, r.unwrap().0, r.unwrap().1@, r.unwrap().2@),
        // [CS-3] a commit naming keys at its transaction's primary's store: committed there at the request's timestamp
        // (what its status reply says, `replies::lemma_commit_reply`)
        r is Ok && cmd is Commit && cmd->Commit_0.keys@.len() > 0
            && crate::protocol::TiKV::ghost_log::primary_home(cfg, cmd->Commit_0.lock_ts.0 as int) == e.id() ==>
            replay(r.unwrap().1@).commits.dom().contains(cmd->Commit_0.lock_ts.0 as int)
            && replay(r.unwrap().1@).commits[cmd->Commit_0.lock_ts.0 as int] == cmd->Commit_0.commit_ts.0 as int,
        // [SR] a commit's result is the status "committed at the request's timestamp" (`effect_cert`): what the reply
        // interface compares with the recorded reply
        r is Ok && cmd is Commit ==>
            r.unwrap().0.pr == (ProcessResult::TxnStatus { txn_status: TxnStatus::Committed { commit_ts: cmd->Commit_0.commit_ts } }),
{
    let ghost si = e.id(); // [MS-2] the engine's store index
    let ghost si = e.id();
    let ghost v0 = snap.mvcc_view();
    let ghost cmdg = cmd;
    proof { lemma_cmd_gate(cfg, si, h, vn, env, others, sch, cmdg, v0, dom); }
    let rc = run_effect_exec::<E::Snap, L>(cmd, snap, ctx);
    match rc {
        Err(err) => Err(err),
        Ok(wr) => {
            let ghost mut log1: Seq<Entry> = h;
            let ghost mut sch1: Seq<int> = sch;
            proof {
                assert(cmd_classic(cmdg, v0)); // [T3b-2] from `cmd_view_ok`
                assert(cmd_overlap_free(cmdg, v0)); // [T3b-5] from `cmd_view_ok`
                // [T3b-6c-2] an async prewrite's premises: the store's fence for its key guards, the fallback's record
                assert forall|g: int, r: Read| 0 <= g < wr.lock_guards@.len() && (#[trigger] wr.lock_guards@[g]).published@ is Some
                    && is_data_lock(wr.lock_guards@[g].published@.unwrap())
                    && #[trigger] replay(h).reads.contains(r) && r.key == kid(wr.lock_guards@[g].key@) implies r.ts < lock_min(wr.lock_guards@[g].published@.unwrap()) by {
                    let gg = wr.lock_guards@[g];
                    e.fenced(&gg);
                }
                assert(guards_fenced(h, wr.lock_guards@));
                if cmdg is Prewrite {
                    lemma_fallback_wrote(cmdg->Prewrite_0.spec_prewriter(arbitrary()), v0, wr);
                    lemma_1pc_fallback_wrote(cmdg->Prewrite_0.spec_prewriter(arbitrary()), v0, wr); // [1PC-4c]
                }
                if cmdg is PrewritePessimistic { // [T4d-4b] the premises ([fix T-4] P-3 gone: the step's minimum is above the lock's)
                    crate::ports::tikv::surface::pess_async::lemma_pess_fallback_wrote(cmdg->PrewritePessimistic_0, v0, wr);
                    crate::ports::tikv::surface::pess_async::premise_pess_async_rb(cmdg->PrewritePessimistic_0, v0, wr);
                    crate::ports::tikv::surface::onepc_pess_host::lemma_pess_1pc_fallback_wrote(cmdg->PrewritePessimistic_0, v0, wr); // [T4d-5e]
                    crate::ports::tikv::surface::onepc_pess_host::premise_pess_1pc_rb(cmdg->PrewritePessimistic_0, v0, wr);
                    crate::ports::tikv::surface::onepc_pess_host::premise_pess_1pc_fresh(cmdg->PrewritePessimistic_0, v0, wr);
                }
                crate::ports::tikv::surface::ready::premise_not_given_up(cmdg, replay(h)); // [PL-2] the client contract at the effect
                let p = lemma_effect_certify(cfg, si, h, vn, env, others, sch, dom, cmdg, v0, wr);
                log1 = p.0;
                sch1 = p.1;
                if cmdg is Commit && cmdg->Commit_0.keys@.len() > 0
                    && crate::protocol::TiKV::ghost_log::primary_home(cfg, cmdg->Commit_0.lock_ts.0 as int) == si {
                    crate::ports::tikv::surface::replies::lemma_commit_reply(cfg, si, h, vn, env, others, sch, dom, cmdg->Commit_0, v0, wr, log1, sch1); // [CS-3]
                }
            }
            Ok((wr, Ghost(log1), Ghost(sch1)))
        }
    }
}

} // verus!

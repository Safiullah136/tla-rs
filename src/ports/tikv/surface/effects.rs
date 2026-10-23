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
use crate::ports::tikv::surface::views::{MvccView, view_ok, key_same};
use crate::ports::tikv::surface::couple::{fresh_at, fresh_start, view_after, commit_chain, batch_held};
use crate::ports::tikv::surface::segments::{extends, commit_log, lemma_commit_segments, lemma_commit_chain_stable_same, lemma_commit_chain_held,
    lemma_commit_log_extends, lemma_extends_refl};
use crate::ports::tikv::surface::store::{store_inv};
use crate::ports::tikv::surface::compose_bridge::{store_composed, commit_sched, lemma_commit_log_composed, lemma_cleanup_log_composed,
    lemma_check_log_composed, lemma_rollback_chain_composed, lemma_resolve_chain_composed, lemma_env_cert};
use crate::ports::tikv::storage::txn::commands::resolve_lock::{resolve_gate, known_ok};
use crate::ports::tikv::storage::mvcc::MAX_TXN_WRITE_SIZE;
use crate::ports::tikv::surface::drivers::{lemma_commit_gate, commit_ready, commit_evidence, cleanup_ready, abort_evidence, rollback_ready,
    check_ready_log, check_view_ok, lite_ready};
use crate::ports::tikv::surface::ready::{cmd_ready, cmd_stable, cmd_view_ok, cmd_keys, log_frame, eff_ex_at, eff_ex_start, lemma_ready_of_stable, lemma_commit_fresh_from_view, lemma_lite_fresh_start, lemma_resolve_fresh_from_view, lemma_resolve_abort_fresh_start};
use crate::ports::tikv::surface::compose_bridge::{lemma_run_wf, resolve_evidence_at};
use crate::ports::tikv::surface::abort::{resolve_chain, resolve_log, resolve_sched, lemma_resolve_chain_segments, lemma_resolve_chain_view,
    lemma_resolve_chain_stable_same, lemma_resolve_chain_held, rl_key, rl_txn, rl_cts, resolve_keys_cost,
    lock_consistent, slot_free, cleanup_outcome, cleanup_log, cleanup_sched, cu_stages, lemma_cleanup_segments,
    lemma_cleanup_batch_view, lemma_slot_free_of, lemma_lock_consistent_of, check_outcome, ck_log, ck_stages, lemma_check_segments,
    lemma_check_batch_view, rollback_chain, rollback_log, rollback_sched, rb_run_view, lemma_rollback_chain_segments, lemma_rollback_chain_view,
    lemma_cleanup_outcome_stable_same, lemma_check_outcome_stable_same, lemma_rollback_chain_stable_same,
    lemma_cleanup_outcome_held, lemma_check_outcome_held, lemma_rollback_chain_held, lemma_lock_consistent_same, lemma_slot_free_same};
use crate::ports::tikv::storage::kv::Snapshot;
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock};
use crate::ports::tikv::storage::{TxnStatus, ProcessResult};
use crate::ports::tikv::storage::txn::commands::{Command, Commit, Cleanup, CheckTxnStatus, Rollback, ResolveLockLite, ResolveLock, Prewrite, PrewritePessimistic,
    WriteCommand, WriteContext, WriteResult};
use crate::ports::tikv::storage::txn::commands::commit::commit_gate;
use crate::ports::tikv::storage::txn::commands::cleanup::cleanup_gate;
use crate::ports::tikv::storage::txn::commands::rollback::rollback_gate;
use crate::ports::tikv::storage::txn::commands::check_txn_status::{check_gate, check_known};
use crate::ports::tikv::storage::txn::commands::resolve_lock_lite::lite_gate;
use crate::ports::tikv::storage::txn::{Result, Error, ErrorInner};
use crate::ports::tikv::storage::lock_manager::LockManager;
use crate::ports::tikv::txn_types::TimeStamp;
use vstd::iset::ISet;

verus! {

/// What the effect of `cmd`, certified at the snapshot's view `v0` and taken at the current history `h` / view `vn`,
/// hands the store: the batch, the history extended by the command's segments, the schedule extended — with the
/// store's invariant at the new history and view, the composition, the batch held by the command's tokens, and the
/// frame on the other commands' readiness.
pub open spec fn effect_ok(cfg: TCfg, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, sch: Seq<int>, dom: ISet<u64>, cmd: Command,
    wr: WriteResult, log1: Seq<Entry>, sch1: Seq<int>) -> bool
{
    &&& extends(h, log1)
    &&& store_inv(cfg, 0, log1, view_after(vn, wr.to_be_write.modifies@))
    &&& store_composed(cfg, log1, env, sch1)
    &&& batch_held(wr.to_be_write.modifies@, dom)
    &&& log_frame(replay(h), replay(log1), cmd)
    &&& wr.new_acquired_locks@.len() == 0
    &&& !(wr.pr is NextCommand)
}

/// The command's keys look the same at the two views and their hashes are held.
pub open spec fn keys_carried(cmd: Command, v0: MvccView, vn: MvccView, dom: ISet<u64>) -> bool {
    forall|j: int| 0 <= j < cmd_keys(cmd).len() ==>
        key_same(v0, vn, (#[trigger] cmd_keys(cmd)[j]).0@) && dom.contains(key_hash(cmd_keys(cmd)[j].0@))
}

/// [port, T2-3d, T9-call] a kind the host does not admit: unreachable (`cmd_ready` is false of it); the error value
/// is a commit's own (`InvalidTxnTso` at zero), never returned
fn unreachable_kind_error() -> (r: Error)
    requires false,
{
    Error::from(ErrorInner::InvalidTxnTso { start_ts: TimeStamp::zero(), commit_ts: TimeStamp::zero() })
}

/// The effect of a gated command at a later view (the kinds' arms are the drivers' bodies, `drivers.rs`).
#[verifier::rlimit(60)]
pub fn run_effect<S: Snapshot, L: LockManager>(cmd: Command, snap: S, ctx: WriteContext<'_, L>,
    Ghost(cfg): Ghost<TCfg>, Ghost(h): Ghost<Seq<Entry>>, Ghost(vn): Ghost<MvccView>, Ghost(env): Ghost<Seq<Entry>>, Ghost(sch): Ghost<Seq<int>>,
    Ghost(dom): Ghost<ISet<u64>>) -> (r: Result<(WriteResult, Ghost<Seq<Entry>>, Ghost<Seq<int>>)>)
    requires
        store_inv(cfg, 0, h, vn), store_composed(cfg, h, env, sch),
        // [T2-4e] the stable part of readiness alone: the freshness is derived here, from the view the code checks
        cmd_stable(cfg, h, env, cmd), cmd_view_ok(cmd, snap.mvcc_view()), view_ok(snap.mvcc_view()),
        keys_carried(cmd, snap.mvcc_view(), vn, dom),
    ensures r is Ok ==> effect_ok(cfg, h, vn, env, sch, dom, cmd, r.unwrap().0, r.unwrap().1@, r.unwrap().2@),
{
    let ghost v0 = snap.mvcc_view();
    let ghost cmdg = cmd;
    proof {
        lemma_extends_refl(h);
        lemma_run_wf(cfg, h, env, sch);
        // [T2-4e] the abort kinds' freshness is their transactions' having begun; the commit's is read off the view below
        if cmdg is Cleanup || cmdg is Rollback || cmdg is CheckTxnStatus { lemma_ready_of_stable(cfg, h, env, cmdg); }
    }
    match cmd {
        Command::Commit(c) => {
            let ghost cg = c;
            let ghost keys = c.keys@;
            proof { assert(commit_gate(c.keys@, v0)); }
            let rc = <Commit as WriteCommand<S, L>>::process_write(c, snap, ctx);
            match rc {
                Err(err) => Err(err),
                Ok(wr) => {
                    let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                        #[trigger] commit_chain(v0, keys, cg.lock_ts, cg.commit_ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
                    let ghost n = keys.len() as int;
                    let ghost log1 = commit_log(cfg, h, keys, cg.lock_ts.0 as int, cg.commit_ts.0 as int, oB, n);
                    let ghost sch1 = commit_sched(sch, oB, n);
                    proof {
                        assert forall|j: int| 0 <= j < keys.len() implies key_same(v0, vn, (#[trigger] keys[j]).0@) && dom.contains(key_hash(keys[j].0@)) by {
                            assert(cmd_keys(cmdg)[j] == keys[j]);
                        }
                        lemma_commit_chain_stable_same(v0, vn, keys, cg.lock_ts, cg.commit_ts, sB, oB);
                        // [T2-4e] the committed keys are fresh: the transaction's lock is on them at the current view
                        lemma_commit_fresh_from_view(cfg, 0, h, vn, env, keys, cg.lock_ts, cg.commit_ts, sB, oB);
                        lemma_commit_segments(cfg, 0, h, vn, keys, cg.lock_ts, cg.commit_ts, sB, oB, n);
                        lemma_commit_log_extends(cfg, h, keys, cg.lock_ts.0 as int, cg.commit_ts.0 as int, oB, n);
                        lemma_commit_log_composed(cfg, h, env, sch, vn, keys, cg.lock_ts, cg.commit_ts, sB, oB, n);
                        assert(sB.last() == sB[n]);
                        lemma_commit_chain_held(vn, keys, cg.lock_ts, cg.commit_ts, sB, oB, dom, n);
                        assert(log_frame(replay(h), replay(log1), cmdg));
                    }
                    Ok((wr, Ghost(log1), Ghost(sch1)))
                }
            }
        },
        Command::Cleanup(c) => {
            let ghost cg = c;
            let ghost kb = c.key.0@;
            let ghost ts = c.start_ts;
            proof {
                assert(cmd_keys(cmdg)[0] == cg.key);
                assert(key_same(v0, vn, kb) && dom.contains(key_hash(kb)));
                // the gate at the snapshot: the store's facts at the current view, carried to the snapshot's (the key agrees)
                lemma_lock_consistent_of(cfg, 0, vn, replay(h), kb);
                lemma_slot_free_of(cfg, 0, vn, replay(h), kb, ts.0 as int);
                assert(key_same(vn, v0, kb));
                lemma_lock_consistent_same(vn, v0, kb);
                lemma_slot_free_same(vn, v0, kb, ts.0 as int);
                assert(cleanup_gate(cg.key, cg.start_ts, v0));
            }
            let rc = <Cleanup as WriteCommand<S, L>>::process_write(c, snap, ctx);
            match rc {
                Err(err) => Err(err),
                Ok(wr) => {
                    let ghost (o, n, rel) = choose|old: MvccTxn, new: MvccTxn, rel: Option<ReleasedLock>|
                        #[trigger] cleanup_outcome(v0, kb, ts, true, old, new, rel)
                        && old.modifies@.len() == 0 && old.start_ts == ts && wr.to_be_write.modifies@ == new.modifies@;
                    let ghost st = cu_stages(vn, kb, ts, true, o, n);
                    let ghost log1 = cleanup_log(cfg, h, vn, kb, ts, true, o, n, st);
                    let ghost sch1 = cleanup_sched(sch, st);
                    proof {
                        lemma_cleanup_outcome_stable_same(v0, vn, kb, ts, true, o, n, rel);
                        lemma_cleanup_segments(cfg, 0, h, vn, kb, ts, true, o, n, rel, st);
                        lemma_cleanup_batch_view(vn, kb, ts, true, o, n, rel);
                        lemma_cleanup_log_composed(cfg, h, env, sch, vn, kb, ts, true, o, n, rel, st);
                        assert(view_after(vn, wr.to_be_write.modifies@) == view_after(vn, n.modifies@));
                        assert(batch_held(o.modifies@, dom));
                        lemma_cleanup_outcome_held(vn, kb, ts, true, o, n, rel, dom);
                        assert(log_frame(replay(h), replay(log1), cmdg));
                    }
                    Ok((wr, Ghost(log1), Ghost(sch1)))
                }
            }
        },
        Command::Rollback(c) => {
            let ghost cg = c;
            let ghost ks = c.keys@;
            let ghost ts = c.start_ts;
            proof {
                assert forall|j: int| 0 <= j < ks.len() implies key_same(v0, vn, (#[trigger] ks[j]).0@) && dom.contains(key_hash(ks[j].0@)) by {
                    assert(cmd_keys(cmdg)[j] == ks[j]);
                }
                assert forall|j: int| 0 <= j < ks.len() implies lock_consistent(v0, #[trigger] ks[j].0@) && slot_free(v0, ks[j].0@, ts.0 as int) by {
                    lemma_lock_consistent_of(cfg, 0, vn, replay(h), ks[j].0@);
                    lemma_slot_free_of(cfg, 0, vn, replay(h), ks[j].0@, ts.0 as int);
                    assert(key_same(vn, v0, ks[j].0@));
                    lemma_lock_consistent_same(vn, v0, ks[j].0@);
                    lemma_slot_free_same(vn, v0, ks[j].0@, ts.0 as int);
                }
                assert(rollback_gate(ks, ts, v0));
            }
            let rc = <Rollback as WriteCommand<S, L>>::process_write(c, snap, ctx);
            match rc {
                Err(err) => Err(err),
                Ok(wr) => {
                    let ghost (sR, oR) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                        #[trigger] rollback_chain(v0, ks, ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
                    let ghost nk = ks.len() as int;
                    let ghost log1 = rollback_log(cfg, h, vn, ks, ts, sR, nk);
                    let ghost sch1 = rollback_sched(sch, vn, ks, ts, sR, nk);
                    proof {
                        lemma_rollback_chain_stable_same(v0, vn, ks, ts, sR, oR);
                        lemma_rollback_chain_segments(cfg, 0, h, vn, ks, ts, sR, oR, nk);
                        lemma_rollback_chain_view(vn, ks, ts, sR, oR);
                        lemma_rollback_chain_composed(cfg, h, env, sch, vn, ks, ts, sR, oR, nk);
                        assert(view_after(vn, wr.to_be_write.modifies@) == rb_run_view(vn, sR, nk));
                        lemma_rollback_chain_held(vn, ks, ts, sR, oR, dom, nk);
                        if nk == 0 { assert(log1 == h); }
                        assert(log_frame(replay(h), replay(log1), cmdg));
                    }
                    Ok((wr, Ghost(log1), Ghost(sch1)))
                }
            }
        },
        Command::CheckTxnStatus(c) => {
            let ghost cg = c;
            let ghost kb = c.primary_key.0@;
            let ghost ts = c.lock_ts;
            proof {
                assert(cmd_keys(cmdg)[0] == cg.primary_key);
                assert(key_same(v0, vn, kb) && dom.contains(key_hash(kb)));
                lemma_lock_consistent_of(cfg, 0, vn, replay(h), kb);
                lemma_slot_free_of(cfg, 0, vn, replay(h), kb, ts.0 as int);
                assert(key_same(vn, v0, kb));
                lemma_lock_consistent_same(vn, v0, kb);
                lemma_slot_free_same(vn, v0, kb, ts.0 as int);
                assert(check_gate(cg.primary_key, cg.lock_ts, cg.resolving_pessimistic_lock, v0));
            }
            let rc = <CheckTxnStatus as WriteCommand<S, L>>::process_write(c, snap, ctx);
            match rc {
                Err(err) => Err(err),
                Ok(wr) => {
                    let ghost (o, n, st, rel) = choose|old: MvccTxn, new: MvccTxn, status: TxnStatus, rel: Option<ReleasedLock>|
                        #[trigger] check_outcome(v0, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, old, new, (status, rel))
                        && old.modifies@.len() == 0 && old.start_ts == ts && wr.to_be_write.modifies@ == new.modifies@
                        && wr.pr == (ProcessResult::TxnStatus { txn_status: status })
                        && wr.known_txn_status@ == check_known(ts, status);
                    let ghost r0 = (st, rel);
                    let ghost stg = ck_stages(vn, kb, ts, cg.caller_start_ts, o, n, r0);
                    let ghost log1 = ck_log(cfg, h, vn, kb, ts, cg.caller_start_ts, o, n, r0, stg);
                    let ghost sch1 = cleanup_sched(sch, stg);
                    proof {
                        lemma_check_outcome_stable_same(v0, vn, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, o, n, r0);
                        lemma_env_cert(cfg, h, env, sch);
                        lemma_check_segments(cfg, 0, h, vn, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, o, n, r0, stg);
                        lemma_check_batch_view(vn, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, o, n, r0);
                        lemma_check_log_composed(cfg, h, env, sch, vn, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, o, n, r0, stg);
                        assert(view_after(vn, wr.to_be_write.modifies@) == view_after(vn, n.modifies@));
                        assert(batch_held(o.modifies@, dom));
                        lemma_check_outcome_held(vn, kb, ts, cg.current_ts, cg.caller_start_ts, cg.rollback_if_not_exist, o, n, r0, dom);
                        assert(log_frame(replay(h), replay(log1), cmdg));
                    }
                    Ok((wr, Ghost(log1), Ghost(sch1)))
                }
            }
        },
        Command::ResolveLockLite(c) => {
            let ghost cg = c;
            let ghost ks = c.resolve_keys@;
            let ghost ts = c.start_ts;
            let ghost cts = c.commit_ts;
            let committing = !c.commit_ts.is_zero();
            proof {
                assert forall|j: int| 0 <= j < ks.len() implies key_same(v0, vn, (#[trigger] ks[j]).0@) && dom.contains(key_hash(ks[j].0@)) by {
                    assert(cmd_keys(cmdg)[j] == ks[j]);
                }
                if !committing {
                    lemma_lite_fresh_start(cfg, h, env, cg); // [T2-4e] the keys' freshness for the start timestamp, from the evidence
                    assert forall|j: int| 0 <= j < ks.len() implies lock_consistent(v0, #[trigger] ks[j].0@) && slot_free(v0, ks[j].0@, ts.0 as int) by {
                        lemma_lock_consistent_of(cfg, 0, vn, replay(h), ks[j].0@);
                        lemma_slot_free_of(cfg, 0, vn, replay(h), ks[j].0@, ts.0 as int);
                        assert(key_same(vn, v0, ks[j].0@));
                        lemma_lock_consistent_same(vn, v0, ks[j].0@);
                        lemma_slot_free_same(vn, v0, ks[j].0@, ts.0 as int);
                    }
                    assert(rollback_gate(ks, ts, v0));
                }
                assert(lite_gate(ks, ts, cts, v0));
            }
            let rc = <ResolveLockLite as WriteCommand<S, L>>::process_write(c, snap, ctx);
            match rc {
                Err(err) => Err(err),
                Ok(wr) => {
                    if committing {
                        let ghost (sC, oC) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                            #[trigger] commit_chain(v0, ks, ts, cts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
                        let ghost nk = ks.len() as int;
                        let ghost log1 = commit_log(cfg, h, ks, ts.0 as int, cts.0 as int, oC, nk);
                        let ghost sch1 = commit_sched(sch, oC, nk);
                        proof {
                            lemma_commit_chain_stable_same(v0, vn, ks, ts, cts, sC, oC);
                            lemma_commit_fresh_from_view(cfg, 0, h, vn, env, ks, ts, cts, sC, oC); // [T2-4e]
                            lemma_commit_segments(cfg, 0, h, vn, ks, ts, cts, sC, oC, nk);
                            lemma_commit_log_extends(cfg, h, ks, ts.0 as int, cts.0 as int, oC, nk);
                            lemma_commit_log_composed(cfg, h, env, sch, vn, ks, ts, cts, sC, oC, nk);
                            assert(sC.last() == sC[nk]);
                            lemma_commit_chain_held(vn, ks, ts, cts, sC, oC, dom, nk);
                            if nk == 0 { assert(log1 == h); }
                            assert(log_frame(replay(h), replay(log1), cmdg));
                        }
                        Ok((wr, Ghost(log1), Ghost(sch1)))
                    } else {
                        let ghost (sR, oR) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                            #[trigger] rollback_chain(v0, ks, ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
                        let ghost nk = ks.len() as int;
                        let ghost log1 = rollback_log(cfg, h, vn, ks, ts, sR, nk);
                        let ghost sch1 = rollback_sched(sch, vn, ks, ts, sR, nk);
                        proof {
                            lemma_rollback_chain_stable_same(v0, vn, ks, ts, sR, oR);
                            lemma_rollback_chain_segments(cfg, 0, h, vn, ks, ts, sR, oR, nk);
                            lemma_rollback_chain_view(vn, ks, ts, sR, oR);
                            lemma_rollback_chain_composed(cfg, h, env, sch, vn, ks, ts, sR, oR, nk);
                            assert(view_after(vn, wr.to_be_write.modifies@) == rb_run_view(vn, sR, nk));
                            lemma_rollback_chain_held(vn, ks, ts, sR, oR, dom, nk);
                            if nk == 0 { assert(log1 == h); }
                            assert(log_frame(replay(h), replay(log1), cmdg));
                        }
                        Ok((wr, Ghost(log1), Ghost(sch1)))
                    }
                }
            }
        },
        Command::ResolveLock(c) => {
            let ghost cg = c;
            let ghost kl = c.key_locks@;
            let ghost st = c.txn_status@;
            proof {
                assert forall|j: int| 0 <= j < kl.len() implies key_same(v0, vn, #[trigger] rl_key(kl, j)) && dom.contains(key_hash(rl_key(kl, j))) by {
                    assert(cmd_keys(cmdg)[j] == kl[j].0);
                    assert(rl_key(kl, j) == cmd_keys(cmdg)[j].0@);
                }
                assert forall|j: int| 0 <= j < kl.len() && rl_cts(st, kl, j).0 == 0 implies
                    lock_consistent(v0, #[trigger] rl_key(kl, j)) && slot_free(v0, rl_key(kl, j), rl_txn(kl, j).0 as int) by {
                    assert(resolve_evidence_at(cfg, h, env, kl, st, j));
                    lemma_resolve_abort_fresh_start(cfg, h, env, kl, st, j); // [T2-4e]
                    lemma_lock_consistent_of(cfg, 0, vn, replay(h), rl_key(kl, j));
                    lemma_slot_free_of(cfg, 0, vn, replay(h), rl_key(kl, j), rl_txn(kl, j).0 as int);
                    assert(key_same(vn, v0, rl_key(kl, j)));
                    lemma_lock_consistent_same(vn, v0, rl_key(kl, j));
                    lemma_slot_free_same(vn, v0, rl_key(kl, j), rl_txn(kl, j).0 as int);
                }
                assert(resolve_gate(kl, st, v0));
            }
            let rc = <ResolveLock as WriteCommand<S, L>>::process_write(c, snap, ctx);
            match rc {
                Err(err) => Err(err),
                Ok(wr) => {
                    let ghost (done, sR, oR) = choose|done: int, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                        #[trigger] resolve_chain(v0, kl, st, states, outs, done) && wr.to_be_write.modifies@ == states.last().modifies@
                        && known_ok(wr.known_txn_status@, kl, st, done)
                        && (resolve_keys_cost(kl, st, kl.len() as int) < MAX_TXN_WRITE_SIZE as int ==> done == kl.len() && (cg.scan_key is None ==> wr.pr == ProcessResult::Res));
                    let ghost log1 = resolve_log(cfg, h, vn, kl, st, sR, oR, done);
                    let ghost sch1 = resolve_sched(sch, vn, kl, st, sR, oR, done);
                    proof {
                        assert(done == kl.len());
                        lemma_resolve_chain_stable_same(v0, vn, kl, st, sR, oR, done);
                        lemma_resolve_fresh_from_view(cfg, 0, h, vn, env, kl, st, sR, oR, done); // [T2-4e]
                        lemma_resolve_chain_segments(cfg, 0, h, vn, kl, st, sR, oR, done, done);
                        lemma_resolve_chain_view(vn, kl, st, sR, oR, done);
                        lemma_resolve_chain_composed(cfg, h, env, sch, vn, kl, st, sR, oR, done, done);
                        assert(view_after(vn, wr.to_be_write.modifies@) == rb_run_view(vn, sR, done));
                        lemma_resolve_chain_held(vn, kl, st, sR, oR, done, dom, done);
                        if done == 0 { assert(log1 == h); }
                        assert(log_frame(replay(h), replay(log1), cmdg));
                    }
                    Ok((wr, Ghost(log1), Ghost(sch1)))
                }
            }
        },
        // the kinds the host does not admit (`cmd_ready` is false of them): unreachable
        Command::Prewrite(c) => { proof { assert(cmdg is Prewrite); assert(!cmd_stable(cfg, h, env, cmdg)); assert(false); } Err(unreachable_kind_error()) },
        Command::PrewritePessimistic(c) => { proof { assert(cmdg is PrewritePessimistic); assert(!cmd_stable(cfg, h, env, cmdg)); assert(false); } Err(unreachable_kind_error()) },
        Command::ResolveLockReadPhase(c) => { proof { assert(cmdg is ResolveLockReadPhase); assert(!cmd_stable(cfg, h, env, cmdg)); assert(false); } Err(unreachable_kind_error()) },
    }
}

} // verus!

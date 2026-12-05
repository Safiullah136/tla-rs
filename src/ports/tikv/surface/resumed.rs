//! [PL-6c] The resumed acquire (`AcquirePessimisticLockResumed`, lock waiting): the waiters woken by a release re-run
//! their acquires in one command, each item its own transaction's request. Its certificate
//! (`commands/acquire_pessimistic_lock_resumed.rs`: `res_chain`) is the acquire's chain with the request read per item;
//! this module folds it into the store's log as `segments.rs` folds an acquire's (`lemma_acq_segments`): one
//! `AcquirePessimistic` segment per lock written, certified by the same per-key certificate (`lemma_acquire_cert`), at
//! the item's transaction.

use vstd::prelude::*;
use vstd::iset::ISet;
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay, log_inv, fully_closed, local_apply, action_seg, lemma_action_seg};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, key_hash};
use crate::ports::tikv::surface::views::{MvccView, view_ok, key_same, TTL_BOUND};
use crate::ports::tikv::surface::couple::{couple, store_facts, mine, held, batch_held, untouched, lemma_untouched, view_after, concerns};
use crate::ports::tikv::surface::segments::{extends, lemma_extends_refl, lemma_extends_trans, lemma_action_seg_extends, floor_of,
    acq_sched, acq_writes, acq_lock};
use crate::ports::tikv::surface::compose_bridge::{store_composed, begun, lemma_store_segment, lemma_env_cert, lemma_ev_acquire};
use crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock_resumed::{ResumedPessimisticLockItem, res_at, res_chain};
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::PessimisticLockKeyResult;
use crate::ports::tikv::txn_types::OldValue;

verus! {

broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM] `coupled` is `view_ok` and the Couple

/// [PL-6c] An item's premises (`acq_static`'s, read per item): a pessimistic transaction's request on a key it may lock,
/// hosted here and encoded; a TSO start, a bounded TTL, the request's primary the transaction's, the feature switch off,
/// the request's minimum at most the transaction's floor (the client contract, as the acquire's).
pub open spec fn item_static(cfg: TCfg, i: int, it: ResumedPessimisticLockItem) -> bool {
    let p = it.params;
    let t = p.start_ts.0 as int;
    let kb = it.key.0@;
    &&& tx_known(cfg, t) && cfg.pessimistic.contains(t) && p.start_ts.0 > 0 && p.for_update_ts.0 >= p.start_ts.0
    &&& floor_of(p.start_ts, p.min_commit_ts) <= cfg.c[t].initial_floor
    &&& p.lock_ttl < TTL_BOUND && !crate::ports::tikv::surface::host_types::features_enabled()
    &&& kid(crate::ports::tikv::surface::codec::enc_key(p.primary@)) == cfg.c[t].primary
    &&& is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].lockable.contains(kid(kb))
}

/// [PL-6c] A resumed acquire's premises that read no history: every item's, the keys distinct across the items (the
/// wait queues wake one waiter per released key: `host-contract.md`).
pub open spec fn res_static(cfg: TCfg, i: int, items: Seq<ResumedPessimisticLockItem>) -> bool {
    &&& forall|j: int| 0 <= j < items.len() ==> #[trigger] item_static(cfg, i, items[j])
    &&& forall|j: int, j2: int| 0 <= j < j2 < items.len() ==> (#[trigger] items[j]).key.0@ != (#[trigger] items[j2]).key.0@
}

/// [PL-6c] Every item's transaction begun (an acquire's evidence, per item).
pub open spec fn res_begun(env: Seq<Entry>, items: Seq<ResumedPessimisticLockItem>) -> bool {
    forall|j: int| 0 <= j < items.len() ==> begun(env, (#[trigger] items[j]).params.start_ts.0 as int)
}

/// [PL-6c] The log after the first `j` items: an `AcquirePessimistic` segment per lock written, at the item's transaction
/// and the `for_update_ts` the lock carries.
pub open spec fn res_log(cfg: TCfg, log: Seq<Entry>, items: Seq<ResumedPessimisticLockItem>, states: Seq<Seq<Modify>>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { log } else {
        let l = res_log(cfg, log, items, states, j - 1);
        if acq_writes(states, j - 1) {
            action_seg(cfg, l, crate::ports::tikv::surface::couple::acquire_label(kid(items[j - 1].key.0@),
                items[j - 1].params.start_ts.0 as int, acq_lock(states, j - 1).for_update_ts.0 as int))
        } else { l }
    }
}

/// [PL-6c] A resumed acquire's chain reads each key alone: the same at a view agreeing on the keys.
pub proof fn lemma_res_chain_stable_same(v: MvccView, v2: MvccView, items: Seq<ResumedPessimisticLockItem>, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>)
    requires
        res_chain(v, items, states, outs),
        forall|j: int| 0 <= j < items.len() ==> key_same(v, v2, (#[trigger] items[j]).key.0@),
    ensures res_chain(v2, items, states, outs),
{
    assert forall|j: int| 0 <= j < items.len() implies #[trigger] res_at(v2, items, states, outs, j) by {
        assert(res_at(v, items, states, outs, j));
        let kb = items[j].key.0@;
        assert(key_same(v, v2, kb));
        if states[j + 1] != states[j] {
            let f = states[j + 1].last()->PessimisticLock_1.for_update_ts;
            crate::ports::tikv::surface::couple::lemma_acquire_facts_same(v, v2, kb, items[j].params.start_ts,
                items[j].params.for_update_ts, true, f);
        }
    }
}

/// [PL-6c] A resumed acquire's batch holds entries of its keys alone.
pub proof fn lemma_res_chain_held(v: MvccView, items: Seq<ResumedPessimisticLockItem>, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>, dom: ISet<u64>, j: int)
    requires
        res_chain(v, items, states, outs),
        forall|j2: int| 0 <= j2 < items.len() ==> dom.contains(key_hash((#[trigger] items[j2]).key.0@)),
        0 <= j <= items.len(),
    ensures batch_held(states[j], dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].len() == 0);
        assert forall|n: int| 0 <= n < states[0].len() implies held(#[trigger] states[0][n], dom) by {}
    } else {
        lemma_res_chain_held(v, items, states, outs, dom, j - 1);
        assert(res_at(v, items, states, outs, j - 1));
        if states[j] != states[j - 1] {
            assert(states[j] == states[j - 1].push(states[j].last()));
            assert forall|n: int| 0 <= n < states[j].len() implies held(#[trigger] states[j][n], dom) by {
                if n < states[j - 1].len() { assert(states[j][n] == states[j - 1][n]); }
                else { assert(states[j][n] == states[j].last()); assert(dom.contains(key_hash(items[j - 1].key.0@))); }
            }
        }
    }
}

/// [PL-6c] The chain of a resumed acquire, folded into the log item by item (`lemma_acq_segments` with the request read
/// per item): each written lock is certified (`lemma_acquire_cert`, the action's facts re-read at the running view); the
/// log stays certified and coupled to the view after the batch so far; the remaining keys are untouched; the step writes
/// the locks, their minima, the pessimistic marks and the conflict points alone; an existing lock keeps its owner.
pub proof fn lemma_res_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, items: Seq<ResumedPessimisticLockItem>,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        res_chain(v, items, states, outs),
        res_static(cfg, i, items),
        0 <= j <= items.len(),
    ensures ({
        let l = res_log(cfg, log, items, states, j);
        &&& log_inv(cfg, i, l) && fully_closed(l) && extends(log, l)
        &&& couple(cfg, i, view_after(v, states[j]), replay(l))
        &&& view_ok(view_after(v, states[j]))
        &&& store_facts(cfg, i, replay(l))
        &&& forall|j2: int| j <= j2 < items.len() ==> untouched(states[j], #[trigger] items[j2].key.0@)
        &&& replay(l) == (crate::protocol::TiKV::ghost_log::Proj { locks: replay(l).locks, lock_min: replay(l).lock_min, pess: replay(l).pess, cp: replay(l).cp, ..replay(log) })
        &&& forall|k2: int| #[trigger] replay(log).locks.dom().contains(k2) ==> replay(l).locks.dom().contains(k2) && replay(l).locks[k2] == replay(log).locks[k2]
    }),
    decreases j,
{
    if j == 0 {
        assert(view_after(v, states[0]) == v);
        lemma_extends_refl(log);
        assert forall|j2: int| 0 <= j2 < items.len() implies untouched(states[0], #[trigger] items[j2].key.0@) by {}
    } else {
        lemma_res_segments(cfg, i, log, v, items, states, outs, j - 1);
        let l = res_log(cfg, log, items, states, j - 1);
        let s = replay(l);
        let old = states[j - 1];
        let new = states[j];
        let it = items[j - 1];
        let p = it.params;
        let t = p.start_ts.0 as int;
        let kb = it.key.0@;
        let k = kid(kb);
        let vj = view_after(v, old);
        assert(res_at(v, items, states, outs, j - 1));
        assert(item_static(cfg, i, items[j - 1]));
        assert(untouched(old, kb));
        lemma_untouched(v, old, kb);
        if acq_writes(states, j - 1) {
            let pl = acq_lock(states, j - 1);
            let f = pl.for_update_ts.0 as int;
            assert(new == old.push(new.last()));
            assert(new.drop_last() == old);
            crate::ports::tikv::surface::couple::lemma_acquire_facts_same(v, vj, kb, p.start_ts, p.for_update_ts, true, pl.for_update_ts);
            crate::ports::tikv::surface::codec::axiom_kid(kb);
            assert(kof(k) == kb);
            // the request's primary names the key when the key is the transaction's primary
            assert(k == cfg.c[t].primary ==> crate::ports::tikv::surface::codec::enc_key(pl.primary@) == kb) by {
                crate::ports::tikv::surface::codec::axiom_enc_dec(p.primary@);
                if k == cfg.c[t].primary {
                    crate::ports::tikv::surface::codec::axiom_kid(kb);
                    crate::ports::tikv::surface::codec::axiom_kid(crate::ports::tikv::surface::codec::enc_key(p.primary@));
                    assert(kb == crate::ports::tikv::surface::codec::enc_key(p.primary@));
                }
            }
            assert(pl.min_commit_ts == p.min_commit_ts); // the record's minimum is the request's
            crate::ports::tikv::surface::couple::lemma_acquire_cert(cfg, i, vj, s, kb, p.start_ts, p.for_update_ts, true, pl);
            let label = crate::ports::tikv::surface::couple::acquire_label(k, t, f);
            let s_ = local_apply(cfg, s, crate::ports::tikv::surface::couple::acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: f });
            lemma_action_seg(cfg, i, l, label);
            let l2 = action_seg(cfg, l, label);
            assert(res_log(cfg, log, items, states, j) == l2);
            assert(replay(l2) == s_);
            crate::ports::tikv::surface::couple::lemma_acquire_keeps_facts(cfg, i, s, k, t, f);
            lemma_action_seg_extends(cfg, l, label);
            lemma_extends_trans(log, l, l2);
            assert(view_after(v, new) == crate::ports::tikv::surface::couple::acquire_view(vj, kb, pl));
            assert forall|j2: int| j <= j2 < items.len() implies untouched(new, #[trigger] items[j2].key.0@) by {
                assert(items[j2].key.0@ != kb);
                assert forall|n: int| 0 <= n < new.len() implies !concerns(#[trigger] new[n], items[j2].key.0@) by {
                    if n < old.len() { assert(new[n] == old[n]); }
                }
            }
        } else {
            assert(new == old);
            assert(res_log(cfg, log, items, states, j) == l);
        }
    }
}

/// [PL-6c] A resumed acquire's segments extend the run: each written lock's label admitted (its item's transaction
/// begun).
pub proof fn lemma_res_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    items: Seq<ResumedPessimisticLockItem>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        res_chain(v, items, states, outs),
        res_static(cfg, si, items),
        res_begun(env, items),
        0 <= j <= items.len(),
    ensures store_composed(cfg, si, res_log(cfg, log, items, states, j), env, others, acq_sched(sched, states, j)),
    decreases j,
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    if j > 0 {
        lemma_res_log_composed(cfg, si, log, env, others, sched, v, items, states, outs, j - 1);
        lemma_res_segments(cfg, si, log, v, items, states, outs, j);
        let l = res_log(cfg, log, items, states, j - 1);
        let sc = acq_sched(sched, states, j - 1);
        if acq_writes(states, j - 1) {
            let t = items[j - 1].params.start_ts.0 as int;
            let f = acq_lock(states, j - 1).for_update_ts.0 as int;
            let label = crate::ports::tikv::surface::couple::acquire_label(kid(items[j - 1].key.0@), t, f);
            assert(res_log(cfg, log, items, states, j) == action_seg(cfg, l, label));
            assert(begun(env, items[j - 1].params.start_ts.0 as int));
            lemma_ev_acquire(cfg, si, l, env, others, sc, kid(items[j - 1].key.0@), t, f);
            lemma_store_segment(cfg, si, l, env, others, sc, label);
        }
    }
}

/// [PL-6c] The effect of a resumed acquire (`lemma_effect_certify_acq`'s, item by item): the chain, re-read at the effect's
/// view, folded, composed and framed; each item's premises from the readiness.
#[verifier::spinoff_prover]
pub proof fn lemma_effect_certify_res(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>, dom: ISet<u64>,
    cmd: crate::ports::tikv::storage::txn::commands::Command, v0: MvccView, wr: crate::ports::tikv::storage::txn::commands::WriteResult) -> (r: (Seq<Entry>, Seq<int>))
    requires
        crate::ports::tikv::surface::store::store_inv(cfg, si, h, vn), store_composed(cfg, si, h, env, others, sch),
        crate::ports::tikv::surface::ready::cmd_stable(cfg, si, h, env, others, cmd), view_ok(v0),
        crate::ports::tikv::surface::effects::keys_carried(cmd, v0, vn, dom),
        crate::ports::tikv::surface::effects::effect_cert(cmd, v0, wr),
        crate::ports::tikv::surface::onepc::onepc_prims_ok(cfg, replay(h)),
        cmd is AcquirePessimisticLockResumed, crate::ports::tikv::surface::ready::cmd_ready(cfg, si, h, env, others, cmd),
    ensures crate::ports::tikv::surface::effects::effect_ok(cfg, si, h, vn, env, others, sch, dom, cmd, wr, r.0, r.1),
{
    let cmdg = cmd;
    crate::ports::tikv::surface::asks::lemma_cmd_covers(cfg, cmdg); crate::ports::tikv::surface::asks::lemma_segs_ask_refl(cfg, h, cmdg); // [DS-W3]
    let c = cmd->AcquirePessimisticLockResumed_0;
    let its = c.items@;
    assert forall|j: int| 0 <= j < its.len() implies key_same(v0, vn, (#[trigger] its[j]).key.0@) && dom.contains(key_hash(its[j].key.0@)) by {
        assert(crate::ports::tikv::surface::ready::cmd_keys(cmdg)[j] == its[j].key);
    }
    let (sA, oA) = choose|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>|
        #[trigger] res_chain(v0, its, states, outs) && wr.to_be_write.modifies@ == states.last();
    let nk = its.len() as int;
    let log1 = res_log(cfg, h, its, sA, nk);
    crate::ports::tikv::surface::asks::lemma_res_log_asks(cfg, h, h, its, sA, nk, cmdg); // [DS-W3]
    let sch1 = acq_sched(sch, sA, nk);
    lemma_res_chain_stable_same(v0, vn, its, sA, oA);
    lemma_res_segments(cfg, si, h, vn, its, sA, oA, nk);
    lemma_res_log_composed(cfg, si, h, env, others, sch, vn, its, sA, oA, nk);
    assert(sA.last() == sA[nk]);
    lemma_res_chain_held(vn, its, sA, oA, dom, nk);
    // the frame: the locks, their minima, the pessimistic marks and the conflict points alone
    let s0 = replay(h);
    let s1 = replay(log1);
    assert forall|k2: int, c2: int| !crate::ports::tikv::surface::ready::eff_ex_at(cmdg, c2)
        && #[trigger] crate::ports::tikv::surface::couple::fresh_at(s0, k2, c2) implies crate::ports::tikv::surface::couple::fresh_at(s1, k2, c2) by {}
    assert forall|k2: int, t2: int| !crate::ports::tikv::surface::ready::eff_ex_start(cmdg, t2)
        && #[trigger] crate::ports::tikv::surface::couple::fresh_start(s0, k2, t2) implies crate::ports::tikv::surface::couple::fresh_start(s1, k2, t2) by {}
    assert(crate::ports::tikv::surface::couple::mins_shrink(s0, s1)) by {
        assert forall|k2: int| #[trigger] s1.mins.dom().contains(k2) && s1.locks.dom().contains(k2) implies
            s0.mins.dom().contains(k2) && s0.locks.dom().contains(k2) && s1.locks[k2] == s0.locks[k2] by {
            assert(s0.mins.dom().contains(k2));
            assert(s0.locks.dom().contains(k2)); // a minimum is a lock's (`store_facts`)
        }
    }
    crate::ports::tikv::surface::ready::lemma_mins_frame_of_shrink(s0, s1, cmdg);
    crate::ports::tikv::surface::ready::lemma_txn_kept_of(s0, s1, cmdg);
    assert(crate::ports::tikv::surface::ready::log_frame(s0, s1, cmdg));
    crate::ports::tikv::surface::ready::lemma_prims_kept(cfg, s0, s1, cmdg);
    (log1, sch1)
}

} // verus!

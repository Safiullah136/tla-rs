//! [T4d-5e] What the hosts need of a pessimistic transaction's one-phase command (`onepc_host.rs`'s, for the pessimistic
//! kind): the chain re-based from the snapshot's view onto the effect's (the latches), its batch held by the command's
//! tokens, the premises the action's contract leaves open (T9), and the effect (`lemma_pp1_effect`: the store decides,
//! `onepc_pess::lemma_onepc_p_write`; or the fallback, `onepc_pfb::lemma_onepc_pfb_write`).

use vstd::prelude::*;
use vstd::iset::ISet;
use crate::protocol::TiKV::model::Read;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay};
use crate::ports::tikv::surface::codec::{kid, kof, key_hash, axiom_with_ts, with_ts, user_of, is_encoded};
use crate::ports::tikv::surface::views::{MvccView, lock_at, has_version, write_at, key_same, view_ok};
use crate::ports::tikv::surface::couple::{rolls_back, held, batch_held, lock_floor, is_data_lock, mine, no_protected_rb_from};
use crate::ports::tikv::storage::txn::{prewrite_step_pess, prewrite_step_pess_1pc, pess_rec_2pc, lock_batch_p, lock_type_of, long_value,
    too_large, value_batch};
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain_1pc_pess, prewrite_chain_1pc_k_to, prewrite_step_1pc_k,
    prewrite_step_k, classic_of_pending, records_of_pending_p, rm_count, pend_pos, fmax, lemma_rm_count_step, lemma_pend_pos_below,
    lemma_rm_count_bound};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::txn_types::{Key, Lock, LockType, Mutation, OldValue, TimeStamp};
use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_WRITE, CF_DEFAULT};
use crate::ports::tikv::surface::pess_async::{batch_layout, lemma_p_layout, lemma_layout_held};
use crate::ports::tikv::surface::onepc_pess::{recs_layout_p, lemma_recs_layout_p};
use crate::ports::tikv::storage::txn::commands::{PrewritePessimistic, WriteResult};
use crate::ports::tikv::surface::onepc_fb::onepc_fb_wrote;
// the effect
use crate::protocol::TiKV::ghost_log::Proj;
use crate::ports::tikv::storage::txn::commands::Command;
use crate::ports::tikv::storage::txn::commands::prewrite::{Prewriter, Pessimistic, PessimisticMutation, matches_p, prewriter_cert, prewriter_gate,
    permuted, muts, guards_of_1pc};
use crate::ports::tikv::storage::txn::commands::prewrite::PrewriteKind;
use crate::ports::tikv::surface::effects::{effect_ok, keys_carried, effect_cert, guards_fenced};
use crate::ports::tikv::surface::ready::{cmd_stable, cmd_keys, pp_p3, pp_muts, noop_facts, lemma_pp_muts, mins_frame, async_prewrite, cmd_has_txn,
    log_frame, lemma_prims_kept, lemma_txn_kept_of};
use crate::ports::tikv::surface::store::store_inv;
use crate::ports::tikv::surface::compose_bridge::store_composed;
use crate::ports::tikv::surface::onepc::{onepc_prims_ok, onepc_muts_ok, onepc_req_cover, lemma_prim_not_async_of, onepc_end_frame, locks_frame,
    pinv_frame};
use crate::ports::tikv::surface::segments::{lemma_pp_premises_perm, muts_hosted};
use crate::ports::tikv::surface::onepc_pess::{onepc_p_chain_pre, lemma_onepc_p_chain_to, pend_entry_ok_p, lemma_onepc_p_write, onepc_p_log,
    onepc_p_sched};
use crate::ports::tikv::surface::onepc_pfb::{lemma_onepc_pfb_write, onepc_pfb_log, onepc_pfb_sched, prim_held_p};
use crate::ports::tikv::shims::concurrency_manager::lock_min;

verus! {

broadcast use axiom_with_ts;

// ---------------------------------------------------------------------------------------------------------------
// the chain at the effect's view, its batch held
// ---------------------------------------------------------------------------------------------------------------

/// The pessimistic one-phase chain at a view where its keys look as they did (`key_same`): the steps read their key alone.
pub proof fn lemma_prewrite_chain_1pc_pess_stable_same(v: MvccView, v2: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        prewrite_chain_1pc_pess(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs),
        forall|j: int| 0 <= j < ms.len() ==> key_same(v, v2, (#[trigger] ms[j]).spec_key().0@),
    ensures prewrite_chain_1pc_pess(v2, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs),
{
    let n = ms.len() as int;
    let pf = Some(fut);
    assert forall|j: int| 0 <= j < n implies lock_at(v2, (#[trigger] ms[j]).spec_key().0@) == lock_at(v, ms[j].spec_key().0@)
        && (forall|c: int| #[trigger] has_version(v2, ms[j].spec_key().0@, c) == has_version(v, ms[j].spec_key().0@, c)) by {
        assert(key_same(v, v2, ms[j].spec_key().0@));
    }
    assert forall|j: int| 0 <= j < fb implies
        prewrite_step_1pc_k(pf, v2, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            states[j], states[j + 1], pends[j], pends[j + 1], #[trigger] outs[j])
        && !too_large(outs[j]) && (outs[j] is Ok ==> outs[j].unwrap().0.0 != 0) by {
        let kb = ms[j].spec_key().0@;
        assert(prewrite_step_1pc_k(pf, v, kb, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            states[j], states[j + 1], pends[j], pends[j + 1], outs[j]));
        assert(lock_at(v2, kb) == lock_at(v, kb));
    }
    if fb < n {
        let kb = ms[fb].spec_key().0@;
        let mid = choose|mid: Seq<Modify>| #[trigger] prewrite_step_1pc_k(pf, v, kb, ms[fb], start_ts, primary, ttl, txn_size, min_commit_ts,
            txn_source, states[fb], mid, pends[fb], pends[fb], outs[fb]) && classic_of_pending(mid, states[fb + 1], pends[fb]);
        assert(lock_at(v2, kb) == lock_at(v, kb));
        assert(prewrite_step_1pc_k(pf, v2, kb, ms[fb], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states[fb], mid,
            pends[fb], pends[fb], outs[fb]));
    }
    assert forall|j: int| fb < j < n implies
        prewrite_step_k(pf, v2, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None,
            states[j], states[j + 1], #[trigger] outs[j]) && pends[j + 1].len() == 0 by {
        let kb = ms[j].spec_key().0@;
        assert(prewrite_step_k(pf, v, kb, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, states[j], states[j + 1], outs[j]));
        assert(lock_at(v2, kb) == lock_at(v, kb));
    }
    assert(prewrite_chain_1pc_k_to(pf, v2, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, n));
}

/// A long value's entry for `kb` is held with `kb`'s hash.
proof fn lemma_value_entry_held(m: Modify, kb: Seq<u8>, start_ts: TimeStamp, dom: ISet<u64>)
    requires m is Put, m->Put_0@ == CF_DEFAULT@, m->Put_1.0@ == with_ts(kb, start_ts.0 as int), dom.contains(key_hash(kb)),
    ensures held(m, dom),
{
    axiom_with_ts(kb, start_ts.0 as int);
    assert(user_of(with_ts(kb, start_ts.0 as int)) == kb);
    assert(CF_DEFAULT@ != CF_LOCK@);
}

/// The pessimistic one-phase chain's batch writes its keys' hashes alone, and its pending locks are on its keys.
#[verifier::rlimit(60)]
pub proof fn lemma_prewrite_chain_1pc_pess_held(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, dom: ISet<u64>, j: int)
    requires
        prewrite_chain_1pc_pess(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs),
        forall|j2: int| 0 <= j2 < ms.len() ==> dom.contains(key_hash((#[trigger] ms[j2]).spec_key().0@)),
        0 <= j <= ms.len(),
    ensures
        batch_held(states[j], dom),
        forall|q: int| 0 <= q < pends[j].len() ==> dom.contains(key_hash((#[trigger] pends[j][q]).0.0@)),
    decreases j,
{
    let pf = Some(fut);
    if j == 0 {
        assert(states[0].len() == 0 && pends[0].len() == 0);
    } else {
        lemma_prewrite_chain_1pc_pess_held(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs, dom, j - 1);
        let jj = j - 1;
        let m = ms[jj];
        let kb = m.spec_key().0@;
        let r = outs[jj];
        let old = states[jj];
        let new = states[j];
        let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
        let dup = own && lock_at(v, kb).unwrap().lock_type != LockType::Pessimistic;
        assert(dom.contains(key_hash(kb)));
        if jj < fb {
            assert(prewrite_step_1pc_k(pf, v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, old, new, pends[jj], pends[j], r)
                && !too_large(r));
            assert(prewrite_step_pess_1pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new, pends[jj], pends[j], r));
            if r is Ok && !dup {
                // the long value alone; the lock pending at `kb`
                if long_value(m.spec_value()) {
                    let n0 = old.len() as int;
                    assert forall|x: int| 0 <= x < new.len() implies held(#[trigger] new[x], dom) by {
                        if x < n0 { assert(new[x] == old[x]); } else { lemma_value_entry_held(new[n0], kb, start_ts, dom); }
                    }
                }
                assert forall|q: int| 0 <= q < pends[j].len() implies dom.contains(key_hash((#[trigger] pends[j][q]).0.0@)) by {
                    if q < pends[jj].len() { assert(pends[j][q] == pends[jj][q]); }
                }
            } else {
                assert(new == old && pends[j] == pends[jj]);
            }
        } else if jj == fb {
            let mid = choose|mid: Seq<Modify>| #[trigger] prewrite_step_1pc_k(pf, v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
                old, mid, pends[fb], pends[fb], r) && classic_of_pending(mid, new, pends[fb]);
            assert(prewrite_step_pess_1pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, mid, pends[fb], pends[fb], r));
            if r is Ok {
                if !dup { assert(pends[fb].len() == pends[fb].len() + 1); }
                assert(mid == old);
            } else if mid != old {
                assert(pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, mid));
                lemma_p_layout(old, mid, kb, lock_type_of(m).unwrap(), primary, start_ts, m.spec_value(), txn_size, txn_source);
                lemma_layout_held(old, mid, kb, start_ts, m.spec_value(), dom);
            }
            assert(batch_held(mid, dom));
            let nm = mid.len() as int;
            assert forall|x: int| 0 <= x < new.len() implies held(#[trigger] new[x], dom) by {
                if x < nm { assert(new[x] == mid[x]); } else {
                    assert(new[x] == new[nm + (x - nm)]);
                    assert(dom.contains(key_hash(pends[fb][x - nm].0.0@)));
                }
            }
            assert(pends[j].len() == 0);
        } else {
            assert(prewrite_step_k(pf, v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, old, new, r) && pends[j].len() == 0);
            assert(prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, None, old, new, r));
            if r is Ok && !dup {
                assert(pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new));
                lemma_p_layout(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, m.spec_value(), txn_size, txn_source);
                lemma_layout_held(old, new, kb, start_ts, m.spec_value(), dom);
            } else {
                assert(new == old);
            }
        }
    }
}

/// The commit records and the deletions of pending locks on held keys are held (by the layout, lock by lock).
#[verifier::spinoff_prover]
pub proof fn lemma_records_held_p(old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, c: int, dom: ISet<u64>, m: int)
    requires
        recs_layout_p(old, new, pend, c), batch_held(old, dom), 0 <= m <= pend.len(),
        forall|q: int| 0 <= q < pend.len() ==> dom.contains(key_hash((#[trigger] pend[q]).0.0@)),
    ensures batch_held(new.take(old.len() + pend_pos(pend, m)), dom),
    decreases m,
{
    let n0 = old.len() as int;
    lemma_rm_count_bound(pend);
    if m == 0 {
        assert(pend.take(0) =~= Seq::<(Key, Lock, bool)>::empty());
        assert(pend_pos(pend, 0) == 0);
        assert(new.take(n0) =~= old);
    } else {
        lemma_records_held_p(old, new, pend, c, dom, m - 1);
        lemma_rm_count_step(pend, m - 1);
        lemma_pend_pos_below(pend, m - 1);
        lemma_rm_count_bound(pend.take(m - 1));
        let q = n0 + pend_pos(pend, m - 1);
        let kb = pend[m - 1].0.0@;
        let rm = pend[m - 1].2;
        assert(pend_pos(pend, m) == pend_pos(pend, m - 1) + 1 + if rm { 1int } else { 0int });
        assert(0 <= q && q + 1 + (if rm { 1int } else { 0int }) <= new.len());
        assert(new[q] is Put && new[q]->Put_0@ == CF_WRITE@ && new[q]->Put_1.0@ == with_ts(kb, c));
        assert(CF_WRITE@ != CF_LOCK@);
        axiom_with_ts(kb, c);
        assert(user_of(with_ts(kb, c)) == kb);
        assert(held(new[q], dom));
        let b = new.take(n0 + pend_pos(pend, m));
        assert forall|x: int| 0 <= x < b.len() implies held(#[trigger] b[x], dom) by {
            if x < q { assert(b[x] == new.take(q)[x]); }
            else if x == q { assert(b[x] == new[q]); }
            else { assert(rm && x == q + 1); assert(b[x] == new[q + 1]); }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// the premises the action's contract leaves open
// ---------------------------------------------------------------------------------------------------------------

/// The batch a pessimistic one-phase chain leaves (the certificate's): without a fallback the records over the chain's last
/// state, with one the last state.
pub open spec fn pp1_batch(c: PrewritePessimistic, wr: WriteResult, ms: Seq<Mutation>, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    &&& fb >= ms.len() ==> records_of_pending_p(states.last(), wr.to_be_write.modifies@, pends.last(), c.start_ts, fmax(outs, ms.len() as int))
    &&& fb < ms.len() ==> wr.to_be_write.modifies@ == states.last()
}

/// [T4d-5e] The fallback step of a pessimistic one-phase chain wrote its two-phase record and no later step reports
/// `CommitTsTooLarge` (`onepc_fb_wrote`), stated of every chain the certificate can exhibit for the batch
/// (`effects::prewrite_1pc_fallback_wrote`'s).
pub open spec fn pess_1pc_fallback_wrote(c: PrewritePessimistic, v: MvccView, wr: WriteResult) -> bool {
    forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_1pc_pess(v, ms, c.start_ts, c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts, c.ctx.txn_source,
            c.for_update_ts, fb, states, pends, outs)
        && wr.to_be_write.modifies@ == states.last() && fb < ms.len() ==> onepc_fb_wrote(ms, fb, states, pends, outs)
}

/// [T4d-5e, F-WR] As `effects::lemma_1pc_fallback_wrote`, for a pessimistic one-phase request (host-contract.md §3.u; a
/// T9-premise until F-WR).
pub proof fn lemma_pess_1pc_fallback_wrote(c: PrewritePessimistic, v: MvccView, wr: WriteResult)
    ensures pess_1pc_fallback_wrote(c, v, wr),
{
    assert forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_1pc_pess(v, ms, c.start_ts, c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts, c.ctx.txn_source,
            c.for_update_ts, fb, states, pends, outs)
        && wr.to_be_write.modifies@ == states.last() && fb < ms.len() implies onepc_fb_wrote(ms, fb, states, pends, outs) by {
        if too_large(outs[fb]) {
            let mid = choose|mid: Seq<Modify>| #[trigger] prewrite_step_1pc_k(Some(c.for_update_ts), v, ms[fb].spec_key().0@, ms[fb], c.start_ts,
                c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts, c.ctx.txn_source, states[fb], mid, pends[fb], pends[fb], outs[fb])
                && classic_of_pending(mid, states[fb + 1], pends[fb]);
            assert(prewrite_step_pess_1pc(v, ms[fb].spec_key().0@, ms[fb], c.start_ts, c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts,
                c.ctx.txn_source, c.for_update_ts, states[fb], mid, pends[fb], pends[fb], outs[fb]));
        }
        assert forall|j: int| fb < j < ms.len() implies !too_large(#[trigger] outs[j]) by {
            assert(prewrite_step_k(Some(c.for_update_ts), v, ms[j].spec_key().0@, ms[j], c.start_ts, c.primary@, c.lock_ttl, c.txn_size,
                c.min_commit_ts, c.ctx.txn_source, None, states[j], states[j + 1], outs[j]));
            assert(prewrite_step_pess(v, ms[j].spec_key().0@, ms[j], c.start_ts, c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts,
                c.ctx.txn_source, c.for_update_ts, None, states[j], states[j + 1], outs[j]));
        }
    }
}

/// [T4d-5e] No protected rollback at or above each step's reported minimum at its key (the manager's fact, as
/// `pess_async_rb`), stated of every chain the certificate can exhibit for the batch.
pub open spec fn pess_1pc_rb(c: PrewritePessimistic, v: MvccView, wr: WriteResult) -> bool {
    forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_1pc_pess(v, ms, c.start_ts, c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts, c.ctx.txn_source,
            c.for_update_ts, fb, states, pends, outs)
        && pp1_batch(c, wr, ms, fb, states, pends, outs) ==>
        forall|j: int| 0 <= j < ms.len() && (#[trigger] outs[j]) is Ok ==> no_protected_rb_from(v, ms[j].spec_key().0@, outs[j].unwrap().0.0 as int)
}

/// [T9-premise, T4d-5e] The manager's fence over the protected rollbacks for a one-phase request's minima (host-contract.md
/// §3.u, as `premise_pess_async_rb`).
#[verifier::external_body]
pub proof fn premise_pess_1pc_rb(c: PrewritePessimistic, v: MvccView, wr: WriteResult)
    ensures pess_1pc_rb(c, v, wr),
{
}

/// [T4d-5e] No rollback record at the one-phase commit timestamp on a converted key (candidate P-4, pessimistic.md §5.7:
/// `handle_1pc_locks` writes the record there unchecked, and the pessimistic prewrite skips the newer-version check).
pub open spec fn pess_1pc_fresh(c: PrewritePessimistic, v: MvccView, wr: WriteResult) -> bool {
    forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_1pc_pess(v, ms, c.start_ts, c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts, c.ctx.txn_source,
            c.for_update_ts, fb, states, pends, outs)
        && pp1_batch(c, wr, ms, fb, states, pends, outs) && fb >= ms.len() ==>
        forall|q: int| 0 <= q < pends.last().len() && (#[trigger] pends.last()[q]).2 ==>
            !rolls_back(v, pends.last()[q].0.0@, fmax(outs, ms.len() as int))
}

/// [T9-premise, T4d-5e] P-4's premise (host-contract.md §3.u): TiKV's own comment on `handle_1pc_locks` ("Transactions
/// committed with 1PC should be impossible to overwrite rollback records"); not established for a converted key.
#[verifier::external_body]
pub proof fn premise_pess_1pc_fresh(c: PrewritePessimistic, v: MvccView, wr: WriteResult)
    ensures pess_1pc_fresh(c, v, wr),
{
}

/// [T4d-5e] A pessimistic one-phase request's premises at its effect (`lemma_effect_certify`'s).
pub open spec fn pp1_premises(c: PrewritePessimistic, v0: MvccView, wr: WriteResult) -> bool {
    pess_1pc_fallback_wrote(c, v0, wr) && pess_1pc_rb(c, v0, wr) && pess_1pc_fresh(c, v0, wr)
}

// ---------------------------------------------------------------------------------------------------------------
// the effect
// ---------------------------------------------------------------------------------------------------------------

/// The one-phase request's facts hold of its mutations in the order processed (`onepc::lemma_onepc_perm`'s, for the
/// pessimistic request's mutations).
pub proof fn lemma_pp1_perm(cfg: TCfg, ns: Seq<PessimisticMutation>, ms: Seq<PessimisticMutation>, perm: Seq<int>, t: int)
    requires permuted(ns, ms, perm), ns.to_multiset() == ms.to_multiset(),
    ensures
        onepc_muts_ok(muts::<Pessimistic>(ns)) ==> onepc_muts_ok(muts::<Pessimistic>(ms)),
        onepc_req_cover(cfg, muts::<Pessimistic>(ns), t) ==> onepc_req_cover(cfg, muts::<Pessimistic>(ms), t),
{
    let a = muts::<Pessimistic>(ns);
    let b = muts::<Pessimistic>(ms);
    if onepc_muts_ok(a) {
        assert forall|j: int| 0 <= j < b.len() implies !((#[trigger] b[j]) is CheckNotExists) && !(b[j] is SharedLock) by {
            assert(ms[j] == ns[perm[j]]);
            assert(b[j] == a[perm[j]]);
        }
    }
    if onepc_req_cover(cfg, a, t) {
        ns.to_multiset_ensures();
        ms.to_multiset_ensures();
        assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) implies exists|j: int| 0 <= j < b.len() && kid((#[trigger] b[j]).spec_key().0@) == k by {
            let j = choose|j: int| 0 <= j < a.len() && kid((#[trigger] a[j]).spec_key().0@) == k;
            assert(ns.contains(ns[j]));
            assert(ms.to_multiset().count(ns[j]) > 0);
            assert(ms.contains(ns[j]));
            let j2 = choose|j2: int| 0 <= j2 < ms.len() && ms[j2] == ns[j];
            assert(b[j2] == a[j]);
        }
    }
}

/// [T4d-5e] The effect of a pessimistic one-phase request (`effects::lemma_effect_certify_1pc`'s): the certificate's chain at
/// the snapshot, re-based onto the effect's view (the latches); P-3, the protected rollbacks and P-4's freshness from the
/// premises at the snapshot; without a fallback the store decides (`lemma_onepc_p_write`, the fence off the key guards),
/// after one the two-phase records (`lemma_onepc_pfb_write`, the fallback's record the premise).
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_pp1_effect(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>,
    dom: ISet<u64>, cmd: Command, v0: MvccView, wr: WriteResult) -> (r: (Seq<Entry>, Seq<int>))
    requires
        store_inv(cfg, si, h, vn), store_composed(cfg, si, h, env, others, sch),
        cmd_stable(cfg, si, h, env, others, cmd), view_ok(v0),
        keys_carried(cmd, v0, vn, dom),
        effect_cert(cmd, v0, wr),
        onepc_prims_ok(cfg, replay(h)),
        cmd is PrewritePessimistic, cmd->PrewritePessimistic_0.try_one_pc, wr.to_be_write.modifies@.len() > 0,
        guards_fenced(h, wr.lock_guards@), pp_p3(cmd->PrewritePessimistic_0, v0),
        pp1_premises(cmd->PrewritePessimistic_0, v0, wr),
    ensures effect_ok(cfg, si, h, vn, env, others, sch, dom, cmd, wr, r.0, r.1),
{
    let cmdg = cmd;
    let cg = cmd->PrewritePessimistic_0;
    let pw = choose|pw: Prewriter<Pessimistic>| #[trigger] matches_p(cg, pw) && prewriter_cert(pw, v0, Ok(wr));
    lemma_pp_muts(cg, pw);
    let ms0 = muts::<Pessimistic>(pw.mutations@);
    assert forall|j: int| 0 <= j < ms0.len() implies key_same(v0, vn, (#[trigger] ms0[j]).spec_key().0@) && dom.contains(key_hash(ms0[j].spec_key().0@)) by {
        assert(cmd_keys(cmdg)[j] == cg.mutations@[j].0.spec_key());
        assert(ms0[j] == pp_muts(cg)[j]);
    }
    // the prewriter is a pessimistic one-phase one: no other disjunct of the certificate applies
    assert(prewriter_gate(pw, v0, noop_facts()));
    assert(!pw.kind.optimistic() && pw.try_one_pc && pw.secondary_keys is None);
    assert(pw.kind.pess_fut() == cg.for_update_ts);
    assert(exists|ms: Seq<PessimisticMutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_1pc_pess(v0, muts::<Pessimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size, pw.min_commit_ts,
            pw.ctx.txn_source, pw.kind.pess_fut(), fb, states, pends, outs)
        && ms.to_multiset() == pw.mutations@.to_multiset()
        && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
        && (fb >= ms.len() ==> records_of_pending_p(states.last(), wr.to_be_write.modifies@, pends.last(), pw.start_ts, fmax(outs, ms.len() as int))
            && fmax(outs, ms.len() as int) > pw.start_ts.0 as int
            && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 as int == fmax(outs, ms.len() as int)
            && wr.known_txn_status@ == seq![(pw.start_ts, wr.pr->PrewriteResult_result.one_pc_commit_ts)]
            && guards_of_1pc(wr.lock_guards@, pends.last(), false))
        && (fb < ms.len() ==> wr.to_be_write.modifies@ == states.last()
            && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0 && wr.lock_guards@.len() == 0));
    let (ms, sP, pP, oP, fb) = choose|ms: Seq<PessimisticMutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_1pc_pess(v0, muts::<Pessimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size, pw.min_commit_ts,
            pw.ctx.txn_source, pw.kind.pess_fut(), fb, states, pends, outs)
        && ms.to_multiset() == pw.mutations@.to_multiset()
        && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
        && (fb >= ms.len() ==> records_of_pending_p(states.last(), wr.to_be_write.modifies@, pends.last(), pw.start_ts, fmax(outs, ms.len() as int))
            && fmax(outs, ms.len() as int) > pw.start_ts.0 as int
            && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 as int == fmax(outs, ms.len() as int)
            && wr.known_txn_status@ == seq![(pw.start_ts, wr.pr->PrewriteResult_result.one_pc_commit_ts)]
            && guards_of_1pc(wr.lock_guards@, pends.last(), false))
        && (fb < ms.len() ==> wr.to_be_write.modifies@ == states.last()
            && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0 && wr.lock_guards@.len() == 0);
    let perm = choose|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm);
    let mts = muts::<Pessimistic>(ms);
    let np = ms.len() as int;
    let ts = cg.start_ts;
    let tt = ts.0 as int;
    let pr = cg.primary@;
    let ttl = cg.lock_ttl;
    let mct = cg.min_commit_ts;
    let fut = cg.for_update_ts;
    let tsz = cg.txn_size;
    let src = cg.ctx.txn_source;
    let batch = wr.to_be_write.modifies@;
    assert(prewrite_chain_1pc_pess(v0, mts, ts, pr, ttl, tsz, mct, src, fut, fb, sP, pP, oP));
    assert(pp1_batch(cg, wr, mts, fb, sP, pP, oP));
    assert(cmd_stable(cfg, si, h, env, others, cmdg));
    lemma_pp_premises_perm(cfg, si, pw.mutations@, ms, perm, ts, pr, ttl, mct, fut);
    lemma_pp1_perm(cfg, pw.mutations@, ms, perm, tt);
    assert(onepc_muts_ok(mts) && onepc_req_cover(cfg, mts, tt));
    // the chain at the current view, its keys held
    assert forall|j: int| 0 <= j < mts.len() implies key_same(v0, vn, (#[trigger] mts[j]).spec_key().0@) && dom.contains(key_hash(mts[j].spec_key().0@)) by {
        assert(ms[j] == pw.mutations@[perm[j]]);
        assert(mts[j] == ms0[perm[j]]);
    }
    lemma_prewrite_chain_1pc_pess_stable_same(v0, vn, mts, ts, pr, ttl, tsz, mct, src, fut, fb, sP, pP, oP);
    lemma_prewrite_chain_1pc_pess_held(vn, mts, ts, pr, ttl, tsz, mct, src, fut, fb, sP, pP, oP, dom, np);
    // no async record of the transaction at its primary (the host's invariant, through the Couple)
    let p = cfg.c[tt].primary;
    assert(cfg.c[tt].keys.contains(p)) by { reveal(store_composed); assert(crate::protocol::TiKV::model::config_ok(cfg.c)); }
    let jp = choose|j: int| 0 <= j < mts.len() && kid((#[trigger] mts[j]).spec_key().0@) == p;
    assert(muts_hosted(cfg, si, mts, tt));
    assert(mine(cfg, si, p));
    lemma_prim_not_async_of(cfg, si, vn, replay(h), tt);
    // P-3 at the current view (the request's, through the permutation)
    assert forall|j: int| 0 <= j < mts.len() && lock_at(vn, (#[trigger] mts[j]).spec_key().0@) is Some
        && lock_at(vn, mts[j].spec_key().0@).unwrap().ts == ts implies lock_at(vn, mts[j].spec_key().0@).unwrap().for_update_ts.0 <= fut.0 by {
        let i2 = perm[j];
        assert(0 <= i2 < pw.mutations@.len() && ms[j] == pw.mutations@[i2]);
        assert(pw.mutations@[i2] == (PessimisticMutation { mutation: cg.mutations@[i2].0, pessimistic_action: cg.mutations@[i2].1, expected_for_update_ts: None }));
        assert(mts[j] == cg.mutations@[i2].0);
        assert(key_same(v0, vn, mts[j].spec_key().0@));
    }
    // the protected rollbacks: the premise at the snapshot, the keys' records as there
    assert forall|j: int| 0 <= j < mts.len() && (#[trigger] oP[j]) is Ok implies no_protected_rb_from(vn, mts[j].spec_key().0@, oP[j].unwrap().0.0 as int) by {
        let kb = mts[j].spec_key().0@;
        assert(key_same(v0, vn, kb));
        assert(no_protected_rb_from(v0, kb, oP[j].unwrap().0.0 as int));
        assert forall|c: int| #[trigger] has_version(vn, kb, c) && c >= oP[j].unwrap().0.0 as int implies
            !(write_at(vn, kb, c).unwrap().write_type == crate::ports::tikv::txn_types::WriteType::Rollback
                && crate::ports::tikv::txn_types::protected_write(write_at(vn, kb, c).unwrap())) by {
            assert(has_version(v0, kb, c));
            assert(write_at(vn, kb, c) == write_at(v0, kb, c));
        }
    }
    assert(onepc_p_chain_pre(cfg, si, vn, mts, ts, pr, ttl, tsz, mct, src, fut, fb, sP, pP, oP));
    assert(sP.len() == np + 1 && pP.len() == np + 1 && sP.last() == sP[np] && pP.last() == pP[np]);
    let s0 = replay(h);
    if fb >= np {
        let pend = pP.last();
        let c = fmax(oP, np);
        // the fence: each pending lock's key guard publishes it, and the store's recorded reads at a data key are below
        // its minimum
        lemma_onepc_p_chain_to(cfg, si, vn, mts, ts, pr, ttl, tsz, mct, src, fut, fb, sP, pP, oP, np);
        assert forall|q: int, r: Read| 0 <= q < pend.len() && cfg.c[tt].data_keys.contains(kid(pend[q].0.0@))
            && #[trigger] replay(h).reads.contains(r) && r.key == kid((#[trigger] pend[q]).0.0@) implies lock_floor(pend[q].1) > r.ts by {
            assert(pend_entry_ok_p(cfg, si, vn, pend[q], ts, pr));
            let g = choose|g: int| 0 <= g < wr.lock_guards@.len() && (#[trigger] wr.lock_guards@[g]).key@ == pend[q].0.0@
                && wr.lock_guards@[g].published@ == Some(pend[q].1);
            assert(is_data_lock(pend[q].1));
            assert(r.ts < lock_min(wr.lock_guards@[g].published@.unwrap()));
            assert(lock_min(pend[q].1) == lock_floor(pend[q].1));
        }
        // P-4: no rollback record at the commit timestamp on a converted key (the premise at the snapshot)
        assert forall|q: int| 0 <= q < pend.len() && (#[trigger] pend[q]).2 implies !rolls_back(vn, pend[q].0.0@, c) by {
            assert(!rolls_back(v0, pend[q].0.0@, c));
            assert(pend_entry_ok_p(cfg, si, vn, pend[q], ts, pr));
            let j = choose|j: int| #![trigger mts[j]] 0 <= j < np && pend[q].0.0@ == mts[j].spec_key().0@ && oP[j] is Ok
                && lock_floor(pend[q].1) == oP[j].unwrap().0.0 as int;
            assert(key_same(v0, vn, mts[j].spec_key().0@));
        }
        lemma_onepc_p_write(cfg, si, h, env, others, sch, vn, mts, ts, pr, ttl, tsz, mct, src, fut, fb, sP, pP, oP, batch);
        lemma_recs_layout_p(sP[np], batch, pend, ts, c);
        lemma_records_held_p(sP[np], batch, pend, c, dom, pend.len() as int);
        lemma_rm_count_bound(pend);
        assert(pend.take(pend.len() as int) =~= pend);
        assert(batch.take(sP[np].len() + pend_pos(pend, pend.len() as int)) =~= batch);
        let log1 = onepc_p_log(cfg, h, vn, pend, tt, c);
        let sch1 = onepc_p_sched(sch, vn, pend);
        let s1 = replay(log1);
        // the frame: the evidence grows by the decision alone; the locks are framed, the new ones the transaction's
        assert(onepc_end_frame(cfg, s0, s1, tt, c));
        assert(mins_frame(s0, s1, cmdg)) by {
            assert(locks_frame(s0, s1, tt));
            assert(async_prewrite(cmdg) && cmd_has_txn(cmdg, tt));
        }
        lemma_txn_kept_of(s0, s1, cmdg);
        assert(log_frame(s0, s1, cmdg));
        lemma_prims_kept(cfg, s0, s1, cmdg);
        (log1, sch1)
    } else {
        assert(pess_1pc_fallback_wrote(cg, v0, wr));
        assert(onepc_fb_wrote(mts, fb, sP, pP, oP));
        lemma_onepc_pfb_write(cfg, si, h, env, others, sch, vn, mts, ts, pr, ttl, tsz, mct, src, fut, fb, sP, pP, oP);
        assert(sP.last() == batch);
        let log1 = onepc_pfb_log(cfg, h, vn, batch, tt);
        let sch1 = onepc_pfb_sched(cfg, sch, vn, batch, tt);
        let s1 = replay(log1);
        // the frame: the evidence as it was; the locks framed, the raised ones the transaction's; its primary held without
        // a minimum
        assert(pinv_frame(s0, s1) && locks_frame(s0, s1, tt) && prim_held_p(cfg, s1, tt));
        assert(mins_frame(s0, s1, cmdg)) by {
            assert(async_prewrite(cmdg) && cmd_has_txn(cmdg, tt));
        }
        lemma_txn_kept_of(s0, s1, cmdg);
        assert(log_frame(s0, s1, cmdg));
        lemma_prims_kept(cfg, s0, s1, cmdg);
        (log1, sch1)
    }
}

} // verus!

//! [T4d-3b] A pessimistic transaction's async prewrite chain (`prewrite_chain_pess_async`) folded into the node log, in the
//! shape of `segments.rs`'s async chain (`prewrite_log_async`): the fallback step's two-phase record first (so that the
//! async records written before it carry the `fallen_back` evidence), then a segment per record written — an async
//! conversion `PrewritePessimisticAsync`; an async amend `AcquirePessimistic` (at the start) then
//! `PrewritePessimisticAsync`; a two-phase record after the fallback as `pp_log`'s (`PrewritePessimistic`, then `PushMin`
//! on a pushed primary; the amend's `AcquirePessimistic` first).

use vstd::prelude::*;
use crate::protocol::TiKV::model::{Action, Read};
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, Entry, local_apply, local_cert, replay, log_inv, fully_closed, action_seg,
    lemma_action_seg, no_ev};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, lock_of, axiom_with_ts, with_ts, user_of, enc_key};
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok, TTL_BOUND};
use crate::ports::tikv::surface::couple::{mine, lock_floor, is_data_lock, couple, store_facts, untouched, view_after, apply_modify,
    prewrite_view, concerns, lock_txn, is_pess_lock, prewrite_pess_label, lock_record_pess_ok, conv_pushed, lemma_conversion_cert,
    lemma_amend_cert, acquire_label, acquire_ev, lemma_prewrite_pess_keeps_facts, lemma_push_keeps_facts, lemma_acquire_keeps_facts,
    prewrite_pess_async_label, prewrite_pess_async_ev, lock_record_pess_async_ok, lemma_conversion_async_cert, lemma_amend_async_cert,
    lemma_prewrite_pess_async_keeps_facts, no_protected_rb_from, lemma_pess_floor};
use crate::ports::tikv::surface::abort::push_label;
use crate::ports::tikv::surface::segments::{pp_premises, floor_of, extends, lemma_extends_refl, lemma_extends_trans, lemma_action_seg_extends,
    lemma_couple_lock_write, lemma_view_ok_lock_write, plain, entry_cf, entry_key, disjoint_entries, lemma_view_after_commute, is_data_mutation,
    muts_hosted, lemma_kid_distinct, fb_writes, fb_entries, async_base_view, async_view, fb_witness, async_framed, lemma_async_framed_mono,
    lemma_async_framed_step, lemma_async_framed_base, lemma_async_framed_refl, lemma_secs_for_some};
use crate::ports::tikv::surface::couple::{lemma_untouched, has_min, raised_classic};
use crate::ports::tikv::storage::txn::too_large;
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain_pess_async, sec_at};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::txn_types::OldValue;
use crate::ports::tikv::surface::compose_bridge::{store_composed, run_state, home_proj, begun, lemma_run_state, lemma_home_state,
    lemma_store_segment, lemma_ev_push, lemma_ev_acquire};
use crate::protocol::TiKV::compose::{global, ev_ok};
use crate::ports::tikv::storage::txn::{lock_batch_p, lock_batch_ap, batch_lock, pess_rec_2pc, lock_idx, long_value, lock_type_of};
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::txn_types::{Mutation, LockType, TimeStamp, Value};
use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_DEFAULT, CF_WRITE};
// [T4d-4b] the effect in the concurrent host
use crate::ports::tikv::storage::txn::commands::{Command, WriteResult};
use crate::ports::tikv::storage::txn::commands::prewrite::{Prewriter, Pessimistic, PessimisticMutation, matches_p, prewriter_cert, prewriter_gate,
    permuted, muts, fmax, guards_of};
use crate::ports::tikv::storage::txn::commands::prewrite::PrewriteKind; // the kind's spec methods
use crate::ports::tikv::surface::effects::{effect_ok, keys_carried, effect_cert, guards_fenced};
use crate::ports::tikv::surface::ready::{cmd_stable, cmd_keys, pp_futs, pp_muts, noop_facts, lemma_pp_muts, mins_frame, async_prewrite, cmd_has_txn,
    log_frame, eff_ex_at, eff_ex_start, lemma_prims_kept, lemma_txn_kept_of};
use crate::ports::tikv::surface::couple::{fresh_at, fresh_start, batch_held};
use crate::ports::tikv::surface::segments::{lemma_pp_premises_perm, locks_agree_at, lemma_async_framed_at};
use crate::ports::tikv::surface::store::store_inv;
use crate::ports::tikv::surface::onepc::onepc_prims_ok;
use crate::ports::tikv::surface::views::key_same;
use crate::ports::tikv::surface::codec::key_hash;
use crate::ports::tikv::shims::concurrency_manager::lock_min;

verus! {

broadcast use crate::ports::tikv::surface::codec::axiom_kid, crate::ports::tikv::surface::codec::axiom_kof, axiom_with_ts, crate::ports::tikv::surface::state_match::lemma_couple_format;

// ---------------------------------------------------------------------------------------------------
// The batches' layout: a pessimistic record's entries (`lock_batch_p`, `lock_batch_ap`)
// ---------------------------------------------------------------------------------------------------

/// [T4d-3b] The entries a record's batch appends to `old`: a long value at `(kb, start)`, then the lock at `kb`.
pub open spec fn batch_layout(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, value: Option<Value>) -> bool {
    let n = old.len() as int;
    let lk = lock_idx(old, value);
    &&& new.len() == lk + 1
    &&& (if long_value(value) {
            &&& new == old.push(new[n]).push(new[n + 1])
            &&& new[n] is Put && new[n]->Put_0@ == CF_DEFAULT@ && new[n]->Put_1.0@ == with_ts(kb, start_ts.0 as int)
        } else {
            new == old.push(new[n])
        })
    &&& new[lk] is Put && new[lk]->Put_0@ == CF_LOCK@ && new[lk]->Put_1.0@ == kb
}

pub proof fn lemma_p_layout(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, value: Option<Value>, txn_size: u64, txn_source: u64)
    requires lock_batch_p(old, new, kb, lock_type, primary, start_ts, value, txn_size, txn_source),
    ensures batch_layout(old, new, kb, start_ts, value),
{
}

pub proof fn lemma_ap_layout(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, value: Option<Value>, txn_size: u64, txn_source: u64, secondaries: Seq<Seq<u8>>)
    requires lock_batch_ap(old, new, kb, lock_type, primary, start_ts, value, txn_size, txn_source, secondaries),
    ensures batch_layout(old, new, kb, start_ts, value),
{
}

/// [T4d-3b] The view after a record's batch: the lock at `kb` the batch's last entry, the records as they were.
pub proof fn lemma_layout_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, value: Option<Value>)
    requires batch_layout(old, new, kb, start_ts, value),
    ensures
        view_after(v0, new).lock == view_after(v0, old).lock.insert(kb, new[new.len() - 1]->Put_2@),
        view_after(v0, new).write == view_after(v0, old).write,
{
    let n = old.len() as int;
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert(CF_DEFAULT@ != CF_WRITE@);
    assert(CF_WRITE@ != CF_LOCK@);
    if long_value(value) {
        let m1 = new[n];
        let m2 = new[n + 1];
        assert(new.drop_last() =~= old.push(m1));
        assert(old.push(m1).drop_last() =~= old);
        assert(new.last() == m2);
        assert(old.push(m1).last() == m1);
        assert(view_after(v0, new) == apply_modify(view_after(v0, old.push(m1)), m2));
        assert(view_after(v0, old.push(m1)) == apply_modify(view_after(v0, old), m1));
    } else {
        let m1 = new[n];
        assert(new.drop_last() =~= old);
        assert(new.last() == m1);
        assert(view_after(v0, new) == apply_modify(view_after(v0, old), m1));
    }
}

/// [T4d-3b] A record's entries: `old` then entries at the lock or the long value of `kb`.
pub proof fn lemma_layout_entries(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, value: Option<Value>)
    requires batch_layout(old, new, kb, start_ts, value),
    ensures
        new == old + new.skip(old.len() as int),
        forall|j: int| 0 <= j < new.skip(old.len() as int).len() ==> plain(#[trigger] new.skip(old.len() as int)[j])
            && (entry_cf(new.skip(old.len() as int)[j]) == CF_LOCK@ && entry_key(new.skip(old.len() as int)[j]) == kb
                || entry_cf(new.skip(old.len() as int)[j]) == CF_DEFAULT@ && entry_key(new.skip(old.len() as int)[j]) == with_ts(kb, start_ts.0 as int)),
{
    let n = old.len() as int;
    let e = new.skip(n);
    assert(new =~= old + e);
    assert forall|j: int| 0 <= j < e.len() implies plain(#[trigger] e[j])
        && (entry_cf(e[j]) == CF_LOCK@ && entry_key(e[j]) == kb || entry_cf(e[j]) == CF_DEFAULT@ && entry_key(e[j]) == with_ts(kb, start_ts.0 as int)) by {
        assert(e[j] == new[n + j]);
    }
}

/// [T4d-3b] A record's entries commute with a batch untouched at its key.
pub proof fn lemma_layout_commutes(v: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, value: Option<Value>)
    requires batch_layout(old, new, kb, start_ts, value), untouched(old, kb),
    ensures view_after(v, new) == view_after(v, new.skip(old.len() as int) + old),
{
    let n = old.len() as int;
    let e = new.skip(n);
    lemma_layout_entries(old, new, kb, start_ts, value);
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert(disjoint_entries(old, e)) by {
        assert forall|j: int| 0 <= j < old.len() implies plain(#[trigger] old[j]) by { assert(!concerns(old[j], kb)); }
        assert forall|j: int, j2: int| 0 <= j < old.len() && 0 <= j2 < e.len() implies
            !(entry_cf(#[trigger] old[j]) == entry_cf(#[trigger] e[j2]) && entry_key(old[j]) == entry_key(e[j2])) by {
            assert(!concerns(old[j], kb));
            if entry_cf(old[j]) == CF_LOCK@ { assert(entry_key(old[j]) != kb); }
            else { assert(user_of(entry_key(old[j])) != kb); }
        }
    }
    lemma_view_after_commute(v, old, e);
}

/// [T4d-3b] A record's entries, taken alone, are a record's batch from the empty buffer.
pub proof fn lemma_layout_alone(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, value: Option<Value>)
    requires batch_layout(old, new, kb, start_ts, value),
    ensures
        batch_layout(Seq::<Modify>::empty(), new.skip(old.len() as int), kb, start_ts, value),
        new.skip(old.len() as int).last() == new.last(),
{
    let n = old.len() as int;
    let e = new.skip(n);
    if long_value(value) {
        assert(e =~= Seq::<Modify>::empty().push(new[n]).push(new[n + 1]));
        assert(e[0] == new[n] && e[1] == new[n + 1]);
    } else {
        assert(e =~= Seq::<Modify>::empty().push(new[n]));
        assert(e[0] == new[n]);
    }
}

/// [T4d-3b] A record's entries concern its key only.
pub proof fn lemma_layout_entries_untouched(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, value: Option<Value>, other: Seq<u8>)
    requires batch_layout(old, new, kb, start_ts, value), other != kb,
    ensures untouched(new.skip(old.len() as int), other),
{
    let e = new.skip(old.len() as int);
    lemma_layout_entries(old, new, kb, start_ts, value);
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < e.len() implies !concerns(#[trigger] e[j], other) by {}
}

/// [T4d-3b] A record's batch keeps another key untouched.
pub proof fn lemma_layout_keeps_untouched(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, value: Option<Value>, other: Seq<u8>)
    requires batch_layout(old, new, kb, start_ts, value), untouched(old, other), other != kb,
    ensures untouched(new, other),
{
    let n = old.len() as int;
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < new.len() implies !concerns(#[trigger] new[j], other) by {
        if j < n { assert(new[j] == old[j]); }
    }
}

// ---------------------------------------------------------------------------------------------------
// One record of a pessimistic transaction, as segments
// ---------------------------------------------------------------------------------------------------

/// [T4d-3b] The two-phase record's segments (`pp_log`'s step): over the transaction's pessimistic lock the conversion
/// (and the push of a pushed primary), over a free key the amend.
pub open spec fn pa_rec_log(cfg: TCfg, l: Seq<Entry>, v: MvccView, kb: Seq<u8>, t: int, b: Seq<u8>) -> Seq<Entry> {
    let k = kid(kb);
    if lock_at(v, kb) is Some {
        let l1 = action_seg(cfg, l, prewrite_pess_label(k, t));
        let lk = lock_of(b).unwrap();
        if conv_pushed(cfg, lk) { action_seg(cfg, l1, push_label(t, lock_floor(lk))) } else { l1 }
    } else {
        action_seg(cfg, action_seg(cfg, l, acquire_label(k, t, t)), prewrite_pess_label(k, t))
    }
}

/// [T4d-3b] The async record's segments: over the transaction's pessimistic lock `PrewritePessimisticAsync`, over a free
/// key the amend's `AcquirePessimistic` first.
pub open spec fn pa_async_log(cfg: TCfg, l: Seq<Entry>, v: MvccView, kb: Seq<u8>, t: int, min: int, fb: bool) -> Seq<Entry> {
    let k = kid(kb);
    if lock_at(v, kb) is Some { action_seg(cfg, l, prewrite_pess_async_label(k, t, min, fb)) }
    else { action_seg(cfg, action_seg(cfg, l, acquire_label(k, t, t)), prewrite_pess_async_label(k, t, min, fb)) }
}

/// [T4d-3c] The log after a two-phase record's first segment (the conversion's `PrewritePessimistic`, the amend's
/// `AcquirePessimistic`): what the composition admits before the second.
pub open spec fn pa_rec_mid(cfg: TCfg, l: Seq<Entry>, v: MvccView, kb: Seq<u8>, t: int) -> Seq<Entry> {
    let k = kid(kb);
    if lock_at(v, kb) is Some { action_seg(cfg, l, prewrite_pess_label(k, t)) } else { action_seg(cfg, l, acquire_label(k, t, t)) }
}

/// [T4d-3c] The log after an async amend's first segment (`AcquirePessimistic`).
pub open spec fn pa_async_mid(cfg: TCfg, l: Seq<Entry>, kb: Seq<u8>, t: int) -> Seq<Entry> {
    action_seg(cfg, l, acquire_label(kid(kb), t, t))
}

/// [T4d-3c] The schedule after a record's segments: this store once per segment.
pub open spec fn pa_rec_sched(sc: Seq<int>, cfg: TCfg, v: MvccView, kb: Seq<u8>, b: Seq<u8>) -> Seq<int> {
    if lock_at(v, kb) is Some && !conv_pushed(cfg, lock_of(b).unwrap()) { sc.push(0) } else { sc.push(0).push(0) }
}
pub open spec fn pa_async_sched(sc: Seq<int>, v: MvccView, kb: Seq<u8>) -> Seq<int> {
    if lock_at(v, kb) is Some { sc.push(0) } else { sc.push(0).push(0) }
}

/// [T4d-3b] What a record's segments leave of the projection: the key locked by the transaction, its pessimistic mark
/// gone, the fields outside the key as they were but the transaction's floor.
pub open spec fn pa_rec_frame(cfg: TCfg, s: Proj, s2: Proj, k: int, t: int) -> bool {
    &&& s2.locks == s.locks.insert(k, t)
    &&& !s2.pess.dom().contains(k)
    &&& forall|k2: int| k2 != k ==> (#[trigger] s2.pess.dom().contains(k2) == s.pess.dom().contains(k2))
    &&& forall|k2: int| k2 != k ==> (#[trigger] s2.mins.dom().contains(k2) == s.mins.dom().contains(k2))
        && (s.mins.dom().contains(k2) ==> s2.mins[k2] == s.mins[k2])
    &&& s2.installed == s.installed && s2.rollback == s.rollback && s2.fence == s.fence
    &&& s2.commit_auth == s.commit_auth && s2.abort_auth == s.abort_auth && s2.decided == s.decided
    &&& s2.commits == s.commits && s2.aborted == s.aborted && s2.reads == s.reads
    &&& forall|t2: int| t2 != t ==> (#[trigger] s2.pushed.dom().contains(t2) == s.pushed.dom().contains(t2))
        && (s.pushed.dom().contains(t2) ==> s2.pushed[t2] == s.pushed[t2])
}

/// [T4d-3b] The premises a pessimistic record of key `kb` is certified under, at a running view `vj` that agrees with the
/// snapshot `v` at `kb`.
pub open spec fn pa_key_ok(cfg: TCfg, i: int, v: MvccView, vj: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, min_commit_ts: TimeStamp, fut: TimeStamp) -> bool
{
    let t = start_ts.0 as int;
    let k = kid(kb);
    &&& is_encoded(kb) && mine(cfg, i, k) && tx_known(cfg, t) && cfg.c[t].keys.contains(k) && cfg.c[t].lockable.contains(k)
    &&& cfg.pessimistic.contains(t)
    &&& m.spec_key().0@ == kb
    &&& (is_data_mutation(m) <==> cfg.c[t].data_keys.contains(k)) // the data keys are the writes (`muts_hosted`)
    &&& kid(enc_key(primary)) == cfg.c[t].primary
    &&& floor_of(start_ts, min_commit_ts) == cfg.c[t].initial_floor
    &&& start_ts.0 > 0 && ttl < TTL_BOUND && fut.0 >= start_ts.0
    &&& lock_at(vj, kb) == lock_at(v, kb)
    &&& forall|c: int| #[trigger] has_version(vj, kb, c) == has_version(v, kb, c)
    &&& forall|c: int| #[trigger] write_at(vj, kb, c) == write_at(v, kb, c)
}

/// [T4d-3b] Step met the transaction's own prewrite lock (a duplicate: nothing written).
pub open spec fn pa_dup(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp) -> bool {
    lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts && lock_at(v, kb).unwrap().lock_type != LockType::Pessimistic
}

/// [T4d-3b] A two-phase record of `kb` (`pess_rec_2pc`, the batch `old` -> `new`) at the running log `l` and view `vj`:
/// the conversion's or the amend's segments certified (`lemma_conversion_cert`, `lemma_amend_cert`), the log coupled to
/// the view with the record.
#[verifier::rlimit(100)]
pub proof fn lemma_pa_rec(cfg: TCfg, i: int, l: Seq<Entry>, v: MvccView, vj: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, old: Seq<Modify>, new: Seq<Modify>)
    requires
        log_inv(cfg, i, l), fully_closed(l), view_ok(vj), couple(cfg, i, vj, replay(l)), store_facts(cfg, i, replay(l)),
        pa_key_ok(cfg, i, v, vj, kb, m, start_ts, primary, ttl, min_commit_ts, fut),
        !pa_dup(v, kb, start_ts),
        pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new),
    ensures ({
        let t = start_ts.0 as int;
        let b = new[new.len() - 1]->Put_2@;
        let l2 = pa_rec_log(cfg, l, v, kb, t, b);
        &&& log_inv(cfg, i, l2) && fully_closed(l2) && extends(l, l2)
        &&& couple(cfg, i, prewrite_view(vj, kb, b), replay(l2)) && view_ok(prewrite_view(vj, kb, b))
        &&& store_facts(cfg, i, replay(l2))
        &&& pa_rec_frame(cfg, replay(l), replay(l2), kid(kb), t)
        &&& !replay(l2).mins.dom().contains(kid(kb)) && replay(l2).mins == replay(l).mins
        &&& batch_layout(old, new, kb, start_ts, m.spec_value())
        &&& log_inv(cfg, i, pa_rec_mid(cfg, l, v, kb, t)) && fully_closed(pa_rec_mid(cfg, l, v, kb, t)) // [T4d-3c]
    }),
{
    let t = start_ts.0 as int;
    let k = kid(kb);
    let s = replay(l);
    let lt = lock_type_of(m).unwrap();
    assert(lock_batch_p(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source));
    lemma_p_layout(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source);
    let b = new[new.len() - 1]->Put_2@;
    assert(new[new.len() - 1] == new.last());
    let lk = lock_of(b).unwrap();
    assert(lk == batch_lock(old, new, m.spec_value()));
    assert(lk.ts == start_ts && lk.primary@ == primary && lk.lock_type == lt);
    assert(is_data_lock(lk) <==> cfg.c[t].data_keys.contains(k));
    crate::ports::tikv::surface::codec::axiom_enc_dec(primary);
    if k == cfg.c[t].primary {
        crate::ports::tikv::surface::codec::axiom_kid(kb);
        crate::ports::tikv::surface::codec::axiom_kid(enc_key(primary));
        assert(kb == enc_key(primary));
    }
    assert(kof(k) == kb);
    assert(!s.mins.dom().contains(k)) by {
        if s.mins.dom().contains(k) { assert(lock_at(vj, kof(k)) is Some); }
    }
    assert(lock_record_pess_ok(lk));
    if lock_at(v, kb) is Some {
        // the conversion of the transaction's own pessimistic lock
        let l0 = lock_at(v, kb).unwrap();
        assert(l0.ts == start_ts && l0.lock_type == LockType::Pessimistic);
        assert(lock_at(vj, kb) == Some(l0));
        lemma_pess_floor(cfg, i, vj, s, kb); // [T4c-H3l] the lock's floor, the Couple's
        assert(lock_floor(lk) >= cfg.c[t].initial_floor);
        assert(k != cfg.c[t].primary ==> lock_floor(lk) == cfg.c[t].initial_floor);
        lemma_conversion_cert(cfg, i, vj, s, kb, lk, b);
        let label1 = prewrite_pess_label(k, t);
        let s1 = local_apply(cfg, s, no_ev(), Action::PrewritePessimistic { txn: t, key: k });
        lemma_action_seg(cfg, i, l, label1);
        let l1 = action_seg(cfg, l, label1);
        assert(replay(l1) == s1);
        lemma_prewrite_pess_keeps_facts(cfg, i, s, k, t);
        lemma_action_seg_extends(cfg, l, label1);
        assert(s.locks.insert(k, t) =~= s.locks);
        if conv_pushed(cfg, lk) {
            let label2 = push_label(t, lock_floor(lk));
            let s2 = local_apply(cfg, s1, label2.ev, Action::PushMin { txn: t, lower: lock_floor(lk) });
            lemma_action_seg(cfg, i, l1, label2);
            let l2 = action_seg(cfg, l1, label2);
            assert(pa_rec_log(cfg, l, v, kb, t, b) == l2);
            assert(replay(l2) == s2);
            lemma_push_keeps_facts(cfg, i, s1, label2.ev, t, lock_floor(lk));
            lemma_action_seg_extends(cfg, l1, label2);
            lemma_extends_trans(l, l1, l2);
            assert(pa_rec_frame(cfg, s, s2, k, t));
            assert(s2.mins == s.mins);
        } else {
            assert(pa_rec_log(cfg, l, v, kb, t, b) == l1);
            assert(pa_rec_frame(cfg, s, s1, k, t));
            assert(s1.mins == s.mins);
        }
    } else {
        // the amend over a free key: every version below the start
        assert(lock_at(vj, kb) is None);
        assert forall|c: int| #[trigger] has_version(vj, kb, c) implies c < lk.ts.0 by { assert(has_version(v, kb, c)); }
        assert(lock_floor(lk) == cfg.c[t].initial_floor);
        lemma_amend_cert(cfg, i, vj, s, kb, lk, b);
        let label1 = acquire_label(k, t, t);
        let s1 = local_apply(cfg, s, acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: t });
        lemma_action_seg(cfg, i, l, label1);
        let l1 = action_seg(cfg, l, label1);
        assert(replay(l1) == s1);
        lemma_acquire_keeps_facts(cfg, i, s, k, t, t);
        lemma_action_seg_extends(cfg, l, label1);
        let label2 = prewrite_pess_label(k, t);
        let s2 = local_apply(cfg, s1, no_ev(), Action::PrewritePessimistic { txn: t, key: k });
        lemma_action_seg(cfg, i, l1, label2);
        let l2 = action_seg(cfg, l1, label2);
        assert(pa_rec_log(cfg, l, v, kb, t, b) == l2);
        assert(replay(l2) == s2);
        lemma_prewrite_pess_keeps_facts(cfg, i, s1, k, t);
        lemma_action_seg_extends(cfg, l1, label2);
        lemma_extends_trans(l, l1, l2);
        assert(!s.pess.dom().contains(k));
        assert(pa_rec_frame(cfg, s, s2, k, t));
        assert(s2.mins == s.mins);
    }
}

/// [T4d-3b] An async record of `kb` (`prewrite_step_pess`'s async branch, the batch `old` -> `new`, minimum `min`) at the
/// running log `l` and view `vj`: the conversion's or the amend's segments certified (`lemma_conversion_async_cert`,
/// `lemma_amend_async_cert`) with the step's minimum above the lock's `for_update_ts` ([fix T-4]; was P-3), the
/// manager's facts (no protected rollback at or above `min`; the reads at a data key below it unless fallen back).
#[verifier::rlimit(100)]
pub proof fn lemma_pa_async_rec(cfg: TCfg, i: int, l: Seq<Entry>, v: MvccView, vj: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sec: Seq<Seq<u8>>,
    old: Seq<Modify>, new: Seq<Modify>, r: crate::ports::tikv::storage::mvcc::Result<(TimeStamp, crate::ports::tikv::txn_types::OldValue)>, fb: bool)
    requires
        log_inv(cfg, i, l), fully_closed(l), view_ok(vj), couple(cfg, i, vj, replay(l)), store_facts(cfg, i, replay(l)),
        pa_key_ok(cfg, i, v, vj, kb, m, start_ts, primary, ttl, min_commit_ts, fut),
        !pa_dup(v, kb, start_ts), r is Ok,
        crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts,
            txn_source, fut, Some(sec), old, new, r),
        no_protected_rb_from(v, kb, r.unwrap().0.0 as int),
        cfg.c[start_ts.0 as int].data_keys.contains(kid(kb)) ==>
            (forall|rd: Read| #[trigger] replay(l).reads.contains(rd) && rd.key == kid(kb) ==> r.unwrap().0.0 as int > rd.ts) || fb,
        fb ==> pa_fb_held(cfg, replay(l), start_ts.0 as int), // [DS-W4] the fallback's witness, the store's own
    ensures ({
        let t = start_ts.0 as int;
        let min = r.unwrap().0.0 as int;
        let b = new[new.len() - 1]->Put_2@;
        let l2 = pa_async_log(cfg, l, v, kb, t, min, fb);
        &&& log_inv(cfg, i, l2) && fully_closed(l2) && extends(l, l2)
        &&& couple(cfg, i, prewrite_view(vj, kb, b), replay(l2)) && view_ok(prewrite_view(vj, kb, b))
        &&& store_facts(cfg, i, replay(l2))
        &&& pa_rec_frame(cfg, replay(l), replay(l2), kid(kb), t)
        &&& replay(l2).mins == replay(l).mins.insert(kid(kb), min)
        &&& batch_layout(old, new, kb, start_ts, m.spec_value())
        &&& min > t
        // [T4d-3c] the amend's first segment certified, and what it leaves of the projection
        &&& lock_at(v, kb) is None ==> log_inv(cfg, i, pa_async_mid(cfg, l, kb, t)) && fully_closed(pa_async_mid(cfg, l, kb, t))
            && replay(pa_async_mid(cfg, l, kb, t)) == local_apply(cfg, replay(l), acquire_ev(), Action::AcquirePessimistic { txn: t, key: kid(kb), fut: t })
    }),
{
    let t = start_ts.0 as int;
    let k = kid(kb);
    let s = replay(l);
    let lt = lock_type_of(m).unwrap();
    let min = r.unwrap().0.0 as int;
    assert(lock_batch_ap(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source, sec));
    lemma_ap_layout(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source, sec);
    let b = new[new.len() - 1]->Put_2@;
    assert(new[new.len() - 1] == new.last());
    let lk = lock_of(b).unwrap();
    assert(lk == batch_lock(old, new, m.spec_value()));
    assert(lk.ts == start_ts && lk.primary@ == primary && lk.lock_type == lt);
    assert(lk.min_commit_ts == r.unwrap().0);
    assert(lock_floor(lk) == min);
    assert(is_data_lock(lk) <==> cfg.c[t].data_keys.contains(k));
    crate::ports::tikv::surface::codec::axiom_enc_dec(primary);
    if k == cfg.c[t].primary {
        crate::ports::tikv::surface::codec::axiom_kid(kb);
        crate::ports::tikv::surface::codec::axiom_kid(enc_key(primary));
        assert(kb == enc_key(primary));
    }
    assert(kof(k) == kb);
    assert(lock_floor(lk) >= cfg.c[t].initial_floor);
    assert(no_protected_rb_from(vj, kb, lk.min_commit_ts.0 as int)) by {
        assert forall|c: int| #[trigger] has_version(vj, kb, c) && c >= lk.min_commit_ts.0 implies
            !(write_at(vj, kb, c).unwrap().write_type == crate::ports::tikv::txn_types::WriteType::Rollback
                && crate::ports::tikv::txn_types::protected_write(write_at(vj, kb, c).unwrap())) by {
            assert(has_version(v, kb, c));
        }
    }
    if lock_at(v, kb) is Some {
        // the async conversion of the transaction's own pessimistic lock: the minimum above the lock's `for_update_ts`
        let l0 = lock_at(v, kb).unwrap();
        assert(l0.ts == start_ts && l0.lock_type == LockType::Pessimistic);
        assert(lock_at(vj, kb) == Some(l0));
        assert(lock_record_pess_async_ok(lk));
        assert(lock_floor(lk) > l0.for_update_ts.0);
        lemma_conversion_async_cert(cfg, i, vj, s, kb, lk, b, fb);
        let label = prewrite_pess_async_label(k, t, min, fb);
        let s1 = local_apply(cfg, s, prewrite_pess_async_ev(fb), Action::PrewritePessimisticAsync { txn: t, key: k, min });
        if fb { // [DS-W4]
            let kw = choose|kw: int| #[trigger] cfg.c[t].keys.contains(kw) && pa_fb_witness(s, kw, t);
            assert(s.locks.dom().contains(kw) && s.locks[kw] == t && !s.mins.dom().contains(kw) && !s.pess.dom().contains(kw));
        }
        lemma_action_seg(cfg, i, l, label);
        let l1 = action_seg(cfg, l, label);
        assert(pa_async_log(cfg, l, v, kb, t, min, fb) == l1);
        assert(replay(l1) == s1);
        lemma_prewrite_pess_async_keeps_facts(cfg, i, s, k, t, min, fb);
        lemma_action_seg_extends(cfg, l, label);
        assert(s.locks.insert(k, t) =~= s.locks);
        assert(pa_rec_frame(cfg, s, s1, k, t));
        assert(s1.mins == s.mins.insert(k, min));
    } else {
        // the async amend over a free key: every version below the start
        assert(lock_at(vj, kb) is None);
        assert forall|c: int| #[trigger] has_version(vj, kb, c) implies c < lk.ts.0 by { assert(has_version(v, kb, c)); }
        assert(lock_record_pess_async_ok(lk));
        lemma_amend_async_cert(cfg, i, vj, s, kb, lk, b, fb);
        let label1 = acquire_label(k, t, t);
        let s1 = local_apply(cfg, s, acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: t });
        lemma_action_seg(cfg, i, l, label1);
        let l1 = action_seg(cfg, l, label1);
        assert(replay(l1) == s1);
        lemma_acquire_keeps_facts(cfg, i, s, k, t, t);
        lemma_action_seg_extends(cfg, l, label1);
        let label2 = prewrite_pess_async_label(k, t, min, fb);
        let s2 = local_apply(cfg, s1, prewrite_pess_async_ev(fb), Action::PrewritePessimisticAsync { txn: t, key: k, min });
        if fb { // [DS-W4] the witness is another key: this one was free
            let kw = choose|kw: int| #[trigger] cfg.c[t].keys.contains(kw) && pa_fb_witness(s, kw, t);
            assert(kw != k);
            assert(s1.locks.dom().contains(kw) && s1.locks[kw] == t && !s1.mins.dom().contains(kw) && !s1.pess.dom().contains(kw));
        }
        lemma_action_seg(cfg, i, l1, label2);
        let l2 = action_seg(cfg, l1, label2);
        assert(pa_async_log(cfg, l, v, kb, t, min, fb) == l2);
        assert(replay(l2) == s2);
        assert(s1.locks.dom().contains(k));
        lemma_prewrite_pess_async_keeps_facts(cfg, i, s1, k, t, min, fb);
        lemma_action_seg_extends(cfg, l1, label2);
        lemma_extends_trans(l, l1, l2);
        assert(!s.pess.dom().contains(k));
        assert(pa_rec_frame(cfg, s, s2, k, t));
        assert(s2.mins == s.mins.insert(k, min));
    }
}

// ---------------------------------------------------------------------------------------------------
// The chain's log
// ---------------------------------------------------------------------------------------------------

/// [T4d-3b] The record step `j` wrote (the batch's last entry).
pub open spec fn pa_bytes(states: Seq<Seq<Modify>>, j: int) -> Seq<u8> { states[j + 1][states[j + 1].len() - 1]->Put_2@ }

/// [T4d-3b] Step `j` wrote an async record: it went through, no duplicate, with the secondaries.
pub open spec fn pa_writes(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, sk: Option<Vec<Vec<u8>>>, fb: int,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> bool
{
    outs[j] is Ok && !pa_dup(v, ms[j].spec_key().0@, start_ts) && sec_at(sk, primary, ms, fb, j) is Some
}

/// [T4d-3b] Step `j` wrote a two-phase record: it went through after the fallback.
pub open spec fn pa_classic_writes(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, sk: Option<Vec<Vec<u8>>>, fb: int,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> bool
{
    outs[j] is Ok && !pa_dup(v, ms[j].spec_key().0@, start_ts) && sec_at(sk, primary, ms, fb, j) is None
}

/// [T4d-3b] The fallback's witness in the projection (`fallen_back`): the key locked by the transaction without a minimum
/// and without the pessimistic mark.
pub open spec fn pa_fb_witness(s: Proj, k: int, t: int) -> bool { fb_witness(s, k, t) && !s.pess.dom().contains(k) }

/// [DS-W4] The witness as the store checks it on its own state (`msg_spec::handle_local`): some key of the transaction
/// it holds with neither a minimum nor the pessimistic mark.
pub open spec fn pa_fb_held(cfg: TCfg, s: Proj, t: int) -> bool {
    exists|kw: int| #[trigger] cfg.c[t].keys.contains(kw) && pa_fb_witness(s, kw, t)
}

/// [T4d-3b] The log before the chain's steps: the fallback step's two-phase record, if it wrote one.
pub open spec fn pa_log_base(cfg: TCfg, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> Seq<Entry>
{
    if fb_writes(ms, fb, states, outs) { pa_rec_log(cfg, log, v, ms[fb].spec_key().0@, start_ts.0 as int, pa_bytes(states, fb)) } else { log }
}

/// [T4d-3b] The log after the first `j` steps: the base, then the segments of each record written (the fallback step's
/// at the base).
pub open spec fn pa_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { pa_log_base(cfg, log, v, ms, start_ts, fb, states, outs) } else {
        let l = pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        let t = start_ts.0 as int;
        if j - 1 == fb { l }
        else if pa_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            pa_async_log(cfg, l, v, kb, t, outs[j - 1].unwrap().0.0 as int, fb < ms.len())
        } else if pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            pa_rec_log(cfg, l, v, kb, t, pa_bytes(states, j - 1))
        } else { l }
    }
}

/// [T4d-3c] The schedule after the chain's first `j` steps (`pa_log`'s segments, this store each).
pub open spec fn pa_sched(sched: Seq<int>, cfg: TCfg, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 {
        if fb_writes(ms, fb, states, outs) { pa_rec_sched(sched, cfg, v, ms[fb].spec_key().0@, pa_bytes(states, fb)) } else { sched }
    } else {
        let sc = pa_sched(sched, cfg, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        if j - 1 == fb { sc }
        else if pa_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) { pa_async_sched(sc, v, kb) }
        else if pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) { pa_rec_sched(sc, cfg, v, kb, pa_bytes(states, j - 1)) }
        else { sc }
    }
}

/// [T4d-3c] The mid logs the composition needs: of step `j - 1`'s record (an async amend, or a two-phase record), and of
/// the base's.
pub open spec fn pa_mids(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> bool
{
    let t = start_ts.0 as int;
    &&& j == 0 && fb_writes(ms, fb, states, outs) ==>
        log_inv(cfg, i, pa_rec_mid(cfg, log, v, ms[fb].spec_key().0@, t)) && fully_closed(pa_rec_mid(cfg, log, v, ms[fb].spec_key().0@, t))
    &&& j >= 1 && j - 1 != fb && pa_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) && lock_at(v, ms[j - 1].spec_key().0@) is None ==> {
        let l = pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        &&& log_inv(cfg, i, pa_async_mid(cfg, l, kb, t)) && fully_closed(pa_async_mid(cfg, l, kb, t))
        &&& replay(pa_async_mid(cfg, l, kb, t)) == local_apply(cfg, replay(l), acquire_ev(), Action::AcquirePessimistic { txn: t, key: kid(kb), fut: t })
    }
    &&& j >= 1 && j - 1 != fb && pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) ==> {
        let l = pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        log_inv(cfg, i, pa_rec_mid(cfg, l, v, kb, t)) && fully_closed(pa_rec_mid(cfg, l, v, kb, t))
    }
}

/// [T4d-3b] The chain's premises: the run's state, the chain, the request's contract (`pp_premises`), the fallback step's
/// record, the client contract P-3 (findings.md T-4), and the manager's facts (the protected rollbacks below each async
/// minimum; without a fallback, the reads too).
pub open spec fn pa_pre(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    let t = start_ts.0 as int;
    &&& log_inv(cfg, i, log) && fully_closed(log)
    &&& view_ok(v) && couple(cfg, i, v, replay(log)) && store_facts(cfg, i, replay(log))
    &&& prewrite_chain_pess_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs)
    &&& sk is Some
    &&& pp_premises(cfg, i, ms, start_ts, primary, ttl, min_commit_ts, fut)
    &&& !cfg.one_pc.contains(t) // an async request's transaction is not a one-phase one (the client contract)
    &&& fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len()
    &&& forall|j2: int| 0 <= j2 < ms.len() && #[trigger] pa_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
        no_protected_rb_from(v, ms[j2].spec_key().0@, outs[j2].unwrap().0.0 as int)
    &&& fb >= ms.len() ==> forall|j2: int, r: Read| 0 <= j2 < ms.len() && pa_writes(v, ms, start_ts, primary, sk, fb, outs, j2)
        && cfg.c[t].data_keys.contains(kid(ms[j2].spec_key().0@))
        && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] ms[j2]).spec_key().0@) ==> outs[j2].unwrap().0.0 as int > r.ts
}

/// [T4d-3b] What the chain's log after `j` steps satisfies.
pub open spec fn pa_chain_inv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> bool
{
    let l2 = pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j);
    let t = start_ts.0 as int;
    &&& log_inv(cfg, i, l2) && fully_closed(l2) && extends(log, l2)
    &&& couple(cfg, i, async_view(v, ms, fb, states, j), replay(l2))
    &&& view_ok(async_view(v, ms, fb, states, j))
    &&& store_facts(cfg, i, replay(l2))
    &&& forall|j2: int| j <= j2 < ms.len() ==> untouched(states[j], (#[trigger] ms[j2]).spec_key().0@)
    &&& replay(l2).installed == replay(log).installed && replay(l2).rollback == replay(log).rollback && replay(l2).fence == replay(log).fence
    &&& replay(l2).commit_auth == replay(log).commit_auth && replay(l2).abort_auth == replay(log).abort_auth
    &&& replay(l2).decided == replay(log).decided
    &&& replay(l2).commits == replay(log).commits && replay(l2).aborted == replay(log).aborted && replay(l2).reads == replay(log).reads
    &&& forall|t2: int| t2 != t ==> (#[trigger] replay(l2).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2))
        && (replay(log).pushed.dom().contains(t2) ==> replay(l2).pushed[t2] == replay(log).pushed[t2])
    &&& async_framed(log, l2, ms, fb, j)
    &&& forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] pa_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
        replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
        && replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int
    &&& forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
        replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
        && !replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@))
    &&& fb < ms.len() ==> pa_fb_witness(replay(l2), kid(ms[fb].spec_key().0@), t)
}

/// [T4d-4] An async record written at step `j` (`pa_writes`): the batch's last entry is the lock the key guard published
/// (`guards_of` reads `async_wrote`), with the step's minimum, the async flag and the mutation's kind; a lock met at the key
/// is the transaction's own.
pub proof fn lemma_pa_written_lock(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        prewrite_chain_pess_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        0 <= j < ms.len(), pa_writes(v, ms, start_ts, primary, sk, fb, outs, j),
    ensures
        crate::ports::tikv::storage::txn::commands::prewrite::async_wrote(states, outs, j),
        lock_of(states[j + 1].last()->Put_2@) is Some,
        lock_of(states[j + 1].last()->Put_2@).unwrap().min_commit_ts == outs[j].unwrap().0,
        lock_of(states[j + 1].last()->Put_2@).unwrap().use_async_commit,
        lock_of(states[j + 1].last()->Put_2@).unwrap().lock_type == lock_type_of(ms[j]).unwrap(),
        lock_at(v, ms[j].spec_key().0@) is Some ==> lock_at(v, ms[j].spec_key().0@).unwrap().ts == start_ts,
{
    let kb = ms[j].spec_key().0@;
    let m = ms[j];
    let sec = sec_at(sk, primary, ms, fb, j);
    let old = states[j];
    let new = states[j + 1];
    assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut,
        sec, old, new, outs[j]));
    assert(sec is Some);
    let lt = lock_type_of(m).unwrap();
    assert(lock_batch_ap(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source, sec.unwrap()));
    lemma_ap_layout(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source, sec.unwrap());
    let lk = lock_idx(old, m.spec_value());
    assert(new.len() == lk + 1);
    assert(new.last() == new[lk]);
    assert(lock_of(new.last()->Put_2@).unwrap() == batch_lock(old, new, m.spec_value()));
    assert(outs[j].unwrap().0.0 > start_ts.0);
}

/// [T4d-3b] The per-key premises of step `j` from the request's (`pp_premises`), at a view agreeing with the snapshot at
/// the key.
pub proof fn lemma_pa_key_ok(cfg: TCfg, i: int, v: MvccView, vj: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, min_commit_ts: TimeStamp, fut: TimeStamp, j: int)
    requires
        pp_premises(cfg, i, ms, start_ts, primary, ttl, min_commit_ts, fut), 0 <= j < ms.len(),
        lock_at(vj, ms[j].spec_key().0@) == lock_at(v, ms[j].spec_key().0@),
        forall|c: int| #[trigger] has_version(vj, ms[j].spec_key().0@, c) == has_version(v, ms[j].spec_key().0@, c),
        forall|c: int| #[trigger] write_at(vj, ms[j].spec_key().0@, c) == write_at(v, ms[j].spec_key().0@, c),
    ensures pa_key_ok(cfg, i, v, vj, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, min_commit_ts, fut),
{
    let kb = ms[j].spec_key().0@;
    let t = start_ts.0 as int;
    assert(muts_hosted(cfg, i, ms, t));
    assert(is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb)));
    assert(is_data_mutation(ms[j]) <==> cfg.c[t].data_keys.contains(kid(kb)));
    assert(cfg.c[t].lockable.contains(kid(kb)));
}

/// [T4d-3b] The fallback step's entries concern its key only.
pub proof fn lemma_pa_fb_entries_untouched(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, other: Seq<u8>)
    requires
        prewrite_chain_pess_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        sk is Some,
        fb < ms.len() ==> other != ms[fb].spec_key().0@,
        fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len(),
    ensures
        untouched(fb_entries(ms, fb, states), other),
        fb < ms.len() && !too_large(outs[fb]) ==> states[fb + 1] == states[fb],
        fb < ms.len() && too_large(outs[fb]) ==> batch_layout(states[fb], states[fb + 1], ms[fb].spec_key().0@, start_ts, ms[fb].spec_value()),
{
    if fb < ms.len() {
        let m = ms[fb];
        let kb = m.spec_key().0@;
        let old = states[fb];
        let new = states[fb + 1];
        let r = outs[fb];
        let secf = sec_at(sk, primary, ms, fb, fb);
        lemma_secs_for_some(sk, primary, ms[fb]);
        assert(secf is Some);
        assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            fut, secf, old, new, r));
        if too_large(r) {
            assert(pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new));
            lemma_p_layout(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, m.spec_value(), txn_size, txn_source);
            lemma_layout_entries_untouched(old, new, kb, start_ts, m.spec_value(), other);
        } else {
            assert(r is Ok && r.unwrap().0.0 == 0);
            assert(new == old);
            assert(new.skip(old.len() as int) =~= Seq::<Modify>::empty());
        }
    } else {
        assert(fb_entries(ms, fb, states) =~= Seq::<Modify>::empty());
    }
}

// ---------------------------------------------------------------------------------------------------
// The chain folded step by step
// ---------------------------------------------------------------------------------------------------

/// [T4d-3b] The async chain folded into the log (`lemma_prewrite_segments_async`'s shape): the base (the fallback step's
/// two-phase record, certified at the snapshot), then per step an async record, a two-phase record after the fallback,
/// nothing, or the crossing of the fallback step.
pub proof fn lemma_pa_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        pa_pre(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        0 <= j <= ms.len(),
    ensures pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j), pa_mids(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
    decreases j,
{
    if j == 0 {
        lemma_pa_base(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs);
    } else {
        lemma_pa_segments(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, j - 1);
        if j - 1 == fb {
            lemma_pa_step_cross(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, j);
        } else if pa_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            lemma_pa_step_async(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, j);
        } else if pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            lemma_pa_step_classic(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, j);
        } else {
            lemma_pa_step_none(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, j);
        }
    }
}

/// [T4d-3b] A step that wrote an async record (before the fallback, if any).
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
proof fn lemma_pa_step_async(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        pa_pre(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        1 <= j <= ms.len(), j - 1 != fb,
        pa_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1),
        pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1),
    ensures pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j), pa_mids(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
{
    let t = start_ts.0 as int;
    let s0 = replay(log);
    let fbe = fb_entries(ms, fb, states);
    let l = pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
    let s = replay(l);
    let old = states[j - 1];
    let new = states[j];
    let m = ms[j - 1];
    let kb = m.spec_key().0@;
    let k = kid(kb);
    let r = outs[j - 1];
    let sec = sec_at(sk, primary, ms, fb, j - 1);
    let base = async_base_view(v, ms, fb, states, j - 1);
    let vj = async_view(v, ms, fb, states, j - 1);
    let fbf = fb < ms.len();
    assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut,
        sec, old, new, r));
    assert(muts_hosted(cfg, i, ms, t));
    assert(untouched(old, kb));
    assert(j - 1 < fb) by { if j - 1 > fb { assert(sec is None); } }
    assert(base == view_after(v, fbe));
    assert(async_base_view(v, ms, fb, states, j) == base);
    if fb < ms.len() { assert(ms[fb].spec_key().0@ != kb); }
    lemma_pa_fb_entries_untouched(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, kb);
    lemma_untouched(v, fbe, kb);
    lemma_untouched(base, old, kb);
    lemma_pa_key_ok(cfg, i, v, vj, ms, start_ts, primary, ttl, min_commit_ts, fut, j - 1);
    // the reads, through the manager; or the waiver
    assert(cfg.c[t].data_keys.contains(k) ==> (forall|rd: Read| #[trigger] s.reads.contains(rd) && rd.key == k ==> r.unwrap().0.0 as int > rd.ts) || fbf) by {
        if cfg.c[t].data_keys.contains(k) && !fbf {
            assert forall|rd: Read| #[trigger] s.reads.contains(rd) && rd.key == k implies r.unwrap().0.0 as int > rd.ts by {
                assert(s0.reads.contains(rd));
            }
        }
    }
    assert(sec == Some(sec.unwrap()));
    if fbf { // [DS-W4] the fallback step's classic lock, a key of the transaction
        assert(cfg.c[t].keys.contains(kid(ms[fb].spec_key().0@)) && pa_fb_witness(s, kid(ms[fb].spec_key().0@), t));
    }
    lemma_pa_async_rec(cfg, i, l, v, vj, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sec.unwrap(), old, new, r, fbf);
    let min = r.unwrap().0.0 as int;
    let b = new[new.len() - 1]->Put_2@;
    let l2 = pa_async_log(cfg, l, v, kb, t, min, fbf);
    assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == l2);
    let s2 = replay(l2);
    // the view after the step
    lemma_layout_view(base, old, new, kb, start_ts, m.spec_value());
    let pv = prewrite_view(vj, kb, b);
    assert(view_after(base, new).lock == pv.lock);
    assert(view_after(base, new).write == pv.write);
    assert(async_view(v, ms, fb, states, j) == view_after(base, new));
    lemma_couple_lock_write(cfg, i, pv, view_after(base, new), s2);
    lemma_view_ok_lock_write(pv, view_after(base, new));
    lemma_extends_trans(log, l, l2);
    lemma_async_framed_step(log, l, l2, ms, fb, j, t, Some(min));
    // the earlier steps' keys and the fallback's: other keys than `kb`
    assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] pa_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
        s2.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s2.locks[kid(ms[j2].spec_key().0@)] == t
        && s2.mins.dom().contains(kid(ms[j2].spec_key().0@)) && s2.mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int by {
        if j2 < j - 1 { assert(ms[j2].spec_key().0@ != kb); lemma_kid_distinct(ms[j2].spec_key().0@, kb); }
    }
    assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
        s2.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s2.locks[kid(ms[j2].spec_key().0@)] == t
        && !s2.mins.dom().contains(kid(ms[j2].spec_key().0@)) by {
        if j2 < j - 1 { assert(ms[j2].spec_key().0@ != kb); lemma_kid_distinct(ms[j2].spec_key().0@, kb); }
    }
    if fb < ms.len() {
        assert(ms[fb].spec_key().0@ != kb); lemma_kid_distinct(ms[fb].spec_key().0@, kb);
        assert(pa_fb_witness(s2, kid(ms[fb].spec_key().0@), t));
    }
    assert forall|j2: int| j <= j2 < ms.len() implies untouched(new, (#[trigger] ms[j2]).spec_key().0@) by {
        assert(ms[j2].spec_key().0@ != kb);
        lemma_layout_keeps_untouched(old, new, kb, start_ts, m.spec_value(), ms[j2].spec_key().0@);
    }
    assert forall|t2: int| t2 != t implies (#[trigger] s2.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s2.pushed[t2] == s0.pushed[t2]) by {
        assert(s.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2));
    }
    lemma_pa_chain_inv_intro(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j, l2, t);
}

/// `pa_chain_inv` from its clauses, in a context of its own: with every clause proved, the conjunction still failed in
/// `lemma_pa_step_async`'s context once the tla-rs merge reordered the crate's axioms (2026-12-12).
proof fn lemma_pa_chain_inv_intro(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int, l2: Seq<Entry>, t: int)
    requires
        l2 == pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
        t == start_ts.0 as int,
        log_inv(cfg, i, l2) && fully_closed(l2) && extends(log, l2),
        couple(cfg, i, async_view(v, ms, fb, states, j), replay(l2)),
        view_ok(async_view(v, ms, fb, states, j)),
        store_facts(cfg, i, replay(l2)),
        forall|j2: int| j <= j2 < ms.len() ==> untouched(states[j], (#[trigger] ms[j2]).spec_key().0@),
        replay(l2).installed == replay(log).installed && replay(l2).rollback == replay(log).rollback && replay(l2).fence == replay(log).fence,
        replay(l2).commit_auth == replay(log).commit_auth && replay(l2).abort_auth == replay(log).abort_auth,
        replay(l2).decided == replay(log).decided,
        replay(l2).commits == replay(log).commits && replay(l2).aborted == replay(log).aborted && replay(l2).reads == replay(log).reads,
        forall|t2: int| t2 != t ==> (#[trigger] replay(l2).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2))
            && (replay(log).pushed.dom().contains(t2) ==> replay(l2).pushed[t2] == replay(log).pushed[t2]),
        async_framed(log, l2, ms, fb, j),
        forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] pa_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
            replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
            && replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int,
        forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) ==>
            replay(l2).locks.dom().contains(kid(ms[j2].spec_key().0@)) && replay(l2).locks[kid(ms[j2].spec_key().0@)] == t
            && !replay(l2).mins.dom().contains(kid(ms[j2].spec_key().0@)),
        fb < ms.len() ==> pa_fb_witness(replay(l2), kid(ms[fb].spec_key().0@), t),
    ensures pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
{
}

/// [T4d-3b] A step that wrote a two-phase record (after the fallback).
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
proof fn lemma_pa_step_classic(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        pa_pre(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        1 <= j <= ms.len(), j - 1 != fb,
        pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1),
        pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1),
    ensures pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j), pa_mids(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
{
    let t = start_ts.0 as int;
    let s0 = replay(log);
    let fbe = fb_entries(ms, fb, states);
    let l = pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
    let s = replay(l);
    let old = states[j - 1];
    let new = states[j];
    let m = ms[j - 1];
    let kb = m.spec_key().0@;
    let k = kid(kb);
    let r = outs[j - 1];
    let sec = sec_at(sk, primary, ms, fb, j - 1);
    let base = async_base_view(v, ms, fb, states, j - 1);
    let vj = async_view(v, ms, fb, states, j - 1);
    let fbf = fb < ms.len();
    assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut,
        sec, old, new, r));
    assert(muts_hosted(cfg, i, ms, t));
    assert(untouched(old, kb));
    assert(j - 1 > fb) by { if j - 1 < fb { lemma_secs_for_some(sk, primary, ms[j - 1]); } }
    assert(base == v);
    assert(async_base_view(v, ms, fb, states, j) == v);
    lemma_untouched(v, old, kb);
    lemma_pa_key_ok(cfg, i, v, vj, ms, start_ts, primary, ttl, min_commit_ts, fut, j - 1);
    assert(pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new));
    lemma_pa_rec(cfg, i, l, v, vj, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new);
    let b = new[new.len() - 1]->Put_2@;
    assert(b == pa_bytes(states, j - 1));
    let l2 = pa_rec_log(cfg, l, v, kb, t, b);
    assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == l2);
    let s2 = replay(l2);
    lemma_layout_view(v, old, new, kb, start_ts, m.spec_value());
    let pv = prewrite_view(vj, kb, b);
    assert(view_after(v, new).lock == pv.lock);
    assert(view_after(v, new).write == pv.write);
    assert(async_view(v, ms, fb, states, j) == view_after(v, new));
    lemma_couple_lock_write(cfg, i, pv, view_after(v, new), s2);
    lemma_view_ok_lock_write(pv, view_after(v, new));
    lemma_extends_trans(log, l, l2);
    lemma_async_framed_step(log, l, l2, ms, fb, j, t, None);
    // the earlier steps' keys and the fallback's: other keys than `kb`
    assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] pa_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
        s2.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s2.locks[kid(ms[j2].spec_key().0@)] == t
        && s2.mins.dom().contains(kid(ms[j2].spec_key().0@)) && s2.mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int by {
        if j2 < j - 1 { assert(ms[j2].spec_key().0@ != kb); lemma_kid_distinct(ms[j2].spec_key().0@, kb); }
    }
    assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
        s2.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s2.locks[kid(ms[j2].spec_key().0@)] == t
        && !s2.mins.dom().contains(kid(ms[j2].spec_key().0@)) by {
        if j2 < j - 1 { assert(ms[j2].spec_key().0@ != kb); lemma_kid_distinct(ms[j2].spec_key().0@, kb); }
    }
    if fb < ms.len() {
        assert(ms[fb].spec_key().0@ != kb); lemma_kid_distinct(ms[fb].spec_key().0@, kb);
        assert(pa_fb_witness(s2, kid(ms[fb].spec_key().0@), t));
    }
    assert forall|j2: int| j <= j2 < ms.len() implies untouched(new, (#[trigger] ms[j2]).spec_key().0@) by {
        assert(ms[j2].spec_key().0@ != kb);
        lemma_layout_keeps_untouched(old, new, kb, start_ts, m.spec_value(), ms[j2].spec_key().0@);
    }
    assert forall|t2: int| t2 != t implies (#[trigger] s2.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s2.pushed[t2] == s0.pushed[t2]) by {
        assert(s.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2));
    }
    assert(pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j));
}

/// [T4d-3b] A step that wrote nothing: a duplicate, or an error the command swallowed.
proof fn lemma_pa_step_none(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        pa_pre(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        1 <= j <= ms.len(), j - 1 != fb,
        !pa_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) && !pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1),
        pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1),
    ensures pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j), pa_mids(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
{
    let t = start_ts.0 as int;
    let s0 = replay(log);
    let fbe = fb_entries(ms, fb, states);
    let l = pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
    let s = replay(l);
    let old = states[j - 1];
    let new = states[j];
    let m = ms[j - 1];
    let kb = m.spec_key().0@;
    let k = kid(kb);
    let r = outs[j - 1];
    let sec = sec_at(sk, primary, ms, fb, j - 1);
    let base = async_base_view(v, ms, fb, states, j - 1);
    let vj = async_view(v, ms, fb, states, j - 1);
    let fbf = fb < ms.len();
    assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut,
        sec, old, new, r));
    assert(muts_hosted(cfg, i, ms, t));
    assert(untouched(old, kb));
    assert(new == old) by {
        if r is Err { if j - 1 < fb { assert(!too_large(r)); } else { assert(sec is None); } }
    }
    assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == l);
    assert(async_base_view(v, ms, fb, states, j) == base);
    lemma_async_framed_mono(log, l, ms, fb, j);
    assert(async_view(v, ms, fb, states, j) == vj);
    assert forall|j2: int| j <= j2 < ms.len() implies untouched(states[j], (#[trigger] ms[j2]).spec_key().0@) by {
        assert(untouched(states[j - 1], ms[j2].spec_key().0@));
    }
    assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] pa_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
        s.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s.locks[kid(ms[j2].spec_key().0@)] == t
        && s.mins.dom().contains(kid(ms[j2].spec_key().0@)) && s.mins[kid(ms[j2].spec_key().0@)] == outs[j2].unwrap().0.0 as int by {
        assert(j2 < j - 1);
    }
    assert forall|j2: int| 0 <= j2 < j && j2 != fb && #[trigger] pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j2) implies
        s.locks.dom().contains(kid(ms[j2].spec_key().0@)) && s.locks[kid(ms[j2].spec_key().0@)] == t
        && !s.mins.dom().contains(kid(ms[j2].spec_key().0@)) by {
        assert(j2 < j - 1);
    }
}

/// [T4d-3b] The step across the fallback: the log unchanged (its record is at the base), the running view crossing from
/// "the fallback's entries first" to the batch's order (the entries commute).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_pa_step_cross(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        pa_pre(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        1 <= j <= ms.len(), j - 1 == fb,
        pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1),
    ensures pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j), pa_mids(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j),
{
    let t = start_ts.0 as int;
    let m = ms[fb];
    let kb = m.spec_key().0@;
    let old = states[fb];
    let new = states[fb + 1];
    let r = outs[fb];
    let e = fb_entries(ms, fb, states);
    let l = pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, fb);
    assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == l);
    assert(untouched(old, kb));
    assert(async_base_view(v, ms, fb, states, fb) == view_after(v, e));
    assert(async_base_view(v, ms, fb, states, fb + 1) == v);
    lemma_pa_fb_entries_untouched(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, kb + seq![0u8]);
    if too_large(r) {
        lemma_layout_commutes(v, old, new, kb, start_ts, m.spec_value());
        assert(view_after(v, new) == view_after(v, e + old));
        crate::ports::tikv::surface::abort::lemma_view_after_append(v, e, old);
        assert(async_view(v, ms, fb, states, fb) == view_after(view_after(v, e), old));
        assert forall|j2: int| fb + 1 <= j2 < ms.len() implies untouched(new, (#[trigger] ms[j2]).spec_key().0@) by {
            assert(ms[j2].spec_key().0@ != kb);
            lemma_layout_keeps_untouched(old, new, kb, start_ts, m.spec_value(), ms[j2].spec_key().0@);
        }
    } else {
        assert(new == old);
        assert(e =~= Seq::<Modify>::empty());
        assert(view_after(v, e) == v);
        assert forall|j2: int| fb + 1 <= j2 < ms.len() implies untouched(new, (#[trigger] ms[j2]).spec_key().0@) by {}
    }
    assert(async_view(v, ms, fb, states, j) == async_view(v, ms, fb, states, fb));
    lemma_async_framed_mono(log, l, ms, fb, j);
    assert(pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, j));
}

/// [T4d-3b] The base: the fallback step's two-phase record certified at the snapshot, or nothing; the fallback's witness
/// (the record written, or the transaction's own classic lock the duplicate met).
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
#[verifier::spinoff_prover] // [fix T-4] the base case's context changed with `pa_pre` (P-3 gone): a fresh solver
proof fn lemma_pa_base(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int,
    states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        pa_pre(cfg, i, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
    ensures pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, 0), pa_mids(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, 0),
{
    let t = start_ts.0 as int;
    let s = replay(log);
    assert(states[0].len() == 0);
    assert(muts_hosted(cfg, i, ms, t));
    assert forall|j2: int| 0 <= j2 < ms.len() implies untouched(states[0], (#[trigger] ms[j2]).spec_key().0@) by {}
    if fb < ms.len() {
        let m = ms[fb];
        let kb = m.spec_key().0@;
        let k = kid(kb);
        let old = states[fb];
        let new = states[fb + 1];
        let r = outs[fb];
        let secf = sec_at(sk, primary, ms, fb, fb);
        lemma_secs_for_some(sk, primary, ms[fb]);
        assert(secf is Some);
        assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            fut, secf, old, new, r));
        assert(kof(k) == kb);
        if too_large(r) {
            // the fallback's two-phase record, certified at the snapshot
            assert(fb_writes(ms, fb, states, outs));
            assert(new != old);
            assert(!pa_dup(v, kb, start_ts));
            assert(pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new));
            lemma_pa_key_ok(cfg, i, v, v, ms, start_ts, primary, ttl, min_commit_ts, fut, fb);
            lemma_pa_rec(cfg, i, log, v, v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new);
            let b = new[new.len() - 1]->Put_2@;
            assert(b == pa_bytes(states, fb));
            let l2 = pa_rec_log(cfg, log, v, kb, t, b);
            assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, 0) == l2);
            let s2 = replay(l2);
            // the view: the fallback's entries alone, from the snapshot
            let e = fb_entries(ms, fb, states);
            lemma_layout_alone(old, new, kb, start_ts, m.spec_value());
            lemma_layout_view(v, Seq::<Modify>::empty(), e, kb, start_ts, m.spec_value());
            assert(view_after(v, Seq::<Modify>::empty()) == v);
            let pv = prewrite_view(v, kb, b);
            assert(e[e.len() - 1] == new[new.len() - 1]);
            assert(view_after(v, e).lock == pv.lock);
            assert(view_after(v, e).write == pv.write);
            assert(async_view(v, ms, fb, states, 0) == view_after(v, e)) by {
                assert(async_base_view(v, ms, fb, states, 0) == view_after(v, e));
                assert(view_after(view_after(v, e), states[0]) == view_after(v, e));
            }
            lemma_couple_lock_write(cfg, i, pv, view_after(v, e), s2);
            lemma_view_ok_lock_write(pv, view_after(v, e));
            lemma_async_framed_base(log, l2, ms, fb, t);
            assert(pa_fb_witness(s2, k, t));
            // [fix T-4] the invariant's conjuncts spelled out (the context changed with `pa_pre`)
            assert(log_inv(cfg, i, l2) && fully_closed(l2) && extends(log, l2));
            assert(couple(cfg, i, async_view(v, ms, fb, states, 0), replay(l2)));
            assert(view_ok(async_view(v, ms, fb, states, 0)));
            assert(store_facts(cfg, i, replay(l2)));
            assert(forall|j2: int| 0 <= j2 < ms.len() ==> untouched(states[0], (#[trigger] ms[j2]).spec_key().0@));
            assert(replay(l2).installed == replay(log).installed && replay(l2).rollback == replay(log).rollback && replay(l2).fence == replay(log).fence);
            assert(replay(l2).commit_auth == replay(log).commit_auth && replay(l2).abort_auth == replay(log).abort_auth);
            assert(replay(l2).decided == replay(log).decided);
            assert(replay(l2).commits == replay(log).commits && replay(l2).aborted == replay(log).aborted && replay(l2).reads == replay(log).reads);
            assert(forall|t2: int| t2 != t ==> (#[trigger] replay(l2).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2))
                && (replay(log).pushed.dom().contains(t2) ==> replay(l2).pushed[t2] == replay(log).pushed[t2]));
            assert(async_framed(log, l2, ms, fb, 0));
            assert(pa_chain_inv(cfg, i, log, v, ms, start_ts, primary, sk, fb, states, outs, 0));
        } else {
            // a duplicate reporting no minimum: the transaction's own prewrite lock, a classic one (the witness)
            assert(r is Ok && r.unwrap().0.0 == 0);
            assert(!fb_writes(ms, fb, states, outs));
            assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, 0) == log);
            assert(pa_dup(v, kb, start_ts)) by { if !pa_dup(v, kb, start_ts) { assert(r.unwrap().0.0 > start_ts.0); } }
            assert(new == old);
            let lk = lock_at(v, kb).unwrap();
            assert(lock_at(v, kof(k)) == Some(lk));
            assert(!lk.use_async_commit) by {
                if lk.use_async_commit { assert(v.lock.dom().contains(kb)); assert(lk.min_commit_ts.0 > lk.ts.0); assert(lk.ts.0 > 0); }
            }
            assert(mine(cfg, i, k));
            assert(s.locks.dom().contains(k));
            assert(s.locks[k] == lock_txn(lk));
            assert(lock_txn(lk) == t);
            assert(!raised_classic(cfg, k, lk));
            assert(!s.mins.dom().contains(k));
            assert(!is_pess_lock(lk));
            assert(!s.pess.dom().contains(k));
            assert(pa_fb_witness(s, k, t));
            let e = fb_entries(ms, fb, states);
            assert(e =~= Seq::<Modify>::empty());
            assert(async_view(v, ms, fb, states, 0) == v) by {
                assert(async_base_view(v, ms, fb, states, 0) == view_after(v, e));
                assert(view_after(v, e) == v);
                assert(view_after(v, states[0]) == v);
            }
            lemma_async_framed_refl(log, ms, fb);
            lemma_extends_refl(log);
        }
    } else {
        assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, 0) == log);
        assert(async_view(v, ms, fb, states, 0) == v) by {
            assert(async_base_view(v, ms, fb, states, 0) == v);
            assert(view_after(v, states[0]) == v);
        }
        lemma_async_framed_refl(log, ms, fb);
        lemma_extends_refl(log);
    }
}

// ---------------------------------------------------------------------------------------------------
// [T4d-3c] The chain composed with the run (kept out of `compose_bridge.rs`: its module context would grow with this
// module's definitions, and a brittle lemma there broke)
// ---------------------------------------------------------------------------------------------------

/// [T4d-3c] A pessimistic async prewrite's evidence: when the transaction fell back, the fallback's witness — a key of the
/// transaction at this store, locked by it with neither a minimum nor the pessimistic mark — is the spec's `fallen_back`.
pub proof fn lemma_ev_prewrite_pess_async(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>,
    k: int, t: int, min: int, fb: bool, kw: int)
    requires
        store_composed(cfg, si, log, env, others, sched), tx_known(cfg, t),
        fb ==> cfg.c[t].keys.contains(kw) && mine(cfg, si, kw) && pa_fb_witness(replay(log), kw, t),
    ensures ev_ok(cfg, global(cfg, run_state(cfg, si, log, env, others, sched)), prewrite_pess_async_label(k, t, min, fb)),
{
    lemma_run_state(cfg, si, log, env, others, sched);
    if fb {
        lemma_home_state(cfg, si, log, env, others, sched);
        let g = global(cfg, run_state(cfg, si, log, env, others, sched));
        assert(home_proj(cfg, si, log, env, others, kw) == replay(log));
        assert(g.locks.dom().contains(kw) && g.locks[kw] == t);
        assert(!g.mins.dom().contains(kw));
        assert(!g.pess.dom().contains(kw));
        assert(crate::protocol::TiKV::model::owns(g, t, kw)); // the existential's witness
        assert(crate::protocol::TiKV::model::fallen_back(cfg.c, g, t));
    }
}

/// [T4d-3c] A two-phase record's segments of a pessimistic transaction extend the run (`lemma_pp_log_composed`'s step): the
/// conversion's `PrewritePessimistic` carries no evidence, a pushed primary's `PushMin` and the amend's `AcquirePessimistic`
/// the transaction begun.
pub proof fn lemma_pa_rec_composed(cfg: TCfg, si: int, l: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sc: Seq<int>, v: MvccView,
    kb: Seq<u8>, t: int, b: Seq<u8>)
    requires
        store_composed(cfg, si, l, env, others, sc), begun(env, t),
        log_inv(cfg, si, pa_rec_mid(cfg, l, v, kb, t)) && fully_closed(pa_rec_mid(cfg, l, v, kb, t)),
        log_inv(cfg, si, pa_rec_log(cfg, l, v, kb, t, b)) && fully_closed(pa_rec_log(cfg, l, v, kb, t, b)),
    ensures store_composed(cfg, si, pa_rec_log(cfg, l, v, kb, t, b), env, others, pa_rec_sched(sc, cfg, v, kb, b)),
{
    let k = kid(kb);
    let l1 = pa_rec_mid(cfg, l, v, kb, t);
    if lock_at(v, kb) is Some {
        let label1 = prewrite_pess_label(k, t);
        assert(l1 == action_seg(cfg, l, label1));
        lemma_store_segment(cfg, si, l, env, others, sc, label1);
        let lk = crate::ports::tikv::surface::codec::lock_of(b).unwrap();
        if conv_pushed(cfg, lk) {
            let label2 = crate::ports::tikv::surface::abort::push_label(t, lock_floor(lk));
            assert(pa_rec_log(cfg, l, v, kb, t, b) == action_seg(cfg, l1, label2));
            lemma_ev_push(cfg, si, l1, env, others, sc.push(0), t, lock_floor(lk));
            lemma_store_segment(cfg, si, l1, env, others, sc.push(0), label2);
        } else {
            assert(pa_rec_log(cfg, l, v, kb, t, b) == l1);
        }
    } else {
        let label1 = acquire_label(k, t, t);
        assert(l1 == action_seg(cfg, l, label1));
        lemma_ev_acquire(cfg, si, l, env, others, sc, k, t, t);
        lemma_store_segment(cfg, si, l, env, others, sc, label1);
        let label2 = prewrite_pess_label(k, t);
        assert(pa_rec_log(cfg, l, v, kb, t, b) == action_seg(cfg, l1, label2));
        lemma_store_segment(cfg, si, l1, env, others, sc.push(0), label2);
    }
}

/// [T4d-3c] The pessimistic async chain's segments extend the run (`lemma_prewrite_log_async_composed`'s shape): the
/// base's two-phase record, then per step the async record's segments (the `fallen_back` evidence from the fallback's
/// witness) or a two-phase record's.
pub proof fn lemma_pa_log_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64,
    fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        pa_pre(cfg, si, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        begun(env, start_ts.0 as int),
        0 <= j <= ms.len(),
    ensures
        store_composed(cfg, si, pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j), env, others,
            pa_sched(sched, cfg, v, ms, start_ts, primary, sk, fb, states, outs, j)),
    decreases j,
{
    let t = start_ts.0 as int;
    if j == 0 {
        if fb_writes(ms, fb, states, outs) {
            let kb = ms[fb].spec_key().0@;
            lemma_pa_segments(cfg, si, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, 0);
            assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, 0) == pa_rec_log(cfg, log, v, kb, t, pa_bytes(states, fb)));
            lemma_pa_rec_composed(cfg, si, log, env, others, sched, v, kb, t, pa_bytes(states, fb));
        }
    } else {
        lemma_pa_log_composed(cfg, si, log, env, others, sched, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, j - 1);
        lemma_pa_segments(cfg, si, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, j - 1);
        lemma_pa_segments(cfg, si, log, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, j);
        let l = pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let sc = pa_sched(sched, cfg, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        let k = kid(kb);
        if j - 1 == fb {
        } else if pa_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            let fbf = fb < ms.len();
            let min = outs[j - 1].unwrap().0.0 as int;
            let label = prewrite_pess_async_label(k, t, min, fbf);
            let kw = if fbf { kid(ms[fb].spec_key().0@) } else { 0 };
            assert(crate::ports::tikv::surface::segments::muts_hosted(cfg, si, ms, t));
            if fbf { assert(cfg.c[t].keys.contains(kw) && mine(cfg, si, kw) && pa_fb_witness(replay(l), kw, t)); }
            if lock_at(v, kb) is Some {
                assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == action_seg(cfg, l, label));
                lemma_ev_prewrite_pess_async(cfg, si, l, env, others, sc, k, t, min, fbf, kw);
                lemma_store_segment(cfg, si, l, env, others, sc, label);
            } else {
                let label1 = acquire_label(k, t, t);
                let l1 = pa_async_mid(cfg, l, kb, t);
                assert(l1 == action_seg(cfg, l, label1));
                lemma_ev_acquire(cfg, si, l, env, others, sc, k, t, t);
                lemma_store_segment(cfg, si, l, env, others, sc, label1);
                assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == action_seg(cfg, l1, label));
                if fbf {
                    // the witness kept by the acquire of another key
                    assert(ms[fb].spec_key().0@ != kb);
                    crate::ports::tikv::surface::segments::lemma_kid_distinct(ms[fb].spec_key().0@, kb);
                    assert(pa_fb_witness(replay(l1), kw, t));
                }
                lemma_ev_prewrite_pess_async(cfg, si, l1, env, others, sc.push(0), k, t, min, fbf, kw);
                lemma_store_segment(cfg, si, l1, env, others, sc.push(0), label);
            }
        } else if pa_classic_writes(v, ms, start_ts, primary, sk, fb, outs, j - 1) {
            assert(pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j) == pa_rec_log(cfg, l, v, kb, t, pa_bytes(states, j - 1)));
            lemma_pa_rec_composed(cfg, si, l, env, others, sc, v, kb, t, pa_bytes(states, j - 1));
        }
    }
}


// ---------------------------------------------------------------------------------------------------
// [T4d-4b] The chain at a later view, under the latches, its keys left alone
// ---------------------------------------------------------------------------------------------------

/// [T4d-4b] The chain reads its keys alone: the same at a view agreeing on them (`lemma_prewrite_chain_pess_stable_same`'s).
pub proof fn lemma_pa_chain_stable_same(v: MvccView, v2: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        prewrite_chain_pess_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        forall|j: int| 0 <= j < ms.len() ==> crate::ports::tikv::surface::views::key_same(v, v2, (#[trigger] ms[j]).spec_key().0@),
    ensures prewrite_chain_pess_async(v2, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
{
    assert forall|j: int| 0 <= j < ms.len() implies
        crate::ports::tikv::storage::txn::prewrite_step_pess(v2, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts,
            txn_source, fut, sec_at(sk, primary, ms, fb, j), states[j], states[j + 1], #[trigger] outs[j]) by {
        let kb = ms[j].spec_key().0@;
        assert(crate::ports::tikv::surface::views::key_same(v, v2, kb));
        assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts,
            txn_source, fut, sec_at(sk, primary, ms, fb, j), states[j], states[j + 1], outs[j]));
        assert(lock_at(v2, kb) == lock_at(v, kb));
        assert forall|c: int| #[trigger] has_version(v2, kb, c) == has_version(v, kb, c) by {}
    }
}

/// [T4d-4b] A record's batch for `kb` adds entries of `kb` alone.
pub proof fn lemma_layout_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, value: Option<Value>, dom: vstd::iset::ISet<u64>)
    requires
        batch_layout(old, new, kb, start_ts, value),
        crate::ports::tikv::surface::couple::batch_held(old, dom), dom.contains(crate::ports::tikv::surface::codec::key_hash(kb)),
    ensures crate::ports::tikv::surface::couple::batch_held(new, dom),
{
    let n = old.len() as int;
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < new.len() implies crate::ports::tikv::surface::couple::held(#[trigger] new[j], dom) by {
        if j < n { assert(new[j] == old[j]); }
        else if long_value(value) {
            if j == n { assert(crate::ports::tikv::surface::couple::held(new[n], dom)); }
            else { assert(crate::ports::tikv::surface::couple::held(new[n + 1], dom)); }
        } else { assert(crate::ports::tikv::surface::couple::held(new[n], dom)); }
    }
}

/// [T4d-4b] The chain's batch writes its keys' hashes alone: held when the command holds its keys' tokens.
pub proof fn lemma_pa_chain_held(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, dom: vstd::iset::ISet<u64>, j: int)
    requires
        prewrite_chain_pess_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        forall|j2: int| 0 <= j2 < ms.len() ==> dom.contains(crate::ports::tikv::surface::codec::key_hash((#[trigger] ms[j2]).spec_key().0@)),
        0 <= j <= ms.len(),
    ensures crate::ports::tikv::surface::couple::batch_held(states[j], dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].len() == 0);
    } else {
        lemma_pa_chain_held(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, dom, j - 1);
        let m = ms[j - 1];
        let kb = m.spec_key().0@;
        let r = outs[j - 1];
        let sec = sec_at(sk, primary, ms, fb, j - 1);
        let old = states[j - 1];
        let new = states[j];
        assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            fut, sec, old, new, r));
        assert(dom.contains(crate::ports::tikv::surface::codec::key_hash(kb)));
        let lt = lock_type_of(m).unwrap();
        if new == old {
        } else if r is Ok && sec is Some {
            assert(lock_batch_ap(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source, sec.unwrap()));
            lemma_ap_layout(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source, sec.unwrap());
            lemma_layout_held(old, new, kb, start_ts, m.spec_value(), dom);
        } else {
            assert(pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new));
            lemma_p_layout(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source);
            lemma_layout_held(old, new, kb, start_ts, m.spec_value(), dom);
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// [T4d-4b] The effect of a pessimistic async prewrite in the concurrent host
// ---------------------------------------------------------------------------------------------------

/// [T4d-4b] The fallback step of a pessimistic async chain wrote its two-phase record (`write_lock` puts the record, then
/// returns `CommitTsTooLarge`), stated of every chain the request's certificate can exhibit for the batch (as
/// `effects::prewrite_fallback_wrote`).
pub open spec fn pess_fallback_wrote(c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic, v: MvccView, wr: WriteResult) -> bool {
    forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_pess_async(v, ms, c.start_ts, c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts, c.ctx.txn_source,
            c.for_update_ts, c.secondary_keys, fb, states, outs)
        && wr.to_be_write.modifies@ == states.last()
        && fb < ms.len() && too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len()
}

/// [T4d-4b, F-WR] The fallback wrote (host-contract.md §3.u; a T9-premise until F-WR), as `effects::lemma_fallback_wrote`:
/// the pessimistic branch of `write_lock` puts the two-phase record before returning `CommitTsTooLarge`, and an error that
/// wrote nothing is not that error (`prewrite_step_pess`).
pub proof fn lemma_pess_fallback_wrote(c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic, v: MvccView, wr: crate::ports::tikv::storage::txn::commands::WriteResult)
    ensures pess_fallback_wrote(c, v, wr),
{
    assert forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_pess_async(v, ms, c.start_ts, c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts, c.ctx.txn_source,
            c.for_update_ts, c.secondary_keys, fb, states, outs)
        && wr.to_be_write.modifies@ == states.last()
        && fb < ms.len() && too_large(outs[fb]) implies states[fb + 1].len() > states[fb].len() by {
        assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, ms[fb].spec_key().0@, ms[fb], c.start_ts, c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts,
            c.ctx.txn_source, c.for_update_ts, sec_at(c.secondary_keys, c.primary@, ms, fb, fb), states[fb], states[fb + 1], outs[fb]));
    }
}

/// [T4d-4b] No protected rollback at or above an async record's minimum, for every async record a pessimistic async chain
/// the certificate can exhibit wrote — those before a fallback too, whose key guards the command dropped (`Engine::rb_fenced`
/// covers the guarded ones).
pub open spec fn pess_async_rb(c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic, v: MvccView, wr: WriteResult) -> bool {
    forall|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_pess_async(v, ms, c.start_ts, c.primary@, c.lock_ttl, c.txn_size, c.min_commit_ts, c.ctx.txn_source,
            c.for_update_ts, c.secondary_keys, fb, states, outs)
        && wr.to_be_write.modifies@ == states.last() ==>
        forall|j: int| 0 <= j < ms.len() && #[trigger] pa_writes(v, ms, c.start_ts, c.primary@, c.secondary_keys, fb, outs, j) ==>
            no_protected_rb_from(v, ms[j].spec_key().0@, outs[j].unwrap().0.0 as int)
}

/// [T9-premise, T4d-4b] The manager's fence over the protected rollbacks for every async record (host-contract.md, the
/// user's decision of 2026-10-31, as `Engine::rb_fenced`): TiKV's writers of a protected rollback push `max_ts` first and
/// an async minimum is above the `max_ts` it read; the latches keep the keys' records from the snapshot to the effect.
#[verifier::external_body]
pub proof fn premise_pess_async_rb(c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic, v: MvccView, wr: crate::ports::tikv::storage::txn::commands::WriteResult)
    ensures pess_async_rb(c, v, wr),
{
}

/// [T4d-4b] A pessimistic request's premises at its effect (`lemma_effect_certify`'s): the store's fence for the key guards
/// (`guards_fenced`, as an async prewrite's), the fallback's record and the fence over the protected rollbacks. [fix T-4] The
/// client contract P-3 is gone: the step's minimum is above the converted lock's `for_update_ts` (`prewrite_step_pess`).
pub open spec fn pp_async_premises(h: Seq<Entry>, c: crate::ports::tikv::storage::txn::commands::PrewritePessimistic, v0: MvccView, wr: WriteResult) -> bool {
    &&& guards_fenced(h, wr.lock_guards@)
    &&& pess_fallback_wrote(c, v0, wr) && pess_async_rb(c, v0, wr)
    &&& pp_futs(c, v0) // [fix T-4] the own locks' `for_update_ts` bound at the snapshot (the gate's; was the client contract P-3)
}

/// [T4d-4b] A step that wrote nothing leaves its key untouched by the whole chain (the keys are distinct).
pub proof fn lemma_pa_chain_untouched(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j0: int, j: int)
    requires
        prewrite_chain_pess_async(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs),
        forall|a: int, b: int| 0 <= a < b < ms.len() ==> (#[trigger] ms[a]).spec_key().0@ != (#[trigger] ms[b]).spec_key().0@,
        0 <= j0 < ms.len(), states[j0 + 1] == states[j0],
        0 <= j <= ms.len(),
    ensures untouched(states[j], ms[j0].spec_key().0@),
    decreases j,
{
    let kb0 = ms[j0].spec_key().0@;
    if j == 0 {
        assert(states[0].len() == 0);
        assert(untouched(states[0], kb0));
    } else {
        lemma_pa_chain_untouched(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, sk, fb, states, outs, j0, j - 1);
        let m = ms[j - 1];
        let kb = m.spec_key().0@;
        let r = outs[j - 1];
        let sec = sec_at(sk, primary, ms, fb, j - 1);
        assert(crate::ports::tikv::storage::txn::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            fut, sec, states[j - 1], states[j], r));
        if states[j] != states[j - 1] {
            assert(j - 1 != j0);
            assert(kb != kb0) by {
                if j - 1 < j0 { assert(ms[j - 1].spec_key().0@ != ms[j0].spec_key().0@); }
                else { assert(ms[j0].spec_key().0@ != ms[j - 1].spec_key().0@); }
            }
            let lt = lock_type_of(m).unwrap();
            if r is Ok && sec is Some && !pa_dup(v, kb, start_ts) {
                lemma_ap_layout(states[j - 1], states[j], kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source, sec.unwrap());
            } else {
                assert(pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, states[j - 1], states[j]));
                lemma_p_layout(states[j - 1], states[j], kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source);
            }
            lemma_layout_keeps_untouched(states[j - 1], states[j], kb, start_ts, m.spec_value(), kb0);
        }
    }
}

/// [T4d-4b] The effect of a pessimistic async request (`lemma_effect_certify_pp`'s async branch, its batch nonempty): the
/// certificate's chain at the snapshot, re-based onto the effect's view (its keys look as at the snapshot: the latches);
/// [fix T-4] (no client contract P-3), the fence over the protected rollbacks (`pess_async_rb`) and the
/// fallback's record (`pess_fallback_wrote`) read through the permutation; without a fallback the reads' fence off the
/// key guards (`guards_fenced`); the segments, the composition and the frame as the optimistic async effect's.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_pa_effect(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>,
    dom: vstd::iset::ISet<u64>, cmd: Command, v0: MvccView, wr: WriteResult) -> (r: (Seq<Entry>, Seq<int>))
    requires
        store_inv(cfg, si, h, vn), store_composed(cfg, si, h, env, others, sch),
        cmd_stable(cfg, si, h, env, others, cmd), view_ok(v0),
        keys_carried(cmd, v0, vn, dom),
        effect_cert(cmd, v0, wr),
        onepc_prims_ok(cfg, replay(h)),
        cmd is PrewritePessimistic, cmd->PrewritePessimistic_0.secondary_keys is Some, wr.to_be_write.modifies@.len() > 0,
        pp_async_premises(h, cmd->PrewritePessimistic_0, v0, wr),
    ensures effect_ok(cfg, si, h, vn, env, others, sch, dom, cmd, wr, r.0, r.1),
{
    let cmdg = cmd;
    crate::ports::tikv::surface::asks::lemma_cmd_covers(cfg, cmdg); crate::ports::tikv::surface::asks::lemma_segs_ask_refl(cfg, h, cmdg); // [DS-W3]
    let cg = cmd->PrewritePessimistic_0;
    let pw = choose|pw: Prewriter<Pessimistic>| #[trigger] matches_p(cg, pw) && prewriter_cert(pw, v0, Ok(wr));
    lemma_pp_muts(cg, pw);
    let ms0 = muts::<Pessimistic>(pw.mutations@);
    assert forall|j: int| 0 <= j < ms0.len() implies key_same(v0, vn, (#[trigger] ms0[j]).spec_key().0@) && dom.contains(key_hash(ms0[j].spec_key().0@)) by {
        assert(cmd_keys(cmdg)[j] == cg.mutations@[j].0.spec_key());
        assert(ms0[j] == pp_muts(cg)[j]);
    }
    // the prewriter is a pessimistic async one: no other disjunct of the certificate applies
    assert(prewriter_gate(pw, v0, noop_facts()));
    assert(!pw.kind.optimistic() && !pw.try_one_pc && pw.secondary_keys is Some);
    assert(pw.kind.pess_fut() == cg.for_update_ts);
    assert(exists|ms: Seq<PessimisticMutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_pess_async(v0, muts::<Pessimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size,
            pw.min_commit_ts, pw.ctx.txn_source, pw.kind.pess_fut(), pw.secondary_keys, fb, states, outs)
        && ms.to_multiset() == pw.mutations@.to_multiset()
        && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
        && wr.to_be_write.modifies@ == states.last()
        && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
        && guards_of(wr.lock_guards@, muts::<Pessimistic>(ms), states, outs, fb));
    let (ms, sP, oP, fb) = choose|ms: Seq<PessimisticMutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
        #[trigger] prewrite_chain_pess_async(v0, muts::<Pessimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size,
            pw.min_commit_ts, pw.ctx.txn_source, pw.kind.pess_fut(), pw.secondary_keys, fb, states, outs)
        && ms.to_multiset() == pw.mutations@.to_multiset()
        && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
        && wr.to_be_write.modifies@ == states.last()
        && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
        && guards_of(wr.lock_guards@, muts::<Pessimistic>(ms), states, outs, fb);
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
    let sk = cg.secondary_keys;
    assert(prewrite_chain_pess_async(v0, mts, ts, pr, ttl, tsz, mct, src, fut, sk, fb, sP, oP));
    assert(cmd_stable(cfg, si, h, env, others, cmdg));
    lemma_pp_premises_perm(cfg, si, pw.mutations@, ms, perm, ts, pr, ttl, mct, fut);
    // the chain at the current view, its keys held
    assert forall|j: int| 0 <= j < mts.len() implies key_same(v0, vn, (#[trigger] mts[j]).spec_key().0@) && dom.contains(key_hash(mts[j].spec_key().0@)) by {
        assert(ms[j] == pw.mutations@[perm[j]]);
        assert(mts[j] == ms0[perm[j]]);
    }
    lemma_pa_chain_stable_same(v0, vn, mts, ts, pr, ttl, tsz, mct, src, fut, sk, fb, sP, oP);
    // the fallback's record: the premise, at the chain the certificate exhibits
    assert(fb < np && too_large(oP[fb]) ==> sP[fb + 1].len() > sP[fb].len());
    // the protected rollbacks: the premise at the snapshot, the key's records as there
    assert forall|j2: int| 0 <= j2 < mts.len() && #[trigger] pa_writes(vn, mts, ts, pr, sk, fb, oP, j2) implies
        no_protected_rb_from(vn, mts[j2].spec_key().0@, oP[j2].unwrap().0.0 as int) by {
        let kb = mts[j2].spec_key().0@;
        assert(key_same(v0, vn, kb));
        assert(pa_writes(v0, mts, ts, pr, sk, fb, oP, j2));
        assert(no_protected_rb_from(v0, kb, oP[j2].unwrap().0.0 as int));
        assert forall|c: int| #[trigger] has_version(vn, kb, c) && c >= oP[j2].unwrap().0.0 as int implies
            !(write_at(vn, kb, c).unwrap().write_type == crate::ports::tikv::txn_types::WriteType::Rollback
                && crate::ports::tikv::txn_types::protected_write(write_at(vn, kb, c).unwrap())) by {
            assert(has_version(v0, kb, c));
            assert(write_at(vn, kb, c) == write_at(v0, kb, c));
        }
    }
    // without a fallback, the reads at a data key are below its record's minimum: the key guard (`guards_of`) and the
    // store's fence for it (`guards_fenced`)
    if fb >= np {
        assert forall|j2: int, r: Read| 0 <= j2 < mts.len() && pa_writes(vn, mts, ts, pr, sk, fb, oP, j2)
            && cfg.c[tt].data_keys.contains(kid(mts[j2].spec_key().0@))
            && #[trigger] replay(h).reads.contains(r) && r.key == kid((#[trigger] mts[j2]).spec_key().0@) implies oP[j2].unwrap().0.0 as int > r.ts by {
            lemma_pa_written_lock(vn, mts, ts, pr, ttl, tsz, mct, src, fut, sk, fb, sP, oP, j2);
            let kb = mts[j2].spec_key().0@;
            let g = choose|g: int| 0 <= g < wr.lock_guards@.len() && (#[trigger] wr.lock_guards@[g]).key@ == kb
                && wr.lock_guards@[g].published@ == lock_of(sP[j2 + 1].last()->Put_2@);
            let l = lock_of(sP[j2 + 1].last()->Put_2@).unwrap();
            assert(is_data_mutation(mts[j2]));
            assert(is_data_lock(l));
            assert(wr.lock_guards@[g].published@ is Some && is_data_lock(wr.lock_guards@[g].published@.unwrap()));
            assert(r.ts < lock_min(wr.lock_guards@[g].published@.unwrap()));
            assert(lock_min(l) == oP[j2].unwrap().0.0 as int);
        }
    }
    assert(pa_pre(cfg, si, h, vn, mts, ts, pr, ttl, tsz, mct, src, fut, sk, fb, sP, oP));
    lemma_pa_segments(cfg, si, h, vn, mts, ts, pr, ttl, tsz, mct, src, fut, sk, fb, sP, oP, np);
    lemma_pa_log_composed(cfg, si, h, env, others, sch, vn, mts, ts, pr, ttl, tsz, mct, src, fut, sk, fb, sP, oP, np);
    lemma_pa_chain_held(vn, mts, ts, pr, ttl, tsz, mct, src, fut, sk, fb, sP, oP, dom, np);
    let log1 = pa_log(cfg, h, vn, mts, ts, pr, sk, fb, sP, oP, np);
    crate::ports::tikv::surface::asks::lemma_pa_log_asks(cfg, h, h, vn, mts, ts, pr, sk, fb, sP, oP, np, cmdg); // [DS-W3]
    let sch1 = pa_sched(sch, cfg, vn, mts, ts, pr, sk, fb, sP, oP, np);
    assert(pa_chain_inv(cfg, si, h, vn, mts, ts, pr, sk, fb, sP, oP, np));
    assert(sP.last() == sP[np]);
    assert(async_view(vn, mts, fb, sP, np) == view_after(vn, sP[np]));
    assert(store_inv(cfg, si, log1, view_after(vn, wr.to_be_write.modifies@)));
    assert(batch_held(wr.to_be_write.modifies@, dom));
    // the frame: the chain installs, rolls back, commits and aborts nothing and leaves the evidence fields; its new
    // async locks are its own transaction's (`mins_frame`, as the optimistic async effect's)
    let s0 = replay(h);
    let s1 = replay(log1);
    assert forall|k2: int, c2: int| !eff_ex_at(cmdg, c2) && #[trigger] fresh_at(s0, k2, c2) implies fresh_at(s1, k2, c2) by {}
    assert forall|k2: int, t2: int| !eff_ex_start(cmdg, t2) && #[trigger] fresh_start(s0, k2, t2) implies fresh_start(s1, k2, t2) by {}
    assert forall|k: int| #[trigger] s1.mins.dom().contains(k) && s1.locks.dom().contains(k) implies
        (s0.mins.dom().contains(k) && s0.locks.dom().contains(k) && s1.locks[k] == s0.locks[k])
        || (async_prewrite(cmdg) && cmd_has_txn(cmdg, s1.locks[k])) by {
        if exists|j2: int| 0 <= j2 < mts.len() && (j2 < np || j2 == fb) && kid((#[trigger] mts[j2]).spec_key().0@) == k {
            let j2 = choose|j2: int| 0 <= j2 < mts.len() && (j2 < np || j2 == fb) && kid((#[trigger] mts[j2]).spec_key().0@) == k;
            let kb = mts[j2].spec_key().0@;
            if fb < np && j2 == fb {
                assert(pa_fb_witness(s1, kid(mts[fb].spec_key().0@), tt));
                assert(false);
            } else if pa_writes(vn, mts, ts, pr, sk, fb, oP, j2) {
                assert(s1.locks[k] == tt);
                assert(async_prewrite(cmdg) && cmd_has_txn(cmdg, tt));
            } else if pa_classic_writes(vn, mts, ts, pr, sk, fb, oP, j2) {
                assert(false);
            } else {
                // the step wrote nothing: `Ok` on a duplicate, or an error that is not the fallback's (before `fb` no step
                // falls back; after it the steps are two-phase)
                assert(crate::ports::tikv::storage::txn::prewrite_step_pess(vn, kb, mts[j2], ts, pr, ttl, tsz, mct, src, fut,
                    sec_at(sk, pr, mts, fb, j2), sP[j2], sP[j2 + 1], oP[j2]));
                if oP[j2] is Err {
                    if j2 < fb { assert(!too_large(oP[j2])); } else { assert(sec_at(sk, pr, mts, fb, j2) is None); }
                }
                assert(sP[j2 + 1] == sP[j2]);
                assert(muts_hosted(cfg, si, mts, tt));
                lemma_pa_chain_untouched(vn, mts, ts, pr, ttl, tsz, mct, src, fut, sk, fb, sP, oP, j2, np);
                lemma_untouched(vn, sP[np], kb);
                assert(is_encoded(kb) && mine(cfg, si, k));
                assert(kof(k) == kb);
                assert(lock_at(view_after(vn, sP[np]), kb) == lock_at(vn, kb));
                assert(couple(cfg, si, view_after(vn, sP[np]), s1));
                assert(couple(cfg, si, vn, s0));
                // the Couple's lock and minimum clauses at `k`, in steps
                assert(lock_at(vn, kof(k)) is Some);
                assert(s0.locks.dom().contains(k));
                assert(s0.mins.dom().contains(k));
                assert(s1.locks[k] == s0.locks[k]);
            }
        } else {
            assert(async_framed(h, log1, mts, fb, np));
            lemma_async_framed_at(h, log1, mts, fb, np, k);
            assert(locks_agree_at(replay(log1).locks, replay(h).locks, k) && locks_agree_at(replay(log1).mins, replay(h).mins, k));
        }
    }
    assert(mins_frame(s0, s1, cmdg));
    lemma_txn_kept_of(s0, s1, cmdg);
    assert(log_frame(s0, s1, cmdg));
    // an async request's transaction is not a one-phase one (`pp_ready`)
    lemma_prims_kept(cfg, s0, s1, cmdg);
    (log1, sch1)
}

} // verus!

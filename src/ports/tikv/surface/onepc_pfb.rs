//! [T4d-5d] A pessimistic transaction's one-phase write that fell back (`onepc_fb.rs`'s, for the pessimistic kind). At the
//! fallback step TiKV writes the failing key's two-phase record (on `CommitTsTooLarge`), then the pending locks as
//! two-phase records that keep their computed minima (`fallback_1pc_locks`), and prewrites the later keys in two phases.
//! The history certified for the batch: the primary's record first — the conversion's `PrewritePessimistic` (with
//! `PushMin` when its minimum is above the initial floor), or the amend's `AcquirePessimistic`, `PrewritePessimistic` at
//! the initial floor and `PushMin` — then each other lock record in the batch's order: a two-phase record at the initial
//! floor as `pa_rec_log`'s, a raised one (`raised_classic`) as `PrewritePessimisticAsync` with `fallen_back`
//! (`pa_async_log`, the amend's `AcquirePessimistic` first) certified on its async twin and swapped, witnessed by the
//! primary, which the transaction holds without a minimum and without the pessimistic mark.

use vstd::prelude::*;
use crate::protocol::TiKV::model::{Action, Read};
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, TLabel, Entry, local_apply, local_cert, replay, log_inv, fully_closed, action_seg,
    lemma_action_seg, primary_home, no_ev};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, lock_of, lock_enc, axiom_lock_enc, axiom_kid, axiom_kof, axiom_with_ts, enc_key,
    axiom_enc_dec, short_len};
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok, TTL_BOUND, key_same, lock_marks_ok,
    lemma_lock_marks_classic, lemma_lock_marks_of_key_same};
use crate::ports::tikv::surface::couple::{mine, lock_floor, is_data_lock, couple, store_facts, lock_txn, view_after, apply_modify, installs,
    rolls_back, plain_rollback, has_min, raised_classic, prewrite_view, is_pess_lock, lock_record_pess_ok, no_protected_rb_from,
    lemma_pess_floor};
use crate::ports::tikv::surface::onepc::{virt_lock, onepc_req_cover, locks_frame, pinv_frame, pinv_pushed, key_among, chain_pend,
    prim_not_async, onepc_muts_ok};
use crate::ports::tikv::surface::onepc_fb::{is_lock_put, lock_put_at, own_lock, own_classic, lock_keys_distinct, lock_keys_among,
    onepc_fb_wrote, lemma_put_at_extend, fb_covered};
use crate::ports::tikv::surface::onepc_pess::{onepc_p_chain_pre, lemma_onepc_p_chain_to, pend_entry_ok_p};
use crate::ports::tikv::surface::pess_async::batch_layout;
use crate::ports::tikv::surface::segments::{muts_hosted, floor_of, is_data_mutation, pp_premises, lemma_kid_distinct};
use crate::ports::tikv::storage::txn::{prewrite_step_pess, prewrite_step_pess_1pc, pess_rec_2pc, lock_batch_p, batch_lock, lock_type_of,
    too_large, long_value, lock_idx};
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_step_1pc_k, prewrite_step_k, classic_of_pending};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::txn_types::{Key, Lock, LockType, LastChange, Mutation, OldValue, TimeStamp};
// the records as segments
use crate::ports::tikv::surface::couple::{lemma_conversion_cert, lemma_amend_cert, lemma_conversion_async_cert, lemma_amend_async_cert,
    prewrite_pess_label, acquire_label, acquire_ev, prewrite_pess_async_label, prewrite_pess_async_ev, lock_record_pess_async_ok,
    lemma_prewrite_pess_keeps_facts, lemma_push_keeps_facts, lemma_acquire_keeps_facts, lemma_prewrite_pess_async_keeps_facts, conv_pushed};
use crate::ports::tikv::surface::abort::{push_label, push_view, lemma_push_segment};
use crate::ports::tikv::surface::segments::{extends, lemma_extends_refl, lemma_extends_trans, lemma_action_seg_extends};
use crate::ports::tikv::surface::pess_async::{pa_rec_log, pa_rec_mid, pa_async_log, pa_async_mid, pa_rec_frame};
// the history
use crate::ports::tikv::surface::onepc_fb::{has_prim, prim_x, put_lock, prim_view, prim_held, fb_seg, fb_view, seg_among, finv_view};
// the composition
use crate::ports::tikv::surface::onepc_fb::{defaults_or_locks, lemma_fb_view};
use crate::ports::tikv::surface::pess_async::{pa_rec_sched, pa_async_sched, lemma_pa_rec_composed, lemma_ev_prewrite_pess_async};
use crate::ports::tikv::surface::compose_bridge::{store_composed, begun, lemma_store_segment, lemma_ev_acquire, lemma_ev_push};
use crate::ports::tikv::surface::store::store_inv;
use crate::ports::tikv::surface::segments::{lemma_couple_lock_write, lemma_view_ok_lock_write};
use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_WRITE, CF_DEFAULT};

verus! {

broadcast use axiom_lock_enc, axiom_with_ts, axiom_kof, crate::ports::tikv::surface::state_match::lemma_couple_format;

// ---------------------------------------------------------------------------------------------------------------
// the batch
// ---------------------------------------------------------------------------------------------------------------

/// A lock record the fallback writes at `kb` (`fb_lock_ok`'s): a two-phase record of the transaction naming the request's
/// primary, with the key's kind and a floor at least the initial one; the key at the snapshot the transaction's own
/// pessimistic lock (a conversion) or free with every version below the start (an amend); a raised record (a secondary's
/// above the initial floor: a pending lock's) above the converted lock's `for_update_ts` (P-3) with no protected rollback at
/// or above its minimum (the manager's fact).
pub open spec fn pfb_lock_ok(cfg: TCfg, i: int, v: MvccView, kb: Seq<u8>, l: Lock, start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    let t = start_ts.0 as int;
    let l0 = lock_at(v, kb).unwrap();
    &&& is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb))
    &&& lock_record_pess_ok(l) && l.ts == start_ts && l.primary@ == primary
    &&& (is_data_lock(l) <==> cfg.c[t].data_keys.contains(kid(kb)))
    &&& lock_floor(l) >= cfg.c[t].initial_floor
    &&& lock_at(v, kb) is Some ==> is_pess_lock(l0) && l0.ts == start_ts
    &&& lock_at(v, kb) is None ==> (forall|c: int| #[trigger] has_version(v, kb, c) ==> c < t) && cfg.c[t].lockable.contains(kid(kb))
    &&& raised_at(cfg, t, kb, l) ==> no_protected_rb_from(v, kb, l.min_commit_ts.0 as int)
        && (lock_at(v, kb) is Some ==> lock_floor(l) > l0.for_update_ts.0)
}

/// A record at a secondary above the initial floor: a raised one (`onepc_fb::raised_at`'s).
pub open spec fn raised_at(cfg: TCfg, t: int, kb: Seq<u8>, l: Lock) -> bool {
    kid(kb) != cfg.c[t].primary && lock_floor(l) > cfg.c[t].initial_floor
}

/// An entry of the batch: a long value, or a lock record with its facts.
pub open spec fn pfb_entry_ok(cfg: TCfg, i: int, v: MvccView, m: Modify, start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    &&& m is Put
    &&& m->Put_0@ == CF_DEFAULT@ || (m->Put_0@ == CF_LOCK@ && lock_of(m->Put_2@) is Some
        && pfb_lock_ok(cfg, i, v, m->Put_1.0@, lock_of(m->Put_2@).unwrap(), start_ts, primary))
}

pub open spec fn pfb_batch_ok(cfg: TCfg, i: int, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, n: int, start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    &&& forall|x: int| 0 <= x < b.len() ==> #[trigger] pfb_entry_ok(cfg, i, v, b[x], start_ts, primary)
    &&& lock_keys_distinct(b) && lock_keys_among(b, ms, n)
}

/// Each of the first `n` mutations' keys has a lock record in the batch, or the transaction's own prewrite lock (not its
/// pessimistic one) at the snapshot (`fb_covered`'s).
pub open spec fn pfb_covered(v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, n: int, start_ts: TimeStamp) -> bool {
    forall|j: int| 0 <= j < n ==> lock_put_at(b, (#[trigger] ms[j]).spec_key().0@)
        || (own_lock(v, ms[j].spec_key().0@, start_ts) && lock_at(v, ms[j].spec_key().0@).unwrap().lock_type != LockType::Pessimistic)
}

/// A two-phase pessimistic record's facts (`pess_rec_2pc`, the batch `old` -> `new`): its lock record with its facts, at the
/// initial floor at a secondary (the Couple: a secondary's pessimistic lock's floor at most the transaction's).
#[verifier::rlimit(60)]
pub proof fn lemma_pfb_rec_ok(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, old: Seq<Modify>, new: Seq<Modify>)
    requires
        view_ok(v), couple(cfg, i, v, s),
        pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new),
        !(lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts && lock_at(v, kb).unwrap().lock_type != LockType::Pessimistic),
        lock_at(v, kb) is Some ==> lock_at(v, kb).unwrap().ts == start_ts,
        is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[start_ts.0 as int].keys.contains(kid(kb)) && m.spec_key().0@ == kb,
        is_data_mutation(m) <==> cfg.c[start_ts.0 as int].data_keys.contains(kid(kb)),
        cfg.c[start_ts.0 as int].lockable.contains(kid(kb)),
        floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
        start_ts.0 > 0, ttl < TTL_BOUND, fut.0 >= start_ts.0,
    ensures ({
        &&& batch_layout(old, new, kb, start_ts, m.spec_value())
        &&& new.last() is Put && new.last()->Put_0@ == CF_LOCK@ && new.last()->Put_1.0@ == kb && lock_of(new.last()->Put_2@) is Some
        &&& pfb_lock_ok(cfg, i, v, kb, lock_of(new.last()->Put_2@).unwrap(), start_ts, primary)
        &&& !raised_at(cfg, start_ts.0 as int, kb, lock_of(new.last()->Put_2@).unwrap())
    }),
{
    let t = start_ts.0 as int;
    let lt = lock_type_of(m).unwrap();
    assert(lock_batch_p(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source));
    crate::ports::tikv::surface::pess_async::lemma_p_layout(old, new, kb, lt, primary, start_ts, m.spec_value(), txn_size, txn_source);
    let b = new[new.len() - 1]->Put_2@;
    assert(new[new.len() - 1] == new.last());
    let lk = lock_of(b).unwrap();
    assert(lk == batch_lock(old, new, m.spec_value()));
    assert(lk.ts == start_ts && lk.primary@ == primary && lk.lock_type == lt);
    assert(is_data_lock(lk) <==> cfg.c[t].data_keys.contains(kid(kb)));
    if lock_at(v, kb) is Some {
        let l0 = lock_at(v, kb).unwrap();
        assert(v.lock.dom().contains(kb));
        assert(is_pess_lock(l0));
        lemma_pess_floor(cfg, i, v, s, kb);
        assert(lock_txn(l0) == t);
    }
    assert(lock_record_pess_ok(lk));
    assert(lock_floor(lk) >= cfg.c[t].initial_floor);
    assert(pfb_lock_ok(cfg, i, v, kb, lk, start_ts, primary));
}

/// A two-phase record of mutation `n` appended (`lemma_fb_push_lock`'s): its entries a long value and a lock record with its
/// facts, on a key none of the earlier mutations has.
pub proof fn lemma_pfb_push_lock(cfg: TCfg, i: int, v: MvccView, old: Seq<Modify>, new: Seq<Modify>, ms: Seq<Mutation>, n: int,
    start_ts: TimeStamp, primary: Seq<u8>)
    requires
        pfb_batch_ok(cfg, i, v, old, ms, n, start_ts, primary), 0 <= n < ms.len(),
        batch_layout(old, new, ms[n].spec_key().0@, start_ts, ms[n].spec_value()),
        new.last() is Put, lock_of(new.last()->Put_2@) is Some,
        pfb_lock_ok(cfg, i, v, ms[n].spec_key().0@, lock_of(new.last()->Put_2@).unwrap(), start_ts, primary),
        forall|j: int| 0 <= j < n ==> (#[trigger] ms[j]).spec_key().0@ != ms[n].spec_key().0@,
    ensures
        pfb_batch_ok(cfg, i, v, new, ms, n + 1, start_ts, primary),
        old.len() <= new.len(), forall|x: int| 0 <= x < old.len() ==> new[x] == old[x],
        lock_put_at(new, ms[n].spec_key().0@),
{
    let kb = ms[n].spec_key().0@;
    let n0 = old.len() as int;
    let lk = new.len() - 1;
    assert(new[lk] == new.last());
    assert(new[lk] is Put && new[lk]->Put_0@ == CF_LOCK@ && new[lk]->Put_1.0@ == kb);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|x: int| 0 <= x < old.len() implies new[x] == old[x] by {}
    assert forall|x: int| 0 <= x < new.len() implies #[trigger] pfb_entry_ok(cfg, i, v, new[x], start_ts, primary) by {
        if x < n0 { assert(new[x] == old[x]); }
    }
    assert forall|x1: int, x2: int| 0 <= x1 < new.len() && 0 <= x2 < new.len() && x1 != x2 && is_lock_put(#[trigger] new[x1]) && is_lock_put(#[trigger] new[x2])
        implies new[x1]->Put_1.0@ != new[x2]->Put_1.0@ by {
        if x1 < n0 && x2 < n0 {
            assert(new[x1] == old[x1] && new[x2] == old[x2]);
        } else if x1 < n0 {
            assert(x2 == lk);
            assert(new[x1] == old[x1]);
            let j = choose|j: int| 0 <= j < n && old[x1]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@;
        } else if x2 < n0 {
            assert(x1 == lk);
            assert(new[x2] == old[x2]);
            let j = choose|j: int| 0 <= j < n && old[x2]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@;
        } else {
            assert(x1 == lk || x2 == lk);
        }
    }
    assert forall|x: int| 0 <= x < new.len() && is_lock_put(#[trigger] new[x]) implies
        exists|j: int| 0 <= j < n + 1 && new[x]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@ by {
        if x < n0 {
            assert(new[x] == old[x]);
            let j = choose|j: int| 0 <= j < n && old[x]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@;
        } else {
            assert(x == lk);
            assert(new[x]->Put_1.0@ == ms[n].spec_key().0@);
        }
    }
    assert(lock_put_at(new, kb)) by { assert(is_lock_put(new[lk])); }
}

/// The premises of the chain's facts at the snapshot: the chain's, and the Couple there (a secondary's pessimistic lock's
/// floor at most the transaction's).
pub open spec fn pfb_chain_pre(cfg: TCfg, i: int, v: MvccView, s: Proj, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    &&& onepc_p_chain_pre(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs)
    &&& couple(cfg, i, v, s)
    &&& fb < ms.len() && onepc_fb_wrote(ms, fb, states, pends, outs)
}

/// The fallback step and the pending locks' two-phase records (`lemma_onepc_fb_base`'s): the failing key's record
/// (`CommitTsTooLarge`), or its own two-phase lock (a duplicate reporting no minimum); then a record per pending lock.
#[verifier::rlimit(100)]
pub proof fn lemma_pfb_base(cfg: TCfg, i: int, v: MvccView, s: Proj, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        pfb_chain_pre(cfg, i, v, s, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs),
    ensures
        pfb_batch_ok(cfg, i, v, states[fb + 1], ms, fb + 1, start_ts, primary),
        pfb_covered(v, states[fb + 1], ms, fb + 1, start_ts),
{
    let t = start_ts.0 as int;
    lemma_onepc_p_chain_to(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs, fb);
    let pend = pends[fb];
    let s0 = states[fb];
    let kb = ms[fb].spec_key().0@;
    let m = ms[fb];
    let r = outs[fb];
    assert(too_large(r) || (r is Ok && r.unwrap().0.0 == 0));
    let mid = choose|mid: Seq<Modify>| #[trigger] prewrite_step_1pc_k(Some(fut), v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts,
        txn_source, s0, mid, pend, pend, r) && classic_of_pending(mid, states[fb + 1], pend);
    assert(prewrite_step_pess_1pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, s0, mid, pend, pend, r));
    let nm = mid.len() as int;
    let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
    assert(!(m is CheckNotExists) && !(m is SharedLock));
    assert(pp_premises(cfg, i, ms, start_ts, primary, ttl, min_commit_ts, fut));
    assert(muts_hosted(cfg, i, ms, t));
    assert(is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb)) && (is_data_mutation(m) <==> cfg.c[t].data_keys.contains(kid(kb))));
    // the fallback step: its two-phase record, or the transaction's own two-phase lock
    let wrote = too_large(r);
    assert(pfb_batch_ok(cfg, i, v, s0, ms, fb, start_ts, primary)) by {
        assert forall|x: int| 0 <= x < s0.len() implies #[trigger] pfb_entry_ok(cfg, i, v, s0[x], start_ts, primary) by {}
        assert forall|x1: int, x2: int| 0 <= x1 < s0.len() && 0 <= x2 < s0.len() && x1 != x2 && is_lock_put(#[trigger] s0[x1]) && is_lock_put(#[trigger] s0[x2])
            implies s0[x1]->Put_1.0@ != s0[x2]->Put_1.0@ by { assert(CF_DEFAULT@ != CF_LOCK@); }
        assert forall|x: int| 0 <= x < s0.len() && is_lock_put(#[trigger] s0[x]) implies
            exists|j: int| 0 <= j < fb && s0[x]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@ by { assert(CF_DEFAULT@ != CF_LOCK@); }
    }
    if wrote {
        assert(states[fb + 1].len() == nm + pend.len());
        assert(nm > s0.len());
        assert(!(own && lock_at(v, kb).unwrap().lock_type != LockType::Pessimistic)
            && pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, s0, mid));
        assert(cfg.c[t].lockable.contains(kid(kb)));
        lemma_pfb_rec_ok(cfg, i, v, s, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, s0, mid);
        assert forall|j: int| 0 <= j < fb implies (#[trigger] ms[j]).spec_key().0@ != ms[fb].spec_key().0@ by {}
        lemma_pfb_push_lock(cfg, i, v, s0, mid, ms, fb, start_ts, primary);
    } else {
        assert(r is Ok);
        assert(own && lock_at(v, kb).unwrap().lock_type != LockType::Pessimistic) by {
            if !(own && lock_at(v, kb).unwrap().lock_type != LockType::Pessimistic) { assert(pend.len() == pend.len() + 1); }
        }
        assert(!lock_at(v, kb).unwrap().use_async_commit) by {
            if lock_at(v, kb).unwrap().use_async_commit { assert(v.lock.dom().contains(kb)); }
        }
        assert(mid == s0);
        assert(pfb_batch_ok(cfg, i, v, mid, ms, fb + 1, start_ts, primary)) by {
            assert forall|x: int| 0 <= x < mid.len() && is_lock_put(#[trigger] mid[x]) implies
                exists|j: int| 0 <= j < fb + 1 && mid[x]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@ by { assert(CF_DEFAULT@ != CF_LOCK@); }
        }
    }
    // the lock records of `mid`: the step's at most, at the failing key
    assert forall|x: int| 0 <= x < nm && is_lock_put(#[trigger] mid[x]) implies mid[x]->Put_1.0@ == kb by {
        assert(CF_DEFAULT@ != CF_LOCK@);
        if x < s0.len() { } else { assert(wrote); }
    }
    // the pending locks' two-phase records: each at an earlier step's key
    let b = states[fb + 1];
    assert forall|q: int| 0 <= q < pend.len() implies (#[trigger] pend[q]).0.0@ != kb && exists|j: int| #![trigger ms[j]] 0 <= j < fb
        && pend[q].0.0@ == ms[j].spec_key().0@ by {
        let j = choose|j: int| #![trigger ms[j]] 0 <= j < fb && pend[q].0.0@ == ms[j].spec_key().0@ && outs[j] is Ok
            && lock_floor(pend[q].1) == outs[j].unwrap().0.0 as int;
        assert(ms[j].spec_key().0@ != ms[fb].spec_key().0@);
    }
    assert forall|q: int| 0 <= q < pend.len() implies (#[trigger] b[nm + q]) is Put && b[nm + q]->Put_0@ == CF_LOCK@
        && b[nm + q]->Put_1.0@ == pend[q].0.0@ && lock_of(b[nm + q]->Put_2@) == Some(Lock { use_one_pc: false, ..pend[q].1 })
        && pfb_lock_ok(cfg, i, v, pend[q].0.0@, Lock { use_one_pc: false, ..pend[q].1 }, start_ts, primary) by {
        assert(pend_entry_ok_p(cfg, i, v, pend[q], start_ts, primary));
        let l = pend[q].1;
        let lc = Lock { use_one_pc: false, ..l };
        assert(crate::ports::tikv::surface::couple::lock_record_pess_async_ok(virt_lock(l)));
        assert(lock_record_pess_ok(lc));
        assert(lock_floor(lc) == lock_floor(l));
        assert(is_data_lock(lc) == is_data_lock(l));
        assert(lc.min_commit_ts == l.min_commit_ts);
    }
    assert(pend.len() <= fb);
    assert forall|x: int| 0 <= x < b.len() implies #[trigger] pfb_entry_ok(cfg, i, v, b[x], start_ts, primary) by {
        if x < nm { assert(b[x] == mid[x]); } else { assert(b[x] == b[nm + (x - nm)]); }
    }
    assert forall|x1: int, x2: int| 0 <= x1 < b.len() && 0 <= x2 < b.len() && x1 != x2 && is_lock_put(#[trigger] b[x1]) && is_lock_put(#[trigger] b[x2])
        implies b[x1]->Put_1.0@ != b[x2]->Put_1.0@ by {
        if x1 < nm && x2 < nm {
            assert(b[x1] == mid[x1] && b[x2] == mid[x2]);
        } else if x1 < nm {
            assert(b[x1] == mid[x1] && b[x2] == b[nm + (x2 - nm)]);
            assert(pend[x2 - nm].0.0@ != kb);
        } else if x2 < nm {
            assert(b[x2] == mid[x2] && b[x1] == b[nm + (x1 - nm)]);
            assert(pend[x1 - nm].0.0@ != kb);
        } else {
            assert(b[x1] == b[nm + (x1 - nm)] && b[x2] == b[nm + (x2 - nm)]);
            assert(pend[x1 - nm].0.0@ != pend[x2 - nm].0.0@);
        }
    }
    assert forall|x: int| 0 <= x < b.len() && is_lock_put(#[trigger] b[x]) implies
        exists|j: int| 0 <= j < fb + 1 && b[x]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@ by {
        if x < nm { assert(b[x] == mid[x]); assert(b[x]->Put_1.0@ == ms[fb].spec_key().0@); }
        else {
            assert(b[x] == b[nm + (x - nm)]);
            let j = choose|j: int| #![trigger ms[j]] 0 <= j < fb && pend[x - nm].0.0@ == ms[j].spec_key().0@;
            assert(b[x]->Put_1.0@ == ms[j].spec_key().0@);
        }
    }
    // the cover: a pending key's record, or the own async lock; the failing key's record or own lock
    assert forall|j: int| 0 <= j < fb + 1 implies lock_put_at(b, (#[trigger] ms[j]).spec_key().0@)
        || (own_lock(v, ms[j].spec_key().0@, start_ts) && lock_at(v, ms[j].spec_key().0@).unwrap().lock_type != LockType::Pessimistic) by {
        if j < fb {
            if !key_among(pend, pend.len() as int, ms[j].spec_key().0@) {
                assert(crate::ports::tikv::surface::onepc::own_async_sec(cfg, v, ms[j].spec_key().0@, t));
                assert(v.lock.dom().contains(ms[j].spec_key().0@));
            }
            if key_among(pend, pend.len() as int, ms[j].spec_key().0@) {
                let q = choose|q: int| 0 <= q < pend.len() && (#[trigger] pend[q]).0.0@ == ms[j].spec_key().0@;
                assert(is_lock_put(b[nm + q]) && b[nm + q]->Put_1.0@ == ms[j].spec_key().0@);
            }
        } else if wrote {
            let lk = nm - 1;
            assert(b[lk] == mid[lk]);
            assert(is_lock_put(b[lk]) && b[lk]->Put_1.0@ == kb);
        }
    }
}

/// The two-phase steps after the fallback, folded (`lemma_onepc_fb_chain_to`'s): each wrote its record or met the
/// transaction's own lock.
#[verifier::rlimit(60)]
pub proof fn lemma_pfb_chain_to(cfg: TCfg, i: int, v: MvccView, s: Proj, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int)
    requires
        pfb_chain_pre(cfg, i, v, s, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs),
        fb + 1 <= n <= ms.len(),
    ensures
        pfb_batch_ok(cfg, i, v, states[n], ms, n, start_ts, primary),
        pfb_covered(v, states[n], ms, n, start_ts),
    decreases n,
{
    let t = start_ts.0 as int;
    if n == fb + 1 {
        lemma_pfb_base(cfg, i, v, s, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs);
    } else {
        lemma_pfb_chain_to(cfg, i, v, s, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs, n - 1);
        let j = n - 1;
        let kb = ms[j].spec_key().0@;
        let m = ms[j];
        let r = outs[j];
        let old = states[j];
        let new = states[j + 1];
        assert(prewrite_step_k(Some(fut), v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, old, new, r));
        assert(prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, None, old, new, r));
        assert(!too_large(r) && (r is Ok || too_large(r)));
        assert(!(m is CheckNotExists) && !(m is SharedLock));
        assert(pp_premises(cfg, i, ms, start_ts, primary, ttl, min_commit_ts, fut));
        assert(muts_hosted(cfg, i, ms, t));
        let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
        if own && lock_at(v, kb).unwrap().lock_type != LockType::Pessimistic {
            assert(new == old);
            assert(pfb_batch_ok(cfg, i, v, new, ms, n, start_ts, primary)) by {
                assert forall|x: int| 0 <= x < new.len() && is_lock_put(#[trigger] new[x]) implies
                    exists|j2: int| 0 <= j2 < n && new[x]->Put_1.0@ == (#[trigger] ms[j2]).spec_key().0@ by {
                    let j2 = choose|j2: int| 0 <= j2 < n - 1 && old[x]->Put_1.0@ == (#[trigger] ms[j2]).spec_key().0@;
                }
            }
            assert(own_lock(v, kb, start_ts));
        } else {
            assert(pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new));
            assert(is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb)) && (is_data_mutation(m) <==> cfg.c[t].data_keys.contains(kid(kb))));
            assert(cfg.c[t].lockable.contains(kid(kb)));
            if lock_at(v, kb) is Some { assert(lock_at(v, kb).unwrap().ts == start_ts); }
            lemma_pfb_rec_ok(cfg, i, v, s, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new);
            assert forall|j2: int| 0 <= j2 < j implies (#[trigger] ms[j2]).spec_key().0@ != ms[j].spec_key().0@ by {}
            lemma_pfb_push_lock(cfg, i, v, old, new, ms, j, start_ts, primary);
            lemma_put_at_extend(old, new);
        }
        assert forall|j2: int| 0 <= j2 < n implies lock_put_at(new, (#[trigger] ms[j2]).spec_key().0@)
            || (own_lock(v, ms[j2].spec_key().0@, start_ts) && lock_at(v, ms[j2].spec_key().0@).unwrap().lock_type != LockType::Pessimistic) by {
            if j2 < j {
                assert(lock_put_at(old, ms[j2].spec_key().0@)
                    || (own_lock(v, ms[j2].spec_key().0@, start_ts) && lock_at(v, ms[j2].spec_key().0@).unwrap().lock_type != LockType::Pessimistic));
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// one record of the fallback's batch, as segments
// ---------------------------------------------------------------------------------------------------------------

/// A two-phase record `lk` (bytes `bb`) of `kb` at the running log `l` and view `vj` (`lemma_pa_rec`'s, for a given record):
/// the conversion's segments (with `PushMin` at a pushed primary) or the amend's (the record at the initial floor),
/// certified (`lemma_conversion_cert`, `lemma_amend_cert`).
#[verifier::rlimit(100)]
pub proof fn lemma_pa_rec_lk(cfg: TCfg, i: int, l: Seq<Entry>, vj: MvccView, kb: Seq<u8>, lk: Lock, bb: Seq<u8>, primary: Seq<u8>)
    requires
        log_inv(cfg, i, l), fully_closed(l), view_ok(vj), couple(cfg, i, vj, replay(l)), store_facts(cfg, i, replay(l)),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, lk.ts.0 as int), cfg.c[lk.ts.0 as int].keys.contains(kid(kb)),
        lock_of(bb) == Some(lk), lock_record_pess_ok(lk), lk.primary@ == primary,
        kid(enc_key(primary)) == cfg.c[lk.ts.0 as int].primary,
        lock_floor(lk) >= cfg.c[lk.ts.0 as int].initial_floor,
        kid(kb) != cfg.c[lk.ts.0 as int].primary ==> lock_floor(lk) == cfg.c[lk.ts.0 as int].initial_floor,
        is_data_lock(lk) <==> cfg.c[lk.ts.0 as int].data_keys.contains(kid(kb)),
        lock_at(vj, kb) is Some ==> is_pess_lock(lock_at(vj, kb).unwrap()) && lock_at(vj, kb).unwrap().ts == lk.ts,
        lock_at(vj, kb) is None ==> (forall|c: int| #[trigger] has_version(vj, kb, c) ==> c < lk.ts.0)
            && cfg.c[lk.ts.0 as int].lockable.contains(kid(kb)) && cfg.pessimistic.contains(lk.ts.0 as int)
            && lock_floor(lk) == cfg.c[lk.ts.0 as int].initial_floor,
    ensures ({
        let t = lk.ts.0 as int;
        let l2 = pa_rec_log(cfg, l, vj, kb, t, bb);
        &&& log_inv(cfg, i, l2) && fully_closed(l2) && extends(l, l2)
        &&& couple(cfg, i, prewrite_view(vj, kb, bb), replay(l2)) && view_ok(prewrite_view(vj, kb, bb))
        &&& store_facts(cfg, i, replay(l2))
        &&& pa_rec_frame(cfg, replay(l), replay(l2), kid(kb), t)
        &&& replay(l2).mins == replay(l).mins
        &&& log_inv(cfg, i, pa_rec_mid(cfg, l, vj, kb, t)) && fully_closed(pa_rec_mid(cfg, l, vj, kb, t))
    }),
{
    let t = lk.ts.0 as int;
    let k = kid(kb);
    let s = replay(l);
    axiom_enc_dec(primary);
    if k == cfg.c[t].primary {
        axiom_kid(kb);
        axiom_kid(enc_key(primary));
        assert(kb == enc_key(primary));
    }
    axiom_kid(kb);
    assert(kof(k) == kb);
    assert(!s.mins.dom().contains(k)) by {
        if s.mins.dom().contains(k) { assert(lock_at(vj, kof(k)) is Some); assert(vj.lock.dom().contains(kb)); }
    }
    if lock_at(vj, kb) is Some {
        lemma_conversion_cert(cfg, i, vj, s, kb, lk, bb);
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
            assert(pa_rec_log(cfg, l, vj, kb, t, bb) == l2);
            assert(replay(l2) == s2);
            lemma_push_keeps_facts(cfg, i, s1, label2.ev, t, lock_floor(lk));
            lemma_action_seg_extends(cfg, l1, label2);
            lemma_extends_trans(l, l1, l2);
            assert(pa_rec_frame(cfg, s, s2, k, t));
            assert(s2.mins == s.mins);
        } else {
            assert(pa_rec_log(cfg, l, vj, kb, t, bb) == l1);
            assert(pa_rec_frame(cfg, s, s1, k, t));
            assert(s1.mins == s.mins);
        }
    } else {
        lemma_amend_cert(cfg, i, vj, s, kb, lk, bb);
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
        assert(pa_rec_log(cfg, l, vj, kb, t, bb) == l2);
        assert(replay(l2) == s2);
        assert(s1.locks.dom().contains(k));
        lemma_prewrite_pess_keeps_facts(cfg, i, s1, k, t);
        lemma_action_seg_extends(cfg, l1, label2);
        lemma_extends_trans(l, l1, l2);
        assert(!s.pess.dom().contains(k));
        assert(pa_rec_frame(cfg, s, s2, k, t));
        assert(s2.mins == s.mins);
    }
}

/// A raised record's async twin `lk` (bytes `b`) of `kb` with `fallen_back` (`onepc_pess::lemma_pa_virt_rec`'s, the reads
/// not fenced: the transaction fell back).
#[verifier::rlimit(100)]
pub proof fn lemma_pa_virt_rec_fb(cfg: TCfg, i: int, l: Seq<Entry>, vj: MvccView, kb: Seq<u8>, lk: Lock, b: Seq<u8>, primary: Seq<u8>)
    requires
        log_inv(cfg, i, l), fully_closed(l), view_ok(vj), couple(cfg, i, vj, replay(l)), store_facts(cfg, i, replay(l)),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, lk.ts.0 as int), cfg.c[lk.ts.0 as int].keys.contains(kid(kb)),
        lock_of(b) == Some(lk), lock_record_pess_async_ok(lk), lk.primary@ == primary,
        kid(enc_key(primary)) == cfg.c[lk.ts.0 as int].primary,
        lock_floor(lk) >= cfg.c[lk.ts.0 as int].initial_floor,
        is_data_lock(lk) <==> cfg.c[lk.ts.0 as int].data_keys.contains(kid(kb)),
        no_protected_rb_from(vj, kb, lk.min_commit_ts.0 as int),
        lock_at(vj, kb) is Some ==> is_pess_lock(lock_at(vj, kb).unwrap()) && lock_at(vj, kb).unwrap().ts == lk.ts
            && lock_floor(lk) > lock_at(vj, kb).unwrap().for_update_ts.0,
        lock_at(vj, kb) is None ==> (forall|c: int| #[trigger] has_version(vj, kb, c) ==> c < lk.ts.0)
            && cfg.c[lk.ts.0 as int].lockable.contains(kid(kb)) && cfg.pessimistic.contains(lk.ts.0 as int),
        crate::ports::tikv::surface::pess_async::pa_fb_held(cfg, replay(l), lk.ts.0 as int), // [DS-W4] the fallback's witness, the store's own
    ensures ({
        let t = lk.ts.0 as int;
        let min = lock_floor(lk);
        let l2 = pa_async_log(cfg, l, vj, kb, t, min, true);
        &&& log_inv(cfg, i, l2) && fully_closed(l2) && extends(l, l2)
        &&& couple(cfg, i, prewrite_view(vj, kb, b), replay(l2)) && view_ok(prewrite_view(vj, kb, b))
        &&& store_facts(cfg, i, replay(l2))
        &&& pa_rec_frame(cfg, replay(l), replay(l2), kid(kb), t)
        &&& replay(l2).mins == replay(l).mins.insert(kid(kb), min)
        &&& lock_at(vj, kb) is None ==> log_inv(cfg, i, pa_async_mid(cfg, l, kb, t)) && fully_closed(pa_async_mid(cfg, l, kb, t))
            && replay(pa_async_mid(cfg, l, kb, t)) == local_apply(cfg, replay(l), acquire_ev(), Action::AcquirePessimistic { txn: t, key: kid(kb), fut: t })
    }),
{
    let t = lk.ts.0 as int;
    let k = kid(kb);
    let s = replay(l);
    let min = lock_floor(lk);
    axiom_enc_dec(primary);
    if k == cfg.c[t].primary {
        axiom_kid(kb);
        axiom_kid(enc_key(primary));
        assert(kb == enc_key(primary));
    }
    axiom_kid(kb);
    assert(kof(k) == kb);
    if lock_at(vj, kb) is Some {
        lemma_conversion_async_cert(cfg, i, vj, s, kb, lk, b, true);
        let label = prewrite_pess_async_label(k, t, min, true);
        let s1 = local_apply(cfg, s, prewrite_pess_async_ev(true), Action::PrewritePessimisticAsync { txn: t, key: k, min });
        let kw = choose|kw: int| #[trigger] cfg.c[t].keys.contains(kw) && crate::ports::tikv::surface::pess_async::pa_fb_witness(s, kw, t); // [DS-W4]
        assert(s.locks.dom().contains(kw) && s.locks[kw] == t && !s.mins.dom().contains(kw) && !s.pess.dom().contains(kw));
        lemma_action_seg(cfg, i, l, label);
        let l1 = action_seg(cfg, l, label);
        assert(pa_async_log(cfg, l, vj, kb, t, min, true) == l1);
        assert(replay(l1) == s1);
        lemma_prewrite_pess_async_keeps_facts(cfg, i, s, k, t, min, true);
        lemma_action_seg_extends(cfg, l, label);
        assert(s.locks.insert(k, t) =~= s.locks);
        assert(pa_rec_frame(cfg, s, s1, k, t));
        assert(s1.mins == s.mins.insert(k, min));
    } else {
        lemma_amend_async_cert(cfg, i, vj, s, kb, lk, b, true);
        let label1 = acquire_label(k, t, t);
        let s1 = local_apply(cfg, s, acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: t });
        lemma_action_seg(cfg, i, l, label1);
        let l1 = action_seg(cfg, l, label1);
        assert(replay(l1) == s1);
        lemma_acquire_keeps_facts(cfg, i, s, k, t, t);
        lemma_action_seg_extends(cfg, l, label1);
        let label2 = prewrite_pess_async_label(k, t, min, true);
        let s2 = local_apply(cfg, s1, prewrite_pess_async_ev(true), Action::PrewritePessimisticAsync { txn: t, key: k, min });
        let kw = choose|kw: int| #[trigger] cfg.c[t].keys.contains(kw) && crate::ports::tikv::surface::pess_async::pa_fb_witness(s, kw, t); // [DS-W4] another key: this one was free
        assert(kw != k);
        assert(s1.locks.dom().contains(kw) && s1.locks[kw] == t && !s1.mins.dom().contains(kw) && !s1.pess.dom().contains(kw));
        lemma_action_seg(cfg, i, l1, label2);
        let l2 = action_seg(cfg, l1, label2);
        assert(pa_async_log(cfg, l, vj, kb, t, min, true) == l2);
        assert(replay(l2) == s2);
        assert(s1.locks.dom().contains(k));
        lemma_prewrite_pess_async_keeps_facts(cfg, i, s1, k, t, min, true);
        lemma_action_seg_extends(cfg, l1, label2);
        lemma_extends_trans(l, l1, l2);
        assert(!s.pess.dom().contains(k));
        assert(pa_rec_frame(cfg, s, s2, k, t));
        assert(s2.mins == s.mins.insert(k, min));
    }
}

/// The Couple and `view_ok` read a raised two-phase pessimistic record as they read its async twin (`lemma_raised_swap`'s,
/// for a record at a `for_update_ts`).
pub proof fn lemma_raised_swap_p(cfg: TCfg, i: int, w: MvccView, s: Proj, kb: Seq<u8>, l: Lock, b: Seq<u8>)
    requires
        couple(cfg, i, prewrite_view(w, kb, lock_enc(virt_lock(l))), s), view_ok(prewrite_view(w, kb, lock_enc(virt_lock(l)))),
        lock_of(b) == Some(l), lock_record_pess_ok(l), is_encoded(kb),
        raised_classic(cfg, kid(kb), l),
    ensures couple(cfg, i, prewrite_view(w, kb, b), s), view_ok(prewrite_view(w, kb, b)),
{
    let v = prewrite_view(w, kb, lock_enc(virt_lock(l)));
    let v2 = prewrite_view(w, kb, b);
    let l0 = virt_lock(l);
    let k = kid(kb);
    axiom_kid(kb);
    assert(kof(k) == kb);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    assert(lock_at(v, kb) == Some(l0) && lock_at(v2, kb) == Some(l));
    assert(has_min(cfg, k, l0) && has_min(cfg, k, l));
    assert(!is_pess_lock(l0) && !is_pess_lock(l));
    assert forall|k2: int| #![auto] (lock_at(v2, kof(k2)) is Some) == (lock_at(v, kof(k2)) is Some)
        && (lock_at(v, kof(k2)) is Some ==> lock_txn(lock_at(v2, kof(k2)).unwrap()) == lock_txn(lock_at(v, kof(k2)).unwrap())
            && lock_floor(lock_at(v2, kof(k2)).unwrap()) == lock_floor(lock_at(v, kof(k2)).unwrap())
            && has_min(cfg, k2, lock_at(v2, kof(k2)).unwrap()) == has_min(cfg, k2, lock_at(v, kof(k2)).unwrap())
            && is_data_lock(lock_at(v2, kof(k2)).unwrap()) == is_data_lock(lock_at(v, kof(k2)).unwrap())
            && is_pess_lock(lock_at(v2, kof(k2)).unwrap()) == is_pess_lock(lock_at(v, kof(k2)).unwrap())
            && lock_at(v2, kof(k2)).unwrap().for_update_ts == lock_at(v, kof(k2)).unwrap().for_update_ts
            && lock_at(v2, kof(k2)).unwrap().primary == lock_at(v, kof(k2)).unwrap().primary) by {
        if kof(k2) == kb { assert(k2 == k); } else { assert(lock_at(v2, kof(k2)) == lock_at(v, kof(k2))); }
    }
    assert(v2.write == v.write && v2.default == v.default);
    assert forall|k2: int, t2: int, c2: int| #[trigger] installs(v2, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {}
    assert forall|k2: int, t2: int| #[trigger] rolls_back(v2, kof(k2), t2) == rolls_back(v, kof(k2), t2)
        && plain_rollback(v2, kof(k2), t2) == plain_rollback(v, kof(k2), t2) by {}
    assert forall|k2: int, c2: int| #[trigger] has_version(v2, kof(k2), c2) == has_version(v, kof(k2), c2)
        && write_at(v2, kof(k2), c2) == write_at(v, kof(k2), c2) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v2, kof(k2), t2, c2)) by {
        if s.installed.dom().contains((t2, k2)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k2), t2, c);
            assert(installs(v2, kof(k2), t2, c));
        } else if exists|c2: int| #[trigger] installs(v2, kof(k2), t2, c2) {
            let c = choose|c: int| #[trigger] installs(v2, kof(k2), t2, c);
            assert(installs(v, kof(k2), t2, c));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s.aborted.contains(t2) implies
        rolls_back(v2, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v2, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        if !rolls_back(v, p2, t2) {
            let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
            assert(has_version(v2, p2, c));
        }
    }
    crate::ports::tikv::surface::couple::lemma_giveup_keep_writes(cfg, i, v, s, v2, s); // [PL-2]
    crate::ports::tikv::surface::couple::lemma_push_keep_writes(cfg, i, v, s, v2, s); // [PL-2]
    assert(couple(cfg, i, v2, s));
    // `view_ok`: the two-phase record's clauses at the key, the rest as in the twin's view
    assert forall|q: Seq<u8>| #[trigger] v2.lock.dom().contains(q) implies is_encoded(q) && {
        let l2 = lock_of(v2.lock[q]);
        &&& l2 is Some
        &&& l2.unwrap().lock_type != LockType::Shared
        &&& (l2.unwrap().lock_type == LockType::Pessimistic ==>
            !l2.unwrap().use_async_commit && l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0)
        &&& (l2.unwrap().lock_type != LockType::Pessimistic ==> l2.unwrap().for_update_ts.0 == 0 || l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0)
        &&& !l2.unwrap().use_one_pc
        &&& lock_marks_ok(v2, q)
        &&& l2.unwrap().last_change == LastChange::Unknown
        &&& l2.unwrap().generation == 0
        &&& short_len(l2.unwrap().short_value) <= 255
        &&& l2.unwrap().ts.0 > 0
        &&& l2.unwrap().ttl < TTL_BOUND
        &&& (l2.unwrap().use_async_commit ==> l2.unwrap().min_commit_ts.0 > l2.unwrap().ts.0)
    } by {
        assert(v.lock.dom().contains(q));
        if q == kb {
            lemma_lock_marks_classic(v2, kb);
        } else {
            assert(key_same(v, v2, q));
            lemma_lock_marks_of_key_same(v, v2, q);
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// the history
// ---------------------------------------------------------------------------------------------------------------

/// The primary's segments (`onepc_fb::prim_log`'s): over the transaction's pessimistic lock the conversion's
/// (`pa_rec_log`: `PrewritePessimistic`, `PushMin` above the initial floor); over a free key the amend's
/// `AcquirePessimistic`, `PrewritePessimistic` at the initial floor, then `PushMin` above it.
pub open spec fn pfb_prim_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, t: int) -> Seq<Entry> {
    if !has_prim(cfg, b, t) { log } else {
        let m = b[prim_x(cfg, b, t)];
        let kb = m->Put_1.0@;
        let l = put_lock(m);
        let p = cfg.c[t].primary;
        if lock_at(v, kb) is Some { pa_rec_log(cfg, log, v, kb, t, m->Put_2@) } else {
            let l2 = action_seg(cfg, action_seg(cfg, log, acquire_label(p, t, t)), prewrite_pess_label(p, t));
            if lock_floor(l) > cfg.c[t].initial_floor { action_seg(cfg, l2, push_label(t, lock_floor(l))) } else { l2 }
        }
    }
}

/// The primary's segments' logs before the last (what the composition admits segment by segment).
pub open spec fn pfb_prim_mids(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, t: int) -> bool {
    has_prim(cfg, b, t) ==> {
        let m = b[prim_x(cfg, b, t)];
        let kb = m->Put_1.0@;
        let p = cfg.c[t].primary;
        let la = action_seg(cfg, log, acquire_label(p, t, t));
        &&& lock_at(v, kb) is Some ==> log_inv(cfg, i, pa_rec_mid(cfg, log, v, kb, t)) && fully_closed(pa_rec_mid(cfg, log, v, kb, t))
        &&& lock_at(v, kb) is None ==> log_inv(cfg, i, la) && fully_closed(la)
            && log_inv(cfg, i, action_seg(cfg, la, prewrite_pess_label(p, t))) && fully_closed(action_seg(cfg, la, prewrite_pess_label(p, t)))
    }
}

/// The transaction holds its primary without a minimum and without the pessimistic mark: the `fallen_back` witness
/// (`pess_async::pa_fb_witness`).
pub open spec fn prim_held_p(cfg: TCfg, s: Proj, t: int) -> bool {
    prim_held(cfg, s, t) && !s.pess.dom().contains(cfg.c[t].primary)
}

/// The premises of the fallback's history (`fb_pre`'s): the log certified with its view, the batch's facts, the client
/// contracts, and the primary's record in the batch or the transaction's own two-phase lock there.
pub open spec fn pfb_pre(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, min_commit_ts: TimeStamp) -> bool
{
    let t = start_ts.0 as int;
    &&& log_inv(cfg, i, log) && fully_closed(log)
    &&& view_ok(v) && couple(cfg, i, v, replay(log)) && store_facts(cfg, i, replay(log))
    &&& pfb_batch_ok(cfg, i, v, b, ms, ms.len() as int, start_ts, primary)
    &&& tx_known(cfg, t) && start_ts.0 > 0 && cfg.one_pc.contains(t) && cfg.pessimistic.contains(t)
    &&& cfg.c[t].keys.contains(cfg.c[t].primary) // [DS-W4] the primary is a key of the transaction (`config_ok`)
    &&& floor_of(start_ts, min_commit_ts) == cfg.c[t].initial_floor
    &&& kid(enc_key(primary)) == cfg.c[t].primary && mine(cfg, i, cfg.c[t].primary)
    &&& has_prim(cfg, b, t) || (own_classic(v, kof(cfg.c[t].primary), start_ts)
        && lock_at(v, kof(cfg.c[t].primary)).unwrap().lock_type != LockType::Pessimistic)
}

/// What the primary's segments establish (`prim_inv`'s).
pub open spec fn pfb_prim_inv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, t: int) -> bool {
    let l1 = pfb_prim_log(cfg, log, v, b, t);
    let w1 = prim_view(cfg, v, b, t);
    &&& log_inv(cfg, i, l1) && fully_closed(l1) && extends(log, l1)
    &&& couple(cfg, i, w1, replay(l1)) && view_ok(w1) && store_facts(cfg, i, replay(l1))
    &&& pinv_frame(replay(log), replay(l1)) && pinv_pushed(replay(log), replay(l1), t)
    &&& prim_held_p(cfg, replay(l1), t)
    &&& w1.write == v.write
    &&& locks_frame(replay(log), replay(l1), t)
    &&& pfb_prim_mids(cfg, i, log, v, b, t)
}

/// The primary's segments: the conversion (`lemma_pa_rec_lk`), or the amend at the initial floor and the push
/// (`lemma_amend_cert`, `lemma_push_segment`); or the transaction's own two-phase lock there already.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_pfb_prim(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, min_commit_ts: TimeStamp)
    requires pfb_pre(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts),
    ensures pfb_prim_inv(cfg, i, log, v, b, start_ts.0 as int),
{
    let t = start_ts.0 as int;
    let s = replay(log);
    let p = cfg.c[t].primary;
    if has_prim(cfg, b, t) {
        let x = prim_x(cfg, b, t);
        let m = b[x];
        let kb = m->Put_1.0@;
        let l = put_lock(m);
        let bb = m->Put_2@;
        assert(pfb_entry_ok(cfg, i, v, m, start_ts, primary));
        assert(pfb_lock_ok(cfg, i, v, kb, l, start_ts, primary));
        axiom_kid(kb);
        axiom_enc_dec(primary);
        axiom_kid(enc_key(primary));
        assert(kb == enc_key(primary));
        assert(kof(p) == kb);
        if lock_at(v, kb) is Some {
            lemma_pa_rec_lk(cfg, i, log, v, kb, l, bb, primary);
            let l1 = pa_rec_log(cfg, log, v, kb, t, bb);
            let s1 = replay(l1);
            assert(l1 == pfb_prim_log(cfg, log, v, b, t));
            assert(prim_view(cfg, v, b, t) == prewrite_view(v, kb, bb));
            assert(pinv_frame(s, s1));
            assert(prim_held(cfg, s1, t));
            assert(locks_frame(s, s1, t)) by {
                assert forall|k: int| #[trigger] s1.mins.dom().contains(k) && s1.locks.dom().contains(k) implies
                    (s.mins.dom().contains(k) && s.locks.dom().contains(k) && s1.locks[k] == s.locks[k]) || s1.locks[k] == t by {
                    if k != p { assert(s1.locks.dom().contains(k) == s.locks.dom().contains(k)); }
                }
            }
        } else {
            assert(!v.lock.dom().contains(kb)) by { if v.lock.dom().contains(kb) { assert(lock_of(v.lock[kb]) is Some); } }
            let label1 = acquire_label(p, t, t);
            let label2 = prewrite_pess_label(p, t);
            let la = action_seg(cfg, log, label1);
            let lb = action_seg(cfg, la, label2);
            if lock_floor(l) > cfg.c[t].initial_floor {
                // the amend at the initial floor, then the push to the record's minimum
                let l0 = Lock { min_commit_ts, ..l };
                let b0 = lock_enc(l0);
                assert(lock_floor(l0) == cfg.c[t].initial_floor);
                assert(lock_record_pess_ok(l0));
                lemma_pa_rec_lk(cfg, i, log, v, kb, l0, b0, primary);
                assert(pa_rec_log(cfg, log, v, kb, t, b0) == lb);
                assert(pa_rec_mid(cfg, log, v, kb, t) == la);
                let v1 = prewrite_view(v, kb, b0);
                assert(lock_at(v1, kb) == Some(l0));
                assert(l == Lock { min_commit_ts: l.min_commit_ts, ..l0 });
                assert(tx_known(cfg, l0.ts.0 as int) && kid(kb) == cfg.c[l0.ts.0 as int].primary);
                lemma_push_segment(cfg, i, lb, v1, kb, l0, l, bb);
                let label3 = push_label(t, lock_floor(l));
                let lc = action_seg(cfg, lb, label3);
                assert(lc == pfb_prim_log(cfg, log, v, b, t));
                assert(v.lock.insert(kb, b0).insert(kb, bb) =~= v.lock.insert(kb, bb));
                assert(push_view(v1, kb, bb) == prim_view(cfg, v, b, t));
                lemma_action_seg_extends(cfg, lb, label3);
                lemma_extends_trans(log, lb, lc);
                let sb = replay(lb);
                let sc = replay(lc);
                assert(pinv_frame(s, sc));
                assert forall|t2: int| t2 != t implies (#[trigger] sc.pushed.dom().contains(t2) == s.pushed.dom().contains(t2))
                    && (s.pushed.dom().contains(t2) ==> sc.pushed[t2] == s.pushed[t2]) by {
                    assert(sb.pushed.dom().contains(t2) == s.pushed.dom().contains(t2));
                }
                assert(prim_held_p(cfg, sc, t));
                assert(locks_frame(s, sc, t)) by {
                    assert forall|k: int| #[trigger] sc.mins.dom().contains(k) && sc.locks.dom().contains(k) implies
                        (s.mins.dom().contains(k) && s.locks.dom().contains(k) && sc.locks[k] == s.locks[k]) || sc.locks[k] == t by {
                        if k != p { assert(sb.locks.dom().contains(k) == s.locks.dom().contains(k)); }
                    }
                }
            } else {
                assert(lock_floor(l) == cfg.c[t].initial_floor);
                lemma_pa_rec_lk(cfg, i, log, v, kb, l, bb, primary);
                assert(pa_rec_log(cfg, log, v, kb, t, bb) == lb);
                assert(pa_rec_mid(cfg, log, v, kb, t) == la);
                assert(lb == pfb_prim_log(cfg, log, v, b, t));
                let sb = replay(lb);
                assert(pinv_frame(s, sb));
                assert(prim_held_p(cfg, sb, t));
                assert(locks_frame(s, sb, t)) by {
                    assert forall|k: int| #[trigger] sb.mins.dom().contains(k) && sb.locks.dom().contains(k) implies
                        (s.mins.dom().contains(k) && s.locks.dom().contains(k) && sb.locks[k] == s.locks[k]) || sb.locks[k] == t by {
                        if k != p { assert(sb.locks.dom().contains(k) == s.locks.dom().contains(k)); }
                    }
                }
            }
        }
    } else {
        assert(mine(cfg, i, p) && lock_at(v, kof(p)) is Some);
        let lk = lock_at(v, kof(p)).unwrap();
        assert(s.locks.dom().contains(p));
        assert(s.locks[p] == lock_txn(lk));
        assert(!has_min(cfg, p, lk));
        assert(!s.pess.dom().contains(p));
        assert(prim_held_p(cfg, s, t));
        assert(locks_frame(s, s, t));
        lemma_extends_refl(log);
    }
}

/// A fold record's segments: a raised record's async twin with `fallen_back` (`pa_async_log`), a two-phase one's
/// (`pa_rec_log`), by the key's lock at the snapshot.
pub open spec fn pfb_rec_log(cfg: TCfg, l: Seq<Entry>, v: MvccView, t: int, m: Modify) -> Seq<Entry> {
    let kb = m->Put_1.0@;
    let lk = put_lock(m);
    if raised_at(cfg, t, kb, lk) { pa_async_log(cfg, l, v, kb, t, lock_floor(lk), true) } else { pa_rec_log(cfg, l, v, kb, t, m->Put_2@) }
}

pub open spec fn pfb_log(cfg: TCfg, l0: Seq<Entry>, v: MvccView, b: Seq<Modify>, t: int, n: int) -> Seq<Entry>
    decreases n,
{
    if n <= 0 { l0 } else {
        let l = pfb_log(cfg, l0, v, b, t, n - 1);
        if fb_seg(cfg, t, b[n - 1]) { pfb_rec_log(cfg, l, v, t, b[n - 1]) } else { l }
    }
}

/// A fold record's first segment's log (what the composition admits).
pub open spec fn pfb_rec_mids(cfg: TCfg, i: int, l: Seq<Entry>, v: MvccView, t: int, m: Modify) -> bool {
    let kb = m->Put_1.0@;
    if raised_at(cfg, t, kb, put_lock(m)) {
        lock_at(v, kb) is None ==> log_inv(cfg, i, pa_async_mid(cfg, l, kb, t)) && fully_closed(pa_async_mid(cfg, l, kb, t))
            && replay(pa_async_mid(cfg, l, kb, t)) == local_apply(cfg, replay(l), acquire_ev(), Action::AcquirePessimistic { txn: t, key: kid(kb), fut: t })
    } else {
        log_inv(cfg, i, pa_rec_mid(cfg, l, v, kb, t)) && fully_closed(pa_rec_mid(cfg, l, v, kb, t))
    }
}

/// What the fold keeps (`finv`'s).
pub open spec fn pfb_finv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, t: int, n: int) -> bool {
    let l1 = pfb_prim_log(cfg, log, v, b, t);
    let w1 = prim_view(cfg, v, b, t);
    let l2 = pfb_log(cfg, l1, v, b, t, n);
    let w2 = fb_view(cfg, w1, b, t, n);
    &&& log_inv(cfg, i, l2) && fully_closed(l2) && extends(log, l2)
    &&& couple(cfg, i, w2, replay(l2)) && view_ok(w2) && store_facts(cfg, i, replay(l2))
    &&& pinv_frame(replay(log), replay(l2)) && pinv_pushed(replay(log), replay(l2), t)
    &&& prim_held_p(cfg, replay(l2), t)
    &&& finv_view(cfg, w1, w2, b, t, n)
    &&& locks_frame(replay(log), replay(l2), t)
}

/// The projection's frame across one fold record (another key than the primary locked by `t`): the evidence and the other
/// transactions' floors as they were, the primary held, the locks framed.
#[verifier::spinoff_prover]
pub proof fn lemma_pfb_frame_step(cfg: TCfg, s0: Proj, s: Proj, s2: Proj, k: int, t: int)
    requires
        pinv_frame(s0, s), pinv_pushed(s0, s, t), prim_held_p(cfg, s, t), locks_frame(s0, s, t),
        pa_rec_frame(cfg, s, s2, k, t), k != cfg.c[t].primary,
    ensures pinv_frame(s0, s2), pinv_pushed(s0, s2, t), prim_held_p(cfg, s2, t), locks_frame(s0, s2, t),
{
    let p = cfg.c[t].primary;
    assert forall|t2: int| t2 != t implies (#[trigger] s2.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s2.pushed[t2] == s0.pushed[t2]) by {
        assert(s.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2));
        assert(s0.pushed.dom().contains(t2) ==> s.pushed[t2] == s0.pushed[t2]);
        assert(s2.pushed.dom().contains(t2) == s.pushed.dom().contains(t2));
        assert(s.pushed.dom().contains(t2) ==> s2.pushed[t2] == s.pushed[t2]);
    }
    assert(s2.locks == s.locks.insert(k, t));
    assert(s2.mins.dom().contains(p) == s.mins.dom().contains(p));
    assert(s2.pess.dom().contains(p) == s.pess.dom().contains(p));
    assert(prim_held_p(cfg, s2, t));
    assert forall|k2: int| #[trigger] s2.mins.dom().contains(k2) && s2.locks.dom().contains(k2) implies
        (s0.mins.dom().contains(k2) && s0.locks.dom().contains(k2) && s2.locks[k2] == s0.locks[k2]) || s2.locks[k2] == t by {
        if k2 != k {
            assert(s2.locks.dom().contains(k2) == s.locks.dom().contains(k2) && s2.mins.dom().contains(k2) == s.mins.dom().contains(k2));
            assert(s.mins.dom().contains(k2) && s.locks.dom().contains(k2));
        }
    }
}

/// A fold step over an entry that is no segment (a long value, the primary's record).
#[verifier::spinoff_prover]
pub proof fn lemma_pfb_fstep_skip(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, min_commit_ts: TimeStamp, n: int)
    requires
        pfb_pre(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts), pfb_prim_inv(cfg, i, log, v, b, start_ts.0 as int),
        0 <= n < b.len(), pfb_finv(cfg, i, log, v, b, start_ts.0 as int, n), !fb_seg(cfg, start_ts.0 as int, b[n]),
    ensures pfb_finv(cfg, i, log, v, b, start_ts.0 as int, n + 1),
{
    let t = start_ts.0 as int;
    let p = cfg.c[t].primary;
    let s0 = replay(log);
    let l1 = pfb_prim_log(cfg, log, v, b, t);
    let w1 = prim_view(cfg, v, b, t);
    let l = pfb_log(cfg, l1, v, b, t, n);
    let w = fb_view(cfg, w1, b, t, n);
    let s = replay(l);
    let m = b[n];
    assert(pfb_log(cfg, l1, v, b, t, n + 1) == l);
    assert(fb_view(cfg, w1, b, t, n + 1) == w);
    assert forall|kb: Seq<u8>| !seg_among(cfg, t, b, n + 1, kb) implies (#[trigger] w.lock.dom().contains(kb) == w1.lock.dom().contains(kb))
        && (w1.lock.dom().contains(kb) ==> w.lock[kb] == w1.lock[kb]) by {
        assert(!seg_among(cfg, t, b, n, kb)) by {
            if seg_among(cfg, t, b, n, kb) { let y = choose|y: int| 0 <= y < n && fb_seg(cfg, t, #[trigger] b[y]) && b[y]->Put_1.0@ == kb; assert(seg_among(cfg, t, b, n + 1, kb)); }
        }
    }
    assert(finv_view(cfg, w1, w, b, t, n + 1));
    assert(pfb_finv(cfg, i, log, v, b, t, n + 1));
}

/// A fold step over a record: a two-phase one at the initial floor (`lemma_pa_rec_lk`), or a raised one (its async twin with
/// `fallen_back`, `lemma_pa_virt_rec_fb`, then the swap).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_pfb_fstep_seg(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, min_commit_ts: TimeStamp, n: int)
    requires
        pfb_pre(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts), pfb_prim_inv(cfg, i, log, v, b, start_ts.0 as int),
        0 <= n < b.len(), pfb_finv(cfg, i, log, v, b, start_ts.0 as int, n), fb_seg(cfg, start_ts.0 as int, b[n]),
    ensures
        pfb_finv(cfg, i, log, v, b, start_ts.0 as int, n + 1),
        pfb_rec_mids(cfg, i, pfb_log(cfg, pfb_prim_log(cfg, log, v, b, start_ts.0 as int), v, b, start_ts.0 as int, n), v, start_ts.0 as int, b[n]),
{
    let t = start_ts.0 as int;
    let p = cfg.c[t].primary;
    let s0 = replay(log);
    let l1 = pfb_prim_log(cfg, log, v, b, t);
    let w1 = prim_view(cfg, v, b, t);
    let l = pfb_log(cfg, l1, v, b, t, n);
    let w = fb_view(cfg, w1, b, t, n);
    let s = replay(l);
    let m = b[n];
    let kb = m->Put_1.0@;
    let k = kid(kb);
    let lk = put_lock(m);
    let bb = m->Put_2@;
    assert(pfb_entry_ok(cfg, i, v, m, start_ts, primary));
    assert(pfb_lock_ok(cfg, i, v, kb, lk, start_ts, primary));
    axiom_kid(kb);
    // the key at the running view as at the snapshot: not the primary's, no earlier segment's
    assert(w1.lock.dom().contains(kb) == v.lock.dom().contains(kb) && (v.lock.dom().contains(kb) ==> w1.lock[kb] == v.lock[kb])) by {
        if has_prim(cfg, b, t) {
            let x = prim_x(cfg, b, t);
            assert(kid(b[x]->Put_1.0@) == p);
            assert(b[x]->Put_1.0@ != kb);
        }
    }
    assert(!seg_among(cfg, t, b, n, kb)) by {
        if seg_among(cfg, t, b, n, kb) {
            let y = choose|y: int| 0 <= y < n && fb_seg(cfg, t, #[trigger] b[y]) && b[y]->Put_1.0@ == kb;
            assert(is_lock_put(b[y]) && is_lock_put(b[n]));
        }
    }
    assert(w.lock.dom().contains(kb) == v.lock.dom().contains(kb));
    assert(lock_at(w, kb) == lock_at(v, kb));
    assert(w.write == v.write);
    assert forall|c: int| #[trigger] has_version(w, kb, c) == has_version(v, kb, c) by {}
    assert forall|c: int| #[trigger] write_at(w, kb, c) == write_at(v, kb, c) by {}
    assert(tx_known(cfg, lk.ts.0 as int) && lk.ts == start_ts);
    let w_ = prewrite_view(w, kb, bb);
    if raised_at(cfg, t, kb, lk) {
        let lv = virt_lock(lk);
        assert(lock_floor(lk) == lk.min_commit_ts.0 as int);
        assert(lock_record_pess_async_ok(lv));
        assert(lock_floor(lv) == lock_floor(lk));
        assert(no_protected_rb_from(w, kb, lv.min_commit_ts.0 as int)) by {
            assert forall|c: int| #[trigger] has_version(w, kb, c) && c >= lv.min_commit_ts.0 implies
                !(write_at(w, kb, c).unwrap().write_type == crate::ports::tikv::txn_types::WriteType::Rollback
                    && crate::ports::tikv::txn_types::protected_write(write_at(w, kb, c).unwrap())) by {
                assert(has_version(v, kb, c));
            }
        }
        // [DS-W4] the store's own check: the primary's classic lock stands (`prim_held_p`)
        assert(cfg.c[t].keys.contains(cfg.c[t].primary) && crate::ports::tikv::surface::pess_async::pa_fb_witness(replay(l), cfg.c[t].primary, t));
        lemma_pa_virt_rec_fb(cfg, i, l, w, kb, lv, lock_enc(lv), primary);
        assert(raised_classic(cfg, k, lk));
        let l2 = pa_async_log(cfg, l, w, kb, t, lock_floor(lk), true);
        lemma_raised_swap_p(cfg, i, w, replay(l2), kb, lk, bb);
        assert(pa_async_log(cfg, l, w, kb, t, lock_floor(lk), true) == pa_async_log(cfg, l, v, kb, t, lock_floor(lk), true));
    } else {
        assert(lock_floor(lk) == cfg.c[t].initial_floor);
        lemma_pa_rec_lk(cfg, i, l, w, kb, lk, bb, primary);
        assert(pa_rec_log(cfg, l, w, kb, t, bb) == pa_rec_log(cfg, l, v, kb, t, bb));
        assert(pa_rec_mid(cfg, l, w, kb, t) == pa_rec_mid(cfg, l, v, kb, t));
    }
    let l2 = pfb_rec_log(cfg, l, v, t, m);
    let s2 = replay(l2);
    assert(pfb_log(cfg, l1, v, b, t, n + 1) == l2);
    assert(fb_view(cfg, w1, b, t, n + 1) == w_);
    lemma_extends_trans(log, l, l2);
    assert(pa_rec_frame(cfg, s, s2, k, t));
    assert(k != p);
    lemma_pfb_frame_step(cfg, s0, s, s2, k, t); // in a small context
    assert forall|kb2: Seq<u8>| !seg_among(cfg, t, b, n + 1, kb2) implies (#[trigger] w_.lock.dom().contains(kb2) == w1.lock.dom().contains(kb2))
        && (w1.lock.dom().contains(kb2) ==> w_.lock[kb2] == w1.lock[kb2]) by {
        assert(kb2 != kb) by { if kb2 == kb { assert(seg_among(cfg, t, b, n + 1, kb2)); } }
        assert(!seg_among(cfg, t, b, n, kb2)) by {
            if seg_among(cfg, t, b, n, kb2) { let y = choose|y: int| 0 <= y < n && fb_seg(cfg, t, #[trigger] b[y]) && b[y]->Put_1.0@ == kb2; assert(seg_among(cfg, t, b, n + 1, kb2)); }
        }
    }
    assert forall|y: int| 0 <= y < n + 1 && fb_seg(cfg, t, #[trigger] b[y]) implies w_.lock.dom().contains(b[y]->Put_1.0@) && w_.lock[b[y]->Put_1.0@] == b[y]->Put_2@ by {
        if y < n { assert(is_lock_put(b[y]) && is_lock_put(b[n])); assert(b[y]->Put_1.0@ != kb); }
    }
    assert(finv_view(cfg, w1, w_, b, t, n + 1));
    // `pfb_finv`'s conjuncts one by one
    assert(log_inv(cfg, i, l2) && fully_closed(l2) && extends(log, l2));
    assert(couple(cfg, i, w_, s2) && view_ok(w_) && store_facts(cfg, i, s2));
    assert(pfb_log(cfg, l1, v, b, t, n + 1) == l2 && fb_view(cfg, w1, b, t, n + 1) == w_);
    assert(pfb_finv(cfg, i, log, v, b, t, n + 1));
    assert(pfb_rec_mids(cfg, i, l, v, t, m));
}

/// One step of the fold (`lemma_onepc_fb_fstep`'s).
pub proof fn lemma_pfb_fstep(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, min_commit_ts: TimeStamp, n: int)
    requires
        pfb_pre(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts), pfb_prim_inv(cfg, i, log, v, b, start_ts.0 as int),
        0 <= n < b.len(), pfb_finv(cfg, i, log, v, b, start_ts.0 as int, n),
    ensures
        pfb_finv(cfg, i, log, v, b, start_ts.0 as int, n + 1),
        fb_seg(cfg, start_ts.0 as int, b[n]) ==>
            pfb_rec_mids(cfg, i, pfb_log(cfg, pfb_prim_log(cfg, log, v, b, start_ts.0 as int), v, b, start_ts.0 as int, n), v, start_ts.0 as int, b[n]),
{
    if fb_seg(cfg, start_ts.0 as int, b[n]) {
        lemma_pfb_fstep_seg(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts, n);
    } else {
        lemma_pfb_fstep_skip(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts, n);
    }
}

/// The fold.
pub proof fn lemma_pfb_fold(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, min_commit_ts: TimeStamp, n: int)
    requires pfb_pre(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts), 0 <= n <= b.len(),
    ensures pfb_prim_inv(cfg, i, log, v, b, start_ts.0 as int), pfb_finv(cfg, i, log, v, b, start_ts.0 as int, n),
    decreases n,
{
    let t = start_ts.0 as int;
    if n == 0 {
        lemma_pfb_prim(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts);
        let l1 = pfb_prim_log(cfg, log, v, b, t);
        let w1 = prim_view(cfg, v, b, t);
        assert(pfb_log(cfg, l1, v, b, t, 0) == l1);
        assert(fb_view(cfg, w1, b, t, 0) == w1);
        assert(finv_view(cfg, w1, w1, b, t, 0));
    } else {
        lemma_pfb_fold(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts, n - 1);
        lemma_pfb_fstep(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts, n - 1);
    }
}

// ---------------------------------------------------------------------------------------------------------------
// the composition
// ---------------------------------------------------------------------------------------------------------------

/// The store's segments of the primary.
pub open spec fn pfb_prim_sched(cfg: TCfg, sched: Seq<int>, v: MvccView, b: Seq<Modify>, t: int) -> Seq<int> {
    if !has_prim(cfg, b, t) { sched } else {
        let m = b[prim_x(cfg, b, t)];
        let kb = m->Put_1.0@;
        if lock_at(v, kb) is Some { pa_rec_sched(sched, cfg, v, kb, m->Put_2@) }
        else if lock_floor(put_lock(m)) > cfg.c[t].initial_floor { sched.push(0).push(0).push(0) }
        else { sched.push(0).push(0) }
    }
}

/// The store's segments of a fold record, and of the fold.
pub open spec fn pfb_rec_sched(sc: Seq<int>, cfg: TCfg, v: MvccView, t: int, m: Modify) -> Seq<int> {
    let kb = m->Put_1.0@;
    if raised_at(cfg, t, kb, put_lock(m)) { pa_async_sched(sc, v, kb) } else { pa_rec_sched(sc, cfg, v, kb, m->Put_2@) }
}
pub open spec fn pfb_sched(cfg: TCfg, s0: Seq<int>, v: MvccView, b: Seq<Modify>, t: int, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 { s0 } else {
        let sc = pfb_sched(cfg, s0, v, b, t, n - 1);
        if fb_seg(cfg, t, b[n - 1]) { pfb_rec_sched(sc, cfg, v, t, b[n - 1]) } else { sc }
    }
}

/// The history of a pessimistic one-phase write that fell back, and its schedule.
pub open spec fn onepc_pfb_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, t: int) -> Seq<Entry> {
    pfb_log(cfg, pfb_prim_log(cfg, log, v, b, t), v, b, t, b.len() as int)
}
pub open spec fn onepc_pfb_sched(cfg: TCfg, sched: Seq<int>, v: MvccView, b: Seq<Modify>, t: int) -> Seq<int> {
    pfb_sched(cfg, pfb_prim_sched(cfg, sched, v, b, t), v, b, t, b.len() as int)
}

/// The primary's segments compose: the conversion's (`lemma_pa_rec_composed`), or the amend's `AcquirePessimistic`,
/// `PrewritePessimistic` and `PushMin`; the transaction begun.
pub proof fn lemma_pfb_prim_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>,
    v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, min_commit_ts: TimeStamp)
    requires
        store_composed(cfg, si, log, env, others, sched), pfb_pre(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts),
        begun(env, start_ts.0 as int),
    ensures store_composed(cfg, si, pfb_prim_log(cfg, log, v, b, start_ts.0 as int), env, others, pfb_prim_sched(cfg, sched, v, b, start_ts.0 as int)),
{
    let t = start_ts.0 as int;
    let p = cfg.c[t].primary;
    lemma_pfb_prim(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts);
    if has_prim(cfg, b, t) {
        let m = b[prim_x(cfg, b, t)];
        let kb = m->Put_1.0@;
        let l = put_lock(m);
        if lock_at(v, kb) is Some {
            assert(kid(kb) == p);
            lemma_pa_rec_composed(cfg, si, log, env, others, sched, v, kb, t, m->Put_2@);
        } else {
            let label1 = acquire_label(p, t, t);
            let label2 = prewrite_pess_label(p, t);
            let la = action_seg(cfg, log, label1);
            let lb = action_seg(cfg, la, label2);
            lemma_ev_acquire(cfg, si, log, env, others, sched, p, t, t);
            lemma_store_segment(cfg, si, log, env, others, sched, label1);
            lemma_store_segment(cfg, si, la, env, others, sched.push(0), label2);
            if lock_floor(l) > cfg.c[t].initial_floor {
                lemma_ev_push(cfg, si, lb, env, others, sched.push(0).push(0), t, lock_floor(l));
                lemma_store_segment(cfg, si, lb, env, others, sched.push(0).push(0), push_label(t, lock_floor(l)));
            }
        }
    }
}

/// The fold's segments compose: a two-phase record's (`lemma_pa_rec_composed`), or a raised one's
/// `PrewritePessimisticAsync` with `fallen_back` witnessed by the primary (the amend's `AcquirePessimistic` first).
pub proof fn lemma_pfb_fold_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>,
    v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, min_commit_ts: TimeStamp, n: int)
    requires
        store_composed(cfg, si, log, env, others, sched), pfb_pre(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts),
        begun(env, start_ts.0 as int), 0 <= n <= b.len(),
    ensures ({
        let t = start_ts.0 as int;
        store_composed(cfg, si, pfb_log(cfg, pfb_prim_log(cfg, log, v, b, t), v, b, t, n), env, others,
            pfb_sched(cfg, pfb_prim_sched(cfg, sched, v, b, t), v, b, t, n))
    }),
    decreases n,
{
    let t = start_ts.0 as int;
    let p = cfg.c[t].primary;
    let l1 = pfb_prim_log(cfg, log, v, b, t);
    let ps = pfb_prim_sched(cfg, sched, v, b, t);
    if n == 0 {
        lemma_pfb_prim_composed(cfg, si, log, env, others, sched, v, b, ms, start_ts, primary, min_commit_ts);
    } else {
        lemma_pfb_fold_composed(cfg, si, log, env, others, sched, v, b, ms, start_ts, primary, min_commit_ts, n - 1);
        lemma_pfb_fold(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts, n - 1);
        lemma_pfb_fstep(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts, n - 1);
        let l = pfb_log(cfg, l1, v, b, t, n - 1);
        let sc = pfb_sched(cfg, ps, v, b, t, n - 1);
        let m = b[n - 1];
        if fb_seg(cfg, t, m) {
            let kb = m->Put_1.0@;
            let k = kid(kb);
            let lk = put_lock(m);
            assert(pfb_entry_ok(cfg, si, v, m, start_ts, primary));
            if raised_at(cfg, t, kb, lk) {
                let min = lock_floor(lk);
                let label = prewrite_pess_async_label(k, t, min, true);
                assert(cfg.c[t].keys.contains(p)) by { reveal(store_composed); assert(crate::protocol::TiKV::model::config_ok(cfg.c)); }
                assert(crate::ports::tikv::surface::pess_async::pa_fb_witness(replay(l), p, t));
                if lock_at(v, kb) is Some {
                    assert(pfb_rec_log(cfg, l, v, t, m) == action_seg(cfg, l, label));
                    lemma_ev_prewrite_pess_async(cfg, si, l, env, others, sc, k, t, min, true, p);
                    lemma_store_segment(cfg, si, l, env, others, sc, label);
                } else {
                    let label1 = acquire_label(k, t, t);
                    let la = pa_async_mid(cfg, l, kb, t);
                    assert(la == action_seg(cfg, l, label1));
                    lemma_ev_acquire(cfg, si, l, env, others, sc, k, t, t);
                    lemma_store_segment(cfg, si, l, env, others, sc, label1);
                    assert(pfb_rec_log(cfg, l, v, t, m) == action_seg(cfg, la, label));
                    // the witness kept by the acquire of another key
                    assert(k != p);
                    assert(crate::ports::tikv::surface::pess_async::pa_fb_witness(replay(la), p, t));
                    lemma_ev_prewrite_pess_async(cfg, si, la, env, others, sc.push(0), k, t, min, true, p);
                    lemma_store_segment(cfg, si, la, env, others, sc.push(0), label);
                }
            } else {
                lemma_pa_rec_composed(cfg, si, l, env, others, sc, v, kb, t, m->Put_2@);
            }
        }
    }
}

/// A pessimistic one-phase command that fell back, as its certificate states it (the chain with its fallback step, the
/// batch the chain's last state), is the history `onepc_pfb_log` (`lemma_onepc_fb_write`'s): it composes with the
/// environment, and the view the batch leaves is coupled with it. The host's premises: the request's
/// (`onepc_p_chain_pre`), the whole transaction in the request, the transaction begun, and `onepc_fb_wrote` (the
/// fallback's record, as for the optimistic one). No fence and no `!cancelled`: a fallback decides nothing.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_onepc_pfb_write(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp,
    fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        store_composed(cfg, si, log, env, others, sched), store_inv(cfg, si, log, v),
        onepc_p_chain_pre(cfg, si, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs),
        fb < ms.len(), onepc_fb_wrote(ms, fb, states, pends, outs), onepc_req_cover(cfg, ms, start_ts.0 as int),
        begun(env, start_ts.0 as int),
    ensures ({
        let t = start_ts.0 as int;
        let b = states.last();
        let l2 = onepc_pfb_log(cfg, log, v, b, t);
        &&& store_composed(cfg, si, l2, env, others, onepc_pfb_sched(cfg, sched, v, b, t))
        &&& store_inv(cfg, si, l2, view_after(v, b))
        &&& pinv_frame(replay(log), replay(l2))
        &&& locks_frame(replay(log), replay(l2), t)
        &&& prim_held_p(cfg, replay(l2), t)
        &&& extends(log, l2)
    }),
{
    let t = start_ts.0 as int;
    let p = cfg.c[t].primary;
    let len = ms.len() as int;
    let b = states.last();
    assert(states.len() == len + 1 && b == states[len]);
    lemma_pfb_chain_to(cfg, si, v, replay(log), ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs, len);
    assert(pp_premises(cfg, si, ms, start_ts, primary, ttl, min_commit_ts, fut));
    // the primary: a key of the request, so its record is in the batch or the transaction's own prewrite lock is there
    assert(cfg.c[t].keys.contains(p)) by { reveal(store_composed); assert(crate::protocol::TiKV::model::config_ok(cfg.c)); }
    let jp = choose|j: int| 0 <= j < ms.len() && kid((#[trigger] ms[j]).spec_key().0@) == p;
    let kbp = ms[jp].spec_key().0@;
    assert(muts_hosted(cfg, si, ms, t));
    assert(is_encoded(kbp) && mine(cfg, si, kid(kbp)));
    axiom_kid(kbp);
    assert(kof(p) == kbp);
    if lock_put_at(b, kbp) {
        let x = choose|x: int| 0 <= x < b.len() && is_lock_put(#[trigger] b[x]) && b[x]->Put_1.0@ == kbp;
        assert(has_prim(cfg, b, t));
    } else {
        assert(own_lock(v, kbp, start_ts) && lock_at(v, kbp).unwrap().lock_type != LockType::Pessimistic);
        assert(lock_txn(lock_at(v, kof(p)).unwrap()) == t);
        assert(own_classic(v, kof(p), start_ts)); // `prim_not_async`
    }
    assert(pfb_pre(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts));
    lemma_pfb_fold(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts, b.len() as int);
    lemma_pfb_fold_composed(cfg, si, log, env, others, sched, v, b, ms, start_ts, primary, min_commit_ts, b.len() as int);
    // the view the batch leaves is the history's end on the lock and write families
    let w1 = prim_view(cfg, v, b, t);
    let w = fb_view(cfg, w1, b, t, b.len() as int);
    let vf = view_after(v, b);
    assert(defaults_or_locks(b)) by {
        assert forall|x: int| 0 <= x < b.len() implies (#[trigger] b[x]) is Put && (b[x]->Put_0@ == CF_DEFAULT@ || b[x]->Put_0@ == CF_LOCK@) by {
            assert(pfb_entry_ok(cfg, si, v, b[x], start_ts, primary));
        }
    }
    lemma_fb_view(v, b);
    assert forall|kb: Seq<u8>| #[trigger] vf.lock.dom().contains(kb) == w.lock.dom().contains(kb)
        && (vf.lock.dom().contains(kb) ==> vf.lock[kb] == w.lock[kb]) by {
        if lock_put_at(b, kb) {
            let x = choose|x: int| 0 <= x < b.len() && is_lock_put(#[trigger] b[x]) && b[x]->Put_1.0@ == kb;
            assert(vf.lock.dom().contains(kb) && vf.lock[kb] == b[x]->Put_2@);
            if fb_seg(cfg, t, b[x]) {
                assert(w.lock.dom().contains(kb) && w.lock[kb] == b[x]->Put_2@);
            } else {
                assert(has_prim(cfg, b, t));
                let xp = prim_x(cfg, b, t);
                assert(pfb_entry_ok(cfg, si, v, b[x], start_ts, primary) && pfb_entry_ok(cfg, si, v, b[xp], start_ts, primary));
                assert(b[xp]->Put_1.0@ == kb) by {
                    if b[xp]->Put_1.0@ != kb { lemma_kid_distinct(b[xp]->Put_1.0@, kb); }
                }
                assert(xp == x) by { if xp != x { assert(is_lock_put(b[xp]) && is_lock_put(b[x])); } }
                assert(!seg_among(cfg, t, b, b.len() as int, kb)) by {
                    if seg_among(cfg, t, b, b.len() as int, kb) {
                        let y = choose|y: int| 0 <= y < b.len() && fb_seg(cfg, t, #[trigger] b[y]) && b[y]->Put_1.0@ == kb;
                    }
                }
                assert(w1.lock.dom().contains(kb) && w1.lock[kb] == b[x]->Put_2@);
            }
        } else {
            assert(!seg_among(cfg, t, b, b.len() as int, kb)) by {
                if seg_among(cfg, t, b, b.len() as int, kb) {
                    let y = choose|y: int| 0 <= y < b.len() && fb_seg(cfg, t, #[trigger] b[y]) && b[y]->Put_1.0@ == kb;
                    assert(lock_put_at(b, kb));
                }
            }
            if has_prim(cfg, b, t) {
                let xp = prim_x(cfg, b, t);
                assert(b[xp]->Put_1.0@ != kb);
            }
        }
    }
    assert(vf.lock =~= w.lock);
    assert(vf.write == w.write);
    let l2 = onepc_pfb_log(cfg, log, v, b, t);
    lemma_couple_lock_write(cfg, si, w, vf, replay(l2));
    lemma_view_ok_lock_write(w, vf);
}

} // verus!

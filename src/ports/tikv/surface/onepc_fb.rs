//! [1PC-3c] A one-phase write that fell back (roadmap §5, 1PC-3c). At the fallback step TiKV writes the failing key's
//! classic record (on `CommitTsTooLarge`), then the pending locks as classic records that keep their computed minima
//! (`fallback_1pc_locks`), and prewrites the later keys classically. The history certified for the batch: the primary's
//! `Prewrite` first (with `PushMin` to its record's minimum when that is above the initial floor), then each other lock
//! record in the batch's order — `Prewrite` for a record at the initial floor, `PrewriteAsync{t, k, min}` with
//! `fallen_back` for a raised one (`raised_classic`, the Couple's widening of 1PC-3a), witnessed by the primary, which
//! the transaction holds without a minimum.

use vstd::prelude::*;
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, TLabel, Entry, local_guard, local_apply, local_cert, replay, log_inv, fully_closed,
    action_seg, lemma_action_seg, primary_home};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, lock_of, lock_enc, axiom_lock_enc, axiom_kid, axiom_kof, axiom_with_ts, enc_key,
    axiom_enc_dec, short_len};
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok, TTL_BOUND, key_same, lock_marks_ok,
    lemma_lock_marks_classic, lemma_lock_marks_of_key_same};
use crate::ports::tikv::surface::couple::{mine, lock_floor, is_data_lock, couple, store_facts, lock_txn, lock_record_ok, view_after,
    apply_modify, installs, rolls_back, plain_rollback, has_min, raised_classic, prewrite_view, prewrite_async_label, prewrite_async_ev,
    lock_record_async_ok, lemma_prewrite_async_cert, prewrite_label, prewrite_ev, lemma_prewrite_cert};
use crate::ports::tikv::surface::segments::{lemma_prewrite_keeps_facts, lemma_prewrite_async_keeps_facts};
use crate::ports::tikv::surface::abort::{push_label, push_view, lemma_push_segment};
use crate::ports::tikv::surface::onepc::{pinv_frame, pinv_pushed, onepc_req_cover, locks_frame};
use crate::ports::tikv::surface::compose_bridge::{store_composed, begun, lemma_ev_prewrite, lemma_ev_prewrite_async, lemma_ev_push,
    lemma_store_segment};
use crate::ports::tikv::surface::store::store_inv;
use crate::ports::tikv::surface::segments::{lemma_couple_lock_write, lemma_view_ok_lock_write, extends, lemma_extends_refl, lemma_extends_trans,
    lemma_action_seg_extends};
use crate::ports::tikv::txn_types::{LockType, LastChange};
use crate::ports::tikv::surface::segments::{muts_hosted, floor_of, is_data_mutation, lemma_lock_shape_ok, lemma_kid_distinct};
use crate::ports::tikv::surface::onepc::{onepc_chain_pre, lemma_onepc_chain_to, chain_pend, defaults_only, pend_entry_ok, virt_lock,
    onepc_muts_ok, own_async_sec, prim_not_async, key_among, distinct_keys};
use crate::ports::tikv::storage::txn::{prewrite_facts, prewrite_step, prewrite_step_1pc, lock_batch, lock_shape, lock_type_of, too_large};
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain_1pc, classic_of_pending};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::txn_types::{Key, Lock, Mutation, OldValue, TimeStamp};
use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_WRITE, CF_DEFAULT};

verus! {

broadcast use axiom_lock_enc, axiom_with_ts, axiom_kof, crate::ports::tikv::surface::state_match::lemma_couple_format;

// ---------------------------------------------------------------------------------------------------------------
// the batch
// ---------------------------------------------------------------------------------------------------------------

/// A lock record entry.
pub open spec fn is_lock_put(m: Modify) -> bool { m is Put && m->Put_0@ == CF_LOCK@ }

/// `kb` has a lock record in the batch.
pub open spec fn lock_put_at(b: Seq<Modify>, kb: Seq<u8>) -> bool {
    exists|x: int| 0 <= x < b.len() && is_lock_put(#[trigger] b[x]) && b[x]->Put_1.0@ == kb
}

/// The transaction's own lock at the snapshot (what a duplicate step meets).
pub open spec fn own_lock(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp) -> bool {
    lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts
}

/// The transaction's own classic lock at the snapshot.
pub open spec fn own_classic(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp) -> bool {
    own_lock(v, kb, start_ts) && !lock_at(v, kb).unwrap().use_async_commit
}

/// A lock record the fallback writes at `kb`: the key's prewrite facts at the snapshot, a classic record of the
/// transaction naming the request's primary, with the key's kind and a floor at least the initial one.
pub open spec fn fb_lock_ok(cfg: TCfg, i: int, v: MvccView, kb: Seq<u8>, l: Lock, start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    let t = start_ts.0 as int;
    &&& is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb))
    &&& prewrite_facts(v, kb, start_ts)
    &&& lock_record_ok(l) && l.ts == start_ts && l.primary@ == primary
    &&& (is_data_lock(l) <==> cfg.c[t].data_keys.contains(kid(kb)))
    &&& lock_floor(l) >= cfg.c[t].initial_floor
}

/// An entry of the batch: a long value, or a lock record with its facts.
pub open spec fn fb_entry_ok(cfg: TCfg, i: int, v: MvccView, m: Modify, start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    &&& m is Put
    &&& m->Put_0@ == CF_DEFAULT@ || (m->Put_0@ == CF_LOCK@ && lock_of(m->Put_2@) is Some
        && fb_lock_ok(cfg, i, v, m->Put_1.0@, lock_of(m->Put_2@).unwrap(), start_ts, primary))
}

/// The lock records are on distinct keys.
pub open spec fn lock_keys_distinct(b: Seq<Modify>) -> bool {
    forall|x1: int, x2: int| 0 <= x1 < b.len() && 0 <= x2 < b.len() && x1 != x2 && is_lock_put(#[trigger] b[x1]) && is_lock_put(#[trigger] b[x2])
        ==> b[x1]->Put_1.0@ != b[x2]->Put_1.0@
}

/// The lock records are on keys of the first `n` mutations.
pub open spec fn lock_keys_among(b: Seq<Modify>, ms: Seq<Mutation>, n: int) -> bool {
    forall|x: int| 0 <= x < b.len() && is_lock_put(#[trigger] b[x]) ==> exists|j: int| 0 <= j < n && b[x]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@
}

pub open spec fn fb_batch_ok(cfg: TCfg, i: int, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, n: int, start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    &&& forall|x: int| 0 <= x < b.len() ==> #[trigger] fb_entry_ok(cfg, i, v, b[x], start_ts, primary)
    &&& lock_keys_distinct(b) && lock_keys_among(b, ms, n)
}

/// Each of the first `n` mutations' keys has a lock record in the batch or the transaction's own lock.
pub open spec fn fb_covered(v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, n: int, start_ts: TimeStamp) -> bool {
    forall|j: int| 0 <= j < n ==> lock_put_at(b, (#[trigger] ms[j]).spec_key().0@) || own_lock(v, ms[j].spec_key().0@, start_ts)
}

/// [1PC-3c] What the action's contract leaves open (host-contract §3.z, as `prewrite_fallback_wrote` for the async
/// fallback): the fallback step that reports `CommitTsTooLarge` wrote its classic record (`write_lock` puts the record,
/// then returns the error), and no later step reports it (under two-phase commit `write_lock` computes no minimum).
pub open spec fn onepc_fb_wrote(ms: Seq<Mutation>, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    &&& too_large(outs[fb]) ==> states[fb + 1].len() > states[fb].len() + pends[fb].len()
    &&& forall|j: int| fb < j < ms.len() ==> !too_large(#[trigger] outs[j])
}

/// A batch's prefix keeps its lock records.
pub proof fn lemma_put_at_extend(old: Seq<Modify>, new: Seq<Modify>)
    requires old.len() <= new.len(), forall|x: int| 0 <= x < old.len() ==> new[x] == old[x],
    ensures forall|kb: Seq<u8>| #[trigger] lock_put_at(old, kb) ==> lock_put_at(new, kb),
{
    assert forall|kb: Seq<u8>| #[trigger] lock_put_at(old, kb) implies lock_put_at(new, kb) by {
        let x = choose|x: int| 0 <= x < old.len() && is_lock_put(#[trigger] old[x]) && old[x]->Put_1.0@ == kb;
        assert(new[x] == old[x]);
    }
}

/// A classic lock batch of mutation `n` appended: its entries a long value and a lock record with its facts, on a key
/// none of the earlier mutations has.
pub proof fn lemma_fb_push_lock(cfg: TCfg, i: int, v: MvccView, old: Seq<Modify>, new: Seq<Modify>, ms: Seq<Mutation>, n: int,
    start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64)
    requires
        fb_batch_ok(cfg, i, v, old, ms, n, start_ts, primary), 0 <= n < ms.len(),
        lock_batch(old, new, ms[n].spec_key().0@, lock_type_of(ms[n]).unwrap(), primary, start_ts, ttl, ms[n].spec_value(), txn_size,
            min_commit_ts, txn_source),
        prewrite_facts(v, ms[n].spec_key().0@, start_ts),
        muts_hosted(cfg, i, ms, start_ts.0 as int), !(ms[n] is CheckNotExists),
        start_ts.0 > 0, ttl < TTL_BOUND, floor_of(start_ts, min_commit_ts) == cfg.c[start_ts.0 as int].initial_floor,
    ensures
        fb_batch_ok(cfg, i, v, new, ms, n + 1, start_ts, primary),
        old.len() <= new.len(), forall|x: int| 0 <= x < old.len() ==> new[x] == old[x],
        lock_put_at(new, ms[n].spec_key().0@),
{
    let t = start_ts.0 as int;
    let kb = ms[n].spec_key().0@;
    let m = ms[n];
    let n0 = old.len() as int;
    let lk = new.len() - 1;
    assert(new[lk] is Put && new[lk]->Put_0@ == CF_LOCK@ && new[lk]->Put_1.0@ == kb);
    let l = lock_of(new[lk]->Put_2@).unwrap();
    lemma_lock_shape_ok(l, m, primary, start_ts, ttl, txn_size, min_commit_ts, txn_source);
    assert(is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb)) && (is_data_mutation(m) <==> cfg.c[t].data_keys.contains(kid(kb))));
    assert(fb_lock_ok(cfg, i, v, kb, l, start_ts, primary));
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|x: int| 0 <= x < old.len() implies new[x] == old[x] by {}
    assert forall|x: int| 0 <= x < new.len() implies #[trigger] fb_entry_ok(cfg, i, v, new[x], start_ts, primary) by {
        if x < n0 { assert(new[x] == old[x]); }
    }
    // the new key is none of the earlier mutations': the earlier lock records are elsewhere
    assert forall|x1: int, x2: int| 0 <= x1 < new.len() && 0 <= x2 < new.len() && x1 != x2 && is_lock_put(#[trigger] new[x1]) && is_lock_put(#[trigger] new[x2])
        implies new[x1]->Put_1.0@ != new[x2]->Put_1.0@ by {
        if x1 < n0 && x2 < n0 {
            assert(new[x1] == old[x1] && new[x2] == old[x2]);
        } else if x1 < n0 {
            assert(x2 == lk);
            assert(new[x1] == old[x1]);
            let j = choose|j: int| 0 <= j < n && old[x1]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@;
            assert(ms[j].spec_key().0@ != ms[n].spec_key().0@);
        } else if x2 < n0 {
            assert(x1 == lk);
            assert(new[x2] == old[x2]);
            let j = choose|j: int| 0 <= j < n && old[x2]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@;
            assert(ms[j].spec_key().0@ != ms[n].spec_key().0@);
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

/// The fallback step and the pending locks' classic records: the failing key's record (`CommitTsTooLarge`), or its own
/// classic lock (a duplicate reporting no minimum); then a classic record per pending lock.
pub proof fn lemma_onepc_fb_base(cfg: TCfg, i: int, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        onepc_chain_pre(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs),
        fb < ms.len(), onepc_fb_wrote(ms, fb, states, pends, outs),
    ensures
        fb_batch_ok(cfg, i, v, states[fb + 1], ms, fb + 1, start_ts, primary),
        fb_covered(v, states[fb + 1], ms, fb + 1, start_ts),
{
    let t = start_ts.0 as int;
    lemma_onepc_chain_to(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, fb);
    let pend = pends[fb];
    let s0 = states[fb];
    let kb = ms[fb].spec_key().0@;
    let m = ms[fb];
    let r = outs[fb];
    assert(too_large(r) || (r is Ok && r.unwrap().0.0 == 0));
    let mid = choose|mid: Seq<Modify>| #[trigger] prewrite_step_1pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
        s0, mid, pend, pend, r) && classic_of_pending(mid, states[fb + 1], pend);
    let nm = mid.len() as int;
    let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
    assert(!(m is CheckNotExists) && !(m is SharedLock));
    // the fallback step: its classic record, or the transaction's own classic lock
    let wrote = too_large(r);
    if wrote {
        assert(states[fb + 1].len() == nm + pend.len());
        assert(nm > s0.len());
        assert(!own && prewrite_facts(v, kb, start_ts)
            && lock_batch(s0, mid, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source));
    } else {
        assert(r is Ok);
        assert(own) by {
            if !own {
                if m is CheckNotExists { } else { assert(pend.len() == pend.len() + 1); }
            }
        }
        assert(!lock_at(v, kb).unwrap().use_async_commit) by {
            if lock_at(v, kb).unwrap().use_async_commit { assert(v.lock.dom().contains(kb)); }
        }
        assert(mid == s0);
    }
    // the batch after the step: long values, then the step's record
    let mn = mid;
    assert(fb_batch_ok(cfg, i, v, s0, ms, fb, start_ts, primary)) by {
        assert forall|x: int| 0 <= x < s0.len() implies #[trigger] fb_entry_ok(cfg, i, v, s0[x], start_ts, primary) by {}
        assert forall|x1: int, x2: int| 0 <= x1 < s0.len() && 0 <= x2 < s0.len() && x1 != x2 && is_lock_put(#[trigger] s0[x1]) && is_lock_put(#[trigger] s0[x2])
            implies s0[x1]->Put_1.0@ != s0[x2]->Put_1.0@ by { assert(CF_DEFAULT@ != CF_LOCK@); }
        assert forall|x: int| 0 <= x < s0.len() && is_lock_put(#[trigger] s0[x]) implies
            exists|j: int| 0 <= j < fb && s0[x]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@ by { assert(CF_DEFAULT@ != CF_LOCK@); }
    }
    if wrote {
        lemma_fb_push_lock(cfg, i, v, s0, mid, ms, fb, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source);
    } else {
        assert(fb_batch_ok(cfg, i, v, mid, ms, fb + 1, start_ts, primary)) by {
            assert forall|x: int| 0 <= x < mid.len() && is_lock_put(#[trigger] mid[x]) implies
                exists|j: int| 0 <= j < fb + 1 && mid[x]->Put_1.0@ == (#[trigger] ms[j]).spec_key().0@ by { assert(CF_DEFAULT@ != CF_LOCK@); }
        }
    }
    // the lock records of `mid`: the step's at most, at the failing key
    assert forall|x: int| 0 <= x < nm && is_lock_put(#[trigger] mid[x]) implies mid[x]->Put_1.0@ == kb by {
        assert(CF_DEFAULT@ != CF_LOCK@);
        if x < s0.len() { } else { assert(wrote); }
    }
    // the pending locks' classic records: each at an earlier step's key
    let b = states[fb + 1];
    assert forall|q: int| 0 <= q < pend.len() implies (#[trigger] pend[q]).0.0@ != kb && exists|j: int| #![trigger ms[j]] 0 <= j < fb
        && pend[q].0.0@ == ms[j].spec_key().0@ by {
        let j = choose|j: int| #![trigger ms[j]] 0 <= j < fb && pend[q].0.0@ == ms[j].spec_key().0@ && outs[j] is Ok
            && lock_floor(pend[q].1) == outs[j].unwrap().0.0 as int;
        assert(ms[j].spec_key().0@ != ms[fb].spec_key().0@);
    }
    assert forall|q: int| 0 <= q < pend.len() implies (#[trigger] b[nm + q]) is Put && b[nm + q]->Put_0@ == CF_LOCK@
        && b[nm + q]->Put_1.0@ == pend[q].0.0@ && lock_of(b[nm + q]->Put_2@) == Some(Lock { use_one_pc: false, ..pend[q].1 })
        && fb_lock_ok(cfg, i, v, pend[q].0.0@, Lock { use_one_pc: false, ..pend[q].1 }, start_ts, primary) by {
        assert(pend_entry_ok(cfg, i, v, pend[q], start_ts, primary));
        let l = pend[q].1;
        let lc = Lock { use_one_pc: false, ..l };
        assert(crate::ports::tikv::surface::couple::lock_record_async_ok(virt_lock(l)));
        assert(lock_record_ok(lc));
        assert(lock_floor(lc) == lock_floor(l));
        assert(is_data_lock(lc) == is_data_lock(l));
    }
    assert(pend.len() <= fb);
    assert forall|x: int| 0 <= x < b.len() implies #[trigger] fb_entry_ok(cfg, i, v, b[x], start_ts, primary) by {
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
    // the cover: a pending key's classic record, or the own async lock; the failing key's record or own lock
    assert forall|j: int| 0 <= j < fb + 1 implies lock_put_at(b, (#[trigger] ms[j]).spec_key().0@) || own_lock(v, ms[j].spec_key().0@, start_ts) by {
        if j < fb {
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

/// The classic steps after the fallback, folded: each wrote its record (a long value and a lock record) or met the
/// transaction's own lock.
pub proof fn lemma_onepc_fb_chain_to(cfg: TCfg, i: int, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int)
    requires
        onepc_chain_pre(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs),
        fb < ms.len(), onepc_fb_wrote(ms, fb, states, pends, outs),
        fb + 1 <= n <= ms.len(),
    ensures
        fb_batch_ok(cfg, i, v, states[n], ms, n, start_ts, primary),
        fb_covered(v, states[n], ms, n, start_ts),
    decreases n,
{
    let t = start_ts.0 as int;
    if n == fb + 1 {
        lemma_onepc_fb_base(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs);
    } else {
        lemma_onepc_fb_chain_to(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, n - 1);
        let j = n - 1;
        let kb = ms[j].spec_key().0@;
        let m = ms[j];
        let r = outs[j];
        let old = states[j];
        let new = states[j + 1];
        assert(prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, old, new, r));
        assert(!too_large(r) && (r is Ok || too_large(r)));
        assert(!(m is CheckNotExists) && !(m is SharedLock));
        let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
        if own {
            assert(new == old);
            assert(fb_batch_ok(cfg, i, v, new, ms, n, start_ts, primary)) by {
                assert forall|x: int| 0 <= x < new.len() && is_lock_put(#[trigger] new[x]) implies
                    exists|j2: int| 0 <= j2 < n && new[x]->Put_1.0@ == (#[trigger] ms[j2]).spec_key().0@ by {
                    let j2 = choose|j2: int| 0 <= j2 < n - 1 && old[x]->Put_1.0@ == (#[trigger] ms[j2]).spec_key().0@;
                }
            }
            assert(own_lock(v, kb, start_ts));
        } else {
            assert(prewrite_facts(v, kb, start_ts)
                && lock_batch(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source));
            lemma_fb_push_lock(cfg, i, v, old, new, ms, j, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source);
            lemma_put_at_extend(old, new);
        }
        assert forall|j2: int| 0 <= j2 < n implies lock_put_at(new, (#[trigger] ms[j2]).spec_key().0@) || own_lock(v, ms[j2].spec_key().0@, start_ts) by {
            if j2 < j {
                assert(lock_put_at(old, ms[j2].spec_key().0@) || own_lock(v, ms[j2].spec_key().0@, start_ts));
            }
        }
    }
}

/// The view a batch of long values and lock records on distinct keys leaves: the records untouched, each lock record at
/// its key, the other keys' locks as they were.
pub open spec fn defaults_or_locks(b: Seq<Modify>) -> bool {
    forall|x: int| 0 <= x < b.len() ==> (#[trigger] b[x]) is Put && (b[x]->Put_0@ == CF_DEFAULT@ || b[x]->Put_0@ == CF_LOCK@)
}

pub proof fn lemma_fb_view(v: MvccView, b: Seq<Modify>)
    requires defaults_or_locks(b), lock_keys_distinct(b),
    ensures
        view_after(v, b).write == v.write,
        forall|kb: Seq<u8>| !lock_put_at(b, kb) ==> (#[trigger] view_after(v, b).lock.dom().contains(kb) == v.lock.dom().contains(kb))
            && (v.lock.dom().contains(kb) ==> view_after(v, b).lock[kb] == v.lock[kb]),
        forall|x: int| 0 <= x < b.len() && is_lock_put(#[trigger] b[x]) ==> view_after(v, b).lock.dom().contains(b[x]->Put_1.0@)
            && view_after(v, b).lock[b[x]->Put_1.0@] == b[x]->Put_2@,
    decreases b.len(),
{
    if b.len() > 0 {
        let b0 = b.drop_last();
        let n = b.len() - 1;
        assert forall|x: int| 0 <= x < b0.len() implies (#[trigger] b0[x]) is Put && (b0[x]->Put_0@ == CF_DEFAULT@ || b0[x]->Put_0@ == CF_LOCK@) by {
            assert(b0[x] == b[x]);
        }
        assert forall|x1: int, x2: int| 0 <= x1 < b0.len() && 0 <= x2 < b0.len() && x1 != x2 && is_lock_put(#[trigger] b0[x1]) && is_lock_put(#[trigger] b0[x2])
            implies b0[x1]->Put_1.0@ != b0[x2]->Put_1.0@ by { assert(b0[x1] == b[x1] && b0[x2] == b[x2]); }
        lemma_fb_view(v, b0);
        let w0 = view_after(v, b0);
        let w = view_after(v, b);
        let m = b[n];
        assert(b.last() == m);
        assert(w == apply_modify(w0, m));
        assert(CF_DEFAULT@ != CF_LOCK@ && CF_DEFAULT@ != CF_WRITE@ && CF_LOCK@ != CF_WRITE@);
        assert forall|kb: Seq<u8>| !lock_put_at(b, kb) implies (#[trigger] w.lock.dom().contains(kb) == v.lock.dom().contains(kb))
            && (v.lock.dom().contains(kb) ==> w.lock[kb] == v.lock[kb]) by {
            assert(!lock_put_at(b0, kb)) by {
                if lock_put_at(b0, kb) {
                    let x = choose|x: int| 0 <= x < b0.len() && is_lock_put(#[trigger] b0[x]) && b0[x]->Put_1.0@ == kb;
                    assert(b[x] == b0[x]);
                }
            }
            assert(w0.lock.dom().contains(kb) == v.lock.dom().contains(kb));
            if is_lock_put(m) {
                assert(m->Put_1.0@ != kb) by { if m->Put_1.0@ == kb { assert(is_lock_put(b[n]) && b[n]->Put_1.0@ == kb); } }
                assert(w.lock == w0.lock.insert(m->Put_1.0@, m->Put_2@));
            } else {
                assert(w.lock == w0.lock);
            }
        }
        assert forall|x: int| 0 <= x < b.len() && is_lock_put(#[trigger] b[x]) implies w.lock.dom().contains(b[x]->Put_1.0@)
            && w.lock[b[x]->Put_1.0@] == b[x]->Put_2@ by {
            if x < n {
                assert(b0[x] == b[x]);
                if is_lock_put(m) { assert(m->Put_1.0@ != b[x]->Put_1.0@); }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// a raised record: the async certificate on its twin
// ---------------------------------------------------------------------------------------------------------------

/// [1PC-3c] The Couple and `view_ok` read a raised classic record as they read its async twin (`virt_lock`): the same
/// transaction, floor, kind and primary, and a minimum either way (`has_min`: the async flag, or `raised_classic`).
pub proof fn lemma_raised_swap(cfg: TCfg, i: int, w: MvccView, s: Proj, kb: Seq<u8>, l: Lock, b: Seq<u8>)
    requires
        couple(cfg, i, prewrite_view(w, kb, lock_enc(virt_lock(l))), s), view_ok(prewrite_view(w, kb, lock_enc(virt_lock(l)))),
        lock_of(b) == Some(l), lock_record_ok(l), is_encoded(kb),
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
    assert forall|k2: int| #![auto] (lock_at(v2, kof(k2)) is Some) == (lock_at(v, kof(k2)) is Some)
        && (lock_at(v, kof(k2)) is Some ==> lock_txn(lock_at(v2, kof(k2)).unwrap()) == lock_txn(lock_at(v, kof(k2)).unwrap())
            && lock_floor(lock_at(v2, kof(k2)).unwrap()) == lock_floor(lock_at(v, kof(k2)).unwrap())
            && has_min(cfg, k2, lock_at(v2, kof(k2)).unwrap()) == has_min(cfg, k2, lock_at(v, kof(k2)).unwrap())
            && is_data_lock(lock_at(v2, kof(k2)).unwrap()) == is_data_lock(lock_at(v, kof(k2)).unwrap())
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
    // `view_ok`: the classic record's clauses at the key, the rest as in the twin's view
    assert forall|q: Seq<u8>| #[trigger] v2.lock.dom().contains(q) implies is_encoded(q) && {
        let l2 = lock_of(v2.lock[q]);
        &&& l2 is Some
        &&& l2.unwrap().lock_type != LockType::Shared
        &&& (l2.unwrap().lock_type == LockType::Pessimistic ==>
            !l2.unwrap().use_async_commit && l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0) // [T4c] the widened view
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

pub open spec fn put_lock(m: Modify) -> Lock { lock_of(m->Put_2@).unwrap() }

/// A record at a secondary above the initial floor: a raised one.
pub open spec fn raised_at(cfg: TCfg, t: int, kb: Seq<u8>, l: Lock) -> bool {
    kid(kb) != cfg.c[t].primary && lock_floor(l) > cfg.c[t].initial_floor
}

/// Entry `m` has a segment in the fold: a lock record off the primary (the primary's comes first).
pub open spec fn fb_seg(cfg: TCfg, t: int, m: Modify) -> bool { is_lock_put(m) && kid(m->Put_1.0@) != cfg.c[t].primary }

/// Its label: `PrewriteAsync` with `fallen_back` for a raised record, `Prewrite` otherwise.
pub open spec fn fb_label(cfg: TCfg, t: int, m: Modify) -> TLabel {
    if raised_at(cfg, t, m->Put_1.0@, put_lock(m)) { prewrite_async_label(kid(m->Put_1.0@), t, lock_floor(put_lock(m)), true) }
    else { prewrite_label(kid(m->Put_1.0@), t) }
}

pub open spec fn fb_log(cfg: TCfg, l0: Seq<Entry>, b: Seq<Modify>, t: int, n: int) -> Seq<Entry>
    decreases n,
{
    if n <= 0 { l0 } else {
        let l = fb_log(cfg, l0, b, t, n - 1);
        if fb_seg(cfg, t, b[n - 1]) { action_seg(cfg, l, fb_label(cfg, t, b[n - 1])) } else { l }
    }
}

pub open spec fn fb_view(cfg: TCfg, w0: MvccView, b: Seq<Modify>, t: int, n: int) -> MvccView
    decreases n,
{
    if n <= 0 { w0 } else {
        let w = fb_view(cfg, w0, b, t, n - 1);
        if fb_seg(cfg, t, b[n - 1]) { prewrite_view(w, b[n - 1]->Put_1.0@, b[n - 1]->Put_2@) } else { w }
    }
}

/// The batch's record at the primary.
pub open spec fn has_prim(cfg: TCfg, b: Seq<Modify>, t: int) -> bool {
    exists|x: int| 0 <= x < b.len() && is_lock_put(#[trigger] b[x]) && kid(b[x]->Put_1.0@) == cfg.c[t].primary
}
pub open spec fn prim_x(cfg: TCfg, b: Seq<Modify>, t: int) -> int {
    choose|x: int| 0 <= x < b.len() && is_lock_put(#[trigger] b[x]) && kid(b[x]->Put_1.0@) == cfg.c[t].primary
}

/// The primary's segments: `Prewrite` at the initial floor, then `PushMin` to the record's minimum when above it.
pub open spec fn prim_log(cfg: TCfg, log: Seq<Entry>, b: Seq<Modify>, t: int) -> Seq<Entry> {
    if !has_prim(cfg, b, t) { log } else {
        let l = put_lock(b[prim_x(cfg, b, t)]);
        let l1 = action_seg(cfg, log, prewrite_label(cfg.c[t].primary, t));
        if lock_floor(l) > cfg.c[t].initial_floor { action_seg(cfg, l1, push_label(t, lock_floor(l))) } else { l1 }
    }
}
pub open spec fn prim_view(cfg: TCfg, v: MvccView, b: Seq<Modify>, t: int) -> MvccView {
    if !has_prim(cfg, b, t) { v } else { prewrite_view(v, b[prim_x(cfg, b, t)]->Put_1.0@, b[prim_x(cfg, b, t)]->Put_2@) }
}

/// The transaction holds its primary without a minimum (`fb_witness`): what a raised record's `fallen_back` reads.
pub open spec fn prim_held(cfg: TCfg, s: Proj, t: int) -> bool {
    s.locks.dom().contains(cfg.c[t].primary) && s.locks[cfg.c[t].primary] == t && !s.mins.dom().contains(cfg.c[t].primary)
}

/// The premises of the fallback's history: the log certified with its view, the batch's facts, the client contracts
/// (the request's primary, its floor), and the primary's record in the batch or the transaction's own lock there.
pub open spec fn fb_pre(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, min_commit_ts: TimeStamp) -> bool
{
    let t = start_ts.0 as int;
    &&& log_inv(cfg, i, log) && fully_closed(log)
    &&& view_ok(v) && couple(cfg, i, v, replay(log)) && store_facts(cfg, i, replay(log))
    &&& fb_batch_ok(cfg, i, v, b, ms, ms.len() as int, start_ts, primary)
    &&& tx_known(cfg, t) && start_ts.0 > 0 && cfg.one_pc.contains(t)
    &&& !cfg.pessimistic.contains(t) // [DS-W4] an optimistic transaction: the primary's classic lock is no pessimistic lock
    &&& cfg.c[t].keys.contains(cfg.c[t].primary) // [DS-W4] the primary is a key of the transaction (`config_ok`)
    &&& floor_of(start_ts, min_commit_ts) == cfg.c[t].initial_floor
    &&& kid(enc_key(primary)) == cfg.c[t].primary && mine(cfg, i, cfg.c[t].primary)
    &&& has_prim(cfg, b, t) || own_classic(v, kof(cfg.c[t].primary), start_ts)
}

/// What the primary's segments establish.
pub open spec fn prim_inv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, t: int) -> bool {
    let l1 = prim_log(cfg, log, b, t);
    let w1 = prim_view(cfg, v, b, t);
    &&& log_inv(cfg, i, l1) && fully_closed(l1)
    &&& couple(cfg, i, w1, replay(l1)) && view_ok(w1) && store_facts(cfg, i, replay(l1))
    &&& pinv_frame(replay(log), replay(l1)) && pinv_pushed(replay(log), replay(l1), t)
    &&& prim_held(cfg, replay(l1), t)
    &&& w1.write == v.write
    &&& locks_frame(replay(log), replay(l1), t) // [1PC-4c]
    // the log after the primary's `Prewrite` (the composition extends the run segment by segment)
    &&& has_prim(cfg, b, t) ==> log_inv(cfg, i, action_seg(cfg, log, prewrite_label(cfg.c[t].primary, t)))
        && fully_closed(action_seg(cfg, log, prewrite_label(cfg.c[t].primary, t)))
}

/// The primary's segments: its record at the initial floor (`lemma_prewrite_cert`), pushed to its minimum
/// (`lemma_push_segment`); or the transaction's own classic lock there already.
#[verifier::spinoff_prover]
pub proof fn lemma_onepc_fb_prim(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, min_commit_ts: TimeStamp)
    requires fb_pre(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts),
    ensures prim_inv(cfg, i, log, v, b, start_ts.0 as int),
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
        assert(fb_entry_ok(cfg, i, v, m, start_ts, primary));
        assert(fb_lock_ok(cfg, i, v, kb, l, start_ts, primary));
        axiom_kid(kb);
        axiom_enc_dec(primary);
        axiom_kid(enc_key(primary));
        assert(kb == enc_key(primary));
        assert(kof(p) == kb);
        assert(!v.lock.dom().contains(kb)) by { if v.lock.dom().contains(kb) { assert(lock_of(v.lock[kb]) is Some); } }
        assert(!s.locks.dom().contains(p));
        assert(!s.mins.dom().contains(p));
        let label = prewrite_label(p, t);
        let l1 = action_seg(cfg, log, label);
        if lock_floor(l) > cfg.c[t].initial_floor {
            let l0 = Lock { min_commit_ts, ..l };
            let b0 = lock_enc(l0);
            assert(lock_floor(l0) == cfg.c[t].initial_floor);
            assert(lock_record_ok(l0));
            lemma_prewrite_cert(cfg, i, v, s, kb, l0, start_ts, b0);
            lemma_prewrite_keeps_facts(cfg, i, s, p, t);
            lemma_action_seg(cfg, i, log, label);
            let s1 = replay(l1);
            let v1 = prewrite_view(v, kb, b0);
            assert(lock_at(v1, kb) == Some(l0));
            assert(l == Lock { min_commit_ts: l.min_commit_ts, ..l0 });
            lemma_push_segment(cfg, i, l1, v1, kb, l0, l, bb);
            let l2 = action_seg(cfg, l1, push_label(t, lock_floor(l)));
            assert(l2 == prim_log(cfg, log, b, t));
            assert(v.lock.insert(kb, b0).insert(kb, bb) =~= v.lock.insert(kb, bb));
            assert(push_view(v1, kb, bb) == prim_view(cfg, v, b, t));
            let s2 = replay(l2);
            assert(pinv_frame(s, s2));
            assert forall|t2: int| t2 != t implies (#[trigger] s2.pushed.dom().contains(t2) == s.pushed.dom().contains(t2))
                && (s.pushed.dom().contains(t2) ==> s2.pushed[t2] == s.pushed[t2]) by {}
            assert(prim_held(cfg, s2, t));
            assert(locks_frame(s, s2, t)) by {
                assert forall|k: int| #[trigger] s2.mins.dom().contains(k) && s2.locks.dom().contains(k) implies
                    (s.mins.dom().contains(k) && s.locks.dom().contains(k) && s2.locks[k] == s.locks[k]) || s2.locks[k] == t by {
                    if k != p { assert(s1.locks.dom().contains(k) == s.locks.dom().contains(k)); }
                }
            }
        } else {
            assert(lock_floor(l) == cfg.c[t].initial_floor);
            lemma_prewrite_cert(cfg, i, v, s, kb, l, start_ts, bb);
            lemma_prewrite_keeps_facts(cfg, i, s, p, t);
            lemma_action_seg(cfg, i, log, label);
            assert(l1 == prim_log(cfg, log, b, t));
            let s1 = replay(l1);
            assert(pinv_frame(s, s1));
            assert forall|t2: int| t2 != t implies (#[trigger] s1.pushed.dom().contains(t2) == s.pushed.dom().contains(t2))
                && (s.pushed.dom().contains(t2) ==> s1.pushed[t2] == s.pushed[t2]) by {}
            assert(prim_held(cfg, s1, t));
            assert(locks_frame(s, s1, t)) by {
                assert forall|k: int| #[trigger] s1.mins.dom().contains(k) && s1.locks.dom().contains(k) implies
                    (s.mins.dom().contains(k) && s.locks.dom().contains(k) && s1.locks[k] == s.locks[k]) || s1.locks[k] == t by {}
            }
        }
    } else {
        assert(own_classic(v, kof(p), start_ts));
        assert(mine(cfg, i, p) && lock_at(v, kof(p)) is Some);
        let lk = lock_at(v, kof(p)).unwrap();
        assert(s.locks.dom().contains(p));
        assert(s.locks[p] == lock_txn(lk));
        assert(!has_min(cfg, p, lk));
        assert(prim_held(cfg, s, t));
        assert(locks_frame(s, s, t));
    }
}

/// `kb` is the key of a fold segment among the first `n` entries.
pub open spec fn seg_among(cfg: TCfg, t: int, b: Seq<Modify>, n: int, kb: Seq<u8>) -> bool {
    exists|y: int| 0 <= y < n && fb_seg(cfg, t, #[trigger] b[y]) && b[y]->Put_1.0@ == kb
}

/// The fold's view: the records as they were, each segment's record at its key, the other keys as they were.
pub open spec fn finv_view(cfg: TCfg, w1: MvccView, w: MvccView, b: Seq<Modify>, t: int, n: int) -> bool {
    &&& w.write == w1.write
    &&& forall|kb: Seq<u8>| !seg_among(cfg, t, b, n, kb) ==> (#[trigger] w.lock.dom().contains(kb) == w1.lock.dom().contains(kb))
        && (w1.lock.dom().contains(kb) ==> w.lock[kb] == w1.lock[kb])
    &&& forall|y: int| 0 <= y < n && fb_seg(cfg, t, #[trigger] b[y]) ==> w.lock.dom().contains(b[y]->Put_1.0@) && w.lock[b[y]->Put_1.0@] == b[y]->Put_2@
}

/// What the fold keeps.
pub open spec fn finv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, t: int, n: int) -> bool {
    let l1 = prim_log(cfg, log, b, t);
    let w1 = prim_view(cfg, v, b, t);
    let l2 = fb_log(cfg, l1, b, t, n);
    let w2 = fb_view(cfg, w1, b, t, n);
    &&& log_inv(cfg, i, l2) && fully_closed(l2)
    &&& couple(cfg, i, w2, replay(l2)) && view_ok(w2) && store_facts(cfg, i, replay(l2))
    &&& pinv_frame(replay(log), replay(l2)) && pinv_pushed(replay(log), replay(l2), t)
    &&& prim_held(cfg, replay(l2), t)
    &&& finv_view(cfg, w1, w2, b, t, n)
    &&& locks_frame(replay(log), replay(l2), t) // [1PC-4c]
}

/// One step of the fold: a record at the initial floor (`lemma_prewrite_cert`), or a raised one (the async certificate on
/// its twin with `fallen_back`, then the swap).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_onepc_fb_fstep(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, min_commit_ts: TimeStamp, n: int)
    requires
        fb_pre(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts), prim_inv(cfg, i, log, v, b, start_ts.0 as int),
        0 <= n < b.len(), finv(cfg, i, log, v, b, start_ts.0 as int, n),
    ensures finv(cfg, i, log, v, b, start_ts.0 as int, n + 1),
{
    let t = start_ts.0 as int;
    let p = cfg.c[t].primary;
    let s0 = replay(log);
    let l1 = prim_log(cfg, log, b, t);
    let w1 = prim_view(cfg, v, b, t);
    let l = fb_log(cfg, l1, b, t, n);
    let w = fb_view(cfg, w1, b, t, n);
    let s = replay(l);
    let m = b[n];
    if !fb_seg(cfg, t, m) {
        assert(fb_log(cfg, l1, b, t, n + 1) == l);
        assert(fb_view(cfg, w1, b, t, n + 1) == w);
        assert forall|kb: Seq<u8>| !seg_among(cfg, t, b, n + 1, kb) implies (#[trigger] w.lock.dom().contains(kb) == w1.lock.dom().contains(kb))
            && (w1.lock.dom().contains(kb) ==> w.lock[kb] == w1.lock[kb]) by {
            assert(!seg_among(cfg, t, b, n, kb)) by {
                if seg_among(cfg, t, b, n, kb) { let y = choose|y: int| 0 <= y < n && fb_seg(cfg, t, #[trigger] b[y]) && b[y]->Put_1.0@ == kb; assert(seg_among(cfg, t, b, n + 1, kb)); }
            }
        }
        // [PL-2] the clauses spelled out (the context grew with the Couple's give-up clauses)
        assert(w.write == w1.write);
        assert forall|y: int| 0 <= y < n + 1 && fb_seg(cfg, t, #[trigger] b[y]) implies w.lock.dom().contains(b[y]->Put_1.0@) && w.lock[b[y]->Put_1.0@] == b[y]->Put_2@ by {
            assert(y < n);
        }
        assert(finv_view(cfg, w1, w, b, t, n + 1));
    } else {
        let kb = m->Put_1.0@;
        let k = kid(kb);
        let lk = put_lock(m);
        let bb = m->Put_2@;
        assert(fb_entry_ok(cfg, i, v, m, start_ts, primary));
        assert(fb_lock_ok(cfg, i, v, kb, lk, start_ts, primary));
        axiom_kid(kb);
        // the key is unlocked at the running view: not in the snapshot, not the primary's, no earlier segment's
        assert(!v.lock.dom().contains(kb)) by { if v.lock.dom().contains(kb) { assert(lock_of(v.lock[kb]) is Some); } }
        assert(!w1.lock.dom().contains(kb)) by {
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
        assert(!w.lock.dom().contains(kb));
        assert(lock_at(w, kb) is None);
        assert(w.write == v.write);
        assert forall|c: int| #[trigger] has_version(w, kb, c) implies c <= start_ts.0 by { assert(has_version(v, kb, c)); }
        assert(rolls_back(w, kb, t) == rolls_back(v, kb, t));
        let label = fb_label(cfg, t, m);
        let w_ = prewrite_view(w, kb, bb);
        if raised_at(cfg, t, kb, lk) {
            let lv = virt_lock(lk);
            assert(lock_floor(lk) == lk.min_commit_ts.0 as int);
            assert(lock_record_async_ok(lv));
            assert(lock_floor(lv) == lock_floor(lk));
            lemma_prewrite_async_cert(cfg, i, w, s, kb, lv, start_ts, lock_enc(lv), true);
            assert(raised_classic(cfg, k, lk));
            let a = Action::PrewriteAsync { txn: t, key: k, min: lock_floor(lk) };
            let s_ = local_apply(cfg, s, prewrite_async_ev(true), a);
            lemma_raised_swap(cfg, i, w, s_, kb, lk, bb);
            lemma_prewrite_async_keeps_facts(cfg, i, s, k, t, lock_floor(lk), true);
            assert(label == prewrite_async_label(k, t, lock_floor(lk), true));
            // [DS-W4] the store's own check: the primary's classic lock stands (`prim_held`), no pessimistic lock
            assert(cfg.c[t].keys.contains(p));
            assert(s.locks.dom().contains(p) && s.locks[p] == t && !s.mins.dom().contains(p) && !s.pess.dom().contains(p));
            lemma_action_seg(cfg, i, l, label);
            assert(replay(action_seg(cfg, l, label)) == s_);
        } else {
            assert(lock_floor(lk) == cfg.c[t].initial_floor);
            lemma_prewrite_cert(cfg, i, w, s, kb, lk, start_ts, bb);
            lemma_prewrite_keeps_facts(cfg, i, s, k, t);
            assert(label == prewrite_label(k, t));
            lemma_action_seg(cfg, i, l, label);
        }
        let l2 = action_seg(cfg, l, label);
        let s2 = replay(l2);
        assert(fb_log(cfg, l1, b, t, n + 1) == l2);
        assert(fb_view(cfg, w1, b, t, n + 1) == w_);
        assert(pinv_frame(s0, s2));
        assert forall|t2: int| t2 != t implies (#[trigger] s2.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
            && (s0.pushed.dom().contains(t2) ==> s2.pushed[t2] == s0.pushed[t2]) by {
            assert(s.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2));
        }
        assert(prim_held(cfg, s2, t));
        assert(locks_frame(s0, s2, t)) by {
            assert(locks_frame(s0, s, t));
            assert forall|k2: int| #[trigger] s2.mins.dom().contains(k2) && s2.locks.dom().contains(k2) implies
                (s0.mins.dom().contains(k2) && s0.locks.dom().contains(k2) && s2.locks[k2] == s0.locks[k2]) || s2.locks[k2] == t by {
                if k2 != k {
                    assert(s2.locks.dom().contains(k2) == s.locks.dom().contains(k2) && s2.mins.dom().contains(k2) == s.mins.dom().contains(k2));
                    assert(s.mins.dom().contains(k2) && s.locks.dom().contains(k2));
                }
            }
        }
        assert forall|kb2: Seq<u8>| !seg_among(cfg, t, b, n + 1, kb2) implies (#[trigger] w_.lock.dom().contains(kb2) == w1.lock.dom().contains(kb2))
            && (w1.lock.dom().contains(kb2) ==> w_.lock[kb2] == w1.lock[kb2]) by {
            assert(kb2 != kb) by { if kb2 == kb { assert(seg_among(cfg, t, b, n + 1, kb2)); } }
            assert(!seg_among(cfg, t, b, n, kb2)) by {
                if seg_among(cfg, t, b, n, kb2) { let y = choose|y: int| 0 <= y < n && fb_seg(cfg, t, #[trigger] b[y]) && b[y]->Put_1.0@ == kb2; assert(seg_among(cfg, t, b, n + 1, kb2)); }
            }
            // the two halves stated one by one (the conjunction alone failed once the tla-rs merge reordered the crate's axioms, 2026-12-12)
            assert(w_.lock.dom().contains(kb2) == w1.lock.dom().contains(kb2));
            assert(w1.lock.dom().contains(kb2) ==> w_.lock[kb2] == w1.lock[kb2]);
        }
        assert forall|y: int| 0 <= y < n + 1 && fb_seg(cfg, t, #[trigger] b[y]) implies w_.lock.dom().contains(b[y]->Put_1.0@) && w_.lock[b[y]->Put_1.0@] == b[y]->Put_2@ by {
            if y < n { assert(is_lock_put(b[y]) && is_lock_put(b[n])); assert(b[y]->Put_1.0@ != kb); }
        }
        assert(finv_view(cfg, w1, w_, b, t, n + 1));
    }
    // [PL-2] the pushed-floor frame spelled out (flaky since `prim_lock_live` left `store_facts`, as at fix T-3)
    let l2n = fb_log(cfg, prim_log(cfg, log, b, start_ts.0 as int), b, start_ts.0 as int, n + 1);
    assert forall|t2: int| t2 != start_ts.0 as int implies (#[trigger] replay(l2n).pushed.dom().contains(t2) == replay(log).pushed.dom().contains(t2))
        && (replay(log).pushed.dom().contains(t2) ==> replay(l2n).pushed[t2] == replay(log).pushed[t2]) by {}
    lemma_pinv_pushed_intro(replay(log), replay(l2n), start_ts.0 as int);
}

/// `pinv_pushed` from its body, in a context of its own: with the body proved just above, the predicate still failed in
/// `lemma_onepc_fb_fstep`'s context once the tla-rs merge reordered the crate's axioms (2026-12-12).
proof fn lemma_pinv_pushed_intro(s0: Proj, s: Proj, t: int)
    requires forall|t2: int| t2 != t ==> (#[trigger] s.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s.pushed[t2] == s0.pushed[t2]),
    ensures pinv_pushed(s0, s, t),
{
}

/// The fold.
pub proof fn lemma_onepc_fb_fold(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, ms: Seq<Mutation>, start_ts: TimeStamp,
    primary: Seq<u8>, min_commit_ts: TimeStamp, n: int)
    requires fb_pre(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts), 0 <= n <= b.len(),
    ensures prim_inv(cfg, i, log, v, b, start_ts.0 as int), finv(cfg, i, log, v, b, start_ts.0 as int, n),
    decreases n,
{
    let t = start_ts.0 as int;
    if n == 0 {
        lemma_onepc_fb_prim(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts);
        let l1 = prim_log(cfg, log, b, t);
        let w1 = prim_view(cfg, v, b, t);
        assert(fb_log(cfg, l1, b, t, 0) == l1);
        assert(fb_view(cfg, w1, b, t, 0) == w1);
        assert(finv_view(cfg, w1, w1, b, t, 0));
        assert(locks_frame(replay(log), replay(l1), t));
    } else {
        lemma_onepc_fb_fold(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts, n - 1);
        lemma_onepc_fb_fstep(cfg, i, log, v, b, ms, start_ts, primary, min_commit_ts, n - 1);
    }
}

// ---------------------------------------------------------------------------------------------------------------
// the composition
// ---------------------------------------------------------------------------------------------------------------

/// The store's segments of the primary.
pub open spec fn prim_sched(cfg: TCfg, sched: Seq<int>, b: Seq<Modify>, t: int) -> Seq<int> {
    if !has_prim(cfg, b, t) { sched }
    else if lock_floor(put_lock(b[prim_x(cfg, b, t)])) > cfg.c[t].initial_floor { sched.push(0).push(0) }
    else { sched.push(0) }
}

/// The store's segments of the fold.
pub open spec fn fb_sched(cfg: TCfg, s0: Seq<int>, b: Seq<Modify>, t: int, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 { s0 } else {
        let sc = fb_sched(cfg, s0, b, t, n - 1);
        if fb_seg(cfg, t, b[n - 1]) { sc.push(0) } else { sc }
    }
}

/// The history of a one-phase write that fell back, and its schedule.
pub open spec fn onepc_fb_log(cfg: TCfg, log: Seq<Entry>, b: Seq<Modify>, t: int) -> Seq<Entry> {
    fb_log(cfg, prim_log(cfg, log, b, t), b, t, b.len() as int)
}
pub open spec fn onepc_fb_sched(cfg: TCfg, sched: Seq<int>, b: Seq<Modify>, t: int) -> Seq<int> {
    fb_sched(cfg, prim_sched(cfg, sched, b, t), b, t, b.len() as int)
}

/// The primary's segments compose: `Prewrite` and `PushMin`, the transaction begun.
pub proof fn lemma_onepc_fb_prim_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, b: Seq<Modify>,
    ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, min_commit_ts: TimeStamp)
    requires
        store_composed(cfg, si, log, env, others, sched), fb_pre(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts),
        begun(env, start_ts.0 as int),
    ensures store_composed(cfg, si, prim_log(cfg, log, b, start_ts.0 as int), env, others, prim_sched(cfg, sched, b, start_ts.0 as int)),
{
    let t = start_ts.0 as int;
    let p = cfg.c[t].primary;
    lemma_onepc_fb_prim(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts);
    if has_prim(cfg, b, t) {
        let label = prewrite_label(p, t);
        lemma_ev_prewrite(cfg, si, log, env, others, sched, p, t);
        lemma_store_segment(cfg, si, log, env, others, sched, label);
        let l = put_lock(b[prim_x(cfg, b, t)]);
        if lock_floor(l) > cfg.c[t].initial_floor {
            let l1 = action_seg(cfg, log, label);
            lemma_ev_push(cfg, si, l1, env, others, sched.push(0), t, lock_floor(l));
            lemma_store_segment(cfg, si, l1, env, others, sched.push(0), push_label(t, lock_floor(l)));
        }
    }
}

/// The fold's segments compose: `Prewrite`, or `PrewriteAsync` with `fallen_back` witnessed by the primary.
pub proof fn lemma_onepc_fb_fold_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, b: Seq<Modify>,
    ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, min_commit_ts: TimeStamp, n: int)
    requires
        store_composed(cfg, si, log, env, others, sched), fb_pre(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts),
        begun(env, start_ts.0 as int), 0 <= n <= b.len(),
        !cfg.pessimistic.contains(start_ts.0 as int), // [T4c] an optimistic transaction (the client contract)
    ensures ({
        let t = start_ts.0 as int;
        store_composed(cfg, si, fb_log(cfg, prim_log(cfg, log, b, t), b, t, n), env, others, fb_sched(cfg, prim_sched(cfg, sched, b, t), b, t, n))
    }),
    decreases n,
{
    let t = start_ts.0 as int;
    let p = cfg.c[t].primary;
    let l1 = prim_log(cfg, log, b, t);
    let ps = prim_sched(cfg, sched, b, t);
    if n == 0 {
        lemma_onepc_fb_prim_composed(cfg, si, log, env, others, sched, v, b, ms, start_ts, primary, min_commit_ts);
    } else {
        lemma_onepc_fb_fold_composed(cfg, si, log, env, others, sched, v, b, ms, start_ts, primary, min_commit_ts, n - 1);
        lemma_onepc_fb_fold(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts, n - 1);
        lemma_onepc_fb_fold(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts, n);
        let l = fb_log(cfg, l1, b, t, n - 1);
        let sc = fb_sched(cfg, ps, b, t, n - 1);
        let m = b[n - 1];
        if fb_seg(cfg, t, m) {
            let kb = m->Put_1.0@;
            let label = fb_label(cfg, t, m);
            if raised_at(cfg, t, kb, put_lock(m)) {
                assert(cfg.c[t].keys.contains(p)) by { reveal(store_composed); assert(crate::protocol::TiKV::model::config_ok(cfg.c)); }
                assert(crate::ports::tikv::surface::segments::fb_witness(replay(l), p, t));
                lemma_ev_prewrite_async(cfg, si, l, env, others, sc, kid(kb), t, lock_floor(put_lock(m)), true, p);
            } else {
                lemma_ev_prewrite(cfg, si, l, env, others, sc, kid(kb), t);
            }
            lemma_store_segment(cfg, si, l, env, others, sc, label);
        }
    }
}

/// [1PC-3c] A one-phase command that fell back, as its certificate states it (the chain with its fallback step, the batch
/// the chain's last state), is the history `onepc_fb_log`: it composes with the environment, and the view the batch
/// leaves is coupled with it. The host's premises: the request's static ones (as for the no-fallback write), the
/// one-phase client contracts (the whole transaction in the request, no `CheckNotExists`, no async record of its own at
/// the primary: `prim_not_async`), the transaction begun, and `onepc_fb_wrote` (the action's contract leaves the fallback's record a
/// disjunction, as for the async fallback). No fence and no `!cancelled`: a fallback decides nothing.
pub proof fn lemma_onepc_fb_write(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, ms: Seq<Mutation>,
    start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int,
    states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        store_composed(cfg, si, log, env, others, sched), store_inv(cfg, si, log, v),
        onepc_chain_pre(cfg, si, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs),
        fb < ms.len(), onepc_fb_wrote(ms, fb, states, pends, outs), onepc_req_cover(cfg, ms, start_ts.0 as int),
        kid(enc_key(primary)) == cfg.c[start_ts.0 as int].primary,
        begun(env, start_ts.0 as int),
        !cfg.pessimistic.contains(start_ts.0 as int), // [T4c] an optimistic transaction (the client contract)
    ensures ({
        let t = start_ts.0 as int;
        let b = states.last();
        &&& store_composed(cfg, si, onepc_fb_log(cfg, log, b, t), env, others, onepc_fb_sched(cfg, sched, b, t))
        &&& store_inv(cfg, si, onepc_fb_log(cfg, log, b, t), view_after(v, b))
        // [1PC-4c] the evidence as it was, the locks framed, the primary held without a minimum
        &&& pinv_frame(replay(log), replay(onepc_fb_log(cfg, log, b, t)))
        &&& locks_frame(replay(log), replay(onepc_fb_log(cfg, log, b, t)), t)
        &&& prim_held(cfg, replay(onepc_fb_log(cfg, log, b, t)), t)
    }),
{
    let t = start_ts.0 as int;
    let p = cfg.c[t].primary;
    let len = ms.len() as int;
    let b = states.last();
    assert(states.len() == len + 1 && b == states[len]);
    lemma_onepc_fb_chain_to(cfg, si, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, len);
    // the primary: a key of the request, so its record is in the batch or the transaction's own lock is there
    assert(cfg.c[t].keys.contains(p)) by { reveal(store_composed); assert(crate::protocol::TiKV::model::config_ok(cfg.c)); }
    let jp = choose|j: int| 0 <= j < ms.len() && kid((#[trigger] ms[j]).spec_key().0@) == p;
    let kbp = ms[jp].spec_key().0@;
    assert(muts_hosted(cfg, si, ms, t));
    assert(is_encoded(kbp) && mine(cfg, si, kid(kbp)));
    axiom_kid(kbp);
    assert(kof(p) == kbp);
    assert(lock_put_at(b, kbp) || own_lock(v, kbp, start_ts));
    if lock_put_at(b, kbp) {
        let x = choose|x: int| 0 <= x < b.len() && is_lock_put(#[trigger] b[x]) && b[x]->Put_1.0@ == kbp;
        assert(has_prim(cfg, b, t));
    } else {
        assert(lock_txn(lock_at(v, kof(p)).unwrap()) == t);
        assert(own_classic(v, kof(p), start_ts)); // `prim_not_async`
    }
    assert(fb_pre(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts));
    lemma_onepc_fb_fold(cfg, si, log, v, b, ms, start_ts, primary, min_commit_ts, b.len() as int);
    lemma_onepc_fb_fold_composed(cfg, si, log, env, others, sched, v, b, ms, start_ts, primary, min_commit_ts, b.len() as int);
    // the view the batch leaves is the history's end on the lock and write families
    let w1 = prim_view(cfg, v, b, t);
    let w = fb_view(cfg, w1, b, t, b.len() as int);
    let vf = view_after(v, b);
    assert(defaults_or_locks(b)) by {
        assert forall|x: int| 0 <= x < b.len() implies (#[trigger] b[x]) is Put && (b[x]->Put_0@ == CF_DEFAULT@ || b[x]->Put_0@ == CF_LOCK@) by {
            assert(fb_entry_ok(cfg, si, v, b[x], start_ts, primary));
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
                assert(fb_entry_ok(cfg, si, v, b[x], start_ts, primary) && fb_entry_ok(cfg, si, v, b[xp], start_ts, primary));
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
    let l2 = onepc_fb_log(cfg, log, b, t);
    lemma_couple_lock_write(cfg, si, w, vf, replay(l2));
    lemma_view_ok_lock_write(w, vf);
}

/// The history of a one-phase write that fell back extends the store's.
pub proof fn lemma_onepc_fb_log_extends(cfg: TCfg, log: Seq<Entry>, b: Seq<Modify>, t: int)
    ensures extends(log, onepc_fb_log(cfg, log, b, t)),
{
    let p = cfg.c[t].primary;
    if has_prim(cfg, b, t) {
        let l1 = action_seg(cfg, log, prewrite_label(p, t));
        lemma_action_seg_extends(cfg, log, prewrite_label(p, t));
        let l = put_lock(b[prim_x(cfg, b, t)]);
        if lock_floor(l) > cfg.c[t].initial_floor {
            lemma_action_seg_extends(cfg, l1, push_label(t, lock_floor(l)));
            lemma_extends_trans(log, l1, prim_log(cfg, log, b, t));
        }
    } else {
        lemma_extends_refl(log);
    }
    lemma_fb_log_extends(cfg, prim_log(cfg, log, b, t), b, t, b.len() as int);
    lemma_extends_trans(log, prim_log(cfg, log, b, t), onepc_fb_log(cfg, log, b, t));
}

pub proof fn lemma_fb_log_extends(cfg: TCfg, l0: Seq<Entry>, b: Seq<Modify>, t: int, n: int)
    ensures extends(l0, fb_log(cfg, l0, b, t, n)),
    decreases n,
{
    if n <= 0 { lemma_extends_refl(l0); } else {
        lemma_fb_log_extends(cfg, l0, b, t, n - 1);
        let l = fb_log(cfg, l0, b, t, n - 1);
        if fb_seg(cfg, t, b[n - 1]) {
            lemma_action_seg_extends(cfg, l, fb_label(cfg, t, b[n - 1]));
            lemma_extends_trans(l0, l, fb_log(cfg, l0, b, t, n));
        }
    }
}

} // verus!

//! [T4d-5c] A pessimistic transaction's one-phase write's history (`onepc.rs`'s, for the pessimistic kind). TiKV keeps
//! each key's lock pending in memory (`txn.locks_for_1pc`, flagged when it converts the transaction's pessimistic lock)
//! and at the end writes every pending key's commit record at the maximum of the minima, deleting the converted
//! pessimistic locks (`handle_1pc_locks`). The history certified for such a write: per pending key the pessimistic async
//! record over the virtual view (`onepc::virt_view`: the pending lock in async shape over the converted key's pessimistic
//! lock, or over the amended free key) — `PrewritePessimisticAsync`, after `AcquirePessimistic` for an amend
//! (`pess_async::pa_async_log`); then `DecideAsync{t, c}` at the store and a `ResolveCommit{t, k}` per pending key
//! (`onepc.rs`'s). The view at the end is the physical one: the commit records, the converted keys' locks deleted.

use vstd::prelude::*;
use crate::protocol::TiKV::model::{Action, Read};
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, Entry, local_apply, local_cert, replay, log_inv, fully_closed, action_seg,
    lemma_action_seg};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, lock_of, lock_enc, axiom_lock_enc, axiom_kid, axiom_with_ts, enc_key,
    axiom_enc_dec};
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok};
use crate::ports::tikv::surface::couple::{mine, lock_floor, is_data_lock, couple, store_facts, prewrite_view, is_pess_lock,
    acquire_label, acquire_ev, prewrite_pess_async_label, prewrite_pess_async_ev, lock_record_pess_async_ok, lemma_conversion_async_cert,
    lemma_amend_async_cert, lemma_prewrite_pess_async_keeps_facts, lemma_acquire_keeps_facts, no_protected_rb_from};
use crate::ports::tikv::surface::segments::{extends, lemma_extends_refl, lemma_extends_trans, lemma_action_seg_extends, lemma_kid_distinct};
use crate::ports::tikv::surface::onepc::{virt_lock, virt_view, lemma_virt_view, distinct_keys, key_among, kid_among, pinv_frame,
    pinv_pending, pinv_others, pinv_pushed, onepc_sched};
use crate::ports::tikv::surface::pess_async::{pa_async_log, pa_async_mid, pa_rec_frame};
use crate::ports::tikv::surface::compose_bridge::{store_composed, begun, lemma_store_segment, lemma_ev_acquire};
use crate::ports::tikv::surface::pess_async::lemma_ev_prewrite_pess_async;
use crate::ports::tikv::txn_types::{Key, Lock, TimeStamp};
// the commits
use crate::ports::tikv::surface::codec::with_ts;
use crate::ports::tikv::surface::couple::{installs, commit_view, commit_ev, commit_action, commit_label, lemma_commit_cert, commit_record,
    decided_commit, fresh_installed, commit_marked};
use crate::ports::tikv::surface::segments::lemma_commit_keeps_facts;
use crate::ports::tikv::surface::onepc::{commit_virt_view, onepc_clog, recs_ok, write_of_ok, onepc_cinv, cinv_frame, cinv_locked,
    cinv_lock_view, cinv_write_view, cinv_others, rec_among, lemma_cinv_others_step};
use crate::ports::tikv::surface::compose_bridge::{authorized, commit_evidence_at, lemma_run_wf, lemma_ev_commit};
// the composition
use crate::protocol::TiKV::ghost_log::primary_home;
use crate::ports::tikv::surface::couple::{rolls_back, lock_txn, has_min};
use crate::ports::tikv::surface::compose_bridge::{decide_label, lemma_decide_composed};
use crate::ports::tikv::surface::store::store_inv;
use crate::ports::tikv::surface::onepc::{own_async_sec, onepc_cover, onepc_max, locks_frame, onepc_end_frame};
// from the command's chain
use crate::ports::tikv::surface::onepc::{chain_pend, onepc_muts_ok, prim_not_async, onepc_req_cover, defaults_only, short_len_ok,
    lemma_fmax_bounds, lemma_defaults_view};
use crate::ports::tikv::surface::segments::{pp_premises, muts_hosted, is_data_mutation};
use crate::ports::tikv::storage::txn::{prewrite_step_pess_1pc, pending_1pc_p, lock_shape_1pc_p, lock_type_of, long_value, too_large};
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain_1pc_pess, prewrite_step_1pc_k, records_of_pending_p, rm_count,
    pend_pos, fmax, lemma_rm_count_step, lemma_pend_pos_below, lemma_rm_count_prefix, lemma_rm_count_bound};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::txn_types::{Mutation, OldValue, LockType};
use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_WRITE, CF_DEFAULT};
use crate::ports::tikv::surface::couple::view_after;
use crate::ports::tikv::surface::segments::{lemma_couple_lock_write, lemma_view_ok_lock_write};
use crate::ports::tikv::surface::onepc::lemma_onepc_clog_extends;

verus! {

broadcast use axiom_lock_enc, axiom_with_ts;

// ---------------------------------------------------------------------------------------------------------------
// the pending locks and the prewrite segments
// ---------------------------------------------------------------------------------------------------------------

/// A pessimistic transaction's pending lock's facts at the snapshot `v`: the record's shape (async once virtual), the
/// client contracts, and the key's state — the transaction's own pessimistic lock below the minimum (a conversion, the
/// lock flagged; P-3 with the minimum above the request's `for_update_ts`), or a free key with every version below the
/// start (an amend); no protected rollback at or above the minimum (the manager's fact, `pess_async_rb`'s).
pub open spec fn pend_entry_ok_p(cfg: TCfg, i: int, v: MvccView, e: (Key, Lock, bool), start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    let kb = e.0.0@;
    let t = start_ts.0 as int;
    let l0 = lock_at(v, kb).unwrap();
    &&& is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb))
    &&& e.1.ts == start_ts && e.1.primary@ == primary
    &&& lock_record_pess_async_ok(virt_lock(e.1))
    &&& (is_data_lock(e.1) <==> cfg.c[t].data_keys.contains(kid(kb)))
    &&& lock_floor(e.1) >= cfg.c[t].initial_floor
    &&& !e.1.use_async_commit && e.1.secondaries@.len() == 0
    &&& no_protected_rb_from(v, kb, e.1.min_commit_ts.0 as int)
    &&& (e.2 <==> lock_at(v, kb) is Some)
    &&& e.2 ==> is_pess_lock(l0) && l0.ts == start_ts && lock_floor(e.1) > l0.for_update_ts.0
    &&& !e.2 ==> (forall|c: int| #[trigger] has_version(v, kb, c) ==> c < t)
        && cfg.c[t].lockable.contains(kid(kb)) && cfg.pessimistic.contains(t)
}

/// The pending locks: each with its facts, pairwise on distinct keys.
pub open spec fn pend_ok_p(cfg: TCfg, i: int, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    &&& forall|j: int| 0 <= j < pend.len() ==> #[trigger] pend_entry_ok_p(cfg, i, v, pend[j], start_ts, primary)
    &&& distinct_keys(pend)
}

/// The log after the first `n` pending locks' segments: a converted key's `PrewritePessimisticAsync`, an amended key's
/// `AcquirePessimistic` then `PrewritePessimisticAsync` (`pa_async_log`, by the key's lock at the snapshot).
pub open spec fn onepc_p_plog(cfg: TCfg, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, t: int, n: int) -> Seq<Entry>
    decreases n,
{
    if n <= 0 { log } else { pa_async_log(cfg, onepc_p_plog(cfg, log, v, pend, t, n - 1), v, pend[n - 1].0.0@, t, lock_floor(pend[n - 1].1), false) }
}

/// The store's segments of the first `n` pending locks: one per segment.
pub open spec fn onepc_p_psched(sched: Seq<int>, v: MvccView, pend: Seq<(Key, Lock, bool)>, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 { sched } else {
        let sc = onepc_p_psched(sched, v, pend, n - 1);
        if lock_at(v, pend[n - 1].0.0@) is Some { sc.push(0) } else { sc.push(0).push(0) }
    }
}

/// What the prewrite segments keep (`onepc_pinv`'s): the store's facts, the Couple with the virtual view, the evidence
/// fields as they were, the pending keys locked by `t` with their minima, the other keys as they were; the log extended.
pub open spec fn onepc_p_pinv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, t: int, n: int) -> bool {
    let l2 = onepc_p_plog(cfg, log, v, pend, t, n);
    &&& log_inv(cfg, i, l2) && fully_closed(l2) && extends(log, l2)
    &&& couple(cfg, i, virt_view(v, pend, n), replay(l2)) && view_ok(virt_view(v, pend, n)) && store_facts(cfg, i, replay(l2))
    &&& pinv_frame(replay(log), replay(l2))
    &&& pinv_pending(replay(l2), pend, t, n)
    &&& pinv_others(replay(log), replay(l2), pend, n)
    &&& pinv_pushed(replay(log), replay(l2), t)
}

/// The premises of the prewrite segments (`onepc_pre`'s): the log certified with its view, the pending locks' facts, the
/// transaction's primary named by the request (the client contract), and the fence over the reads at the pending data
/// keys (the concurrency manager's).
pub open spec fn onepc_p_pre(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>) -> bool
{
    let t = start_ts.0 as int;
    &&& log_inv(cfg, i, log) && fully_closed(log)
    &&& view_ok(v) && couple(cfg, i, v, replay(log)) && store_facts(cfg, i, replay(log))
    &&& pend_ok_p(cfg, i, v, pend, start_ts, primary)
    &&& tx_known(cfg, t) && start_ts.0 > 0
    &&& kid(enc_key(primary)) == cfg.c[t].primary
    &&& forall|j: int, r: Read| 0 <= j < pend.len() && cfg.c[t].data_keys.contains(kid(pend[j].0.0@))
        && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] pend[j]).0.0@) ==> lock_floor(pend[j].1) > r.ts
}

/// One async record of a pessimistic transaction at the running log `l` and view `vj` (`lemma_pa_async_rec`'s, for a given
/// record `lk` with bytes `b`, no fallback): the conversion's segment over the transaction's pessimistic lock, or the
/// amend's two over a free key, certified (`lemma_conversion_async_cert`, `lemma_amend_async_cert`).
#[verifier::rlimit(100)]
pub proof fn lemma_pa_virt_rec(cfg: TCfg, i: int, l: Seq<Entry>, vj: MvccView, kb: Seq<u8>, lk: Lock, b: Seq<u8>, primary: Seq<u8>)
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
        cfg.c[lk.ts.0 as int].data_keys.contains(kid(kb)) ==>
            (forall|rd: Read| #[trigger] replay(l).reads.contains(rd) && rd.key == kid(kb) ==> lock_floor(lk) > rd.ts),
    ensures ({
        let t = lk.ts.0 as int;
        let min = lock_floor(lk);
        let l2 = pa_async_log(cfg, l, vj, kb, t, min, false);
        &&& log_inv(cfg, i, l2) && fully_closed(l2) && extends(l, l2)
        &&& couple(cfg, i, prewrite_view(vj, kb, b), replay(l2)) && view_ok(prewrite_view(vj, kb, b))
        &&& store_facts(cfg, i, replay(l2))
        &&& pa_rec_frame(cfg, replay(l), replay(l2), kid(kb), t)
        &&& replay(l2).mins == replay(l).mins.insert(kid(kb), min)
        // the amend's first segment certified, and what it leaves of the projection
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
        // the conversion of the transaction's own pessimistic lock: the minimum above the lock's `for_update_ts`
        lemma_conversion_async_cert(cfg, i, vj, s, kb, lk, b, false);
        let label = prewrite_pess_async_label(k, t, min, false);
        let s1 = local_apply(cfg, s, prewrite_pess_async_ev(false), Action::PrewritePessimisticAsync { txn: t, key: k, min });
        lemma_action_seg(cfg, i, l, label);
        let l1 = action_seg(cfg, l, label);
        assert(pa_async_log(cfg, l, vj, kb, t, min, false) == l1);
        assert(replay(l1) == s1);
        lemma_prewrite_pess_async_keeps_facts(cfg, i, s, k, t, min, false);
        lemma_action_seg_extends(cfg, l, label);
        assert(s.locks.insert(k, t) =~= s.locks);
        assert(pa_rec_frame(cfg, s, s1, k, t));
        assert(s1.mins == s.mins.insert(k, min));
    } else {
        // the amend over a free key: every version below the start
        lemma_amend_async_cert(cfg, i, vj, s, kb, lk, b, false);
        let label1 = acquire_label(k, t, t);
        let s1 = local_apply(cfg, s, acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: t });
        lemma_action_seg(cfg, i, l, label1);
        let l1 = action_seg(cfg, l, label1);
        assert(replay(l1) == s1);
        lemma_acquire_keeps_facts(cfg, i, s, k, t, t);
        lemma_action_seg_extends(cfg, l, label1);
        let label2 = prewrite_pess_async_label(k, t, min, false);
        let s2 = local_apply(cfg, s1, prewrite_pess_async_ev(false), Action::PrewritePessimisticAsync { txn: t, key: k, min });
        lemma_action_seg(cfg, i, l1, label2);
        let l2 = action_seg(cfg, l1, label2);
        assert(pa_async_log(cfg, l, vj, kb, t, min, false) == l2);
        assert(replay(l2) == s2);
        assert(s1.locks.dom().contains(k));
        lemma_prewrite_pess_async_keeps_facts(cfg, i, s1, k, t, min, false);
        lemma_action_seg_extends(cfg, l1, label2);
        lemma_extends_trans(l, l1, l2);
        assert(!s.pess.dom().contains(k));
        assert(pa_rec_frame(cfg, s, s2, k, t));
        assert(s2.mins == s.mins.insert(k, min));
    }
}

/// One pending lock's segments (`lemma_onepc_pstep`'s): its async record at the virtual view.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_onepc_p_pstep(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>, n: int)
    requires
        onepc_p_pre(cfg, i, log, v, pend, start_ts, primary),
        0 <= n < pend.len(),
        onepc_p_pinv(cfg, i, log, v, pend, start_ts.0 as int, n),
    ensures onepc_p_pinv(cfg, i, log, v, pend, start_ts.0 as int, n + 1),
{
    let t = start_ts.0 as int;
    let l = onepc_p_plog(cfg, log, v, pend, t, n);
    let s0 = replay(log);
    let s = replay(l);
    let w = virt_view(v, pend, n);
    let e = pend[n];
    let kb = e.0.0@;
    let k = kid(kb);
    let lk = virt_lock(e.1);
    let b = lock_enc(lk);
    assert(pend_entry_ok_p(cfg, i, v, e, start_ts, primary));
    lemma_virt_view(v, pend, n);
    lemma_virt_view(v, pend, n + 1);
    // the facts at the virtual view: the key's lock and versions the snapshot's (not one of the earlier pending keys)
    assert(!key_among(pend, n, kb)) by {
        if key_among(pend, n, kb) { let j = choose|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb; assert(pend[j].0.0@ != pend[n].0.0@); }
    }
    assert(w.lock.dom().contains(kb) == v.lock.dom().contains(kb));
    assert(lock_at(w, kb) == lock_at(v, kb));
    assert forall|c: int| #[trigger] has_version(w, kb, c) == has_version(v, kb, c) by {}
    assert forall|c: int| #[trigger] write_at(w, kb, c) == write_at(v, kb, c) by {}
    assert(no_protected_rb_from(w, kb, lk.min_commit_ts.0 as int)) by {
        assert forall|c: int| #[trigger] has_version(w, kb, c) && c >= lk.min_commit_ts.0 implies
            !(write_at(w, kb, c).unwrap().write_type == crate::ports::tikv::txn_types::WriteType::Rollback
                && crate::ports::tikv::txn_types::protected_write(write_at(w, kb, c).unwrap())) by {
            assert(has_version(v, kb, c));
        }
    }
    assert(lock_of(b) == Some(lk));
    assert(lock_floor(lk) == lock_floor(e.1));
    assert(is_data_lock(lk) == is_data_lock(e.1));
    // the fence, at the segment's projection (the reads as they were)
    assert forall|r: Read| cfg.c[t].data_keys.contains(k) && #[trigger] s.reads.contains(r) && r.key == k implies lock_floor(lk) > r.ts by {
        assert(s0.reads.contains(r));
    }
    lemma_pa_virt_rec(cfg, i, l, w, kb, lk, b, primary);
    // the log and the view after the record: `onepc_p_plog`'s step is `pa_async_log` keyed on the snapshot's lock, the same
    assert(pa_async_log(cfg, l, w, kb, t, lock_floor(e.1), false) == pa_async_log(cfg, l, v, kb, t, lock_floor(e.1), false));
    let l2 = onepc_p_plog(cfg, log, v, pend, t, n + 1);
    assert(l2 == pa_async_log(cfg, l, w, kb, t, lock_floor(lk), false));
    let s2 = replay(l2);
    assert(virt_view(v, pend, n + 1) == prewrite_view(w, kb, b));
    lemma_extends_trans(log, l, l2);
    // the pending keys so far, and the other keys
    assert forall|j: int| 0 <= j < n + 1 implies s2.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s2.locks[kid(pend[j].0.0@)] == t
        && s2.mins.dom().contains(kid(pend[j].0.0@)) && s2.mins[kid(pend[j].0.0@)] == lock_floor(pend[j].1) by {
        if j < n {
            assert(pend[j].0.0@ != kb);
            assert(pend_entry_ok_p(cfg, i, v, pend[j], start_ts, primary));
            lemma_kid_distinct(pend[j].0.0@, kb);
        }
    }
    assert(pinv_others(s0, s, pend, n));
    lemma_pinv_others_step(s0, s, s2, pend, n, k, t); // in a small context (as `lemma_cinv_others_step`)
    assert forall|t2: int| t2 != t implies (#[trigger] s2.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s2.pushed[t2] == s0.pushed[t2]) by {
        assert(s2.pushed.dom().contains(t2) == s.pushed.dom().contains(t2));
        assert(s.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2));
    }
    assert(pinv_frame(s0, s2));
    assert(pinv_pending(s2, pend, t, n + 1));
    assert(pinv_pushed(s0, s2, t));
    assert(onepc_p_pinv(cfg, i, log, v, pend, t, n + 1));
}

/// `pinv_others` across one pending key's record (the key locked by `t`, the other keys' minima as they were), in a small
/// context.
#[verifier::spinoff_prover]
pub proof fn lemma_pinv_others_step(s0: Proj, s: Proj, s2: Proj, pend: Seq<(Key, Lock, bool)>, n: int, kp: int, t: int)
    requires
        pinv_others(s0, s, pend, n), 0 <= n < pend.len(), kp == kid(pend[n].0.0@),
        s2.locks == s.locks.insert(kp, t),
        forall|k2: int| k2 != kp ==> (#[trigger] s2.mins.dom().contains(k2) == s.mins.dom().contains(k2))
            && (s.mins.dom().contains(k2) ==> s2.mins[k2] == s.mins[k2]),
    ensures pinv_others(s0, s2, pend, n + 1),
{
    assert forall|k2: int| !kid_among(pend, n + 1, k2) implies (#[trigger] s2.locks.dom().contains(k2) == s0.locks.dom().contains(k2))
        && (s0.locks.dom().contains(k2) ==> s2.locks[k2] == s0.locks[k2])
        && (s2.mins.dom().contains(k2) == s0.mins.dom().contains(k2)) && (s0.mins.dom().contains(k2) ==> s2.mins[k2] == s0.mins[k2]) by {
        assert(k2 != kp) by { if k2 == kp { assert(kid_among(pend, n + 1, k2)); } }
        assert(!kid_among(pend, n, k2)) by {
            if kid_among(pend, n, k2) { let j = choose|j: int| 0 <= j < n && kid((#[trigger] pend[j]).0.0@) == k2; assert(kid_among(pend, n + 1, k2)); }
        }
        assert(s.locks.dom().contains(k2) == s0.locks.dom().contains(k2));
        assert(s0.locks.dom().contains(k2) ==> s.locks[k2] == s0.locks[k2]);
        assert(s.mins.dom().contains(k2) == s0.mins.dom().contains(k2));
        assert(s0.mins.dom().contains(k2) ==> s.mins[k2] == s0.mins[k2]);
        assert(s2.mins.dom().contains(k2) == s.mins.dom().contains(k2));
        assert(s.mins.dom().contains(k2) ==> s2.mins[k2] == s.mins[k2]);
    }
}

/// The prewrite segments, folded.
pub proof fn lemma_onepc_p_prewrites(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>, n: int)
    requires onepc_p_pre(cfg, i, log, v, pend, start_ts, primary), 0 <= n <= pend.len(),
    ensures onepc_p_pinv(cfg, i, log, v, pend, start_ts.0 as int, n),
    decreases n,
{
    let t = start_ts.0 as int;
    if n == 0 {
        assert(onepc_p_plog(cfg, log, v, pend, t, 0) == log);
        assert(virt_view(v, pend, 0) == v);
        lemma_extends_refl(log);
    } else {
        lemma_onepc_p_prewrites(cfg, i, log, v, pend, start_ts, primary, n - 1);
        lemma_onepc_p_pstep(cfg, i, log, v, pend, start_ts, primary, n - 1);
    }
}

/// The prewrite segments compose (`lemma_onepc_prewrites_composed`'s): each `PrewritePessimisticAsync` without a fallback,
/// an amend's `AcquirePessimistic` before it, the transaction begun.
pub proof fn lemma_onepc_p_prewrites_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>,
    v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, primary: Seq<u8>, n: int)
    requires
        store_composed(cfg, si, log, env, others, sched), onepc_p_pre(cfg, si, log, v, pend, start_ts, primary), begun(env, start_ts.0 as int),
        0 <= n <= pend.len(),
    ensures store_composed(cfg, si, onepc_p_plog(cfg, log, v, pend, start_ts.0 as int, n), env, others, onepc_p_psched(sched, v, pend, n)),
    decreases n,
{
    let t = start_ts.0 as int;
    if n > 0 {
        lemma_onepc_p_prewrites_composed(cfg, si, log, env, others, sched, v, pend, start_ts, primary, n - 1);
        lemma_onepc_p_prewrites(cfg, si, log, v, pend, start_ts, primary, n - 1);
        let l = onepc_p_plog(cfg, log, v, pend, t, n - 1);
        let sc = onepc_p_psched(sched, v, pend, n - 1);
        let e = pend[n - 1];
        let kb = e.0.0@;
        let k = kid(kb);
        let min = lock_floor(e.1);
        let label = prewrite_pess_async_label(k, t, min, false);
        assert(pend_entry_ok_p(cfg, si, v, e, start_ts, primary));
        // the record's certificate again, for the amend's first segment
        let w = virt_view(v, pend, n - 1);
        lemma_virt_view(v, pend, n - 1);
        assert(!key_among(pend, n - 1, kb)) by {
            if key_among(pend, n - 1, kb) { let j = choose|j: int| 0 <= j < n - 1 && (#[trigger] pend[j]).0.0@ == kb; assert(pend[j].0.0@ != pend[n - 1].0.0@); }
        }
        assert(lock_at(w, kb) == lock_at(v, kb));
        lemma_onepc_p_pstep(cfg, si, log, v, pend, start_ts, primary, n - 1); // the record's log certified
        if lock_at(v, kb) is Some {
            assert(onepc_p_plog(cfg, log, v, pend, t, n) == action_seg(cfg, l, label));
            lemma_ev_prewrite_pess_async(cfg, si, l, env, others, sc, k, t, min, false, 0);
            lemma_store_segment(cfg, si, l, env, others, sc, label);
        } else {
            lemma_onepc_p_mid(cfg, si, log, v, pend, start_ts, primary, n - 1);
            let label1 = acquire_label(k, t, t);
            let l1 = pa_async_mid(cfg, l, kb, t);
            assert(l1 == action_seg(cfg, l, label1));
            lemma_ev_acquire(cfg, si, l, env, others, sc, k, t, t);
            lemma_store_segment(cfg, si, l, env, others, sc, label1);
            assert(onepc_p_plog(cfg, log, v, pend, t, n) == action_seg(cfg, l1, label));
            lemma_ev_prewrite_pess_async(cfg, si, l1, env, others, sc.push(0), k, t, min, false, 0);
            lemma_store_segment(cfg, si, l1, env, others, sc.push(0), label);
        }
    }
}

/// An amended pending lock's first segment (`AcquirePessimistic`) certified: the mid log the composition admits.
#[verifier::spinoff_prover]
pub proof fn lemma_onepc_p_mid(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>, n: int)
    requires
        onepc_p_pre(cfg, i, log, v, pend, start_ts, primary),
        0 <= n < pend.len(), lock_at(v, pend[n].0.0@) is None,
        onepc_p_pinv(cfg, i, log, v, pend, start_ts.0 as int, n),
    ensures ({
        let l = onepc_p_plog(cfg, log, v, pend, start_ts.0 as int, n);
        log_inv(cfg, i, pa_async_mid(cfg, l, pend[n].0.0@, start_ts.0 as int)) && fully_closed(pa_async_mid(cfg, l, pend[n].0.0@, start_ts.0 as int))
    }),
{
    let t = start_ts.0 as int;
    let l = onepc_p_plog(cfg, log, v, pend, t, n);
    let s0 = replay(log);
    let s = replay(l);
    let w = virt_view(v, pend, n);
    let e = pend[n];
    let kb = e.0.0@;
    let k = kid(kb);
    let lk = virt_lock(e.1);
    let b = lock_enc(lk);
    assert(pend_entry_ok_p(cfg, i, v, e, start_ts, primary));
    lemma_virt_view(v, pend, n);
    assert(!key_among(pend, n, kb)) by {
        if key_among(pend, n, kb) { let j = choose|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb; assert(pend[j].0.0@ != pend[n].0.0@); }
    }
    assert(w.lock.dom().contains(kb) == v.lock.dom().contains(kb));
    assert(lock_at(w, kb) == lock_at(v, kb));
    assert forall|c: int| #[trigger] has_version(w, kb, c) == has_version(v, kb, c) by {}
    assert forall|c: int| #[trigger] write_at(w, kb, c) == write_at(v, kb, c) by {}
    assert(no_protected_rb_from(w, kb, lk.min_commit_ts.0 as int)) by {
        assert forall|c: int| #[trigger] has_version(w, kb, c) && c >= lk.min_commit_ts.0 implies
            !(write_at(w, kb, c).unwrap().write_type == crate::ports::tikv::txn_types::WriteType::Rollback
                && crate::ports::tikv::txn_types::protected_write(write_at(w, kb, c).unwrap())) by {
            assert(has_version(v, kb, c));
        }
    }
    assert(lock_of(b) == Some(lk));
    assert forall|r: Read| cfg.c[t].data_keys.contains(k) && #[trigger] s.reads.contains(r) && r.key == k implies lock_floor(lk) > r.ts by {
        assert(s0.reads.contains(r));
    }
    lemma_pa_virt_rec(cfg, i, l, w, kb, lk, b, primary);
}

// ---------------------------------------------------------------------------------------------------------------
// the commits (`onepc.rs`'s, over the pessimistic pending locks)
// ---------------------------------------------------------------------------------------------------------------

/// The premises of the commits (`onepc_cpre`'s): the pending locks at the view after the prewrites, the records, the
/// decision's timestamp above the start and every minimum; and no version at it on a pending key (an amended key's
/// versions are below the start; a converted key's installed ones at or below its lock's conflict point, its rollback
/// records the premise `onepc_p_fresh`).
pub open spec fn onepc_p_cpre(cfg: TCfg, i: int, v: MvccView, x: MvccView, pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>,
    start_ts: TimeStamp, primary: Seq<u8>, c: int) -> bool
{
    &&& pend_ok_p(cfg, i, v, pend, start_ts, primary)
    &&& x == virt_view(v, pend, pend.len() as int)
    &&& recs_ok(pend, recs, start_ts, c)
    &&& start_ts.0 < c <= u64::MAX
    &&& forall|j: int| 0 <= j < pend.len() ==> (#[trigger] pend[j]).1.min_commit_ts.0 <= c
    &&& forall|j: int| 0 <= j < pend.len() ==> !has_version(v, (#[trigger] pend[j]).0.0@, c)
}

/// One pending key's commit (`lemma_onepc_cstep`'s): `lemma_commit_cert` at the running view.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_onepc_p_cstep(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, x: MvccView, pend: Seq<(Key, Lock, bool)>,
    recs: Seq<Seq<u8>>, start_ts: TimeStamp, primary: Seq<u8>, c: int, n: int)
    requires
        onepc_p_cpre(cfg, i, v, x, pend, recs, start_ts, primary, c), tx_known(cfg, start_ts.0 as int),
        0 <= n < pend.len(),
        onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, n),
    ensures onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, n + 1),
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let t = start_ts.0 as int;
    let l = onepc_clog(cfg, log, pend, t, c, n);
    let sd = replay(log);
    let s = replay(l);
    let xn = commit_virt_view(x, pend, recs, c, n);
    let e = pend[n];
    let kb = e.0.0@;
    let k = kid(kb);
    let lk = virt_lock(e.1);
    let rec = recs[n];
    assert(pend_entry_ok_p(cfg, i, v, e, start_ts, primary));
    assert(write_of_ok(rec, e.1, start_ts, c));
    lemma_virt_view(v, pend, pend.len() as int);
    axiom_kid(kb);
    // the virtual lock still stands at the key (not one of the committed ones)
    assert(!key_among(pend, n, kb)) by {
        if key_among(pend, n, kb) { let j = choose|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb; assert(pend[j].0.0@ != pend[n].0.0@); }
    }
    assert(x.lock.dom().contains(kb) && x.lock[kb] == lock_enc(lk));
    assert(lock_at(xn, kb) == Some(lk));
    // no version at `c` on the key: the snapshot's (`onepc_p_cpre`), the records written so far are other keys'
    axiom_with_ts(kb, c);
    assert(!rec_among(pend, n, c, with_ts(kb, c))) by {
        if rec_among(pend, n, c, with_ts(kb, c)) {
            let j = choose|j: int| 0 <= j < n && with_ts((#[trigger] pend[j]).0.0@, c) == with_ts(kb, c);
            axiom_with_ts(pend[j].0.0@, c);
            assert(pend[j].0.0@ != pend[n].0.0@);
        }
    }
    assert(!has_version(xn, kb, c)) by {
        assert(xn.write.dom().contains(with_ts(kb, c)) == x.write.dom().contains(with_ts(kb, c)));
        assert(x.write == v.write);
        assert(!has_version(v, kb, c));
    }
    assert(fresh_installed(s, k, c)) by {
        assert forall|u: int| #[trigger] s.installed.dom().contains((u, k)) implies s.installed[(u, k)] != c by {
            if s.installed[(u, k)] == c {
                let c2 = choose|c2: int| #[trigger] installs(xn, kof(k), u, c2);
                assert(s.installed[(u, k)] == c2);
                assert(has_version(xn, kb, c));
            }
        }
    }
    assert(commit_marked(xn, kb, c));
    assert(decided_commit(s, t, c));
    assert(commit_record(lk, start_ts, c) == commit_record(e.1, start_ts, c));
    assert(!is_pess_lock(lk));
    lemma_commit_cert(cfg, i, xn, s, kb, lk, start_ts, c, rec);
    let label = commit_label(cfg, s, k, t, c);
    let a = commit_action(cfg, s, k, t);
    assert(a == Action::ResolveCommit { txn: t, key: k });
    let s_ = local_apply(cfg, s, commit_ev(c), a);
    assert(cinv_locked(s, pend, t, n));
    assert(s.locks.dom().contains(k) && s.locks[k] == t);
    lemma_commit_keeps_facts(cfg, i, s, k, t, c);
    lemma_action_seg(cfg, i, l, label);
    let l2 = action_seg(cfg, l, label);
    assert(onepc_clog(cfg, log, pend, t, c, n + 1) == l2);
    let s2 = replay(l2);
    assert(s2 == s_);
    let x2 = commit_virt_view(x, pend, recs, c, n + 1);
    assert(x2 == commit_view(xn, kb, c, rec));
    // the invariant's pieces
    assert(cinv_frame(sd, s2, t, c));
    assert forall|j: int| n + 1 <= j < pend.len() implies s2.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s2.locks[kid(pend[j].0.0@)] == t by {
        assert(pend[j].0.0@ != kb);
        assert(pend_entry_ok_p(cfg, i, v, pend[j], start_ts, primary));
        lemma_kid_distinct(pend[j].0.0@, kb);
    }
    assert(cinv_locked(s2, pend, t, n + 1));
    assert forall|kb2: Seq<u8>| !key_among(pend, n + 1, kb2) implies (#[trigger] x2.lock.dom().contains(kb2) == x.lock.dom().contains(kb2))
        && (x.lock.dom().contains(kb2) ==> x2.lock[kb2] == x.lock[kb2]) by {
        assert(kb2 != kb) by { if kb2 == kb { assert(key_among(pend, n + 1, kb2)); } }
        assert(!key_among(pend, n, kb2)) by {
            if key_among(pend, n, kb2) { let j = choose|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb2; assert(key_among(pend, n + 1, kb2)); }
        }
    }
    assert forall|j: int| 0 <= j < n + 1 implies !x2.lock.dom().contains((#[trigger] pend[j]).0.0@) by {}
    assert(cinv_lock_view(x, x2, pend, n + 1));
    assert forall|p: Seq<u8>| !rec_among(pend, n + 1, c, p) implies (#[trigger] x2.write.dom().contains(p) == x.write.dom().contains(p))
        && (x.write.dom().contains(p) ==> x2.write[p] == x.write[p]) by {
        assert(p != with_ts(kb, c)) by { if p == with_ts(kb, c) { assert(rec_among(pend, n + 1, c, p)); } }
        assert(!rec_among(pend, n, c, p)) by {
            if rec_among(pend, n, c, p) { let j = choose|j: int| 0 <= j < n && with_ts((#[trigger] pend[j]).0.0@, c) == p; assert(rec_among(pend, n + 1, c, p)); }
        }
    }
    assert forall|j: int| 0 <= j < n + 1 implies x2.write.dom().contains(with_ts((#[trigger] pend[j]).0.0@, c)) && x2.write[with_ts(pend[j].0.0@, c)] == recs[j] by {
        if j < n {
            axiom_with_ts(pend[j].0.0@, c);
            assert(pend[j].0.0@ != kb);
            assert(with_ts(pend[j].0.0@, c) != with_ts(kb, c));
        }
    }
    assert(cinv_write_view(x, x2, pend, recs, c, n + 1));
    assert(cinv_others(replay(log), s, pend, n));
    assert(s2.locks == s.locks.remove(k) && s2.mins == s.mins.remove(k));
    lemma_cinv_others_step(replay(log), s, s2, pend, n, k);
    assert(onepc_cinv(cfg, i, log, x, pend, recs, t, c, n + 1));
}

/// The commits, folded.
pub proof fn lemma_onepc_p_commits(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, x: MvccView, pend: Seq<(Key, Lock, bool)>,
    recs: Seq<Seq<u8>>, start_ts: TimeStamp, primary: Seq<u8>, c: int, n: int)
    requires
        onepc_p_cpre(cfg, i, v, x, pend, recs, start_ts, primary, c), tx_known(cfg, start_ts.0 as int),
        0 <= n <= pend.len(),
        onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, 0),
    ensures onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, n),
    decreases n,
{
    if n > 0 {
        lemma_onepc_p_commits(cfg, i, log, v, x, pend, recs, start_ts, primary, c, n - 1);
        lemma_onepc_p_cstep(cfg, i, log, v, x, pend, recs, start_ts, primary, c, n - 1);
    }
}

/// The commit segments compose: each `ResolveCommit` under the store's decision.
pub proof fn lemma_onepc_p_commits_composed(cfg: TCfg, si: int, ld: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sd: Seq<int>, v: MvccView, x: MvccView,
    pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, start_ts: TimeStamp, primary: Seq<u8>, c: int, n: int)
    requires
        store_composed(cfg, si, ld, env, others, sd), begun(env, start_ts.0 as int),
        onepc_p_cpre(cfg, si, v, x, pend, recs, start_ts, primary, c), tx_known(cfg, start_ts.0 as int),
        onepc_cinv(cfg, si, ld, x, pend, recs, start_ts.0 as int, c, 0),
        authorized(ld, start_ts.0 as int, c),
        0 <= n <= pend.len(),
    ensures store_composed(cfg, si, onepc_clog(cfg, ld, pend, start_ts.0 as int, c, n), env, others, onepc_sched(sd, n)),
    decreases n,
{
    let t = start_ts.0 as int;
    if n > 0 {
        lemma_onepc_p_commits_composed(cfg, si, ld, env, others, sd, v, x, pend, recs, start_ts, primary, c, n - 1);
        lemma_onepc_p_commits(cfg, si, ld, v, x, pend, recs, start_ts, primary, c, n - 1);
        lemma_onepc_p_commits(cfg, si, ld, v, x, pend, recs, start_ts, primary, c, n);
        let l = onepc_clog(cfg, ld, pend, t, c, n - 1);
        let sc = onepc_sched(sd, n - 1);
        let k = kid(pend[n - 1].0.0@);
        assert(authorized(l, t, c));
        lemma_run_wf(cfg, si, ld, env, others, sd); // the authority is this store's: the primary is here
        assert(crate::protocol::TiKV::ghost_log::primary_home(cfg, t) == si);
        assert(crate::ports::tikv::surface::compose_bridge::prim_log(cfg, si, l, env, others, t) == l);
        assert(crate::ports::tikv::surface::compose_bridge::prim_authorized(cfg, si, l, env, others, t, c));
        assert(commit_evidence_at(cfg, si, l, env, others, t, c));
        lemma_ev_commit(cfg, si, l, env, others, sc, k, t, c);
        lemma_store_segment(cfg, si, l, env, others, sc, commit_label(cfg, replay(l), k, t, c));
    }
}

// ---------------------------------------------------------------------------------------------------------------
// the composition
// ---------------------------------------------------------------------------------------------------------------

/// The history of a pessimistic one-phase write without a fallback: the prewrites, the decision, the commits.
pub open spec fn onepc_p_dlog(cfg: TCfg, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, t: int, c: int) -> Seq<Entry> {
    action_seg(cfg, onepc_p_plog(cfg, log, v, pend, t, pend.len() as int), decide_label(t, c))
}
pub open spec fn onepc_p_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, t: int, c: int) -> Seq<Entry> {
    onepc_clog(cfg, onepc_p_dlog(cfg, log, v, pend, t, c), pend, t, c, pend.len() as int)
}
pub open spec fn onepc_p_sched(sched: Seq<int>, v: MvccView, pend: Seq<(Key, Lock, bool)>) -> Seq<int> {
    onepc_sched(onepc_p_psched(sched, v, pend, pend.len() as int).push(0), pend.len() as int)
}

/// A pessimistic one-phase write without a fallback composes with the environment (`lemma_onepc_composed`'s): the
/// prewrites over the virtual view, the store's decision at the maximum of the minima, the commits. Premises beyond the
/// store-level ones: the client began the transaction and has not given up on it, the request carries all of its keys,
/// `c` is the maximum, no version at `c` on a pending key.
#[verifier::rlimit(100)]
pub proof fn lemma_onepc_p_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, start_ts: TimeStamp, primary: Seq<u8>, c: int)
    requires
        store_composed(cfg, si, log, env, others, sched), onepc_p_pre(cfg, si, log, v, pend, start_ts, primary),
        begun(env, start_ts.0 as int), !replay(env).cancelled.contains(start_ts.0 as int),
        !replay(log).gave_up.contains(start_ts.0 as int), // [PL-2] the client contract: a one-phase write is not of a given-up transaction
        onepc_cover(cfg, v, pend, start_ts.0 as int), onepc_max(cfg, v, pend, start_ts.0 as int, c),
        recs_ok(pend, recs, start_ts, c), c <= u64::MAX,
        forall|j: int| 0 <= j < pend.len() ==> !has_version(v, (#[trigger] pend[j]).0.0@, c),
        forall|k: int| #[trigger] cfg.c[start_ts.0 as int].keys.contains(k) ==> mine(cfg, si, k), // a one-phase transaction's keys are all this store's
    ensures ({
        let t = start_ts.0 as int;
        let x = virt_view(v, pend, pend.len() as int);
        let l2 = onepc_p_log(cfg, log, v, pend, t, c);
        &&& store_composed(cfg, si, l2, env, others, onepc_p_sched(sched, v, pend))
        &&& store_inv(cfg, si, l2, commit_virt_view(x, pend, recs, c, pend.len() as int))
        &&& onepc_cinv(cfg, si, onepc_p_dlog(cfg, log, v, pend, t, c), x, pend, recs, t, c, pend.len() as int)
        &&& onepc_end_frame(cfg, replay(log), replay(l2), t, c)
    }),
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let t = start_ts.0 as int;
    let len = pend.len() as int;
    let s0 = replay(log);
    // the primary is a pending key, hosted here
    assert(cfg.c[t].keys.contains(cfg.c[t].primary) && crate::protocol::TiKV::ghost_log::tcfg_ok(cfg)) by {
        reveal(store_composed); assert(crate::protocol::TiKV::model::config_ok(cfg.c));
    }
    crate::ports::tikv::surface::codec::axiom_kof(cfg.c[t].primary);
    // the transaction's own async lock is no pending key's (those are the transaction's pessimistic locks or free)
    assert(!own_async_sec(cfg, v, kof(cfg.c[t].primary), t));
    let jp = choose|j: int| 0 <= j < len && kid((#[trigger] pend[j]).0.0@) == cfg.c[t].primary;
    let kbp = pend[jp].0.0@;
    assert(pend_entry_ok_p(cfg, si, v, pend[jp], start_ts, primary));
    axiom_kid(kbp);
    assert(kof(cfg.c[t].primary) == kbp);
    assert(primary_home(cfg, t) == si);
    lemma_run_wf(cfg, si, log, env, others, sched);
    // not aborted, not committed, not decided: the primary holds the transaction's pessimistic lock (the Couple: a lock on a
    // transaction's primary is no aborted transaction's; a locked key is not installed for its locker; a decided
    // transaction's primary holds a minimum, a pessimistic lock none), or is free with every version below the start
    if pend[jp].2 {
        assert(lock_at(v, kbp) is Some && is_pess_lock(lock_at(v, kbp).unwrap()) && lock_at(v, kbp).unwrap().ts == start_ts);
        // the Couple's lock clauses at the primary, in steps
        assert(mine(cfg, si, cfg.c[t].primary));
        assert(lock_at(v, kof(cfg.c[t].primary)) is Some);
        assert(s0.locks.dom().contains(cfg.c[t].primary));
        assert(s0.locks[cfg.c[t].primary] == lock_txn(lock_at(v, kof(cfg.c[t].primary)).unwrap()));
        assert(lock_txn(lock_at(v, kbp).unwrap()) == t);
        assert(s0.locks.dom().contains(cfg.c[t].primary) && s0.locks[cfg.c[t].primary] == t);
        assert(!s0.gave_up.contains(t)); // [PL-2] the contract; the Couple: an aborted transaction's primary lock is a given-up one's
        assert(!s0.aborted.contains(t));
        assert(!s0.installed.dom().contains((t, cfg.c[t].primary)));
        assert(!has_min(cfg, cfg.c[t].primary, lock_at(v, kbp).unwrap()));
        assert(!s0.mins.dom().contains(cfg.c[t].primary));
        assert(!s0.decided.dom().contains(t));
    } else {
        assert(lock_at(v, kbp) is None);
        assert(!s0.aborted.contains(t)) by {
            if s0.aborted.contains(t) {
                if exists|c2: int| #[trigger] has_version(v, kof(cfg.c[t].primary), c2) && c2 > t {
                    let c2 = choose|c2: int| #[trigger] has_version(v, kof(cfg.c[t].primary), c2) && c2 > t;
                    assert(c2 < t);
                } else {
                    assert(rolls_back(v, kbp, t));
                    assert(has_version(v, kbp, t));
                }
            }
        }
        assert(!s0.installed.dom().contains((t, cfg.c[t].primary))) by {
            if s0.installed.dom().contains((t, cfg.c[t].primary)) {
                let c2 = choose|c2: int| #[trigger] installs(v, kof(cfg.c[t].primary), t, c2);
                assert(s0.installed[(t, cfg.c[t].primary)] == c2);
                assert(s0.commits.dom().contains(t));
                assert(c2 > t);
                assert(has_version(v, kbp, c2));
            }
        }
        assert(!s0.locks.dom().contains(cfg.c[t].primary));
        assert(!s0.decided.dom().contains(t));
    }
    assert(!s0.commits.dom().contains(t));
    // the prewrites
    lemma_onepc_p_prewrites(cfg, si, log, v, pend, start_ts, primary, len);
    lemma_onepc_p_prewrites_composed(cfg, si, log, env, others, sched, v, pend, start_ts, primary, len);
    let lp = onepc_p_plog(cfg, log, v, pend, t, len);
    let sp = onepc_p_psched(sched, v, pend, len);
    let x = virt_view(v, pend, len);
    let s = replay(lp);
    lemma_virt_view(v, pend, len);
    // the decision's premises: every key locked by `t` with its minimum, at most `c`, one at `c`; the primary's floor. A
    // key with the transaction's own async lock is no pending key: as it was
    assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) && own_async_sec(cfg, v, kof(k), t) implies
        !kid_among(pend, len, k) && s.locks.dom().contains(k) && s.locks[k] == t && s.mins.dom().contains(k)
        && s.mins[k] == lock_floor(lock_at(v, kof(k)).unwrap()) by {
        if kid_among(pend, len, k) {
            let j = choose|j: int| 0 <= j < len && kid((#[trigger] pend[j]).0.0@) == k;
            assert(pend_entry_ok_p(cfg, si, v, pend[j], start_ts, primary));
            axiom_kid(pend[j].0.0@);
        }
        assert(cfg.home.dom().contains(k) && 0 <= cfg.home[k] < cfg.n);
        assert(mine(cfg, si, k));
        let lk = lock_at(v, kof(k)).unwrap();
        assert(lock_at(v, kof(k)) is Some);
        assert(s0.locks.dom().contains(k));
        assert(s0.locks[k] == lock_txn(lk));
        assert(has_min(cfg, k, lk));
        assert(s0.mins.dom().contains(k));
        assert(s0.mins[k] == lock_floor(lk));
        assert(onepc_p_pinv(cfg, si, log, v, pend, t, len));
        assert(pinv_others(s0, s, pend, len));
        assert(s.locks.dom().contains(k) == s0.locks.dom().contains(k));
        assert(s.locks[k] == s0.locks[k] && s.mins.dom().contains(k) && s.mins[k] == s0.mins[k]);
    }
    assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) implies s.locks.dom().contains(k) && s.locks[k] == t && s.mins.dom().contains(k)
        && s.mins[k] <= c by {
        if kid_among(pend, len, k) {
            let j = choose|j: int| 0 <= j < len && kid((#[trigger] pend[j]).0.0@) == k;
            assert(lock_floor(pend[j].1) <= c);
        }
    }
    assert(exists|k: int| #[trigger] cfg.c[t].keys.contains(k) && s.mins[k] == c) by {
        if exists|j: int| 0 <= j < len && lock_floor((#[trigger] pend[j]).1) == c {
            let j = choose|j: int| 0 <= j < len && lock_floor((#[trigger] pend[j]).1) == c;
            assert(pend_entry_ok_p(cfg, si, v, pend[j], start_ts, primary));
            assert(cfg.c[t].keys.contains(kid(pend[j].0.0@)) && s.mins[kid(pend[j].0.0@)] == c);
        } else {
            let k = choose|k: int| #[trigger] cfg.c[t].keys.contains(k) && own_async_sec(cfg, v, kof(k), t) && lock_floor(lock_at(v, kof(k)).unwrap()) == c;
            assert(s.mins[k] == c);
        }
    }
    assert(s.lock_min.dom().contains(cfg.c[t].primary) && s.lock_min[cfg.c[t].primary] <= c) by {
        assert(x.lock.dom().contains(kbp) && x.lock[kbp] == lock_enc(virt_lock(pend[jp].1)));
        assert(lock_at(x, kof(cfg.c[t].primary)) == Some(virt_lock(pend[jp].1)));
        assert(lock_floor(virt_lock(pend[jp].1)) == lock_floor(pend[jp].1));
    }
    assert(pinv_frame(s0, s));
    assert(!s.commits.dom().contains(t) && !s.aborted.contains(t));
    assert(store_inv(cfg, si, lp, x));
    lemma_decide_composed(cfg, si, lp, env, others, sp, x, t, c);
    // the commits
    let ld = onepc_p_dlog(cfg, log, v, pend, t, c);
    let sd = sp.push(0);
    let sdp = replay(ld);
    assert(onepc_clog(cfg, ld, pend, t, c, 0) == ld);
    assert(commit_virt_view(x, pend, recs, c, 0) == x);
    assert(cinv_frame(sdp, sdp, t, c));
    assert forall|j: int| 0 <= j < len implies sdp.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && sdp.locks[kid(pend[j].0.0@)] == t by {}
    assert(cinv_locked(sdp, pend, t, 0));
    assert(cinv_lock_view(x, x, pend, 0));
    assert(cinv_write_view(x, x, pend, recs, c, 0));
    assert(cinv_others(sdp, sdp, pend, 0));
    assert(onepc_cinv(cfg, si, ld, x, pend, recs, t, c, 0));
    assert forall|j: int| 0 <= j < len implies (#[trigger] pend[j]).1.min_commit_ts.0 <= c by {
        assert(pend_entry_ok_p(cfg, si, v, pend[j], start_ts, primary));
        assert(lock_floor(pend[j].1) <= c);
    }
    assert(start_ts.0 < c) by {
        assert(pend_entry_ok_p(cfg, si, v, pend[jp], start_ts, primary));
        assert(lock_floor(pend[jp].1) <= c);
    }
    assert(onepc_p_cpre(cfg, si, v, x, pend, recs, start_ts, primary, c));
    lemma_onepc_p_commits(cfg, si, ld, v, x, pend, recs, start_ts, primary, c, len);
    lemma_onepc_p_commits_composed(cfg, si, ld, env, others, sd, v, x, pend, recs, start_ts, primary, c, len);
    // the end frame: a pending key is unlocked at the end, any other key's lock as it was
    let l2 = onepc_p_log(cfg, log, v, pend, t, c);
    let s1 = replay(l2);
    let xn = commit_virt_view(x, pend, recs, c, len);
    assert(cinv_frame(sdp, s1, t, c) && cinv_others(sdp, s1, pend, len) && cinv_lock_view(x, xn, pend, len));
    assert(couple(cfg, si, xn, s1));
    assert forall|j: int| 0 <= j < len implies !s1.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) by {
        assert(pend_entry_ok_p(cfg, si, v, pend[j], start_ts, primary));
        axiom_kid(pend[j].0.0@);
        assert(!xn.lock.dom().contains(pend[j].0.0@));
    }
    assert(pinv_others(s0, s, pend, len));
    assert forall|k: int| #[trigger] s1.mins.dom().contains(k) && s1.locks.dom().contains(k) implies
        (s0.mins.dom().contains(k) && s0.locks.dom().contains(k) && s1.locks[k] == s0.locks[k]) || s1.locks[k] == t by {
        if kid_among(pend, len, k) {
            let j = choose|j: int| 0 <= j < len && kid((#[trigger] pend[j]).0.0@) == k;
        } else {
            assert(s.locks.dom().contains(k) == s0.locks.dom().contains(k));
        }
    }
    assert(locks_frame(s0, s1, t));
    assert(!s1.locks.dom().contains(cfg.c[t].primary)) by { assert(kid(pend[jp].0.0@) == cfg.c[t].primary); }
    assert(s1.commit_auth == s0.commit_auth.insert(t, c) && s1.decided == s0.decided.insert(t, c));
    assert(sdp.installed == s.installed && sdp.aborted == s.aborted);
    assert forall|t2: int| t2 != t && #[trigger] s1.commits.dom().contains(t2) implies s0.commits.dom().contains(t2) by {
        assert(sdp.commits.dom().contains(t2));
    }
    assert forall|p: (int, int)| p.0 != t && #[trigger] s1.installed.dom().contains(p) implies s0.installed.dom().contains(p) by {
        assert(sdp.installed.dom().contains(p));
    }
    assert(onepc_end_frame(cfg, s0, s1, t, c));
}

// ---------------------------------------------------------------------------------------------------------------
// from the command's chain
// ---------------------------------------------------------------------------------------------------------------

/// The premises the chain's facts are read under (`onepc_chain_pre`'s, for the pessimistic chain): the request's
/// (`pp_premises`), the one-phase client contracts, and the manager's fact over the protected rollbacks at each step's reported
/// minimum (`pess_1pc_rb`). [fix T-4] No P-3: the step's minimum is above the converted lock's `for_update_ts`.
pub open spec fn onepc_p_chain_pre(cfg: TCfg, i: int, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    let t = start_ts.0 as int;
    &&& prewrite_chain_1pc_pess(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs)
    &&& pp_premises(cfg, i, ms, start_ts, primary, ttl, min_commit_ts, fut)
    &&& view_ok(v)
    &&& onepc_muts_ok(ms) && prim_not_async(cfg, v, t) && cfg.one_pc.contains(t)
    &&& forall|j: int| 0 <= j < ms.len() && (#[trigger] outs[j]) is Ok ==> no_protected_rb_from(v, ms[j].spec_key().0@, outs[j].unwrap().0.0 as int)
}

/// Before the fallback every step pended its key's lock (the conversion's, flagged, or the amend's), or met the
/// transaction's own async lock at a secondary (`lemma_onepc_chain_to`'s).
#[verifier::rlimit(100)]
pub proof fn lemma_onepc_p_chain_to(cfg: TCfg, i: int, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int)
    requires
        onepc_p_chain_pre(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs),
        0 <= n <= ms.len(), n <= fb,
    ensures
        chain_pend(cfg, v, ms, outs, pends[n], n, start_ts.0 as int), defaults_only(states[n]),
        forall|q: int| 0 <= q < pends[n].len() ==> #[trigger] pend_entry_ok_p(cfg, i, v, pends[n][q], start_ts, primary),
    decreases n,
{
    let t = start_ts.0 as int;
    if n > 0 {
        lemma_onepc_p_chain_to(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs, n - 1);
        let j = n - 1;
        let m = ms[j];
        let kb = m.spec_key().0@;
        let r = outs[j];
        let p0 = pends[j];
        assert(prewrite_step_1pc_k(Some(fut), v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states[j], states[j + 1],
            pends[j], pends[j + 1], r) && !too_large(r) && (r is Ok ==> r.unwrap().0.0 != 0));
        assert(prewrite_step_pess_1pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, states[j], states[j + 1],
            pends[j], pends[j + 1], r));
        assert(j != fb && (r is Ok || too_large(r)));
        assert(r is Ok);
        assert(!(m is CheckNotExists) && !(m is SharedLock));
        assert(muts_hosted(cfg, i, ms, t));
        assert(is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb)) && (is_data_mutation(m) <==> cfg.c[t].data_keys.contains(kid(kb))));
        let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
        // the earlier pending keys are earlier steps' keys: none is this step's
        assert forall|q: int| 0 <= q < p0.len() implies (#[trigger] p0[q]).0.0@ != kb by {
            let j2 = choose|j2: int| #![trigger ms[j2]] 0 <= j2 < j && p0[q].0.0@ == ms[j2].spec_key().0@ && outs[j2] is Ok
                && lock_floor(p0[q].1) == outs[j2].unwrap().0.0 as int;
            assert(ms[j2].spec_key().0@ != ms[j].spec_key().0@);
        }
        if own && lock_at(v, kb).unwrap().lock_type != LockType::Pessimistic {
            // the transaction's own prewrite lock: async (a two-phase one reports no minimum), at a secondary
            let lk = lock_at(v, kb).unwrap();
            assert(lk.use_async_commit);
            assert(v.lock.dom().contains(kb));
            assert(lk.min_commit_ts.0 > lk.ts.0);
            assert(kid(kb) != cfg.c[t].primary) by {
                if kid(kb) == cfg.c[t].primary { axiom_kid(kb); assert(kof(cfg.c[t].primary) == kb); }
            }
            assert(own_async_sec(cfg, v, kb, t));
            assert(pends[n] == p0 && states[n] == states[j]);
            assert forall|q: int| #![trigger pends[n][q]] 0 <= q < pends[n].len() implies exists|j2: int| #![trigger ms[j2]] 0 <= j2 < n
                && pends[n][q].0.0@ == ms[j2].spec_key().0@ && outs[j2] is Ok && lock_floor(pends[n][q].1) == outs[j2].unwrap().0.0 as int by {
                let j2 = choose|j2: int| #![trigger ms[j2]] 0 <= j2 < j && p0[q].0.0@ == ms[j2].spec_key().0@ && outs[j2] is Ok
                    && lock_floor(p0[q].1) == outs[j2].unwrap().0.0 as int;
            }
            assert forall|j2: int| #![trigger ms[j2]] 0 <= j2 < n implies key_among(pends[n], pends[n].len() as int, ms[j2].spec_key().0@)
                || (own_async_sec(cfg, v, ms[j2].spec_key().0@, t) && outs[j2] is Ok
                    && lock_floor(lock_at(v, ms[j2].spec_key().0@).unwrap()) == outs[j2].unwrap().0.0 as int) by {}
        } else {
            // the conversion (flagged) or the amend: the pending lock with the step's minimum
            let e = pends[n].last();
            assert(pends[n] == p0.push(e));
            let l = e.1;
            assert(pending_1pc_p(p0, pends[n], kb, lock_type_of(m).unwrap(), primary, start_ts, m.spec_value(), txn_size, r.unwrap().0, txn_source, own));
            assert(e.0.0@ == kb && e.2 == own);
            assert(lock_shape_1pc_p(l, lock_type_of(m).unwrap(), primary, start_ts, m.spec_value(), txn_size, r.unwrap().0, txn_source));
            assert(lock_floor(l) == r.unwrap().0.0 as int);
            assert(short_len_ok(l)) by {
                if l.short_value is Some { assert(!long_value(m.spec_value())); }
            }
            assert(pp_premises(cfg, i, ms, start_ts, primary, ttl, min_commit_ts, fut));
            if own {
                let l0 = lock_at(v, kb).unwrap();
                assert(v.lock.dom().contains(kb));
                assert(l0.ttl < crate::ports::tikv::surface::views::TTL_BOUND && l0.for_update_ts.0 >= l0.ts.0);
                assert(lock_floor(l) > l0.for_update_ts.0);
            } else {
                assert(lock_at(v, kb) is None);
                assert(cfg.c[t].lockable.contains(kid(kb)));
            }
            assert(lock_record_pess_async_ok(virt_lock(l)));
            assert(lock_floor(l) >= cfg.c[t].initial_floor);
            assert(no_protected_rb_from(v, kb, l.min_commit_ts.0 as int));
            assert(pend_entry_ok_p(cfg, i, v, e, start_ts, primary));
            let pn = pends[n];
            assert forall|q: int| 0 <= q < pn.len() implies #[trigger] pend_entry_ok_p(cfg, i, v, pn[q], start_ts, primary) by {
                if q < p0.len() { assert(pn[q] == p0[q]); }
            }
            assert(distinct_keys(pn)) by {
                assert forall|q1: int, q2: int| 0 <= q1 < pn.len() && 0 <= q2 < pn.len() && q1 != q2 implies (#[trigger] pn[q1]).0.0@ != (#[trigger] pn[q2]).0.0@ by {
                    if q1 < p0.len() && q2 < p0.len() { assert(pn[q1] == p0[q1] && pn[q2] == p0[q2]); }
                    else if q1 < p0.len() { assert(pn[q1] == p0[q1]); assert(p0[q1].0.0@ != kb); }
                    else { assert(pn[q2] == p0[q2]); assert(p0[q2].0.0@ != kb); }
                }
            }
            assert forall|q: int| #![trigger pn[q]] 0 <= q < pn.len() implies exists|j2: int| #![trigger ms[j2]] 0 <= j2 < n
                && pn[q].0.0@ == ms[j2].spec_key().0@ && outs[j2] is Ok && lock_floor(pn[q].1) == outs[j2].unwrap().0.0 as int by {
                if q < p0.len() {
                    assert(pn[q] == p0[q]);
                    let j2 = choose|j2: int| #![trigger ms[j2]] 0 <= j2 < j && p0[q].0.0@ == ms[j2].spec_key().0@ && outs[j2] is Ok
                        && lock_floor(p0[q].1) == outs[j2].unwrap().0.0 as int;
                } else {
                    assert(pn[q] == e);
                    assert(pn[q].0.0@ == ms[j].spec_key().0@);
                }
            }
            assert forall|j2: int| #![trigger ms[j2]] 0 <= j2 < n implies key_among(pn, pn.len() as int, ms[j2].spec_key().0@)
                || (own_async_sec(cfg, v, ms[j2].spec_key().0@, t) && outs[j2] is Ok
                    && lock_floor(lock_at(v, ms[j2].spec_key().0@).unwrap()) == outs[j2].unwrap().0.0 as int) by {
                if j2 < j {
                    if key_among(p0, p0.len() as int, ms[j2].spec_key().0@) {
                        let q = choose|q: int| 0 <= q < p0.len() && (#[trigger] p0[q]).0.0@ == ms[j2].spec_key().0@;
                        assert(pn[q] == p0[q]);
                    }
                } else {
                    assert(pn[p0.len() as int] == e);
                }
            }
            assert forall|q: int| 0 <= q < states[n].len() implies (#[trigger] states[n][q]) is Put && states[n][q]->Put_0@ == CF_DEFAULT@ by {
                if q < states[j].len() { assert(states[n][q] == states[j][q]); }
            }
        }
    } else {
        assert(pends[0].len() == 0 && states[0].len() == 0);
    }
}

/// The chain's maximum without a fallback (`lemma_onepc_chain_max`'s): one of the pending minima or the own async locks'
/// minima, at least each of them, above the start; every key of the transaction pended or holding its own async lock.
#[verifier::rlimit(60)]
pub proof fn lemma_onepc_p_chain_max(cfg: TCfg, i: int, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        onepc_p_chain_pre(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs),
        fb >= ms.len(), ms.len() > 0, onepc_req_cover(cfg, ms, start_ts.0 as int),
        cfg.c[start_ts.0 as int].keys.contains(cfg.c[start_ts.0 as int].primary),
        pends.len() == ms.len() + 1,
        chain_pend(cfg, v, ms, outs, pends.last(), ms.len() as int, start_ts.0 as int),
        pend_ok_p(cfg, i, v, pends.last(), start_ts, primary),
    ensures ({
        let pend = pends.last();
        let c = fmax(outs, ms.len() as int);
        &&& onepc_max(cfg, v, pend, start_ts.0 as int, c) && start_ts.0 < c <= u64::MAX
        &&& onepc_cover(cfg, v, pend, start_ts.0 as int)
    }),
{
    let t = start_ts.0 as int;
    let len = ms.len() as int;
    let pend = pends.last();
    let c = fmax(outs, len);
    // a pending key holds the transaction's pessimistic lock or none (no async one), so a step's key is pended or holds
    // the own async lock, not both
    assert forall|j: int| 0 <= j < len && #[trigger] key_among(pend, pend.len() as int, ms[j].spec_key().0@) implies
        !own_async_sec(cfg, v, ms[j].spec_key().0@, t) by {
        let q = choose|q: int| 0 <= q < pend.len() && (#[trigger] pend[q]).0.0@ == ms[j].spec_key().0@;
        assert(pend_entry_ok_p(cfg, i, v, pend[q], start_ts, primary));
        if lock_at(v, pend[q].0.0@) is Some { assert(v.lock.dom().contains(pend[q].0.0@)); }
    }
    assert(muts_hosted(cfg, i, ms, t));
    // the maximum
    assert forall|j: int| 0 <= j < len implies (#[trigger] outs[j]) is Ok by {
        assert(j != fb && !too_large(outs[j]) && (outs[j] is Ok || too_large(outs[j])));
    }
    lemma_fmax_bounds(outs, len);
    assert forall|q: int| 0 <= q < pend.len() implies lock_floor((#[trigger] pend[q]).1) <= c by {
        let j = choose|j: int| #![trigger ms[j]] 0 <= j < len && pend[q].0.0@ == ms[j].spec_key().0@ && outs[j] is Ok
            && lock_floor(pend[q].1) == outs[j].unwrap().0.0 as int;
        assert(outs[j].unwrap().0.0 as int <= c);
    }
    // every key of the transaction is a step's (the request is the whole transaction)
    assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) implies exists|j: int| #![trigger ms[j]] 0 <= j < len
        && kid(ms[j].spec_key().0@) == k && kof(k) == ms[j].spec_key().0@ by {
        let j = choose|j: int| 0 <= j < ms.len() && kid((#[trigger] ms[j]).spec_key().0@) == k;
        assert(is_encoded(ms[j].spec_key().0@));
        axiom_kid(ms[j].spec_key().0@);
    }
    assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) && own_async_sec(cfg, v, kof(k), t) implies lock_floor(lock_at(v, kof(k)).unwrap()) <= c by {
        let j = choose|j: int| #![trigger ms[j]] 0 <= j < len && kid(ms[j].spec_key().0@) == k && kof(k) == ms[j].spec_key().0@;
        assert(!key_among(pend, pend.len() as int, ms[j].spec_key().0@));
        assert(outs[j].unwrap().0.0 as int <= c);
    }
    let j0 = choose|j: int| 0 <= j < len && (#[trigger] outs[j]).unwrap().0.0 as int == c;
    let kb0 = ms[j0].spec_key().0@;
    axiom_kid(kb0);
    if key_among(pend, pend.len() as int, kb0) {
        let q = choose|q: int| 0 <= q < pend.len() && (#[trigger] pend[q]).0.0@ == kb0;
        let j = choose|j: int| #![trigger ms[j]] 0 <= j < len && pend[q].0.0@ == ms[j].spec_key().0@ && outs[j] is Ok
            && lock_floor(pend[q].1) == outs[j].unwrap().0.0 as int;
        assert(j == j0) by { if j != j0 { assert(ms[j].spec_key().0@ != ms[j0].spec_key().0@); } }
        assert(lock_floor(pend[q].1) == c);
    } else {
        assert(own_async_sec(cfg, v, kb0, t));
        assert(cfg.c[t].keys.contains(kid(kb0)) && kof(kid(kb0)) == kb0);
        assert(lock_floor(lock_at(v, kof(kid(kb0))).unwrap()) == c);
    }
    assert(onepc_max(cfg, v, pend, t, c));
    // the primary is pended (a key with the own async lock is a secondary): its floor is above the start
    let jp = choose|j: int| #![trigger ms[j]] 0 <= j < len && kid(ms[j].spec_key().0@) == cfg.c[t].primary && kof(cfg.c[t].primary) == ms[j].spec_key().0@;
    assert(!own_async_sec(cfg, v, ms[jp].spec_key().0@, t));
    let qp = choose|q: int| 0 <= q < pend.len() && (#[trigger] pend[q]).0.0@ == ms[jp].spec_key().0@;
    assert(start_ts.0 < c) by {
        assert(pend_entry_ok_p(cfg, i, v, pend[qp], start_ts, primary));
        assert(lock_floor(pend[qp].1) <= c);
    }
    assert(c <= u64::MAX) by {
        assert(outs[j0].unwrap().0.0 as int <= u64::MAX);
    }
    // the cover
    assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) implies kid_among(pend, pend.len() as int, k) || own_async_sec(cfg, v, kof(k), t) by {
        let j = choose|j: int| #![trigger ms[j]] 0 <= j < len && kid(ms[j].spec_key().0@) == k && kof(k) == ms[j].spec_key().0@;
        if key_among(pend, pend.len() as int, ms[j].spec_key().0@) {
            let q = choose|q: int| 0 <= q < pend.len() && (#[trigger] pend[q]).0.0@ == ms[j].spec_key().0@;
            assert(kid(pend[q].0.0@) == k);
        }
    }
}

/// `kb` is the key of one of the first `n` pending locks with the flag (a converted lock, deleted at the commit).
pub open spec fn rm_among(pend: Seq<(Key, Lock, bool)>, n: int, kb: Seq<u8>) -> bool {
    exists|j: int| 0 <= j < n && (#[trigger] pend[j]).2 && pend[j].0.0@ == kb
}

/// The records and the deletions over `old`, of the first `m` pending locks (`recs_view_ok`'s): the flagged keys' locks
/// gone, the other locks as they were; each record at its key and `c`, the other positions as they were.
pub open spec fn recs_view_ok_p(w0: MvccView, w: MvccView, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, n0: int, c: int, m: int) -> bool {
    &&& forall|kb: Seq<u8>| !rm_among(pend, m, kb) ==> (#[trigger] w.lock.dom().contains(kb) == w0.lock.dom().contains(kb))
        && (w0.lock.dom().contains(kb) ==> w.lock[kb] == w0.lock[kb])
    &&& forall|j: int| 0 <= j < m && (#[trigger] pend[j]).2 ==> !w.lock.dom().contains(pend[j].0.0@)
    &&& forall|p: Seq<u8>| !rec_among(pend, m, c, p) ==> (#[trigger] w.write.dom().contains(p) == w0.write.dom().contains(p))
        && (w0.write.dom().contains(p) ==> w.write[p] == w0.write[p])
    &&& forall|j: int| 0 <= j < m ==> w.write.dom().contains(with_ts((#[trigger] pend[j]).0.0@, c))
        && w.write[with_ts(pend[j].0.0@, c)] == new[n0 + pend_pos(pend, j)]->Put_2@
}

/// The layout of `records_of_pending_p`'s entries (without the records' contents): what the view over them reads.
pub open spec fn recs_layout_p(old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, c: int) -> bool {
    let n = old.len() as int;
    &&& new.len() == n + pend.len() + rm_count(pend)
    &&& forall|i: int| 0 <= i < n ==> new[i] == old[i]
    &&& forall|i: int| #![trigger pend_pos(pend, i)] 0 <= i < pend.len() ==> {
        let q = n + pend_pos(pend, i);
        &&& new[q] is Put && new[q]->Put_0@ == CF_WRITE@ && new[q]->Put_1.0@ == with_ts(pend[i].0.0@, c)
        &&& pend[i].2 ==> new[q + 1] is Delete && new[q + 1]->Delete_0@ == CF_LOCK@ && new[q + 1]->Delete_1.0@ == pend[i].0.0@
    }
}

pub proof fn lemma_recs_layout_p(old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, c: int)
    requires records_of_pending_p(old, new, pend, start_ts, c),
    ensures recs_layout_p(old, new, pend, c),
{
}

/// One pending lock's entries over the view: its record at `p0` (the write family), then, flagged, its key's `Delete` (the
/// lock family).
#[verifier::spinoff_prover]
pub proof fn lemma_view_step_p(v: MvccView, new: Seq<Modify>, q: int, p0: Seq<u8>, kb: Seq<u8>, rm: bool)
    requires
        0 <= q, q + 1 + (if rm { 1int } else { 0int }) <= new.len(),
        new[q] is Put && new[q]->Put_0@ == CF_WRITE@ && new[q]->Put_1.0@ == p0,
        rm ==> new[q + 1] is Delete && new[q + 1]->Delete_0@ == CF_LOCK@ && new[q + 1]->Delete_1.0@ == kb,
    ensures ({
        let wp = view_after(v, new.take(q));
        let w = view_after(v, new.take(q + 1 + (if rm { 1int } else { 0int })));
        &&& w.write == wp.write.insert(p0, new[q]->Put_2@)
        &&& w.lock == (if rm { wp.lock.remove(kb) } else { wp.lock })
    }),
{
    let wp = view_after(v, new.take(q));
    let w1 = view_after(v, new.take(q + 1));
    assert(new.take(q + 1).drop_last() =~= new.take(q));
    assert(new.take(q + 1).last() == new[q]);
    assert(CF_WRITE@ != CF_LOCK@ && CF_WRITE@ != CF_DEFAULT@);
    assert(w1 == MvccView { write: wp.write.insert(p0, new[q]->Put_2@), ..wp });
    if rm {
        assert(new.take(q + 2).drop_last() =~= new.take(q + 1));
        assert(new.take(q + 2).last() == new[q + 1]);
        assert(CF_LOCK@ != CF_WRITE@);
        assert(view_after(v, new.take(q + 2)) == MvccView { lock: w1.lock.remove(kb), ..w1 });
    }
}

/// `recs_view_ok_p` one pending lock further: its record put, its key's lock deleted when flagged.
#[verifier::spinoff_prover]
pub proof fn lemma_recs_view_step(w0: MvccView, wp: MvccView, w: MvccView, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, n0: int, c: int, m: int)
    requires
        recs_view_ok_p(w0, wp, new, pend, n0, c, m - 1), 1 <= m <= pend.len(), distinct_keys(pend),
        w.write == wp.write.insert(with_ts(pend[m - 1].0.0@, c), new[n0 + pend_pos(pend, m - 1)]->Put_2@),
        w.lock == (if pend[m - 1].2 { wp.lock.remove(pend[m - 1].0.0@) } else { wp.lock }),
    ensures recs_view_ok_p(w0, w, new, pend, n0, c, m),
{
    let kb = pend[m - 1].0.0@;
    let p0 = with_ts(kb, c);
    let rm = pend[m - 1].2;
    assert forall|kb2: Seq<u8>| !rm_among(pend, m, kb2) implies (#[trigger] w.lock.dom().contains(kb2) == w0.lock.dom().contains(kb2))
        && (w0.lock.dom().contains(kb2) ==> w.lock[kb2] == w0.lock[kb2]) by {
        assert(!rm_among(pend, m - 1, kb2)) by {
            if rm_among(pend, m - 1, kb2) { let j = choose|j: int| 0 <= j < m - 1 && (#[trigger] pend[j]).2 && pend[j].0.0@ == kb2; assert(rm_among(pend, m, kb2)); }
        }
        if rm { assert(kb2 != kb) by { if kb2 == kb { assert(rm_among(pend, m, kb2)); } } }
        assert(wp.lock.dom().contains(kb2) == w0.lock.dom().contains(kb2));
        assert(w0.lock.dom().contains(kb2) ==> wp.lock[kb2] == w0.lock[kb2]);
    }
    assert forall|j: int| 0 <= j < m && (#[trigger] pend[j]).2 implies !w.lock.dom().contains(pend[j].0.0@) by {
        if j < m - 1 { assert(!wp.lock.dom().contains(pend[j].0.0@)); }
    }
    assert forall|p: Seq<u8>| !rec_among(pend, m, c, p) implies (#[trigger] w.write.dom().contains(p) == w0.write.dom().contains(p))
        && (w0.write.dom().contains(p) ==> w.write[p] == w0.write[p]) by {
        assert(p != p0) by { if p == p0 { assert(rec_among(pend, m, c, p)); } }
        assert(!rec_among(pend, m - 1, c, p)) by {
            if rec_among(pend, m - 1, c, p) { let j = choose|j: int| 0 <= j < m - 1 && with_ts((#[trigger] pend[j]).0.0@, c) == p; assert(rec_among(pend, m, c, p)); }
        }
        assert(wp.write.dom().contains(p) == w0.write.dom().contains(p));
        assert(w0.write.dom().contains(p) ==> wp.write[p] == w0.write[p]);
    }
    assert forall|j: int| 0 <= j < m implies w.write.dom().contains(with_ts((#[trigger] pend[j]).0.0@, c))
        && w.write[with_ts(pend[j].0.0@, c)] == new[n0 + pend_pos(pend, j)]->Put_2@ by {
        if j < m - 1 {
            axiom_with_ts(pend[j].0.0@, c);
            axiom_with_ts(kb, c);
            assert(pend[j].0.0@ != kb);
            assert(wp.write.dom().contains(with_ts(pend[j].0.0@, c)) && wp.write[with_ts(pend[j].0.0@, c)] == new[n0 + pend_pos(pend, j)]->Put_2@);
        }
    }
}

/// The view after the first `m` pending locks' records and deletions (`lemma_records_view`'s).
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub proof fn lemma_records_view_p(v: MvccView, old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, c: int, m: int)
    requires recs_layout_p(old, new, pend, c), distinct_keys(pend), 0 <= m <= pend.len(),
    ensures recs_view_ok_p(view_after(v, old), view_after(v, new.take(old.len() + pend_pos(pend, m))), new, pend, old.len() as int, c, m),
    decreases m,
{
    let n0 = old.len() as int;
    let w0 = view_after(v, old);
    lemma_rm_count_bound(pend);
    if m == 0 {
        assert(pend.take(0) =~= Seq::<(Key, Lock, bool)>::empty());
        assert(pend_pos(pend, 0) == 0);
        assert(new.take(n0) =~= old);
    } else {
        lemma_records_view_p(v, old, new, pend, c, m - 1);
        lemma_rm_count_step(pend, m - 1);
        lemma_pend_pos_below(pend, m - 1);
        lemma_rm_count_bound(pend.take(m - 1));
        let q = n0 + pend_pos(pend, m - 1);
        let rm = pend[m - 1].2;
        assert(0 <= q && q + 1 + (if rm { 1int } else { 0int }) <= new.len());
        assert(pend_pos(pend, m) == pend_pos(pend, m - 1) + 1 + if rm { 1int } else { 0int });
        let kb = pend[m - 1].0.0@;
        let p0 = with_ts(kb, c);
        let wp = view_after(v, new.take(q));
        let w = view_after(v, new.take(n0 + pend_pos(pend, m)));
        assert(new[q] is Put && new[q]->Put_0@ == CF_WRITE@ && new[q]->Put_1.0@ == p0);
        assert(rm ==> new[q + 1] is Delete && new[q + 1]->Delete_0@ == CF_LOCK@ && new[q + 1]->Delete_1.0@ == kb);
        lemma_view_step_p(v, new, q, p0, kb, rm);
        assert(w.write == wp.write.insert(p0, new[q]->Put_2@));
        assert(w.lock == (if rm { wp.lock.remove(kb) } else { wp.lock }));
        lemma_recs_view_step(w0, wp, w, new, pend, n0, c, m);
    }
}

/// The view the batch leaves (long values, the records, the converted keys' deletions) is the one the virtual history
/// ends at, in the lock and write families.
#[verifier::spinoff_prover]
pub proof fn lemma_onepc_p_view(v: MvccView, old: Seq<Modify>, batch: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, c: int)
    requires
        defaults_only(old), recs_layout_p(old, batch, pend, c), distinct_keys(pend),
        recs.len() == pend.len(),
        forall|j: int| 0 <= j < pend.len() ==> #[trigger] recs[j] == batch[old.len() + pend_pos(pend, j)]->Put_2@,
        forall|j: int| 0 <= j < pend.len() && !(#[trigger] pend[j]).2 ==> !v.lock.dom().contains(pend[j].0.0@),
    ensures ({
        let x = virt_view(v, pend, pend.len() as int);
        forall|xn: MvccView| #![trigger cinv_lock_view(x, xn, pend, pend.len() as int)]
            cinv_lock_view(x, xn, pend, pend.len() as int) && cinv_write_view(x, xn, pend, recs, c, pend.len() as int)
            ==> view_after(v, batch).lock == xn.lock && view_after(v, batch).write == xn.write
    }),
{
    let n0 = old.len() as int;
    lemma_defaults_view(v, old);
    lemma_records_view_p(v, old, batch, pend, c, pend.len() as int);
    lemma_rm_count_bound(pend);
    assert(pend.take(pend.len() as int) =~= pend);
    assert(batch.take(n0 + pend_pos(pend, pend.len() as int)) =~= batch);
    let vf = view_after(v, batch);
    let w0 = view_after(v, old);
    let x = virt_view(v, pend, pend.len() as int);
    lemma_virt_view(v, pend, pend.len() as int);
    assert forall|xn: MvccView| #![trigger cinv_lock_view(x, xn, pend, pend.len() as int)]
        cinv_lock_view(x, xn, pend, pend.len() as int) && cinv_write_view(x, xn, pend, recs, c, pend.len() as int)
        implies view_after(v, batch).lock == xn.lock && view_after(v, batch).write == xn.write by {
        assert forall|kb: Seq<u8>| #[trigger] vf.lock.dom().contains(kb) == xn.lock.dom().contains(kb)
            && (vf.lock.dom().contains(kb) ==> vf.lock[kb] == xn.lock[kb]) by {
            if key_among(pend, pend.len() as int, kb) {
                let j = choose|j: int| 0 <= j < pend.len() && (#[trigger] pend[j]).0.0@ == kb;
                assert(!xn.lock.dom().contains(kb));
                if pend[j].2 {
                    assert(!vf.lock.dom().contains(kb));
                } else {
                    assert(!rm_among(pend, pend.len() as int, kb)) by {
                        if rm_among(pend, pend.len() as int, kb) {
                            let j2 = choose|j2: int| 0 <= j2 < pend.len() && (#[trigger] pend[j2]).2 && pend[j2].0.0@ == kb;
                            assert(j2 == j) by { if j2 != j { assert(pend[j2].0.0@ != pend[j].0.0@); } }
                        }
                    }
                    assert(!v.lock.dom().contains(kb));
                    assert(!vf.lock.dom().contains(kb));
                }
            } else {
                assert(!rm_among(pend, pend.len() as int, kb)) by {
                    if rm_among(pend, pend.len() as int, kb) {
                        let j2 = choose|j2: int| 0 <= j2 < pend.len() && (#[trigger] pend[j2]).2 && pend[j2].0.0@ == kb;
                        assert(key_among(pend, pend.len() as int, kb));
                    }
                }
            }
        }
        assert(vf.lock =~= xn.lock);
        assert forall|p: Seq<u8>| #[trigger] vf.write.dom().contains(p) == xn.write.dom().contains(p)
            && (vf.write.dom().contains(p) ==> vf.write[p] == xn.write[p]) by {
            if rec_among(pend, pend.len() as int, c, p) {
                let j = choose|j: int| 0 <= j < pend.len() && with_ts((#[trigger] pend[j]).0.0@, c) == p;
                assert(xn.write[p] == recs[j]);
            }
        }
        assert(vf.write =~= xn.write);
    }
}

/// What the command's chain gives the surface (`lemma_onepc_chain`'s): the pending locks with their facts, the maximum one
/// of the minima and above each, the records `recs_ok` (at their positions among the deletions), and the view the batch
/// leaves the one the virtual history ends at (lock and write families: a converted key's lock deleted, an amended key's
/// never written).
#[verifier::rlimit(60)]
pub proof fn lemma_onepc_p_chain(cfg: TCfg, i: int, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, fb: int, states: Seq<Seq<Modify>>,
    pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, batch: Seq<Modify>)
    requires
        onepc_p_chain_pre(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs),
        fb >= ms.len(),
        records_of_pending_p(states.last(), batch, pends.last(), start_ts, fmax(outs, ms.len() as int)),
        ms.len() > 0, onepc_req_cover(cfg, ms, start_ts.0 as int),
        cfg.c[start_ts.0 as int].keys.contains(cfg.c[start_ts.0 as int].primary),
    ensures ({
        let pend = pends.last();
        let c = fmax(outs, ms.len() as int);
        let recs = Seq::new(pend.len(), |j: int| batch[states.last().len() + pend_pos(pend, j)]->Put_2@);
        let x = virt_view(v, pend, pend.len() as int);
        &&& chain_pend(cfg, v, ms, outs, pend, ms.len() as int, start_ts.0 as int)
        &&& pend_ok_p(cfg, i, v, pend, start_ts, primary)
        &&& onepc_max(cfg, v, pend, start_ts.0 as int, c) && start_ts.0 < c <= u64::MAX
        &&& recs_ok(pend, recs, start_ts, c)
        &&& onepc_cover(cfg, v, pend, start_ts.0 as int)
        &&& forall|xn: MvccView| #![trigger cinv_lock_view(x, xn, pend, pend.len() as int)]
            cinv_lock_view(x, xn, pend, pend.len() as int) && cinv_write_view(x, xn, pend, recs, c, pend.len() as int)
            ==> view_after(v, batch).lock == xn.lock && view_after(v, batch).write == xn.write
    }),
{
    let t = start_ts.0 as int;
    let len = ms.len() as int;
    let pend = pends.last();
    assert(pends.len() == len + 1 && states.len() == len + 1);
    assert(pend == pends[len]);
    lemma_onepc_p_chain_to(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs, len);
    let c = fmax(outs, len);
    let old = states.last();
    let n0 = old.len() as int;
    let recs = Seq::new(pend.len(), |j: int| batch[n0 + pend_pos(pend, j)]->Put_2@);
    assert(pend_ok_p(cfg, i, v, pend, start_ts, primary));
    lemma_onepc_p_chain_max(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs);
    // the records
    assert forall|j: int| 0 <= j < pend.len() implies write_of_ok(#[trigger] recs[j], pend[j].1, start_ts, c) by {
        assert(batch[n0 + pend_pos(pend, j)] is Put);
    }
    assert(recs_ok(pend, recs, start_ts, c));
    // the view: long values, then the records and the deletions (an unflagged pending key holds no lock at the snapshot)
    assert forall|j: int| 0 <= j < pend.len() && !(#[trigger] pend[j]).2 implies !v.lock.dom().contains(pend[j].0.0@) by {
        assert(pend_entry_ok_p(cfg, i, v, pend[j], start_ts, primary));
        if v.lock.dom().contains(pend[j].0.0@) { assert(lock_of(v.lock[pend[j].0.0@]) is Some); }
    }
    assert(defaults_only(old));
    lemma_recs_layout_p(old, batch, pend, start_ts, c);
    lemma_onepc_p_view(v, old, batch, pend, recs, c);
}

/// The history of a pessimistic one-phase write extends the store's.
pub proof fn lemma_onepc_p_log_extends(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>, c: int)
    requires onepc_p_pre(cfg, i, log, v, pend, start_ts, primary),
    ensures extends(log, onepc_p_log(cfg, log, v, pend, start_ts.0 as int, c)),
{
    let t = start_ts.0 as int;
    lemma_onepc_p_prewrites(cfg, i, log, v, pend, start_ts, primary, pend.len() as int);
    let lp = onepc_p_plog(cfg, log, v, pend, t, pend.len() as int);
    lemma_action_seg_extends(cfg, lp, decide_label(t, c));
    lemma_extends_trans(log, lp, onepc_p_dlog(cfg, log, v, pend, t, c));
    lemma_onepc_clog_extends(cfg, onepc_p_dlog(cfg, log, v, pend, t, c), pend, t, c, pend.len() as int);
    lemma_extends_trans(log, onepc_p_dlog(cfg, log, v, pend, t, c), onepc_p_log(cfg, log, v, pend, t, c));
}

/// A pessimistic one-phase command without a fallback, as its certificate states it (the chain, the batch the chain's
/// last state with the pending locks' commit records at the maximum and the converted locks' deletions), is the history
/// `onepc_p_log` (`lemma_onepc_write`'s): it composes with the environment, and the view the batch leaves is coupled
/// with it. The host's premises: the request's (`onepc_p_chain_pre`), the fence over the reads at the pending data keys,
/// the transaction begun and not cancelled, and no rollback record at the commit timestamp on a converted key
/// (`pess_1pc_fresh`: TiKV's `handle_1pc_locks` writes the record there unchecked, candidate P-4).
#[verifier::rlimit(80)]
pub proof fn lemma_onepc_p_write(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp,
    fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, batch: Seq<Modify>)
    requires
        store_composed(cfg, si, log, env, others, sched), store_inv(cfg, si, log, v),
        onepc_p_chain_pre(cfg, si, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs),
        fb >= ms.len(),
        records_of_pending_p(states.last(), batch, pends.last(), start_ts, fmax(outs, ms.len() as int)),
        ms.len() > 0, onepc_req_cover(cfg, ms, start_ts.0 as int),
        forall|q: int, r: Read| 0 <= q < pends.last().len() && cfg.c[start_ts.0 as int].data_keys.contains(kid(pends.last()[q].0.0@))
            && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] pends.last()[q]).0.0@) ==> lock_floor(pends.last()[q].1) > r.ts,
        forall|q: int| 0 <= q < pends.last().len() && (#[trigger] pends.last()[q]).2 ==>
            !rolls_back(v, pends.last()[q].0.0@, fmax(outs, ms.len() as int)),
        begun(env, start_ts.0 as int), !replay(env).cancelled.contains(start_ts.0 as int),
        !replay(log).gave_up.contains(start_ts.0 as int), // [PL-2] the client contract
    ensures ({
        let t = start_ts.0 as int;
        let pend = pends.last();
        let c = fmax(outs, ms.len() as int);
        let l2 = onepc_p_log(cfg, log, v, pend, t, c);
        &&& store_composed(cfg, si, l2, env, others, onepc_p_sched(sched, v, pend))
        &&& store_inv(cfg, si, l2, view_after(v, batch))
        &&& onepc_end_frame(cfg, replay(log), replay(l2), t, c)
        &&& extends(log, l2)
    }),
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let t = start_ts.0 as int;
    let pend = pends.last();
    let len = pend.len() as int;
    let c = fmax(outs, ms.len() as int);
    let s0 = replay(log);
    let recs = Seq::new(pend.len(), |j: int| batch[states.last().len() + pend_pos(pend, j)]->Put_2@);
    assert(cfg.c[t].keys.contains(cfg.c[t].primary)) by { reveal(store_composed); assert(crate::protocol::TiKV::model::config_ok(cfg.c)); }
    lemma_onepc_p_chain(cfg, si, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, fb, states, pends, outs, batch);
    assert(pp_premises(cfg, si, ms, start_ts, primary, ttl, min_commit_ts, fut));
    assert(onepc_p_pre(cfg, si, log, v, pend, start_ts, primary));
    // every key of the transaction is a mutation's (`onepc_req_cover`), hosted here (`muts_hosted`)
    assert forall|k: int| #[trigger] cfg.c[start_ts.0 as int].keys.contains(k) implies mine(cfg, si, k) by {
        let j = choose|j: int| 0 <= j < ms.len() && kid((#[trigger] ms[j]).spec_key().0@) == k;
        assert(mine(cfg, si, kid(ms[j].spec_key().0@)));
    }
    // no version at `c` on a pending key: an amended key's are below the start; a converted key's installed ones at or
    // below its lock's conflict point (`run_wf`'s lock order; the Couple: the pessimistic lock's `for_update_ts`), below
    // the minimum, and no rollback record there (the premise)
    lemma_run_wf(cfg, si, log, env, others, sched);
    assert forall|j: int| 0 <= j < pend.len() implies !has_version(v, (#[trigger] pend[j]).0.0@, c) by {
        let kb = pend[j].0.0@;
        let k = kid(kb);
        assert(pend_entry_ok_p(cfg, si, v, pend[j], start_ts, primary));
        assert(lock_floor(pend[j].1) <= c);
        if has_version(v, kb, c) {
            if pend[j].2 {
                assert(!rolls_back(v, kb, c));
                let u = write_at(v, kb, c).unwrap().start_ts.0 as int;
                assert(installs(v, kb, u, c));
                axiom_kid(kb);
                assert(kof(k) == kb);
                assert(s0.installed.dom().contains((u, k)) && s0.installed[(u, k)] == c);
                let l0 = lock_at(v, kb).unwrap();
                assert(s0.locks.dom().contains(k));
                assert(s0.locks[k] == lock_txn(l0));
                assert(s0.pess.dom().contains(k));
                assert(s0.pess[k] == l0.for_update_ts.0);
                assert(s0.cp.dom().contains((s0.locks[k], k)) && s0.cp[(s0.locks[k], k)] == s0.pess[k]);
                assert(s0.installed[(u, k)] <= crate::ports::tikv::surface::compose_bridge::proj_cpt(s0, s0.locks[k], k));
                assert(false);
            } else {
                assert(c < t);
            }
        }
    }
    lemma_onepc_p_composed(cfg, si, log, env, others, sched, v, pend, recs, start_ts, primary, c);
    let x = virt_view(v, pend, len);
    let xn = commit_virt_view(x, pend, recs, c, len);
    let l2 = onepc_p_log(cfg, log, v, pend, t, c);
    assert(onepc_cinv(cfg, si, onepc_p_dlog(cfg, log, v, pend, t, c), x, pend, recs, t, c, len));
    assert(cinv_lock_view(x, xn, pend, len) && cinv_write_view(x, xn, pend, recs, c, len));
    let vf = view_after(v, batch);
    assert(vf.lock == xn.lock && vf.write == xn.write);
    lemma_couple_lock_write(cfg, si, xn, vf, replay(l2));
    lemma_view_ok_lock_write(xn, vf);
    lemma_onepc_p_log_extends(cfg, si, log, v, pend, start_ts, primary, c);
}

} // verus!

//! [1PC-3b] A one-phase write's history (roadmap §5, 1PC-3b). TiKV's one-phase prewrite keeps each key's lock pending
//! in memory with its computed minimum (`txn.locks_for_1pc`) and at the end writes every pending key's commit record at
//! the maximum of the minima (`handle_1pc_locks`): no lock ever reaches the store. The history certified here for such a
//! write is the spec's async commit with the store as the decider: a `PrewriteAsync{t, k, min}` per pending key, over a
//! *virtual* view holding the pending lock in async shape (`virt_lock`, its bytes `lock_enc`); `DecideAsync{t, c}` at
//! the store; a `ResolveCommit{t, k}` per pending key. Each virtual lock is put and then taken away again, so the view
//! at the end is the physical one: the commit records, and the long values as the prewrite wrote them.

use vstd::prelude::*;
use crate::protocol::TiKV::model::{Action, Read};
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, TLabel, Entry, local_guard, local_apply, local_cert, replay, log_inv, fully_closed,
    action_seg, lemma_action_seg, is_env, primary_home};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, lock_of, lock_enc, axiom_lock_enc, axiom_kid, axiom_with_ts, with_ts, enc_key,
    axiom_enc_dec};
use crate::ports::tikv::surface::views::{MvccView, lock_at, has_version, view_ok, write_matches};
use crate::ports::tikv::surface::couple::{mine, lock_floor, is_data_lock, installs, rolls_back, couple, store_facts, lock_txn,
    lock_record_async_ok, prewrite_async_ev, prewrite_async_label, lemma_prewrite_async_cert, prewrite_view,
    commit_view, commit_ev, commit_action, commit_label, lemma_commit_cert, commit_record, decided_commit, fresh_installed, commit_marked};
use crate::ports::tikv::surface::segments::{lemma_prewrite_async_keeps_facts, lemma_commit_keeps_facts, lemma_kid_distinct};
use crate::ports::tikv::surface::compose_bridge::decide_label;
use crate::ports::tikv::storage::txn::prewrite_facts;
use crate::ports::tikv::txn_types::{Key, Lock, TimeStamp};

verus! {

broadcast use axiom_lock_enc, axiom_with_ts;

// ---------------------------------------------------------------------------------------------------------------
// the pending locks
// ---------------------------------------------------------------------------------------------------------------

/// The async-shaped stand-in of a pending one-phase lock: the same record but for the two flags.
pub open spec fn virt_lock(l: Lock) -> Lock { Lock { use_async_commit: true, use_one_pc: false, ..l } }

/// A pending lock's facts: what its prewrite step established at the snapshot `v` (the key unlocked, no version after
/// the start, no rollback of the transaction), the record's shape, and the client contracts the classic prewrite takes.
pub open spec fn pend_entry_ok(cfg: TCfg, i: int, v: MvccView, e: (Key, Lock, bool), start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    let kb = e.0.0@;
    let t = start_ts.0 as int;
    &&& is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb))
    &&& prewrite_facts(v, kb, start_ts)
    &&& e.1.ts == start_ts && e.1.primary@ == primary
    &&& lock_record_async_ok(virt_lock(e.1))
    &&& (is_data_lock(e.1) <==> cfg.c[t].data_keys.contains(kid(kb)))
    &&& lock_floor(e.1) >= cfg.c[t].initial_floor
}

/// The pending locks: each with its facts, pairwise on distinct keys.
pub open spec fn pend_ok(cfg: TCfg, i: int, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    &&& forall|j: int| 0 <= j < pend.len() ==> #[trigger] pend_entry_ok(cfg, i, v, pend[j], start_ts, primary)
    &&& distinct_keys(pend)
}

pub open spec fn distinct_keys(pend: Seq<(Key, Lock, bool)>) -> bool {
    forall|j1: int, j2: int| 0 <= j1 < pend.len() && 0 <= j2 < pend.len() && j1 != j2 ==> (#[trigger] pend[j1]).0.0@ != (#[trigger] pend[j2]).0.0@
}

/// `kb` is the key of one of the first `n` pending locks.
pub open spec fn key_among(pend: Seq<(Key, Lock, bool)>, n: int, kb: Seq<u8>) -> bool {
    exists|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb
}

/// The spec key `k` is the key of one of the first `n` pending locks.
pub open spec fn kid_among(pend: Seq<(Key, Lock, bool)>, n: int, k: int) -> bool {
    exists|j: int| 0 <= j < n && kid((#[trigger] pend[j]).0.0@) == k
}

// ---------------------------------------------------------------------------------------------------------------
// the virtual view and the prewrite segments
// ---------------------------------------------------------------------------------------------------------------

/// The view with the first `n` pending locks put, in async shape.
pub open spec fn virt_view(v: MvccView, pend: Seq<(Key, Lock, bool)>, n: int) -> MvccView
    decreases n,
{
    if n <= 0 { v } else { prewrite_view(virt_view(v, pend, n - 1), pend[n - 1].0.0@, lock_enc(virt_lock(pend[n - 1].1))) }
}

pub proof fn lemma_virt_view(v: MvccView, pend: Seq<(Key, Lock, bool)>, n: int)
    requires 0 <= n <= pend.len(), distinct_keys(pend),
    ensures
        virt_view(v, pend, n).write == v.write, virt_view(v, pend, n).default == v.default,
        forall|kb: Seq<u8>| !key_among(pend, n, kb) ==>
            (#[trigger] virt_view(v, pend, n).lock.dom().contains(kb) == v.lock.dom().contains(kb))
            && (v.lock.dom().contains(kb) ==> virt_view(v, pend, n).lock[kb] == v.lock[kb]),
        forall|j: int| 0 <= j < n ==> virt_view(v, pend, n).lock.dom().contains((#[trigger] pend[j]).0.0@)
            && virt_view(v, pend, n).lock[pend[j].0.0@] == lock_enc(virt_lock(pend[j].1)),
    decreases n,
{
    if n > 0 {
        lemma_virt_view(v, pend, n - 1);
        let w = virt_view(v, pend, n - 1);
        let kb0 = pend[n - 1].0.0@;
        assert forall|kb: Seq<u8>| !key_among(pend, n, kb) implies
            (#[trigger] virt_view(v, pend, n).lock.dom().contains(kb) == v.lock.dom().contains(kb))
            && (v.lock.dom().contains(kb) ==> virt_view(v, pend, n).lock[kb] == v.lock[kb]) by {
            assert(kb != kb0) by { if kb == kb0 { assert(key_among(pend, n, kb)); } }
            assert(!key_among(pend, n - 1, kb)) by {
                if key_among(pend, n - 1, kb) { let j = choose|j: int| 0 <= j < n - 1 && (#[trigger] pend[j]).0.0@ == kb; assert(key_among(pend, n, kb)); }
            }
        }
        assert forall|j: int| 0 <= j < n implies virt_view(v, pend, n).lock.dom().contains((#[trigger] pend[j]).0.0@)
            && virt_view(v, pend, n).lock[pend[j].0.0@] == lock_enc(virt_lock(pend[j].1)) by {
            if j < n - 1 { assert(pend[j].0.0@ != kb0); }
        }
    }
}

/// The label of a pending lock's prewrite: `PrewriteAsync` with the record's minimum, no fallback.
pub open spec fn virt_label(e: (Key, Lock, bool), t: int) -> TLabel { prewrite_async_label(kid(e.0.0@), t, lock_floor(e.1), false) }

/// The log after the first `n` pending locks' segments.
pub open spec fn onepc_plog(cfg: TCfg, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, n: int) -> Seq<Entry>
    decreases n,
{
    if n <= 0 { log } else { action_seg(cfg, onepc_plog(cfg, log, pend, t, n - 1), virt_label(pend[n - 1], t)) }
}

/// What the prewrite segments keep: the store's facts, the Couple with the virtual view, the evidence fields as they
/// were, the pending keys locked by `t` with their minima, the other keys as they were.
pub open spec fn onepc_pinv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, t: int, n: int) -> bool {
    let l2 = onepc_plog(cfg, log, pend, t, n);
    &&& log_inv(cfg, i, l2) && fully_closed(l2)
    &&& couple(cfg, i, virt_view(v, pend, n), replay(l2)) && view_ok(virt_view(v, pend, n)) && store_facts(cfg, i, replay(l2))
    &&& pinv_frame(replay(log), replay(l2))
    &&& pinv_pending(replay(l2), pend, t, n)
    &&& pinv_others(replay(log), replay(l2), pend, n)
    &&& pinv_pushed(replay(log), replay(l2), t)
}

/// The evidence fields as they were.
pub open spec fn pinv_frame(s0: Proj, s: Proj) -> bool {
    &&& s.installed == s0.installed && s.rollback == s0.rollback && s.fence == s0.fence
    &&& s.commits == s0.commits && s.aborted == s0.aborted && s.decided == s0.decided
    &&& s.commit_auth == s0.commit_auth && s.abort_auth == s0.abort_auth && s.reads == s0.reads
}

/// The first `n` pending keys locked by `t` with their minima.
pub open spec fn pinv_pending(s: Proj, pend: Seq<(Key, Lock, bool)>, t: int, n: int) -> bool {
    forall|j: int| 0 <= j < n ==> s.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s.locks[kid(pend[j].0.0@)] == t
        && s.mins.dom().contains(kid(pend[j].0.0@)) && s.mins[kid(pend[j].0.0@)] == lock_floor(pend[j].1)
}

/// The other keys' locks and minima as they were.
pub open spec fn pinv_others(s0: Proj, s: Proj, pend: Seq<(Key, Lock, bool)>, n: int) -> bool {
    forall|k: int| !kid_among(pend, n, k) ==> (#[trigger] s.locks.dom().contains(k) == s0.locks.dom().contains(k))
        && (s0.locks.dom().contains(k) ==> s.locks[k] == s0.locks[k])
        && (s.mins.dom().contains(k) == s0.mins.dom().contains(k)) && (s0.mins.dom().contains(k) ==> s.mins[k] == s0.mins[k])
}

/// The other transactions' pushed floors as they were.
pub open spec fn pinv_pushed(s0: Proj, s: Proj, t: int) -> bool {
    forall|t2: int| t2 != t ==> (#[trigger] s.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s.pushed[t2] == s0.pushed[t2])
}

/// The premises of the prewrite segments: the log certified with its view, the pending locks' facts, the transaction's
/// primary named by the request (the client contract), and the fence — every read the store recorded at a pending data
/// key is below that key's minimum (the concurrency manager's; the host's premise, as for the async prewrite).
pub open spec fn onepc_pre(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>) -> bool
{
    let t = start_ts.0 as int;
    &&& log_inv(cfg, i, log) && fully_closed(log)
    &&& view_ok(v) && couple(cfg, i, v, replay(log)) && store_facts(cfg, i, replay(log))
    &&& pend_ok(cfg, i, v, pend, start_ts, primary)
    &&& tx_known(cfg, t) && start_ts.0 > 0
    &&& kid(enc_key(primary)) == cfg.c[t].primary
    &&& forall|j: int, r: Read| 0 <= j < pend.len() && cfg.c[t].data_keys.contains(kid(pend[j].0.0@))
        && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] pend[j]).0.0@) ==> lock_floor(pend[j].1) > r.ts
}

/// One pending lock's segment: `lemma_prewrite_async_cert` at the virtual view.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_onepc_pstep(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>, n: int)
    requires
        onepc_pre(cfg, i, log, v, pend, start_ts, primary),
        0 <= n < pend.len(),
        onepc_pinv(cfg, i, log, v, pend, start_ts.0 as int, n),
    ensures onepc_pinv(cfg, i, log, v, pend, start_ts.0 as int, n + 1),
{
    let t = start_ts.0 as int;
    let l = onepc_plog(cfg, log, pend, t, n);
    let s0 = replay(log);
    let s = replay(l);
    let w = virt_view(v, pend, n);
    let e = pend[n];
    let kb = e.0.0@;
    let k = kid(kb);
    let lk = virt_lock(e.1);
    let b = lock_enc(lk);
    assert(pend_entry_ok(cfg, i, v, e, start_ts, primary));
    lemma_virt_view(v, pend, n);
    lemma_virt_view(v, pend, n + 1);
    // the facts at the virtual view: the key unlocked (not one of the earlier pending keys), the versions the snapshot's
    assert(!key_among(pend, n, kb)) by {
        if key_among(pend, n, kb) { let j = choose|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb; assert(pend[j].0.0@ != pend[n].0.0@); }
    }
    assert(!w.lock.dom().contains(kb)) by { assert(lock_at(v, kb) is None); assert(view_ok(v)); if v.lock.dom().contains(kb) { assert(lock_of(v.lock[kb]) is Some); } }
    assert(lock_at(w, kb) is None);
    assert forall|c: int| #[trigger] has_version(w, kb, c) implies c <= start_ts.0 by { assert(has_version(v, kb, c)); }
    assert(rolls_back(w, kb, t) == rolls_back(v, kb, t));
    assert(lock_of(b) == Some(lk));
    assert(lock_floor(lk) == lock_floor(e.1));
    assert(is_data_lock(lk) == is_data_lock(e.1));
    // the lock on the primary names it (the client contract)
    axiom_enc_dec(primary);
    if k == cfg.c[t].primary {
        axiom_kid(kb);
        axiom_kid(enc_key(primary));
        assert(kb == enc_key(primary));
    }
    // the fence, at the segment's projection (the reads as they were)
    assert forall|r: Read| cfg.c[t].data_keys.contains(k) && #[trigger] s.reads.contains(r) && r.key == k implies lock_floor(lk) > r.ts by {
        assert(s0.reads.contains(r));
    }
    lemma_prewrite_async_cert(cfg, i, w, s, kb, lk, start_ts, b, false);
    let label = virt_label(e, t);
    let a = Action::PrewriteAsync { txn: t, key: k, min: lock_floor(lk) };
    let s_ = local_apply(cfg, s, prewrite_async_ev(false), a);
    assert(label == prewrite_async_label(k, t, lock_floor(lk), false));
    assert(local_cert(cfg, i, s, s_, label));
    lemma_prewrite_async_keeps_facts(cfg, i, s, k, t, lock_floor(lk), false);
    lemma_action_seg(cfg, i, l, label);
    let l2 = action_seg(cfg, l, label);
    assert(onepc_plog(cfg, log, pend, t, n + 1) == l2);
    assert(replay(l2) == s_);
    assert(virt_view(v, pend, n + 1) == prewrite_view(w, kb, b));
    assert(s_.decided == s.decided && s_.fence == s.fence);
    // the pending keys so far, and the other keys
    assert forall|j: int| 0 <= j < n + 1 implies s_.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s_.locks[kid(pend[j].0.0@)] == t
        && s_.mins.dom().contains(kid(pend[j].0.0@)) && s_.mins[kid(pend[j].0.0@)] == lock_floor(pend[j].1) by {
        if j < n {
            assert(pend[j].0.0@ != kb);
            assert(pend_entry_ok(cfg, i, v, pend[j], start_ts, primary));
            lemma_kid_distinct(pend[j].0.0@, kb);
        }
    }
    assert forall|k2: int| !kid_among(pend, n + 1, k2) implies (#[trigger] s_.locks.dom().contains(k2) == s0.locks.dom().contains(k2))
        && (s0.locks.dom().contains(k2) ==> s_.locks[k2] == s0.locks[k2])
        && (s_.mins.dom().contains(k2) == s0.mins.dom().contains(k2)) && (s0.mins.dom().contains(k2) ==> s_.mins[k2] == s0.mins[k2]) by {
        assert(k2 != k) by { if k2 == k { assert(kid_among(pend, n + 1, k2)); } }
        assert(!kid_among(pend, n, k2)) by {
            if kid_among(pend, n, k2) { let j = choose|j: int| 0 <= j < n && kid((#[trigger] pend[j]).0.0@) == k2; assert(kid_among(pend, n + 1, k2)); }
        }
        assert(s.locks.dom().contains(k2) == s0.locks.dom().contains(k2));
    }
    assert forall|t2: int| t2 != t implies (#[trigger] s_.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s_.pushed[t2] == s0.pushed[t2]) by {
        assert(s_.pushed.dom().contains(t2) == s.pushed.dom().contains(t2));
        assert(s.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2));
    }
    // the invariant's conjuncts, one by one
    let s2 = replay(l2);
    let w2 = virt_view(v, pend, n + 1);
    assert(log_inv(cfg, i, l2) && fully_closed(l2));
    assert(couple(cfg, i, w2, s2) && view_ok(w2) && store_facts(cfg, i, s2));
    assert(s2.installed == s0.installed && s2.rollback == s0.rollback && s2.fence == s0.fence);
    assert(s2.commits == s0.commits && s2.aborted == s0.aborted && s2.decided == s0.decided);
    assert(s2.commit_auth == s0.commit_auth && s2.abort_auth == s0.abort_auth && s2.reads == s0.reads);
    assert(pinv_frame(s0, s2));
    assert(s2 == s_);
    assert forall|j: int| 0 <= j < n + 1 implies s2.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s2.locks[kid(pend[j].0.0@)] == t
        && s2.mins.dom().contains(kid(pend[j].0.0@)) && s2.mins[kid(pend[j].0.0@)] == lock_floor(pend[j].1) by {}
    assert forall|k2: int| !kid_among(pend, n + 1, k2) implies (#[trigger] s2.locks.dom().contains(k2) == s0.locks.dom().contains(k2))
        && (s0.locks.dom().contains(k2) ==> s2.locks[k2] == s0.locks[k2])
        && (s2.mins.dom().contains(k2) == s0.mins.dom().contains(k2)) && (s0.mins.dom().contains(k2) ==> s2.mins[k2] == s0.mins[k2]) by {
        assert(s_.locks.dom().contains(k2) == s0.locks.dom().contains(k2));
    }
    assert forall|t2: int| t2 != t implies (#[trigger] s2.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s2.pushed[t2] == s0.pushed[t2]) by {
        assert(s_.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2));
    }
    assert(pinv_pending(s2, pend, t, n + 1));
    assert(pinv_others(s0, s2, pend, n + 1));
    assert(pinv_pushed(s0, s2, t));
    assert(onepc_pinv(cfg, i, log, v, pend, t, n + 1));
}

/// The prewrite segments, folded.
pub proof fn lemma_onepc_prewrites(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>, n: int)
    requires onepc_pre(cfg, i, log, v, pend, start_ts, primary), 0 <= n <= pend.len(),
    ensures onepc_pinv(cfg, i, log, v, pend, start_ts.0 as int, n),
    decreases n,
{
    let t = start_ts.0 as int;
    if n == 0 {
        assert(onepc_plog(cfg, log, pend, t, 0) == log);
        assert(virt_view(v, pend, 0) == v);
    } else {
        lemma_onepc_prewrites(cfg, i, log, v, pend, start_ts, primary, n - 1);
        lemma_onepc_pstep(cfg, i, log, v, pend, start_ts, primary, n - 1);
    }
}

// ---------------------------------------------------------------------------------------------------------------
// the decision
// ---------------------------------------------------------------------------------------------------------------

/// The store decides `t` at `ts` (`DecideAsync`, the one-phase write's): `t` neither committed nor aborted, its primary
/// locked by it with a minimum; the view unchanged.
pub proof fn lemma_onepc_decide(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, t: int, ts: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        tx_known(cfg, t), 0 <= i < cfg.n, primary_home(cfg, t) == i,
        !replay(log).commits.dom().contains(t), !replay(log).aborted.contains(t),
        replay(log).locks.dom().contains(cfg.c[t].primary) && replay(log).locks[cfg.c[t].primary] == t
            && replay(log).mins.dom().contains(cfg.c[t].primary),
    ensures
        log_inv(cfg, i, action_seg(cfg, log, decide_label(t, ts))), fully_closed(action_seg(cfg, log, decide_label(t, ts))),
        couple(cfg, i, v, replay(action_seg(cfg, log, decide_label(t, ts)))),
        store_facts(cfg, i, replay(action_seg(cfg, log, decide_label(t, ts)))),
        replay(action_seg(cfg, log, decide_label(t, ts))) == (Proj { commits: replay(log).commits.insert(t, ts),
            decided: replay(log).decided.insert(t, ts), commit_auth: replay(log).commit_auth.insert(t, ts), ..replay(log) }),
{
    let s = replay(log);
    let label = decide_label(t, ts);
    let a = Action::DecideAsync { txn: t, ts };
    assert(!is_env(cfg, i));
    assert(local_guard(cfg, i, s, label.ev, a));
    lemma_action_seg(cfg, i, log, label);
    let s_ = local_apply(cfg, s, label.ev, a);
    assert(s_ == (Proj { commits: s.commits.insert(t, ts), decided: s.decided.insert(t, ts), commit_auth: s.commit_auth.insert(t, ts), ..s }));
    assert(!s.commit_auth.dom().contains(t));
    assert(!s.installed.dom().contains((t, cfg.c[t].primary))); // a locked key is not installed for its locker (`store_facts`)
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i implies
        (#[trigger] s_.commits.dom().contains(t2) <==> s_.installed.dom().contains((t2, cfg.c[t2].primary)) || s_.decided.dom().contains(t2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.commits.dom().contains(t2) && s_.installed.dom().contains((t2, cfg.c[t2].primary)) implies
        s_.commits[t2] == s_.installed[(t2, cfg.c[t2].primary)] by {
        if t2 == t { assert(!s.installed.dom().contains((t, cfg.c[t].primary))); }
    }
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {}
    assert(couple(cfg, i, v, s_));
    assert(store_facts(cfg, i, s_));
}

// ---------------------------------------------------------------------------------------------------------------
// the commits
// ---------------------------------------------------------------------------------------------------------------

/// The view after the first `n` pending keys' commits: the virtual lock gone, the record at `(kb, c)`.
pub open spec fn commit_virt_view(x: MvccView, pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, c: int, n: int) -> MvccView
    decreases n,
{
    if n <= 0 { x } else { commit_view(commit_virt_view(x, pend, recs, c, n - 1), pend[n - 1].0.0@, c, recs[n - 1]) }
}

/// The log after the first `n` pending keys' commits.
pub open spec fn onepc_clog(cfg: TCfg, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, c: int, n: int) -> Seq<Entry>
    decreases n,
{
    if n <= 0 { log } else {
        let l = onepc_clog(cfg, log, pend, t, c, n - 1);
        action_seg(cfg, l, commit_label(cfg, replay(l), kid(pend[n - 1].0.0@), t, c))
    }
}

/// The commit records written: each pending lock's `commit_record` at `c`.
pub open spec fn recs_ok(pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, start_ts: TimeStamp, c: int) -> bool {
    &&& recs.len() == pend.len()
    &&& forall|j: int| 0 <= j < pend.len() ==> write_of_ok(#[trigger] recs[j], pend[j].1, start_ts, c)
}
pub open spec fn write_of_ok(b: Seq<u8>, l: Lock, start_ts: TimeStamp, c: int) -> bool {
    crate::ports::tikv::surface::codec::write_of(b) is Some
        && write_matches(crate::ports::tikv::surface::codec::write_of(b).unwrap(), commit_record(l, start_ts, c))
}

/// What the commits keep (`x` the view after the prewrites, `sd` the projection after the decision).
pub open spec fn onepc_cinv(cfg: TCfg, i: int, log: Seq<Entry>, x: MvccView, pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>,
    t: int, c: int, n: int) -> bool
{
    let l2 = onepc_clog(cfg, log, pend, t, c, n);
    let xn = commit_virt_view(x, pend, recs, c, n);
    &&& log_inv(cfg, i, l2) && fully_closed(l2)
    &&& couple(cfg, i, xn, replay(l2)) && view_ok(xn) && store_facts(cfg, i, replay(l2))
    &&& cinv_frame(replay(log), replay(l2), t, c)
    &&& cinv_locked(replay(l2), pend, t, n)
    &&& cinv_lock_view(x, xn, pend, n)
    &&& cinv_write_view(x, xn, pend, recs, c, n)
    &&& xn.default == x.default
}

/// The decision stands; the abort side and the evidence fields as they were.
pub open spec fn cinv_frame(sd: Proj, s: Proj, t: int, c: int) -> bool {
    &&& s.decided == sd.decided && s.commits == sd.commits && s.commit_auth == sd.commit_auth
    &&& s.aborted == sd.aborted && s.abort_auth == sd.abort_auth && s.rollback == sd.rollback && s.fence == sd.fence
    &&& s.reads == sd.reads
    &&& s.decided.dom().contains(t) && s.decided[t] == c && s.commits.dom().contains(t) && s.commits[t] == c
}

/// The pending keys not yet committed are still locked by `t`.
pub open spec fn cinv_locked(s: Proj, pend: Seq<(Key, Lock, bool)>, t: int, n: int) -> bool {
    forall|j: int| n <= j < pend.len() ==> s.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s.locks[kid(pend[j].0.0@)] == t
}

/// The lock map: the committed pending keys' virtual locks gone, the rest as after the prewrites.
pub open spec fn cinv_lock_view(x: MvccView, xn: MvccView, pend: Seq<(Key, Lock, bool)>, n: int) -> bool {
    &&& forall|kb: Seq<u8>| !key_among(pend, n, kb) ==> (#[trigger] xn.lock.dom().contains(kb) == x.lock.dom().contains(kb))
        && (x.lock.dom().contains(kb) ==> xn.lock[kb] == x.lock[kb])
    &&& forall|j: int| 0 <= j < n ==> !xn.lock.dom().contains((#[trigger] pend[j]).0.0@)
}

/// The write map: the committed pending keys' records at `c`, the rest as after the prewrites.
pub open spec fn cinv_write_view(x: MvccView, xn: MvccView, pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, c: int, n: int) -> bool {
    &&& forall|p: Seq<u8>| !rec_among(pend, n, c, p) ==> (#[trigger] xn.write.dom().contains(p) == x.write.dom().contains(p))
        && (x.write.dom().contains(p) ==> xn.write[p] == x.write[p])
    &&& forall|j: int| 0 <= j < n ==> xn.write.dom().contains(with_ts((#[trigger] pend[j]).0.0@, c)) && xn.write[with_ts(pend[j].0.0@, c)] == recs[j]
}

/// `p` is the record position of one of the first `n` pending keys at `c`.
pub open spec fn rec_among(pend: Seq<(Key, Lock, bool)>, n: int, c: int, p: Seq<u8>) -> bool {
    exists|j: int| 0 <= j < n && with_ts((#[trigger] pend[j]).0.0@, c) == p
}

/// The premises of the commits: the pending locks at the view after the prewrites, the records, the decision's
/// timestamp above the start and every minimum.
pub open spec fn onepc_cpre(cfg: TCfg, i: int, v: MvccView, x: MvccView, pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>,
    start_ts: TimeStamp, primary: Seq<u8>, c: int) -> bool
{
    &&& pend_ok(cfg, i, v, pend, start_ts, primary)
    &&& x == virt_view(v, pend, pend.len() as int)
    &&& recs_ok(pend, recs, start_ts, c)
    &&& start_ts.0 < c <= u64::MAX
    &&& forall|j: int| 0 <= j < pend.len() ==> (#[trigger] pend[j]).1.min_commit_ts.0 <= c
}

/// One pending key's commit: `lemma_commit_cert` at the running view.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_onepc_cstep(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, x: MvccView, pend: Seq<(Key, Lock, bool)>,
    recs: Seq<Seq<u8>>, start_ts: TimeStamp, primary: Seq<u8>, c: int, n: int)
    requires
        onepc_cpre(cfg, i, v, x, pend, recs, start_ts, primary, c), tx_known(cfg, start_ts.0 as int),
        0 <= n < pend.len(),
        onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, n),
    ensures onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, n + 1),
{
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
    assert(pend_entry_ok(cfg, i, v, e, start_ts, primary));
    assert(write_of_ok(rec, e.1, start_ts, c));
    lemma_virt_view(v, pend, pend.len() as int);
    axiom_kid(kb);
    // the virtual lock still stands at the key (not one of the committed ones)
    assert(!key_among(pend, n, kb)) by {
        if key_among(pend, n, kb) { let j = choose|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb; assert(pend[j].0.0@ != pend[n].0.0@); }
    }
    assert(x.lock.dom().contains(kb) && x.lock[kb] == lock_enc(lk));
    assert(lock_at(xn, kb) == Some(lk));
    // no version at `c` on the key: the snapshot's are at or below the start, the records written so far are other keys'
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
        if has_version(v, kb, c) { assert(c <= start_ts.0); }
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
        assert(pend_entry_ok(cfg, i, v, pend[j], start_ts, primary));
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
    assert(onepc_cinv(cfg, i, log, x, pend, recs, t, c, n + 1));
}

/// The commits, folded.
pub proof fn lemma_onepc_commits(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, x: MvccView, pend: Seq<(Key, Lock, bool)>,
    recs: Seq<Seq<u8>>, start_ts: TimeStamp, primary: Seq<u8>, c: int, n: int)
    requires
        onepc_cpre(cfg, i, v, x, pend, recs, start_ts, primary, c), tx_known(cfg, start_ts.0 as int),
        0 <= n <= pend.len(),
        onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, 0),
    ensures onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, n),
    decreases n,
{
    if n > 0 {
        lemma_onepc_commits(cfg, i, log, v, x, pend, recs, start_ts, primary, c, n - 1);
        lemma_onepc_cstep(cfg, i, log, v, x, pend, recs, start_ts, primary, c, n - 1);
    }
}

} // verus!

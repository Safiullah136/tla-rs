//! [PL-8c] The in-memory pessimistic-lock table lost (a step-down, `clear_in_memory_pessimistic_locks`; a flashback): its
//! locks leave the effective lock column with no write. Each lost lock is the spec's `PessimisticRollback` of its
//! transaction at the key — that action's guard reads the store's own fields alone (the lock is the transaction's
//! pessimistic one) — so the loss folds into the history one segment per lock, each certified by the pessimistic
//! rollback's certificate (`lemma_pess_rollback_cert`), as `segments.rs` folds a pessimistic rollback command's.

use vstd::prelude::*;
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay, log_inv, fully_closed, local_apply, action_seg, lemma_action_seg, no_ev, Proj};
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded};
use crate::ports::tikv::surface::views::{MvccView, view_ok, lock_at};
use crate::ports::tikv::surface::couple::{couple, store_facts, mine, lock_txn, is_pess_lock, has_min, pess_rollback_view, pess_rollback_label,
    lemma_pess_rollback_cert, lemma_pess_rollback_keeps_facts, mins_shrink, lemma_mins_shrink_trans};
use crate::ports::tikv::surface::segments::{extends, lemma_extends_refl, lemma_extends_trans, lemma_action_seg_extends};
use crate::ports::tikv::surface::compose_bridge::{store_composed, lemma_store_segment, lemma_env_cert};

verus! {

broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM] `coupled` is `view_ok` and the Couple

/// [PL-8c] The table's keys as the host keeps them (host-contract.md §1): distinct, hosted here, encoded, each holding a
/// pessimistic lock in the effective column.
pub open spec fn table_ok(cfg: TCfg, i: int, v: MvccView, keys: Seq<Seq<u8>>) -> bool {
    &&& keys.no_duplicates()
    &&& forall|j: int| 0 <= j < keys.len() ==> is_encoded(#[trigger] keys[j]) && mine(cfg, i, kid(keys[j]))
        && lock_at(v, keys[j]) is Some && is_pess_lock(lock_at(v, keys[j]).unwrap())
}

/// [PL-8c] The effective column after the first `j` lost locks.
pub open spec fn lose_view(v: MvccView, keys: Seq<Seq<u8>>, j: int) -> MvccView
    decreases j,
{
    if j <= 0 { v } else { pess_rollback_view(lose_view(v, keys, j - 1), keys[j - 1]) }
}

/// [PL-8c] The view after the whole loss: the table's keys out of the lock column.
pub open spec fn lost_view(v: MvccView, keys: Seq<Seq<u8>>) -> MvccView {
    MvccView { lock: v.lock.remove_keys(keys.to_set()), ..v }
}

/// [PL-8c] The history after the first `j` lost locks: a `PessimisticRollback` of each lock's transaction at its key.
pub open spec fn lose_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, keys: Seq<Seq<u8>>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { log } else {
        action_seg(cfg, lose_log(cfg, log, v, keys, j - 1), pess_rollback_label(kid(keys[j - 1]), lock_at(v, keys[j - 1]).unwrap().ts.0 as int))
    }
}

pub open spec fn lose_sched(sched: Seq<int>, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 { sched } else { lose_sched(sched, j - 1).push(0) }
}

/// [PL-8c] The fold's running view is the lost view at the end.
pub proof fn lemma_lose_view(v: MvccView, keys: Seq<Seq<u8>>, j: int)
    requires keys.no_duplicates(), 0 <= j <= keys.len(),
    ensures lose_view(v, keys, j) == (MvccView { lock: v.lock.remove_keys(keys.take(j).to_set()), ..v }),
    decreases j,
{
    if j == 0 {
        assert(keys.take(0).to_set() =~= Set::<Seq<u8>>::empty());
        assert(v.lock.remove_keys(Set::<Seq<u8>>::empty()) =~= v.lock);
    } else {
        lemma_lose_view(v, keys, j - 1);
        let a = keys.take(j - 1);
        assert(keys.take(j) =~= a.push(keys[j - 1]));
        assert forall|x: Seq<u8>| keys.take(j).to_set().contains(x) <==> a.to_set().insert(keys[j - 1]).contains(x) by {
            assert(keys.take(j).to_set().contains(x) <==> keys.take(j).contains(x));
            assert(a.to_set().contains(x) <==> a.contains(x));
            let b = a.push(keys[j - 1]);
            if b.contains(x) {
                let n = choose|n: int| 0 <= n < b.len() && #[trigger] b[n] == x;
                if n < a.len() { assert(a[n] == x); }
            }
            if a.contains(x) {
                let n = choose|n: int| 0 <= n < a.len() && #[trigger] a[n] == x;
                assert(b[n] == x);
            }
            if x == keys[j - 1] { assert(a.push(keys[j - 1])[a.len() as int] == x); }
        }
        assert(keys.take(j).to_set() =~= a.to_set().insert(keys[j - 1]));
        assert(v.lock.remove_keys(keys.take(j - 1).to_set()).remove(keys[j - 1]) =~= v.lock.remove_keys(keys.take(j).to_set()));
    }
}

/// [PL-8c] The loss folded into the history lock by lock: each lost lock certified as its transaction's pessimistic
/// rollback at the running view; the log stays certified and coupled; the locks still ahead are untouched.
pub proof fn lemma_lose_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, keys: Seq<Seq<u8>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        table_ok(cfg, i, v, keys),
        0 <= j <= keys.len(),
    ensures ({
        let l = lose_log(cfg, log, v, keys, j);
        &&& log_inv(cfg, i, l) && fully_closed(l) && extends(log, l)
        &&& couple(cfg, i, lose_view(v, keys, j), replay(l))
        &&& view_ok(lose_view(v, keys, j))
        &&& store_facts(cfg, i, replay(l))
        &&& forall|j2: int| j <= j2 < keys.len() ==> lock_at(lose_view(v, keys, j), #[trigger] keys[j2]) == lock_at(v, keys[j2])
        &&& replay(l) == (Proj { locks: replay(l).locks, lock_min: replay(l).lock_min, mins: replay(l).mins, pess: replay(l).pess, ..replay(log) })
        &&& mins_shrink(replay(log), replay(l))
    }),
    decreases j,
{
    if j == 0 {
        lemma_extends_refl(log);
        assert(mins_shrink(replay(log), replay(log)));
    } else {
        lemma_lose_segments(cfg, i, log, v, keys, j - 1);
        let l = lose_log(cfg, log, v, keys, j - 1);
        let s = replay(l);
        let kb = keys[j - 1];
        let k = kid(kb);
        let vj = lose_view(v, keys, j - 1);
        assert(is_encoded(kb) && mine(cfg, i, k));
        crate::ports::tikv::surface::codec::axiom_kid(kb);
        assert(kof(k) == kb);
        let lk = lock_at(v, kb).unwrap();
        let t = lk.ts.0 as int;
        assert(lock_at(vj, kb) == lock_at(v, kb));
        // the Couple at the running view
        assert(lock_at(vj, kof(k)) is Some);
        assert(s.locks.dom().contains(k));
        assert(s.locks[k] == lock_txn(lock_at(vj, kof(k)).unwrap()));
        assert(s.locks[k] == t);
        assert(is_pess_lock(lock_at(vj, kof(k)).unwrap()));
        assert(s.pess.dom().contains(k));
        assert(!has_min(cfg, k, lock_at(vj, kof(k)).unwrap()));
        assert(!s.mins.dom().contains(k));
        let label = pess_rollback_label(k, t);
        lemma_pess_rollback_cert(cfg, i, vj, s, kb, lk.ts);
        let s_ = local_apply(cfg, s, no_ev(), Action::PessimisticRollback { txn: t, key: k });
        lemma_action_seg(cfg, i, l, label);
        let l2 = action_seg(cfg, l, label);
        assert(lose_log(cfg, log, v, keys, j) == l2);
        assert(replay(l2) == s_);
        lemma_pess_rollback_keeps_facts(cfg, i, s, k, t);
        lemma_action_seg_extends(cfg, l, label);
        lemma_extends_trans(log, l, l2);
        assert(lose_view(v, keys, j) == pess_rollback_view(vj, kb));
        assert(mins_shrink(s, s_));
        lemma_mins_shrink_trans(replay(log), s, s_);
        assert forall|j2: int| j <= j2 < keys.len() implies lock_at(lose_view(v, keys, j), #[trigger] keys[j2]) == lock_at(v, keys[j2]) by {
            assert(keys[j2] != kb); // distinct
            assert(lock_at(vj, keys[j2]) == lock_at(v, keys[j2]));
        }
    }
}

/// [PL-8c] The loss's segments extend the run: a `PessimisticRollback` carries no evidence.
pub proof fn lemma_lose_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    keys: Seq<Seq<u8>>, j: int)
    requires
        store_composed(cfg, si, log, env, others, sched),
        view_ok(v), couple(cfg, si, v, replay(log)), store_facts(cfg, si, replay(log)),
        table_ok(cfg, si, v, keys),
        0 <= j <= keys.len(),
    ensures store_composed(cfg, si, lose_log(cfg, log, v, keys, j), env, others, lose_sched(sched, j)),
    decreases j,
{
    lemma_env_cert(cfg, si, log, env, others, sched);
    if j > 0 {
        lemma_lose_composed(cfg, si, log, env, others, sched, v, keys, j - 1);
        lemma_lose_segments(cfg, si, log, v, keys, j);
        let l = lose_log(cfg, log, v, keys, j - 1);
        let sc = lose_sched(sched, j - 1);
        let label = pess_rollback_label(kid(keys[j - 1]), lock_at(v, keys[j - 1]).unwrap().ts.0 as int);
        assert(lose_log(cfg, log, v, keys, j) == action_seg(cfg, l, label));
        lemma_store_segment(cfg, si, l, env, others, sc, label);
    }
}

} // verus!

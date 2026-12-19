//! [HB-3] The heartbeat (`commands/txn_heart_beat.rs`) on the store: a stutter. The command rewrites the transaction's
//! lock at its primary with a larger TTL; the Couple reads no lock's TTL but for its bound (`view_ok`), so the same
//! projection is represented after the write and the history does not move.

use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, primary_home};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, lock_of, short_len, axiom_kid, axiom_kof, axiom_with_ts};
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok, TTL_BOUND, key_same, lock_marks_ok,
    lemma_lock_marks_of_key_same, rolls_back, plain_rollback};
use crate::ports::tikv::surface::couple::{couple, mine, lock_txn, lock_floor, is_pess_lock, has_min, is_data_lock, is_data_write, installs};
use crate::ports::tikv::surface::abort::push_view;
use crate::ports::tikv::txn_types::{Lock, LockType, LastChange, WriteType, protected_write, TimeStamp};
use crate::protocol::TiKV::ghost_log::{Entry, replay};
use crate::ports::tikv::surface::codec::key_hash;
use crate::ports::tikv::surface::couple::{view_after, apply_modify, batch_held, held};
use crate::ports::tikv::surface::store::store_inv;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::storage::txn::commands::txn_heart_beat::{hb_batch, hb_lock};
use vstd::iset::ISet;
use crate::ports::tikv::storage::txn::commands::txn_heart_beat::{hb_gate, hb_cost};
use crate::ports::tikv::storage::txn::commands::{TxnHeartBeat, WriteCommand, WriteContext, WriteResult};
use crate::ports::tikv::storage::txn::Result;
use crate::ports::tikv::storage::lock_manager::LockManager;
use crate::ports::tikv::surface::store::Engine;
use crate::ports::tikv::surface::drivers::run_ok;
use crate::ports::tikv::surface::segments::{extends, lemma_extends_refl};

verus! {

broadcast use axiom_kid, axiom_kof, axiom_with_ts, crate::ports::tikv::surface::state_match::lemma_couple_format;

/// [HB-3] The rewritten record keeps the lock's marks: its flag, minimum and lists are the lock's, the key's records the
/// same.
pub proof fn lemma_hb_marks(v: MvccView, v_: MvccView, kb: Seq<u8>, lock: Lock, l2: Lock)
    requires
        v.lock.dom().contains(kb), lock_marks_ok(v, kb), lock_of(v.lock[kb]) == Some(lock),
        v_.lock.dom().contains(kb), lock_of(v_.lock[kb]) == Some(l2), v_.write == v.write,
        l2 == (Lock { ttl: l2.ttl, ..lock }),
    ensures lock_marks_ok(v_, kb),
{
    assert forall|t2: int| #[trigger] rolls_back(v_, kb, t2) == rolls_back(v, kb, t2) by {}
    assert forall|t2: int| #[trigger] plain_rollback(v_, kb, t2) == plain_rollback(v, kb, t2) by {}
    assert forall|c: int| #[trigger] has_version(v_, kb, c) == has_version(v, kb, c) by {}
    assert forall|c: int| #[trigger] write_at(v_, kb, c) == write_at(v, kb, c) by {}
}

/// [HB-3] The heartbeat's rewrite (`hb_lock`: the lock at a larger TTL, below the bound) represents the same projection
/// and keeps the view well formed: the Couple reads no lock's TTL. (As `couple::lemma_pess_push_couple`, the record's
/// TTL in place of its minimum.)
pub proof fn lemma_hb_couple(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, l2: Lock, b: Seq<u8>)
    requires
        view_ok(v), couple(cfg, i, v, s), is_encoded(kb), mine(cfg, i, kid(kb)),
        lock_at(v, kb) is Some,
        l2 == (Lock { ttl: l2.ttl, ..lock_at(v, kb).unwrap() }), l2.ttl < TTL_BOUND, lock_of(b) == Some(l2),
    ensures
        couple(cfg, i, crate::ports::tikv::surface::abort::push_view(v, kb, b), s),
        view_ok(crate::ports::tikv::surface::abort::push_view(v, kb, b)),
{
    let k = kid(kb);
    let v_ = crate::ports::tikv::surface::abort::push_view(v, kb, b);
    let lock = lock_at(v, kb).unwrap();
    assert(kof(k) == kb);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    // --- the view after: the lock on `kb` is `l2` (the lock but its TTL), the others as they were; the records untouched
    assert(lock_at(v_, kb) == Some(l2));
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    assert(v_.write == v.write);
    assert forall|kb2: Seq<u8>, c: int| #[trigger] write_at(v_, kb2, c) == write_at(v, kb2, c) by {}
    assert forall|kb2: Seq<u8>, c: int| #[trigger] has_version(v_, kb2, c) == has_version(v, kb2, c) by {}
    assert forall|kb2: Seq<u8>, t2: int, c: int| #[trigger] installs(v_, kb2, t2, c) == installs(v, kb2, t2, c) by {}
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] rolls_back(v_, kb2, t2) == rolls_back(v, kb2, t2) by {}
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] plain_rollback(v_, kb2, t2) == plain_rollback(v, kb2, t2) by {}
    assert(is_pess_lock(l2) == is_pess_lock(lock) && lock_txn(l2) == lock_txn(lock) && l2.for_update_ts == lock.for_update_ts);
    assert(has_min(cfg, k, l2) == has_min(cfg, k, lock) && lock_floor(l2) == lock_floor(lock) && is_data_lock(l2) == is_data_lock(lock));

    // ---- the Couple, clause by clause ----
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.locks.dom().contains(k2) implies
        s.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s.pess.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && is_pess_lock(lock_at(v_, kof(k2)).unwrap()))) by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.pess.dom().contains(k2) implies
        s.pess[k2] == lock_at(v_, kof(k2)).unwrap().for_update_ts.0
        && s.cp.dom().contains((s.locks[k2], k2)) && s.cp[(s.locks[k2], k2)] == s.pess[k2]
        && tx_known(cfg, s.locks[k2]) && s.lock_min[k2] == cfg.c[s.locks[k2]].initial_floor by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.pess.dom().contains(k2) && k2 != cfg.c[s.locks[k2]].primary implies
        lock_floor(lock_at(v_, kof(k2)).unwrap()) <= cfg.c[s.locks[k2]].initial_floor by {
        if k2 == k { assert(lock_at(v, kof(k2)) == Some(lock)); assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.pess.dom().contains(k2) implies !rolls_back(v_, kof(k2), s.locks[k2]) by {}
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s.mins.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && has_min(cfg, k2, lock_at(v_, kof(k2)).unwrap()))) by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.mins.dom().contains(k2) implies s.mins[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap()) by {
        if k2 == k { assert(lock_at(v, kof(k2)) == Some(lock)); assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        if s.installed.dom().contains((t2, k2)) {
            let c3 = choose|c3: int| #[trigger] installs(v, kof(k2), t2, c3);
            assert(installs(v_, kof(k2), t2, c3));
        } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
            let c3 = choose|c3: int| #[trigger] installs(v_, kof(k2), t2, c3);
            assert(installs(v, kof(k2), t2, c3));
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        s.installed.dom().contains((t2, k2)) && s.installed[(t2, k2)] == c2 by { assert(installs(v, kof(k2), t2, c2)); }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s.rollback.contains((t2, k2)) || s.fence.contains((t2, k2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s.aborted.contains(t2) by { assert(rolls_back(v, kof(cfg.c[t2].primary), t2)); }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c2: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c2) && c2 > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        if !rolls_back(v, p2, t2) {
            let c3 = choose|c3: int| #[trigger] has_version(v, p2, c3) && c3 > t2;
            assert(has_version(v_, p2, c3));
        }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.locks.dom().contains(k2) && tx_known(cfg, s.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s.locks[k2]].data_keys.contains(k2)) by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by { assert(installs(v, kof(k2), t2, c2)); }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.locks.dom().contains(k2) && tx_known(cfg, s.locks[k2]) && k2 == cfg.c[s.locks[k2]].primary implies
        crate::ports::tikv::surface::codec::enc_key(lock_at(v_, kof(k2)).unwrap().primary@) == kof(k2) by {
        if k2 == k { assert(lock_at(v, kof(k2)) == Some(lock)); assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert(couple(cfg, i, v_, s));

    // ---- the view stays well formed: the new record's fields are the old one's, but the TTL (below the bound) ----
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies is_encoded(q) && {
        let l3 = lock_of(v_.lock[q]);
        &&& l3 is Some
        &&& l3.unwrap().lock_type != LockType::Shared
        &&& (l3.unwrap().lock_type == LockType::Pessimistic ==>
            !l3.unwrap().use_async_commit && l3.unwrap().for_update_ts.0 >= l3.unwrap().ts.0)
        &&& (l3.unwrap().lock_type != LockType::Pessimistic ==> l3.unwrap().for_update_ts.0 == 0 || l3.unwrap().for_update_ts.0 >= l3.unwrap().ts.0)
        &&& !l3.unwrap().use_one_pc
        &&& lock_marks_ok(v_, q)
        &&& l3.unwrap().last_change == LastChange::Unknown
        &&& l3.unwrap().generation == 0
        &&& short_len(l3.unwrap().short_value) <= 255
        &&& l3.unwrap().ts.0 > 0
        &&& l3.unwrap().ttl < TTL_BOUND
        &&& (l3.unwrap().use_async_commit ==> l3.unwrap().min_commit_ts.0 > l3.unwrap().ts.0)
    } by {
        if q == kb {
            assert(v_.lock[kb] == b); assert(v.lock.dom().contains(kb));
            // the rewritten record keeps the lock's flag, minimum and lists, and the key's records are untouched
            assert(lock_marks_ok(v, kb));
            assert(lock_of(v.lock[kb]) == Some(lock));
            assert(lock_of(v_.lock[kb]) == Some(l2));
            lemma_hb_marks(v, v_, kb, lock, l2);
        } else {
            assert(v.lock.dom().contains(q));
            assert(key_same(v, v_, q));
            lemma_lock_marks_of_key_same(v, v_, q);
        }
    }
    assert(view_ok(v_));
}


/// [HB-3] The heartbeat's write at the current view `vn` (the key as at the snapshot `v0`, its hash held): a stutter —
/// the history as it was, the rewritten view coupled to the same projection.
pub proof fn lemma_hb_write(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, kb: Seq<u8>, start_ts: TimeStamp, advise_ttl: u64,
    v0: MvccView, b: Seq<Modify>, dom: ISet<u64>)
    requires
        store_inv(cfg, si, h, vn), is_encoded(kb), mine(cfg, si, kid(kb)),
        key_same(v0, vn, kb), dom.contains(key_hash(kb)),
        lock_at(v0, kb) is Some, lock_at(v0, kb).unwrap().ts == start_ts, advise_ttl < TTL_BOUND,
        hb_batch(b, kb, lock_at(v0, kb).unwrap(), advise_ttl),
    ensures
        store_inv(cfg, si, h, view_after(vn, b)), batch_held(b, dom),
{
    let l = lock_at(v0, kb).unwrap();
    if l.ttl < advise_ttl {
        let m = b[0];
        assert(b.drop_last() =~= Seq::<Modify>::empty());
        assert(b.last() == m);
        assert(view_after(vn, b.drop_last()) == vn);
        assert(view_after(vn, b) == apply_modify(vn, m));
        assert(view_after(vn, b) == push_view(vn, kb, m->Put_2@));
        assert(lock_at(vn, kb) == Some(l));
        lemma_hb_couple(cfg, si, vn, replay(h), kb, hb_lock(l, advise_ttl), m->Put_2@);
        assert(held(b[0], dom));
    } else {
        assert(b =~= Seq::<Modify>::empty());
        assert(view_after(vn, b) == vn);
    }
}

/// [HB-4] The premises of a heartbeat the run must establish (static: it reads no history): the primary encoded and hosted
/// here, a TSO start, the advised TTL below the bound (`gate.md` G13).
pub open spec fn hb_ready(cfg: TCfg, i: int, c: TxnHeartBeat) -> bool {
    &&& is_encoded(c.primary_key.0@) && mine(cfg, i, kid(c.primary_key.0@))
    &&& c.start_ts.0 > 0 && c.advise_ttl < TTL_BOUND
}

/// [HB-4] The heartbeat's view-dependent premise (read at its snapshot, as the check's byte bound): room in the byte
/// counter for the rewritten lock.
pub open spec fn hb_view_ok(c: TxnHeartBeat, v: MvccView) -> bool {
    lock_at(v, c.primary_key.0@) is Some ==> hb_cost(c.primary_key.0@, lock_at(v, c.primary_key.0@).unwrap()) <= usize::MAX
}

/// [HB-4] A heartbeat runs on the store (the sequential host): its gate from the readiness and the view, its rewrite a
/// stutter (`lemma_hb_write`): the history and the schedule unchanged.
pub fn drive_heartbeat<E: Engine, L: LockManager>(e: &mut E, c: TxnHeartBeat, ctx: WriteContext<'_, L>) -> (r: Result<()>)
    requires
        run_ok(old(e)),
        hb_ready(old(e).cfg(), old(e).id(), c), hb_view_ok(c, old(e).view()),
    ensures
        run_ok(e), e.cfg() == old(e).cfg(), e.env() == old(e).env(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost si = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost sch0 = e.sched();
    let ghost kb = c.primary_key.0@;
    let ghost ts = c.start_ts;
    let ghost ttl = c.advise_ttl;
    proof { assert(hb_gate(c.primary_key, c.start_ts, c.advise_ttl, v0)); }
    let snap = e.snapshot();
    let rc = <TxnHeartBeat as WriteCommand<E::Snap, L>>::process_write(c, snap, ctx);
    let wr = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    proof {
        let dom = ISet::<u64>::empty().insert(key_hash(kb));
        assert(key_same(v0, v0, kb));
        lemma_hb_write(cfg, si, h0, v0, kb, ts, ttl, v0, wr.to_be_write.modifies@, dom);
        lemma_extends_refl(h0);
    }
    let WriteResult { to_be_write: batch, .. } = wr;
    let _receipt = e.write(batch, Ghost(h0), Ghost(sch0));
    Ok(())
}

} // verus!

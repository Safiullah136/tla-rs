//! [T1c] The rollback of one key (`actions/cleanup.rs`, `actions/check_txn_status.rs`): what the actions report
//! (their outcomes over the snapshot's view and the write buffer), the batches they build, and their certificates
//! (the local guards of `AbortPrimary` / `ResolveAbort` / `Collapse` from the facts the actions read, the Couple
//! carried to the actions' effects, `coupling.md` §1.3, §2).

use vstd::prelude::*;
use crate::ports::tikv::surface::codec::{with_ts, write_of, short_len, WRITE_BYTES_OVERHEAD, is_encoded, ts_of, axiom_with_ts};
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok, write_matches};
use crate::ports::tikv::surface::couple::{installs, rolls_back, lock_txn, lock_floor, is_data_lock, is_data_write, couple, store_facts, mine,
    fresh_start, apply_modify, view_after, untouched, concerns};
use crate::ports::tikv::surface::segments::{extends, lemma_extends_refl, lemma_extends_trans, lemma_action_seg_extends};
use crate::protocol::TiKV::ghost_log::{Entry, replay, log_inv, fully_closed, action_seg, lemma_action_seg};
use crate::ports::tikv::surface::codec::{kid, kof, user_of, lock_of, axiom_kid, axiom_kof};
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, Ev, TLabel, no_ev, home_of, primary_home, local_guard, local_apply, local_cert};
use crate::protocol::TiKV::compose::{hosted, tx_known};
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock, appended_del};
use crate::ports::tikv::storage::kv::{Modify, cf_size};
use crate::ports::tikv::shims::engine_traits::{CF_WRITE, CF_LOCK, CF_DEFAULT, CfName};
use crate::ports::tikv::txn_types::{TimeStamp, Write, WriteType, LockType, LastChange};
use crate::ports::tikv::storage::TxnStatus;
use crate::ports::tikv::storage::txn::MissingLockAction;

verus! {

broadcast use axiom_kid, axiom_kof, axiom_with_ts;

// ---------------------------------------------------------------------------------------------------
// The facts a rollback relies on (through the Couple: the composition's `fresh_start` and `store_facts`)
// ---------------------------------------------------------------------------------------------------

/// The slot at `t` of key `kb` is free for `t`'s rollback: it holds nothing, or `t`'s own rollback already (never
/// another transaction's record committed at `t`: `fresh_start`, a begun transaction's timestamp is no ticket).
/// Under it `make_rollback`'s overlapped-rollback arm is dead.
pub open spec fn slot_free(v: MvccView, kb: Seq<u8>, t: int) -> bool {
    has_version(v, kb, t) ==> write_at(v, kb, t).unwrap().write_type == WriteType::Rollback
}

/// A lock on `kb` is consistent with the key's records: the locker has no record installed on `kb`
/// (`store_facts`). Under it `rollback_lock`'s `panic!` arm is dead.
pub open spec fn lock_consistent(v: MvccView, kb: Seq<u8>) -> bool {
    lock_at(v, kb) is Some ==> forall|c: int| !(#[trigger] installs(v, kb, lock_txn(lock_at(v, kb).unwrap()), c))
}

/// No record of `t` on `kb` (`TxnCommitRecord::None`).
pub open spec fn no_record(v: MvccView, kb: Seq<u8>, t: int) -> bool {
    forall|c: int| #[trigger] has_version(v, kb, c) ==> write_at(v, kb, c).unwrap().start_ts.0 as int != t
}

// ---------------------------------------------------------------------------------------------------
// The records and the batch entries
// ---------------------------------------------------------------------------------------------------

/// The rollback record `make_rollback` writes at a free slot (`Write::new_rollback`): a rollback of `t`,
/// protected (a one-byte marker) or not, with none of the excluded features.
pub open spec fn rollback_record(w: Write, t: int) -> bool {
    &&& w.write_type == WriteType::Rollback && w.start_ts.0 as int == t
    &&& !w.has_overlapped_rollback && w.gc_fence is None && w.last_change == LastChange::Unknown && w.txn_source == 0
    &&& short_len(w.short_value) <= 1
}

/// The bytes of a rollback record of `t`.
pub open spec fn rollback_bytes_ok(b: Seq<u8>, t: int) -> bool {
    write_of(b) is Some && rollback_record(write_of(b).unwrap(), t)
}

/// Entry `m` deletes version `c` of `kb` in column family `cf`.
pub open spec fn is_del_version(m: Modify, cf: CfName, kb: Seq<u8>, c: int) -> bool {
    m is Delete && m->Delete_0@ == cf@ && m->Delete_1.0@ == with_ts(kb, c)
}

/// Entry `m` puts a rollback record of `t` at version `t` of `kb`.
pub open spec fn is_put_rollback(m: Modify, kb: Seq<u8>, t: int) -> bool {
    m is Put && m->Put_0@ == CF_WRITE@ && m->Put_1.0@ == with_ts(kb, t) && rollback_bytes_ok(m->Put_2@, t)
}

/// Entry `m` unlocks `kb`.
pub open spec fn is_unlock(m: Modify, kb: Seq<u8>) -> bool {
    m is Delete && m->Delete_0@ == CF_LOCK@ && m->Delete_1.0@ == kb
}

/// The batch gained the unlock of `kb` alone (`rollback_lock` on a key already rolled back).
pub open spec fn unlock_batch(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>) -> bool {
    let n = old.len() as int;
    &&& new.len() == n + 1 && new == old.push(new[n])
    &&& is_unlock(new[n], kb)
}

/// The batch of `rollback_lock` on `kb` past the duplicate: the long value's deletion if the lock carried one
/// (`del_val`), the rollback record at `t`, the collapse of an earlier rollback (`collapsed`), the unlock; in that
/// order.
pub open spec fn rollback_batch(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, del_val: bool, collapsed: Option<int>) -> bool {
    let n = old.len() as int;
    let j = n + (if del_val { 1int } else { 0int });
    let jc = j + 1;
    let jl = jc + (if collapsed is Some { 1int } else { 0int });
    &&& new.len() == jl + 1 && new.take(n) == old
    &&& (del_val ==> is_del_version(new[n], CF_DEFAULT, kb, t))
    &&& is_put_rollback(new[j], kb, t)
    &&& (collapsed is Some ==> is_del_version(new[jc], CF_WRITE, kb, collapsed.unwrap()))
    &&& is_unlock(new[jl], kb)
}

/// The batch of `check_txn_status_missing_lock` on `kb` when it writes: the collapse first (if any), then the
/// rollback record at `t`.
pub open spec fn rollback_put(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, collapsed: Option<int>) -> bool {
    let n = old.len() as int;
    let j = n + (if collapsed is Some { 1int } else { 0int });
    &&& new.len() == j + 1 && new.take(n) == old
    &&& (collapsed is Some ==> is_del_version(new[n], CF_WRITE, kb, collapsed.unwrap()))
    &&& is_put_rollback(new[j], kb, t)
}

// ---------------------------------------------------------------------------------------------------
// What the actions report
// ---------------------------------------------------------------------------------------------------

/// What `collapse_prev_rollback` reports (`coupling.md` §3): nothing written, or the deletion of the newest version
/// at or below `t`, a rollback record (of `c`).
pub open spec fn collapse_outcome(v: MvccView, kb: Seq<u8>, t: int, old: MvccTxn, new: MvccTxn) -> bool {
    ||| new == old
    ||| exists|c: int| #[trigger] appended_del(old, new, CF_WRITE, with_ts(kb, c)) && rolls_back(v, kb, c) && c <= t
        && new.new_locks == old.new_locks
}

/// What `rollback_lock` reports of key `kb`, locked by `start_ts` (`coupling.md` §3): the lock released (a rollback's
/// release: commit timestamp zero); on a key already rolled back the unlock alone, else the rollback batch, its
/// collapse (if the caller asked for one) removing an earlier rollback of the key.
pub open spec fn rollback_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, pessimistic: bool, collapse: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>) -> bool
{
    let t = start_ts.0 as int;
    let lock = lock_at(v, kb).unwrap();
    &&& r is Some && r.unwrap().start_ts == start_ts && r.unwrap().commit_ts.0 == 0 && r.unwrap().key.0@ == kb
        && r.unwrap().pessimistic == pessimistic
    &&& if rolls_back(v, kb, t) {
        unlock_batch(old.modifies@, new.modifies@, kb)
    } else {
        exists|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
            && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
            && (collapsed is Some ==> collapse && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t)
    }
}

/// What `check_txn_status_missing_lock` reports of key `kb` with no lock of `start_ts` on it (`coupling.md` §3):
/// the transaction's status from the key's records, writing nothing when a record decides it; else (no record)
/// the rollback record at `start_ts`, after the collapse of an earlier rollback when the action is the unprotected
/// one.
pub open spec fn missing_lock_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, action: MissingLockAction, resolving: bool,
    old: MvccTxn, new: MvccTxn, st: TxnStatus) -> bool
{
    let t = start_ts.0 as int;
    match st {
        TxnStatus::Committed { commit_ts } => new == old && installs(v, kb, t, commit_ts.0 as int),
        TxnStatus::RolledBack => new == old && rolls_back(v, kb, t),
        TxnStatus::LockNotExistDoNothing => new == old && no_record(v, kb, t) && resolving,
        TxnStatus::LockNotExist => {
            &&& no_record(v, kb, t) && !resolving && !(action is ReturnError)
            &&& exists|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
                && (collapsed is Some ==> action is Rollback && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t)
        },
        _ => false,
    }
}

/// What `cleanup` reports of key `kb` (`coupling.md` §3): with the transaction's lock on the key, `rollback_lock`'s
/// outcome (the lock is not pessimistic under the gate; the collapse iff the rollback is not protected); without it,
/// no lock released, and nothing written when the transaction's rollback is on the key already, else (no record of
/// the transaction: a commit record is the `Committed` error) the rollback record, after a collapse iff the
/// rollback is not protected.
pub open spec fn cleanup_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>) -> bool
{
    let t = start_ts.0 as int;
    let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
    if own {
        rollback_outcome(v, kb, start_ts, false, !protect, old, new, r)
    } else {
        &&& r is None
        &&& if rolls_back(v, kb, t) {
            new == old
        } else {
            &&& no_record(v, kb, t)
            &&& exists|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
                && (collapsed is Some ==> !protect && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t)
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The bytes the actions charge the batch at most (the resource bound, `gate.md`)
// ---------------------------------------------------------------------------------------------------

/// A rollback record's bytes at most: the overhead and the one-byte marker.
pub open spec fn rollback_record_cost() -> int { WRITE_BYTES_OVERHEAD + 1 }

/// The collapse: one versioned deletion in the write column family.
pub open spec fn collapse_cost(kb: Seq<u8>) -> int { cf_size(CF_WRITE) + kb.len() + 8 }

/// `check_txn_status_missing_lock`: the collapse and the record.
pub open spec fn missing_lock_cost(kb: Seq<u8>) -> int {
    collapse_cost(kb) + (cf_size(CF_WRITE) + kb.len() + 8 + rollback_record_cost())
}

/// `rollback_lock` / `cleanup`: the long value's deletion, the record, the collapse, the unlock.
pub open spec fn rollback_cost(kb: Seq<u8>) -> int {
    (cf_size(CF_DEFAULT) + kb.len() + 8) + missing_lock_cost(kb) + (cf_size(CF_LOCK) + kb.len())
}

pub open spec fn rollback_fits(txn: MvccTxn, kb: Seq<u8>) -> bool { txn.write_size + rollback_cost(kb) <= usize::MAX }

/// What `check_determined_txn_status` reports: the transaction's status from the key's records, if a record decides it.
pub open spec fn determined_status(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, r: Option<TxnStatus>) -> bool {
    let t = start_ts.0 as int;
    match r {
        None => no_record(v, kb, t),
        Some(TxnStatus::RolledBack) => rolls_back(v, kb, t),
        Some(TxnStatus::Committed { commit_ts }) => installs(v, kb, t, commit_ts.0 as int),
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------------
// The facts the actions' proofs use
// ---------------------------------------------------------------------------------------------------

/// A rollback record sits at its own timestamp (`view_ok`).
pub proof fn lemma_rollback_own_ts(v: MvccView, kb: Seq<u8>, c: int)
    requires view_ok(v), is_encoded(kb), has_version(v, kb, c), write_at(v, kb, c).unwrap().write_type == WriteType::Rollback,
    ensures write_at(v, kb, c).unwrap().start_ts.0 as int == c,
{
    let p = with_ts(kb, c);
    axiom_with_ts(kb, c);
    assert(v.write.dom().contains(p));
    assert(ts_of(p) == Some(c));
}

/// The transaction's single record, a rollback: the transaction is rolled back on the key, at its own timestamp.
pub proof fn lemma_single_rollback(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, commit_ts: TimeStamp, write: Write)
    requires
        view_ok(v), is_encoded(kb),
        has_version(v, kb, commit_ts.0 as int), write_matches(write, write_at(v, kb, commit_ts.0 as int).unwrap()),
        write.start_ts == start_ts, write.write_type == WriteType::Rollback,
    ensures rolls_back(v, kb, start_ts.0 as int), commit_ts == start_ts,
{
    lemma_rollback_own_ts(v, kb, commit_ts.0 as int);
}

/// No record of `t` on the key: in particular no rollback of `t`.
pub proof fn lemma_no_record_not_rolled_back(v: MvccView, kb: Seq<u8>, t: int)
    requires view_ok(v), is_encoded(kb), no_record(v, kb, t),
    ensures !rolls_back(v, kb, t),
{
    if rolls_back(v, kb, t) { lemma_rollback_own_ts(v, kb, t); }
}

/// A free slot at `t` with no record of `t` on the key holds no version at all: the overlapped write is impossible.
pub proof fn lemma_slot_free_no_overlap(v: MvccView, kb: Seq<u8>, t: int)
    requires view_ok(v), is_encoded(kb), slot_free(v, kb, t), no_record(v, kb, t), has_version(v, kb, t),
    ensures false,
{
    lemma_rollback_own_ts(v, kb, t);
}

// ---------------------------------------------------------------------------------------------------
// The certificates (roadmap §3.4): the local guards of `AbortPrimary` / `ResolveAbort` / `Collapse` from the
// facts the actions read, the Couple carried to the actions' effects, the view kept well formed
// ---------------------------------------------------------------------------------------------------

/// The view after the rollback of `t` on `kb`: the lock gone if it was `t`'s (`unlock`), the rollback record at
/// `t` if it was not there already (`record`), the long value gone if the lock carried one (`del_val`).
pub open spec fn abort_view(v: MvccView, kb: Seq<u8>, t: int, b: Seq<u8>, record: bool, unlock: bool, del_val: bool) -> MvccView {
    MvccView {
        lock: if unlock { v.lock.remove(kb) } else { v.lock },
        write: if record { v.write.insert(with_ts(kb, t), b) } else { v.write },
        default: if del_val { v.default.remove(with_ts(kb, t)) } else { v.default },
    }
}

/// The action a rollback of `t` on `k` is: `AbortPrimary{t}` on `t`'s primary, `ResolveAbort{t, k}` elsewhere.
pub open spec fn abort_action(cfg: TCfg, k: int, t: int) -> Action {
    if k == cfg.c[t].primary { Action::AbortPrimary { txn: t } } else { Action::ResolveAbort { txn: t, key: k } }
}

pub open spec fn abort_label(cfg: TCfg, k: int, t: int, ev: Ev) -> TLabel {
    TLabel { action: abort_action(cfg, k, t), ev }
}

/// The view after the collapse of the rollback record at `(kb, c)`.
pub open spec fn collapse_view(v: MvccView, kb: Seq<u8>, c: int) -> MvccView {
    MvccView { write: v.write.remove(with_ts(kb, c)), ..v }
}

pub open spec fn collapse_label(k: int, c: int) -> TLabel {
    TLabel { action: Action::Collapse { txn: c, key: k }, ev: no_ev() }
}

/// The certificate of a rollback of `t` on `kb` (roadmap §3.4): from the facts the action read (the lock `t`'s or
/// not, `t`'s rollback on the key or not, no commit record of `t` on the key, the slot at `t` free), the local
/// guard of `AbortPrimary{t}` (on the primary; the evidence: `t` begun) or `ResolveAbort{t, k}` (elsewhere; the
/// evidence: the decision against `t`) holds of the projection, the batch's effect carries the Couple to the
/// action's effect, the store's facts survive, and the view stays well formed.
pub proof fn lemma_abort_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, t: int, ev: Ev, b: Seq<u8>,
    record: bool, unlock: bool, del_val: bool)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, t), cfg.c[t].keys.contains(kid(kb)),
        0 < t <= u64::MAX,
        unlock == (lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t),
        record == !rolls_back(v, kb, t),
        record ==> !has_version(v, kb, t) && write_of(b) is Some && rollback_record(write_of(b).unwrap(), t),
        forall|c: int| !(#[trigger] installs(v, kb, t, c)),
        kid(kb) == cfg.c[t].primary ==> ev.begun,
        kid(kb) != cfg.c[t].primary ==> ev.decided_against,
    ensures
        local_cert(cfg, i, s, local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t)), abort_label(cfg, kid(kb), t, ev)),
        couple(cfg, i, abort_view(v, kb, t, b, record, unlock, del_val), local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t))),
        store_facts(cfg, i, local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t))),
        view_ok(abort_view(v, kb, t, b, record, unlock, del_val)),
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t)).rollback == s.rollback.insert((t, kid(kb))),
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t)).installed == s.installed,
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t)).commits == s.commits,
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t)).commit_auth == s.commit_auth,
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t)).pushed == s.pushed,
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t)).locks == (if unlock { s.locks.remove(kid(kb)) } else { s.locks }),
{
    let k = kid(kb);
    let a = abort_action(cfg, k, t);
    let s_ = local_apply(cfg, s, ev, a);
    let v_ = abort_view(v, kb, t, b, record, unlock, del_val);
    let p = with_ts(kb, t);
    let prim = k == cfg.c[t].primary;
    assert(kof(k) == kb);
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    assert forall|k2: int, c2: int| with_ts(kof(k2), c2) == p implies k2 == k && c2 == t by {
        assert(user_of(with_ts(kof(k2), c2)) == kof(k2));
        assert(ts_of(with_ts(kof(k2), c2)) == Some(c2));
    }
    // --- the facts read, in the projection's terms
    assert(s.locks.dom().contains(k) <==> lock_at(v, kb) is Some);
    if unlock { assert(s.locks[k] == t); } else { assert(!(s.locks.dom().contains(k) && s.locks[k] == t)); }
    assert(!s.installed.dom().contains((t, k))) by {
        if s.installed.dom().contains((t, k)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k), t, c);
        }
    }
    assert(s.rollback.contains((t, k)) <==> rolls_back(v, kb, t));
    // --- the guard
    if prim {
        assert(primary_home(cfg, t) == i);
        assert(!s.commits.dom().contains(t));
        assert(local_guard(cfg, i, s, ev, a));
    } else {
        assert(local_guard(cfg, i, s, ev, a));
    }
    // --- the projection after
    assert(s_.installed == s.installed);
    assert(s_.commits == s.commits);
    assert(s_.rollback == s.rollback.insert((t, k)));
    if unlock {
        assert(s_.locks == s.locks.remove(k));
        assert(s_.lock_min == s.lock_min.remove(k));
    } else {
        assert(s_.locks == s.locks);
        assert(s_.lock_min == s.lock_min);
    }
    if prim { assert(s_.aborted == s.aborted.insert(t)); } else { assert(s_.aborted == s.aborted); }
    // --- the view after: the lock, the record, the other positions
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    if unlock { assert(lock_at(v_, kb) is None); } else { assert(lock_at(v_, kb) == lock_at(v, kb)); }
    assert forall|k2: int, c2: int| #[trigger] with_ts(kof(k2), c2) != p implies
        has_version(v_, kof(k2), c2) == has_version(v, kof(k2), c2) && write_at(v_, kof(k2), c2) == write_at(v, kof(k2), c2) by {}
    assert(rolls_back(v_, kb, t)) by {
        if record {
            assert(v_.write.dom().contains(p));
            assert(write_at(v_, kb, t) == write_of(b));
        }
    }
    assert forall|t2: int, c2: int| installs(v_, kb, t2, c2) == installs(v, kb, t2, c2) by {
        if with_ts(kb, c2) == p {
            assert(c2 == t);
            if record {
                assert(write_at(v_, kb, t) == write_of(b));
                assert(!installs(v_, kb, t2, t));
                assert(!installs(v, kb, t2, t));
            }
        }
    }
    assert forall|k2: int, t2: int, c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {
        if k2 == k { assert(kof(k2) == kb); } else { assert(with_ts(kof(k2), c2) != p); }
    }

    // ---- the Couple, clause by clause ----
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {
        if k2 == k {
            if unlock { assert(!s_.locks.dom().contains(k)); }
        }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) implies
        s_.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s_.lock_min.dom().contains(k2) && s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap()) by {
        assert(s.locks.dom().contains(k2));
        if k2 == k { assert(!unlock); }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s_.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        if s.installed.dom().contains((t2, k2)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k2), t2, c);
            assert(installs(v_, kof(k2), t2, c));
        } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
            let c = choose|c: int| #[trigger] installs(v_, kof(k2), t2, c);
            assert(installs(v, kof(k2), t2, c));
            assert(s.installed.dom().contains((t2, k2)));
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        s_.installed.dom().contains((t2, k2)) && s_.installed[(t2, k2)] == c2 by {
        assert(installs(v, kof(k2), t2, c2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) <==> rolls_back(v_, kof(k2), t2)) by {
        if t2 == t && k2 == k {
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i implies
        (#[trigger] s_.commits.dom().contains(t2) <==> s_.installed.dom().contains((t2, cfg.c[t2].primary))) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.commits.dom().contains(t2) implies
        s_.commits[t2] == s_.installed[(t2, cfg.c[t2].primary)] by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s_.aborted.contains(t2) by {
        let p2 = kof(cfg.c[t2].primary);
        if with_ts(p2, t2) == p {
            assert(cfg.c[t2].primary == k && t2 == t);
            assert(prim);
        } else {
            assert(rolls_back(v, p2, t2));
            assert(s.aborted.contains(t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        if t2 == t && prim {
            assert(rolls_back(v_, kb, t));
        } else {
            assert(s.aborted.contains(t2));
            if rolls_back(v, p2, t2) {
                assert(with_ts(p2, t2) != p);
                assert(rolls_back(v_, p2, t2));
            } else {
                let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
                assert(has_version(v_, p2, c));
            }
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.locks.dom().contains(cfg.c[t2].primary)
        && s_.locks[cfg.c[t2].primary] == t2 implies !s_.aborted.contains(t2) by {
        assert(s.locks.dom().contains(cfg.c[t2].primary) && s.locks[cfg.c[t2].primary] == t2);
        if t2 == t && prim { assert(unlock); assert(!s_.locks.dom().contains(k)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2]) implies
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s_.locks[k2]].data_keys.contains(k2)) by {
        assert(s.locks.dom().contains(k2));
        if k2 == k { assert(!unlock); }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        assert(installs(v, kof(k2), t2, c2));
        assert(with_ts(kof(k2), c2) != p);
    }

    // ---- the store's facts survive ----
    assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies
        tx_known(cfg, s_.locks[k2])
        && !s_.installed.dom().contains((s_.locks[k2], k2))
        && (k2 == cfg.c[s_.locks[k2]].primary ==> !s_.rollback.contains((s_.locks[k2], k2))) by {
        assert(s.locks.dom().contains(k2) && s_.locks[k2] == s.locks[k2]);
        if k2 == k { assert(!unlock); assert(s.locks[k] != t); }
    }

    // ---- the view stays well formed ----
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies v.lock.dom().contains(q) && v_.lock[q] == v.lock[q] by {}
    assert forall|q: Seq<u8>| #[trigger] v_.write.dom().contains(q) implies ts_of(q) is Some && is_encoded(user_of(q))
        && q == with_ts(user_of(q), ts_of(q).unwrap()) && 0 < ts_of(q).unwrap() <= u64::MAX && {
        let w2 = write_of(v_.write[q]);
        &&& w2 is Some
        &&& w2.unwrap().gc_fence is None
        &&& w2.unwrap().last_change == LastChange::Unknown
        &&& !w2.unwrap().has_overlapped_rollback
        &&& (w2.unwrap().write_type == WriteType::Rollback ==> w2.unwrap().start_ts.0 == ts_of(q).unwrap())
        &&& (w2.unwrap().write_type != WriteType::Rollback ==> w2.unwrap().start_ts.0 < ts_of(q).unwrap())
        &&& w2.unwrap().start_ts.0 > 0
    } by {
        if record && q == p {
            assert(v_.write[p] == b);
        } else {
            assert(v.write.dom().contains(q) && v_.write[q] == v.write[q]);
        }
    }
}

/// The certificate of a collapse (roadmap §3.4): the rollback record at `(kb, c)` is deleted while a later
/// version stands on the key (the collapsing rollback's record), so the Couple's cover for `c`'s abort survives;
/// `Collapse{c, k}`'s guard is the record itself (its transaction known: the store's facts).
pub proof fn lemma_collapse_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, c: int, above: int)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)),
        rolls_back(v, kb, c),
        has_version(v, kb, above), above > c,
    ensures
        local_cert(cfg, i, s, local_apply(cfg, s, no_ev(), Action::Collapse { txn: c, key: kid(kb) }), collapse_label(kid(kb), c)),
        couple(cfg, i, collapse_view(v, kb, c), local_apply(cfg, s, no_ev(), Action::Collapse { txn: c, key: kid(kb) })),
        store_facts(cfg, i, local_apply(cfg, s, no_ev(), Action::Collapse { txn: c, key: kid(kb) })),
        view_ok(collapse_view(v, kb, c)),
        local_apply(cfg, s, no_ev(), Action::Collapse { txn: c, key: kid(kb) }) == (Proj { rollback: s.rollback.remove((c, kid(kb))), ..s }),
{
    let k = kid(kb);
    let a = Action::Collapse { txn: c, key: k };
    let s_ = local_apply(cfg, s, no_ev(), a);
    let v_ = collapse_view(v, kb, c);
    let p = with_ts(kb, c);
    assert(kof(k) == kb);
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert forall|k2: int, c2: int| with_ts(kof(k2), c2) == p implies k2 == k && c2 == c by {
        assert(user_of(with_ts(kof(k2), c2)) == kof(k2));
        assert(ts_of(with_ts(kof(k2), c2)) == Some(c2));
    }
    // --- the guard: the record is the store's rollback `(c, k)`, of a known transaction
    assert(s.rollback.contains((c, k)));
    assert(tx_known(cfg, c));
    assert(local_guard(cfg, i, s, no_ev(), a));
    assert(s_ == (Proj { rollback: s.rollback.remove((c, k)), ..s }));
    // --- the view after
    assert forall|k2: int| lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by {}
    assert forall|k2: int, c2: int| #[trigger] with_ts(kof(k2), c2) != p implies
        has_version(v_, kof(k2), c2) == has_version(v, kof(k2), c2) && write_at(v_, kof(k2), c2) == write_at(v, kof(k2), c2) by {}
    assert(!has_version(v_, kb, c));
    assert forall|k2: int, t2: int, c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {
        if with_ts(kof(k2), c2) == p {
            assert(k2 == k && c2 == c);
            assert(!installs(v, kb, t2, c));
        }
    }

    // ---- the Couple, clause by clause ----
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) implies
        s_.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s_.lock_min.dom().contains(k2) && s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap()) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s_.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        if s.installed.dom().contains((t2, k2)) {
            let c3 = choose|c3: int| #[trigger] installs(v, kof(k2), t2, c3);
            assert(installs(v_, kof(k2), t2, c3));
        } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
            let c3 = choose|c3: int| #[trigger] installs(v_, kof(k2), t2, c3);
            assert(installs(v, kof(k2), t2, c3));
            assert(s.installed.dom().contains((t2, k2)));
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        s_.installed.dom().contains((t2, k2)) && s_.installed[(t2, k2)] == c2 by {
        assert(installs(v, kof(k2), t2, c2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) <==> rolls_back(v_, kof(k2), t2)) by {
        if t2 == c && k2 == k {
            assert(!s_.rollback.contains((c, k)));
            assert(!rolls_back(v_, kb, c));
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i implies
        (#[trigger] s_.commits.dom().contains(t2) <==> s_.installed.dom().contains((t2, cfg.c[t2].primary))) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.commits.dom().contains(t2) implies
        s_.commits[t2] == s_.installed[(t2, cfg.c[t2].primary)] by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s_.aborted.contains(t2) by {
        let p2 = kof(cfg.c[t2].primary);
        if with_ts(p2, t2) == p {
            assert(!rolls_back(v_, kb, c));
        } else {
            assert(rolls_back(v, p2, t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c2: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c2) && c2 > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        assert(s.aborted.contains(t2));
        if rolls_back(v, p2, t2) {
            if with_ts(p2, t2) == p {
                // `c`'s own rollback on its primary, collapsed: the collapsing record stands above it
                assert(cfg.c[t2].primary == k && t2 == c);
                assert(with_ts(kb, above) != p);
                assert(has_version(v_, kb, above));
            } else {
                assert(rolls_back(v_, p2, t2));
            }
        } else {
            let c3 = choose|c3: int| #[trigger] has_version(v, p2, c3) && c3 > t2;
            if with_ts(p2, c3) == p {
                // the witness was `c`'s rollback, collapsed: the collapsing record stands above it, hence above `t2`
                assert(cfg.c[t2].primary == k && c3 == c);
                assert(with_ts(kb, above) != p);
                assert(has_version(v_, kb, above) && above > t2);
            } else {
                assert(has_version(v_, p2, c3));
            }
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.locks.dom().contains(cfg.c[t2].primary)
        && s_.locks[cfg.c[t2].primary] == t2 implies !s_.aborted.contains(t2) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2]) implies
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s_.locks[k2]].data_keys.contains(k2)) by {}
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        assert(installs(v, kof(k2), t2, c2));
        assert(with_ts(kof(k2), c2) != p);
    }

    // ---- the store's facts survive (fewer rollbacks) ----
    assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies
        tx_known(cfg, s_.locks[k2])
        && !s_.installed.dom().contains((s_.locks[k2], k2))
        && (k2 == cfg.c[s_.locks[k2]].primary ==> !s_.rollback.contains((s_.locks[k2], k2))) by {
        assert(s.locks.dom().contains(k2));
    }

    // ---- the view stays well formed (fewer records) ----
    assert forall|q: Seq<u8>| #[trigger] v_.write.dom().contains(q) implies v.write.dom().contains(q) && v_.write[q] == v.write[q] by {}
}

// ---------------------------------------------------------------------------------------------------
// The facts the certificates read, through the Couple (the composition's obligations, `coupling.md` §5)
// ---------------------------------------------------------------------------------------------------

/// A begun transaction's slot is free at a key no installed record of which carries its timestamp (`fresh_start`).
pub proof fn lemma_slot_free_of(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, t: int)
    requires view_ok(v), couple(cfg, i, v, s), is_encoded(kb), mine(cfg, i, kid(kb)), fresh_start(s, kid(kb), t),
    ensures slot_free(v, kb, t),
{
    let k = kid(kb);
    assert(kof(k) == kb);
    if has_version(v, kb, t) {
        let w = write_at(v, kb, t).unwrap();
        if w.write_type != WriteType::Rollback {
            let u = w.start_ts.0 as int;
            assert(installs(v, kb, u, t));
            assert(s.installed.dom().contains((u, k)) && s.installed[(u, k)] == t);
        }
    }
}

/// A key's lock is consistent with its records (`store_facts`: a locker has no record installed on its key).
pub proof fn lemma_lock_consistent_of(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>)
    requires view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s), is_encoded(kb), mine(cfg, i, kid(kb)),
    ensures lock_consistent(v, kb),
{
    let k = kid(kb);
    assert(kof(k) == kb);
    if lock_at(v, kb) is Some {
        let u = lock_txn(lock_at(v, kb).unwrap());
        assert(lock_at(v, kof(k)) is Some);
        assert(s.locks.dom().contains(k));
        assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
        assert(s.locks[k] == u);
        assert forall|c: int| !(#[trigger] installs(v, kb, u, c)) by {
            if installs(v, kb, u, c) { assert(s.installed.dom().contains((u, k))); }
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The batches as changes of the view
// ---------------------------------------------------------------------------------------------------

/// A batch applied in two parts.
pub proof fn lemma_view_after_append(v: MvccView, a: Seq<Modify>, b: Seq<Modify>)
    ensures view_after(v, a + b) == view_after(view_after(v, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_view_after_append(v, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// One step of a batch, by index.
pub proof fn lemma_view_after_take_step(v: MvccView, ms: Seq<Modify>, i: int)
    requires 0 <= i < ms.len(),
    ensures view_after(v, ms.take(i + 1)) == apply_modify(view_after(v, ms.take(i)), ms[i]),
{
    assert(ms.take(i + 1).drop_last() =~= ms.take(i));
    assert(ms.take(i + 1).last() == ms[i]);
}

/// The effect of the four entry kinds a rollback writes.
pub proof fn lemma_apply_del_default(v: MvccView, m: Modify, kb: Seq<u8>, t: int)
    requires is_del_version(m, CF_DEFAULT, kb, t),
    ensures apply_modify(v, m) == (MvccView { default: v.default.remove(with_ts(kb, t)), ..v }),
{
    assert(CF_DEFAULT@ != CF_LOCK@ && CF_DEFAULT@ != CF_WRITE@);
}
pub proof fn lemma_apply_put_rollback(v: MvccView, m: Modify, kb: Seq<u8>, t: int)
    requires is_put_rollback(m, kb, t),
    ensures apply_modify(v, m) == (MvccView { write: v.write.insert(with_ts(kb, t), m->Put_2@), ..v }),
{
    assert(CF_WRITE@ != CF_LOCK@);
}
pub proof fn lemma_apply_del_write(v: MvccView, m: Modify, kb: Seq<u8>, c: int)
    requires is_del_version(m, CF_WRITE, kb, c),
    ensures apply_modify(v, m) == (MvccView { write: v.write.remove(with_ts(kb, c)), ..v }),
{
    assert(CF_WRITE@ != CF_LOCK@);
}
pub proof fn lemma_apply_unlock(v: MvccView, m: Modify, kb: Seq<u8>)
    requires is_unlock(m, kb),
    ensures apply_modify(v, m) == (MvccView { lock: v.lock.remove(kb), ..v }),
{
}

/// The view after a rollback and (if any) its collapse.
pub open spec fn abort_collapse_view(v: MvccView, kb: Seq<u8>, t: int, b: Seq<u8>, record: bool, unlock: bool, del_val: bool,
    collapsed: Option<int>) -> MvccView
{
    let v1 = abort_view(v, kb, t, b, record, unlock, del_val);
    if collapsed is Some { collapse_view(v1, kb, collapsed.unwrap()) } else { v1 }
}

/// The bytes of the rollback record a `rollback_batch` wrote.
pub open spec fn rollback_batch_bytes(old: Seq<Modify>, new: Seq<Modify>, del_val: bool) -> Seq<u8> {
    new[old.len() + (if del_val { 1int } else { 0int })]->Put_2@
}

/// An unlock batch's effect: the lock gone.
pub proof fn lemma_unlock_batch_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, b: Seq<u8>)
    requires unlock_batch(old, new, kb),
    ensures view_after(v0, new) == abort_view(view_after(v0, old), kb, t, b, false, true, false),
{
    let n = old.len() as int;
    assert(new.drop_last() =~= old);
    lemma_apply_unlock(view_after(v0, old), new[n], kb);
}

/// A `rollback_batch`'s effect: the rollback, then its collapse if any (the entries in that order).
pub proof fn lemma_rollback_batch_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, del_val: bool, collapsed: Option<int>)
    requires rollback_batch(old, new, kb, t, del_val, collapsed),
    ensures view_after(v0, new) == abort_collapse_view(view_after(v0, old), kb, t, rollback_batch_bytes(old, new, del_val), true, true, del_val, collapsed),
{
    let n = old.len() as int;
    let suf = new.skip(n);
    let V = view_after(v0, old);
    assert(new =~= old + suf);
    lemma_view_after_append(v0, old, suf);
    assert(suf.take(0) =~= Seq::<Modify>::empty());
    assert(view_after(V, suf.take(0)) == V);
    let j = n + (if del_val { 1int } else { 0int });
    let jc = j + 1;
    let jl = jc + (if collapsed is Some { 1int } else { 0int });
    let b = new[j]->Put_2@;
    // step by step over the suffix
    let mut i: int = 0;
    let v1 = if del_val {
        lemma_view_after_take_step(V, suf, 0);
        lemma_apply_del_default(V, suf[0], kb, t);
        view_after(V, suf.take(1))
    } else { V };
    let a0 = if del_val { 1int } else { 0int };
    assert(v1 == view_after(V, suf.take(a0)));
    assert(v1 == (MvccView { default: if del_val { V.default.remove(with_ts(kb, t)) } else { V.default }, ..V }));
    lemma_view_after_take_step(V, suf, a0);
    assert(suf[a0] == new[j]);
    lemma_apply_put_rollback(v1, suf[a0], kb, t);
    let v2 = view_after(V, suf.take(a0 + 1));
    assert(v2 == (MvccView { write: v1.write.insert(with_ts(kb, t), b), ..v1 }));
    let a1 = a0 + 1;
    let v3 = if collapsed is Some {
        lemma_view_after_take_step(V, suf, a1);
        assert(suf[a1] == new[jc]);
        lemma_apply_del_write(v2, suf[a1], kb, collapsed.unwrap());
        view_after(V, suf.take(a1 + 1))
    } else { v2 };
    let a2 = a1 + (if collapsed is Some { 1int } else { 0int });
    assert(v3 == view_after(V, suf.take(a2)));
    lemma_view_after_take_step(V, suf, a2);
    assert(suf[a2] == new[jl]);
    lemma_apply_unlock(v3, suf[a2], kb);
    assert(suf.take(a2 + 1) =~= suf);
    let v4 = view_after(V, suf);
    assert(v4 == (MvccView { lock: v3.lock.remove(kb), ..v3 }));
    assert(v4 == abort_collapse_view(V, kb, t, b, true, true, del_val, collapsed));
}

/// A `rollback_put`'s effect: the collapse first, then the record; the same view as the record then the collapse
/// (the two positions differ).
pub proof fn lemma_rollback_put_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, collapsed: Option<int>)
    requires rollback_put(old, new, kb, t, collapsed), collapsed is Some ==> collapsed.unwrap() != t,
    ensures view_after(v0, new) == abort_collapse_view(view_after(v0, old), kb, t, new.last()->Put_2@, true, false, false, collapsed),
{
    let n = old.len() as int;
    let suf = new.skip(n);
    let V = view_after(v0, old);
    assert(new =~= old + suf);
    lemma_view_after_append(v0, old, suf);
    assert(suf.take(0) =~= Seq::<Modify>::empty());
    let b = new.last()->Put_2@;
    if collapsed is Some {
        let c = collapsed.unwrap();
        lemma_view_after_take_step(V, suf, 0);
        lemma_apply_del_write(V, suf[0], kb, c);
        let v1 = view_after(V, suf.take(1));
        lemma_view_after_take_step(V, suf, 1);
        assert(suf[1] == new.last());
        lemma_apply_put_rollback(v1, suf[1], kb, t);
        assert(suf.take(2) =~= suf);
        let v2 = view_after(V, suf);
        assert(v2.write == V.write.remove(with_ts(kb, c)).insert(with_ts(kb, t), b));
        axiom_with_ts(kb, c);
        axiom_with_ts(kb, t);
        assert(ts_of(with_ts(kb, c)) == Some(c) && ts_of(with_ts(kb, t)) == Some(t));
        assert(with_ts(kb, c) != with_ts(kb, t));
        assert(V.write.remove(with_ts(kb, c)).insert(with_ts(kb, t), b) =~= V.write.insert(with_ts(kb, t), b).remove(with_ts(kb, c)));
    } else {
        lemma_view_after_take_step(V, suf, 0);
        assert(suf[0] == new.last());
        lemma_apply_put_rollback(V, suf[0], kb, t);
        assert(suf.take(1) =~= suf);
    }
}

/// A rollback's entries all concern `kb`: the other keys are untouched.
pub proof fn lemma_rollback_entries_untouched(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, other: Seq<u8>)
    requires
        old.len() <= new.len(), new.take(old.len() as int) == old, kb != other, untouched(old, other),
        forall|j: int| old.len() <= j < new.len() ==> #[trigger] concerns(new[j], kb),
        forall|j: int| old.len() <= j < new.len() ==> !((#[trigger] new[j]) is PessimisticLock) && !(new[j] is DeleteRange) && !(new[j] is Ingest),
    ensures untouched(new, other),
{
    assert forall|j: int| 0 <= j < new.len() implies !concerns(#[trigger] new[j], other) by {
        if j < old.len() {
            assert(new[j] == old[j]);
        } else {
            assert(concerns(new[j], kb));
            match new[j] {
                Modify::Put(cf, k, _) => { if cf@ == CF_LOCK@ { } else { assert(user_of(k.0@) == kb); } },
                Modify::Delete(cf, k) => { if cf@ == CF_LOCK@ { } else { assert(user_of(k.0@) == kb); } },
                _ => {},
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The segments of a cleanup (roadmap §3.4): zero, one or two, from the action's outcome
// ---------------------------------------------------------------------------------------------------

/// The evidence a rollback carries: at the primary the request's `start_ts` (`begun`); elsewhere the decision
/// against the transaction (the resolver's knowledge of the primary's status, or the client's cancellation).
pub open spec fn abort_ev(cfg: TCfg, k: int, t: int) -> Ev {
    if k == cfg.c[t].primary { Ev { begun: true, ..no_ev() } } else { Ev { decided_against: true, ..no_ev() } }
}

/// The lock on `kb` is the transaction's own.
pub open spec fn cu_own(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp) -> bool {
    lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts
}

/// The witness of a `cleanup_outcome`'s batch: the long value's deletion and the collapse (`None, None` when the
/// batch wrote no record).
pub open spec fn cu_witness(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn) -> (bool, Option<int>) {
    let t = start_ts.0 as int;
    if rolls_back(v, kb, t) {
        (false, None)
    } else if cu_own(v, kb, start_ts) {
        let lock = lock_at(v, kb).unwrap();
        choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
            && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
            && (collapsed is Some ==> !protect && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t)
    } else {
        (false, choose|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
            && (collapsed is Some ==> !protect && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t))
    }
}

/// The record's bytes the batch wrote (meaningful when it wrote one).
pub open spec fn cu_bytes(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn) -> Seq<u8> {
    if cu_own(v, kb, start_ts) { rollback_batch_bytes(old.modifies@, new.modifies@, cu_witness(v, kb, start_ts, protect, old, new).0) }
    else { new.modifies@.last()->Put_2@ }
}

/// How many segments the cleanup is: none (a duplicate without the lock), the rollback, and its collapse.
pub open spec fn cu_stages(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn) -> int {
    let t = start_ts.0 as int;
    if !cu_own(v, kb, start_ts) && rolls_back(v, kb, t) { 0 }
    else if cu_witness(v, kb, start_ts, protect, old, new).1 is Some { 2 }
    else { 1 }
}

/// The view after the first `j` stages.
pub open spec fn cleanup_view(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn, j: int) -> MvccView {
    let t = start_ts.0 as int;
    let w = cu_witness(v, kb, start_ts, protect, old, new);
    let v1 = abort_view(v, kb, t, cu_bytes(v, kb, start_ts, protect, old, new), !rolls_back(v, kb, t), cu_own(v, kb, start_ts), w.0);
    if j <= 0 { v } else if j == 1 { v1 } else { collapse_view(v1, kb, w.1.unwrap()) }
}

/// The log after the first `j` stages.
pub open spec fn cleanup_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn, j: int) -> Seq<Entry> {
    let t = start_ts.0 as int;
    let k = kid(kb);
    let w = cu_witness(v, kb, start_ts, protect, old, new);
    let l1 = action_seg(cfg, log, abort_label(cfg, k, t, abort_ev(cfg, k, t)));
    if j <= 0 { log } else if j == 1 { l1 } else { action_seg(cfg, l1, collapse_label(k, w.1.unwrap())) }
}

/// The schedule after the first `j` stages: the store once per segment.
pub open spec fn cleanup_sched(sched: Seq<int>, j: int) -> Seq<int> {
    if j <= 0 { sched } else if j == 1 { sched.push(0) } else { sched.push(0).push(0) }
}

/// The witness has the properties the outcome states.
pub proof fn lemma_cu_witness(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires cleanup_outcome(v, kb, start_ts, protect, old, new, r), !rolls_back(v, kb, start_ts.0 as int),
    ensures ({
        let t = start_ts.0 as int;
        let w = cu_witness(v, kb, start_ts, protect, old, new);
        &&& cu_own(v, kb, start_ts) ==> rollback_batch(old.modifies@, new.modifies@, kb, t, w.0, w.1)
        &&& !cu_own(v, kb, start_ts) ==> rollback_put(old.modifies@, new.modifies@, kb, t, w.1) && !w.0
        &&& w.1 is Some ==> !protect && rolls_back(v, kb, w.1.unwrap()) && w.1.unwrap() < t
        &&& rollback_bytes_ok(cu_bytes(v, kb, start_ts, protect, old, new), t)
    }),
{
    let t = start_ts.0 as int;
    let w = cu_witness(v, kb, start_ts, protect, old, new);
    if cu_own(v, kb, start_ts) {
        let lock = lock_at(v, kb).unwrap();
        assert(exists|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
            && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
            && (collapsed is Some ==> !protect && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t));
        assert(rollback_batch(old.modifies@, new.modifies@, kb, t, w.0, w.1));
        let n = old.modifies@.len() as int;
        let j = n + (if w.0 { 1int } else { 0int });
        assert(is_put_rollback(new.modifies@[j], kb, t));
    } else {
        assert(exists|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
            && (collapsed is Some ==> !protect && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t));
        assert(rollback_put(old.modifies@, new.modifies@, kb, t, w.1));
        let n = old.modifies@.len() as int;
        let j = n + (if w.1 is Some { 1int } else { 0int });
        assert(is_put_rollback(new.modifies@[j], kb, t));
        assert(new.modifies@[j] == new.modifies@.last());
    }
}

/// The segments of a cleanup, folded into the log stage by stage (roadmap §3.4): from a certified log whose replay
/// the snapshot's view represents and the outcome the action certified at that view, the log after `j` stages is
/// certified, its replay is represented by the view after those stages, and the store's facts hold of it.
pub proof fn lemma_cleanup_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        cleanup_outcome(v, kb, start_ts, protect, old, new, r),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        start_ts.0 > 0,
        fresh_start(replay(log), kid(kb), start_ts.0 as int),
        0 <= j <= cu_stages(v, kb, start_ts, protect, old, new),
    ensures
        log_inv(cfg, i, cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)),
        fully_closed(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)),
        couple(cfg, i, cleanup_view(v, kb, start_ts, protect, old, new, j), replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j))),
        view_ok(cleanup_view(v, kb, start_ts, protect, old, new, j)),
        store_facts(cfg, i, replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j))),
        extends(log, cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)),
        // the evidence fields the composition reads are untouched; nothing is installed or committed
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).installed == replay(log).installed,
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).commits == replay(log).commits,
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).commit_auth == replay(log).commit_auth,
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).pushed == replay(log).pushed,
        // the first stage is the rollback's segment, the second the collapse's
        j >= 1 ==> cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 1)
            == action_seg(cfg, log, abort_label(cfg, kid(kb), start_ts.0 as int, abort_ev(cfg, kid(kb), start_ts.0 as int))),
        j >= 2 ==> cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 2)
            == action_seg(cfg, cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 1),
                collapse_label(kid(kb), cu_witness(v, kb, start_ts, protect, old, new).1.unwrap())),
    decreases j,
{
    let t = start_ts.0 as int;
    let k = kid(kb);
    let s = replay(log);
    let own = cu_own(v, kb, start_ts);
    let record = !rolls_back(v, kb, t);
    let w = cu_witness(v, kb, start_ts, protect, old, new);
    let b = cu_bytes(v, kb, start_ts, protect, old, new);
    let ev = abort_ev(cfg, k, t);
    assert(kof(k) == kb);
    lemma_slot_free_of(cfg, i, v, s, kb, t);
    lemma_lock_consistent_of(cfg, i, v, s, kb);
    if j == 0 {
        lemma_extends_refl(log);
    } else if j == 1 {
        let a = abort_action(cfg, k, t);
        let label = abort_label(cfg, k, t, ev);
        // the flags, from the outcome
        assert(own == (lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t)) by {
            if lock_at(v, kb) is Some { assert(lock_at(v, kb).unwrap().ts == start_ts <==> lock_at(v, kb).unwrap().ts.0 as int == t); }
        }
        if record { assert(!has_version(v, kb, t)) by { if has_version(v, kb, t) { assert(rolls_back(v, kb, t)); } } }
        if own {
            assert forall|c: int| !(#[trigger] installs(v, kb, t, c)) by {
                assert(!installs(v, kb, lock_txn(lock_at(v, kb).unwrap()), c));
            }
        } else {
            assert(record); // a duplicate without the lock has no stage
            assert(no_record(v, kb, t));
            assert forall|c: int| !(#[trigger] installs(v, kb, t, c)) by {
                if installs(v, kb, t, c) { assert(has_version(v, kb, c)); }
            }
        }
        if record { lemma_cu_witness(v, kb, start_ts, protect, old, new, r); } else { assert(!w.0); }
        lemma_abort_cert(cfg, i, v, s, kb, t, ev, b, record, own, w.0);
        lemma_action_seg(cfg, i, log, label);
        let l1 = action_seg(cfg, log, label);
        assert(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 1) == l1);
        assert(replay(l1) == local_apply(cfg, s, ev, a));
        assert(cleanup_view(v, kb, start_ts, protect, old, new, 1) == abort_view(v, kb, t, b, record, own, w.0));
        lemma_action_seg_extends(cfg, log, label);
    } else {
        lemma_cleanup_segments(cfg, i, log, v, kb, start_ts, protect, old, new, r, 1);
        let l1 = cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 1);
        let v1 = cleanup_view(v, kb, start_ts, protect, old, new, 1);
        let s1 = replay(l1);
        let c = w.1.unwrap();
        assert(record); // a collapse comes with a record
        lemma_cu_witness(v, kb, start_ts, protect, old, new, r);
        assert(rolls_back(v, kb, c) && c < t);
        // the collapsed record is still there after the rollback's segment, and the rollback's record stands above it
        assert(with_ts(kb, c) != with_ts(kb, t));
        assert(has_version(v1, kb, c) && write_at(v1, kb, c) == write_at(v, kb, c));
        assert(rolls_back(v1, kb, c));
        assert(has_version(v1, kb, t));
        lemma_collapse_cert(cfg, i, v1, s1, kb, c, t);
        let label = collapse_label(k, c);
        lemma_action_seg(cfg, i, l1, label);
        assert(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 2) == action_seg(cfg, l1, label));
        assert(cleanup_view(v, kb, start_ts, protect, old, new, 2) == collapse_view(v1, kb, c));
        lemma_action_seg_extends(cfg, l1, label);
        lemma_extends_trans(log, l1, action_seg(cfg, l1, label));
    }
}

/// The batch's effect is the view after all the stages (a single-key command: the batch starts empty).
pub proof fn lemma_cleanup_batch_view(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires cleanup_outcome(v, kb, start_ts, protect, old, new, r), old.modifies@.len() == 0,
    ensures view_after(v, new.modifies@) == cleanup_view(v, kb, start_ts, protect, old, new, cu_stages(v, kb, start_ts, protect, old, new)),
{
    let t = start_ts.0 as int;
    let own = cu_own(v, kb, start_ts);
    let w = cu_witness(v, kb, start_ts, protect, old, new);
    let b = cu_bytes(v, kb, start_ts, protect, old, new);
    assert(view_after(v, old.modifies@) == v);
    if own {
        if rolls_back(v, kb, t) {
            lemma_unlock_batch_view(v, old.modifies@, new.modifies@, kb, t, b);
        } else {
            lemma_cu_witness(v, kb, start_ts, protect, old, new, r);
            lemma_rollback_batch_view(v, old.modifies@, new.modifies@, kb, t, w.0, w.1);
        }
    } else {
        if rolls_back(v, kb, t) {
            assert(new == old);
        } else {
            lemma_cu_witness(v, kb, start_ts, protect, old, new, r);
            lemma_rollback_put_view(v, old.modifies@, new.modifies@, kb, t, w.1);
        }
    }
}

} // verus!

//! [T1c] The rollback of one key (`actions/cleanup.rs`, `actions/check_txn_status.rs`): what the actions report
//! (their outcomes over the snapshot's view and the write buffer), the batches they build, and their certificates
//! (the local guards of `AbortPrimary` / `ResolveAbort` / `Collapse` from the facts the actions read, the Couple
//! carried to the actions' effects, `coupling.md` §1.3, §2).

use vstd::prelude::*;
use crate::ports::tikv::surface::codec::{with_ts, write_of, short_len, enc_key, WRITE_BYTES_OVERHEAD, is_encoded, ts_of, axiom_with_ts};
use crate::ports::tikv::surface::views::{key_same};
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok, write_matches, TTL_BOUND, fence_target, lock_marks_ok, lemma_lock_marks_of_key_same, lemma_lock_marks_classic, classic_lock};
use crate::ports::tikv::surface::couple::{installs, rolls_back, plain_rollback, lock_txn, lock_floor, is_data_lock, is_data_write, couple, store_facts, mine,
    fresh_start, fresh_at, apply_modify, view_after, untouched, concerns, lemma_untouched, commit_outcome, commit_bytes, commit_label, commit_view,
    lemma_commit_cert, lemma_commit_batch_view, lemma_commit_keeps_untouched, per_key_cost};
use crate::ports::tikv::surface::segments::{keys_hosted, lemma_commit_keeps_facts, lemma_kid_distinct};
use crate::ports::tikv::txn_types::Key;
use crate::ports::tikv::surface::segments::{extends, lemma_extends_refl, lemma_extends_trans, lemma_action_seg_extends};
use crate::protocol::TiKV::ghost_log::{Entry, replay, log_inv, fully_closed, action_seg, lemma_action_seg};
use crate::ports::tikv::surface::codec::{kid, kof, user_of, lock_of, axiom_kid, axiom_kof, lock_bytes_len, LOCK_BYTES_OVERHEAD, axiom_lock_bytes_len};
use crate::protocol::TiKV::model::Action;
use crate::ports::tikv::storage::txn::commands::check_secondary_locks::{SecondaryLockStatus, csl_key_outcome, csl_chain}; // [T3b-3]
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, Ev, TLabel, no_ev, home_of, primary_home, local_guard, local_apply, local_cert, tcfg_ok};
use crate::protocol::TiKV::compose::{hosted, tx_known};
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock, appended_del};
use crate::ports::tikv::storage::kv::{Modify, cf_size};
use crate::ports::tikv::shims::engine_traits::{CF_WRITE, CF_LOCK, CF_DEFAULT, CfName};
use crate::ports::tikv::txn_types::protected_write; // [T3b-3]
use crate::ports::tikv::txn_types::{TimeStamp, Write, WriteType, LockType, LastChange, Lock, TSO_PHYSICAL_SHIFT_BITS};
use crate::ports::tikv::storage::TxnStatus;
use crate::ports::tikv::storage::txn::MissingLockAction;

use crate::ports::tikv::surface::couple::{batch_held, held, lemma_marked_of_fresh}; // [T2-3d]
use crate::ports::tikv::surface::couple::is_pess_lock; // [T4b]
use crate::ports::tikv::surface::couple::{decided_commit, commit_ev, commit_action}; // [T3b-4 step 2b]
use crate::ports::tikv::surface::couple::mins_shrink; // [T3b-4 step 2b-3]
use crate::ports::tikv::surface::codec::key_hash; // [T2-3d]
use vstd::iset::ISet; // [T2-3d]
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
    &&& forall|c: int| #[trigger] has_version(v, kb, c) ==> write_at(v, kb, c).unwrap().start_ts.0 as int != t
    &&& !rolls_back(v, kb, t) // [T3b-5] nor `t`'s rollback carried by another transaction's record at `t`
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

/// [T3b-5 step 3c] The flag a rollback of `t` leaves on another transaction's commit record at version `t` (TiKV's
/// overlapped rollback, `make_rollback` with the overlapped write): the record itself, flagged, with the reader's
/// fence.
pub open spec fn flag_record(w: Write, t: int) -> bool {
    &&& w.write_type != WriteType::Rollback && w.has_overlapped_rollback && w.gc_fence is Some
    &&& w.start_ts.0 < t && w.last_change == LastChange::Unknown
}

/// A rollback of `t` as a record at version `t`: a rollback record, or the flag on the overlapped record.
pub open spec fn rb_record(w: Write, t: int) -> bool { rollback_record(w, t) || flag_record(w, t) }

/// The bytes of a rollback of `t` at version `t` ([T3b-5 step 3c] a rollback record, or the flagged overlapped record).
pub open spec fn rollback_bytes_ok(b: Seq<u8>, t: int) -> bool {
    write_of(b) is Some && rb_record(write_of(b).unwrap(), t)
}

/// [T3b-5 step 3c-i] The reader's overlapped write at `t` (`get_txn_commit_record`'s `None { overlapped_write }`):
/// another transaction's commit record at version `t`, unflagged, with the fence the reader computed.
pub open spec fn overlapped_ok(v: MvccView, kb: Seq<u8>, t: int, ow: crate::ports::tikv::storage::mvcc::reader::OverlappedWrite) -> bool {
    &&& has_version(v, kb, t) && write_matches(ow.write, write_at(v, kb, t).unwrap()) && !ow.write.has_overlapped_rollback
    &&& (ow.gc_fence.0 != 0 ==> fence_target(v, kb, t, ow.gc_fence.0 as int))
}

/// [T3b-5 step 3c-i] The overlapped write is another transaction's commit record, below `t` (`view_ok`: a commit
/// record sits above its start timestamp; it is no rollback record, `t` not being rolled back).
pub proof fn lemma_overlapped_below(v: MvccView, kb: Seq<u8>, t: int, ow: crate::ports::tikv::storage::mvcc::reader::OverlappedWrite)
    requires view_ok(v), is_encoded(kb), overlapped_ok(v, kb, t, ow), !rolls_back(v, kb, t),
    ensures ow.write.write_type != WriteType::Rollback, ow.write.start_ts.0 < t, short_len(ow.write.short_value) <= 255,
{
    let p = with_ts(kb, t);
    let w0 = write_at(v, kb, t).unwrap();
    assert(v.write.dom().contains(p));
    assert(user_of(p) == kb && ts_of(p) == Some(t));
    assert(w0.write_type != WriteType::Rollback);
    assert(w0.start_ts.0 < t);
    assert(ow.write.start_ts == w0.start_ts && ow.write.write_type == w0.write_type);
    assert(short_len(ow.write.short_value) == short_len(w0.short_value));
}

/// [T3b-5 step 3c] The record a rollback of `t` puts at `t`, against the view: at a free slot a rollback record; over
/// the overlapped write (another transaction's commit record at `t`, unflagged) that record flagged, with the
/// reader's fence (zero, or a data version of the key above `t`: `fence_target`).
pub open spec fn rb_put_ok(v: MvccView, kb: Seq<u8>, t: int, b: Seq<u8>) -> bool {
    &&& write_of(b) is Some
    &&& if has_version(v, kb, t) {
        let w0 = write_at(v, kb, t).unwrap();
        let w = write_of(b).unwrap();
        &&& w0.write_type != WriteType::Rollback && !w0.has_overlapped_rollback
        &&& w.gc_fence is Some && write_matches(w, Write { has_overlapped_rollback: true, gc_fence: w.gc_fence, ..w0 })
        &&& (w.gc_fence.unwrap().0 != 0 ==> fence_target(v, kb, t, w.gc_fence.unwrap().0 as int))
    } else { rollback_record(write_of(b).unwrap(), t) }
}

/// [T3b-5 step 3c-ii] Entry `m` rewrites the lock record of `kb` (the mark of a mismatching async lock).
pub open spec fn is_put_lock(m: Modify, kb: Seq<u8>) -> bool {
    m is Put && m->Put_0@ == CF_LOCK@ && m->Put_1.0@ == kb
}

/// [T3b-5 step 3c-ii] The mark a missing-lock batch wrote right after its collapse (if any): the rewritten lock's bytes,
/// when the entry there is a lock put (the outcomes pin the mark down: `mark_ok`).
pub open spec fn rb_mark(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, collapsed: Option<int>) -> Option<Seq<u8>> {
    let jc = old.len() as int + (if collapsed is Some { 1int } else { 0int });
    if jc + 1 < new.len() && is_put_lock(new[jc], kb) { Some(new[jc]->Put_2@) } else { None }
}

/// [T3b-5 step 3c-ii] The mark a fence batch wrote first (if any).
pub open spec fn fence_mark(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>) -> Option<Seq<u8>> {
    let n = old.len() as int;
    if n + 1 < new.len() && is_put_lock(new[n], kb) { Some(new[n]->Put_2@) } else { None }
}

/// [T3b-5 step 3c-ii] The mark's condition: another transaction's async lock at the key, its minimum at or below `t`
/// (TiKV: that lock's eventual commit at a version at or above `t` would bury a rollback record at `t`; the mark makes
/// the commit carry it as its flag).
pub open spec fn marks(v: MvccView, kb: Seq<u8>, t: int) -> bool {
    lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) != t && lock_at(v, kb).unwrap().use_async_commit
        && lock_at(v, kb).unwrap().min_commit_ts.0 as int <= t
}

/// [T3b-5 step 3c-ii] The mark is written exactly when wanted, and it is the key's lock with `t` marked.
pub open spec fn mark_ok(v: MvccView, kb: Seq<u8>, t: int, want: bool, mark: Option<Seq<u8>>) -> bool {
    if want {
        mark is Some && lock_of(mark.unwrap()) is Some
            && crate::ports::tikv::surface::views::marks_lock(lock_at(v, kb).unwrap(), lock_of(mark.unwrap()).unwrap(), t)
    } else { mark is None }
}

/// [T3b-5 step 3c-ii] The view with the mark applied (the lock record rewritten), if any.
pub open spec fn mark_view_opt(v: MvccView, kb: Seq<u8>, mark: Option<Seq<u8>>) -> MvccView {
    match mark { Some(b) => push_view(v, kb, b), None => v }
}

/// [T3b-5 step 3c-ii] The mark put's cost: the lock record rewritten with one more mark.
pub open spec fn mark_cost(kb: Seq<u8>, lock: Lock) -> int {
    cf_size(CF_LOCK) + kb.len() + crate::ports::tikv::surface::codec::mark_lock_bytes(lock)
}

/// [T3b-5 step 3c-ii] The mark's cost at a key, if the key is locked (nothing to mark otherwise).
pub open spec fn mark_cost_opt(kb: Seq<u8>, l: Option<Lock>) -> int {
    if l is Some { mark_cost(kb, l.unwrap()) } else { 0 }
}

pub proof fn lemma_mark_cost_nonneg(kb: Seq<u8>, l: Option<Lock>)
    ensures mark_cost_opt(kb, l) >= 0,
{
    if l is Some {
        crate::ports::tikv::surface::codec::lemma_sec_bytes_nonneg(l.unwrap().secondaries@);
        assert(cf_size(CF_LOCK) >= 0);
    }
}

/// [T3b-5 step 3c-ii] When `mark_rollback_on_mismatching_lock` writes: a protected rollback, the lock an async-commit
/// one whose minimum the rollback's timestamp reaches (its commit at a version at or above `start_ts` would bury the
/// record; the mark makes the commit carry it as the record's flag).
pub open spec fn mark_due(lock: Lock, start_ts: TimeStamp, is_protected: bool) -> bool {
    is_protected && lock.use_async_commit && lock.min_commit_ts.0 <= start_ts.0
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

/// [T3b-5 step 3c (C)] The lock at `kb` (the transaction's own) names the key as its primary, or the transaction is a
/// pipelined one (`generation > 0`, outside the gate): `rollback_lock` protects its record then (`key.is_encoded_from(
/// lock.primary) || lock.generation > 0`); elsewhere (a secondary) the record is unprotected and, over another
/// transaction's commit record at `t`, not written at all.
pub open spec fn own_protected(v: MvccView, kb: Seq<u8>) -> bool {
    let l = lock_at(v, kb).unwrap();
    kb == crate::ports::tikv::surface::codec::enc_key(l.primary@) || l.generation > 0
}

/// [T3b-5 step 3c (C)] The transaction's own lock at its primary is protected: the Couple says the lock names the key.
pub proof fn lemma_own_protected_of_couple(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, start_ts: TimeStamp)
    requires
        couple(cfg, i, v, s), is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, start_ts.0 as int),
        cu_own(v, kb, start_ts), kid(kb) == cfg.c[start_ts.0 as int].primary,
    ensures own_protected(v, kb),
{
    let k = kid(kb);
    assert(kof(k) == kb);
    assert(lock_at(v, kof(k)) is Some);
    assert(s.locks.dom().contains(k));
    assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
    assert(s.locks[k] == start_ts.0 as int);
}

/// [T3b-5 step 3c (C)] The rollback writes no record: another transaction's commit record sits at `t` (unflagged — `t`
/// is not rolled back) and the record would be unprotected (the transaction's own lock at a secondary; a missing lock
/// under the unprotected action). The lock goes (if any), an earlier plain rollback may collapse, and no record is
/// written: TiKV relies on the version at `t`, which stops a stale prewrite of `t` as a rollback record would.
pub open spec fn rb_norec(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_missing: bool) -> bool {
    let t = start_ts.0 as int;
    &&& has_version(v, kb, t) && !rolls_back(v, kb, t)
    &&& if cu_own(v, kb, start_ts) { !own_protected(v, kb) } else { collapse_missing }
}

/// [T3b-5 step 3c (C)] The batch of `rollback_lock` writing no record: the long value's deletion if the lock carried one,
/// the collapse of an earlier rollback (if any), the unlock.
pub open spec fn rollback_batch_norec(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, del_val: bool, collapsed: Option<int>) -> bool {
    let n = old.len() as int;
    let jc = n + (if del_val { 1int } else { 0int });
    let jl = jc + (if collapsed is Some { 1int } else { 0int });
    &&& new.len() == jl + 1 && new.take(n) == old
    &&& (del_val ==> is_del_version(new[n], CF_DEFAULT, kb, t))
    &&& (collapsed is Some ==> is_del_version(new[jc], CF_WRITE, kb, collapsed.unwrap()))
    &&& is_unlock(new[jl], kb)
}

/// [T3b-5 step 3c (C)] The missing-lock batch writing no record: the collapse of an earlier rollback alone (if any).
pub open spec fn rollback_put_norec(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, collapsed: Option<int>) -> bool {
    let n = old.len() as int;
    &&& new.len() == n + (if collapsed is Some { 1int } else { 0int }) && new.take(n) == old
    &&& (collapsed is Some ==> is_del_version(new[n], CF_WRITE, kb, collapsed.unwrap()))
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
    let jc = n + (if collapsed is Some { 1int } else { 0int });
    let j = jc + (if rb_mark(old, new, kb, collapsed) is Some { 1int } else { 0int }); // [T3b-5 step 3c-ii] the mark, if any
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
        && plain_rollback(v, kb, c) // [T3b-3] an unprotected record alone is collapsed
        && new.new_locks == old.new_locks
}

/// What `rollback_lock` reports of key `kb`, locked by `start_ts` (`coupling.md` §3): the lock released (a rollback's
/// release: commit timestamp zero); on a key already rolled back the unlock alone, else the rollback batch, its
/// collapse (if the caller asked for one) removing an earlier rollback of the key. [T4c] The released lock's
/// `pessimistic` flag is not stated (it feeds the lock manager's wake-ups alone, which the coupling does not read; a
/// pessimistic lock's rollback raises it): `pessimistic` is the caller's argument, unconstrained.
pub open spec fn rollback_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, pessimistic: bool, collapse: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>) -> bool
{
    let t = start_ts.0 as int;
    let lock = lock_at(v, kb).unwrap();
    &&& r is Some && r.unwrap().start_ts == start_ts && r.unwrap().commit_ts.0 == 0 && r.unwrap().key.0@ == kb
    &&& if rolls_back(v, kb, t) {
        unlock_batch(old.modifies@, new.modifies@, kb)
    } else if has_version(v, kb, t) && !own_protected(v, kb) {
        // [T3b-5 step 3c (C)] an unprotected rollback over another transaction's commit record at `t`: no record
        exists|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch_norec(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
            && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
            && (collapsed is Some ==> collapse && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
    } else {
        exists|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
            && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
            && (collapsed is Some ==> collapse && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
            && rb_put_ok(v, kb, t, rollback_batch_bytes(old.modifies@, new.modifies@, del_val)) // [T3b-5 step 3c]
            // [PL-2] a record at a free slot is protected iff the lock names the key as its primary (or is a pipelined one's)
            && (!has_version(v, kb, t) ==> (protected_write(write_of(rollback_batch_bytes(old.modifies@, new.modifies@, del_val)).unwrap()) <==> own_protected(v, kb)))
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
            &&& if has_version(v, kb, t) && action is Rollback {
                // [T3b-5 step 3c (C)] the unprotected action over another transaction's commit record at `t`: the collapse alone
                exists|collapsed: Option<int>| #[trigger] rollback_put_norec(old.modifies@, new.modifies@, kb, collapsed)
                    && (collapsed is Some ==> rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
            } else {
                &&& exists|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
                    && (collapsed is Some ==> action is Rollback && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
                    // [T3b-5 step 3c-ii] the mark: under the protected action, at a free slot, when another transaction's async lock
                    // has its minimum at or below `t`
                    && mark_ok(v, kb, t, action is ProtectedRollback && marks(v, kb, t) && !has_version(v, kb, t), rb_mark(old.modifies@, new.modifies@, kb, collapsed))
                &&& rb_put_ok(v, kb, t, new.modifies@.last()->Put_2@) // [T3b-5 step 3c]
                // [T3b-5 step 3c-ii] the record at a free slot is protected iff the action is
                &&& (!has_version(v, kb, t) ==> (protected_write(write_of(new.modifies@.last()->Put_2@).unwrap()) <==> action is ProtectedRollback))
            }
        },
        _ => false,
    }
}

/// The shape of a rollback command's outcome on `kb` (`coupling.md` §3): with the transaction's lock on the key,
/// `rollback_lock`'s outcome (the lock is not pessimistic under the gate; the collapse iff `collapse_own`); without
/// it, no lock released, and nothing written when the transaction's rollback is on the key already, else (no
/// record of the transaction) the rollback record, after a collapse iff `collapse_missing`.
pub open spec fn rollback_shape_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>) -> bool
{
    let t = start_ts.0 as int;
    if cu_own(v, kb, start_ts) {
        rollback_outcome(v, kb, start_ts, false, collapse_own, old, new, r)
    } else {
        &&& r is None
        &&& if rolls_back(v, kb, t) {
            new == old
        } else if has_version(v, kb, t) && collapse_missing {
            // [T3b-5 step 3c (C)] the unprotected action over another transaction's commit record at `t`: the collapse alone
            &&& no_record(v, kb, t)
            &&& exists|collapsed: Option<int>| #[trigger] rollback_put_norec(old.modifies@, new.modifies@, kb, collapsed)
                && (collapsed is Some ==> rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
        } else {
            &&& no_record(v, kb, t)
            &&& exists|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
                && (collapsed is Some ==> collapse_missing && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
                && mark_ok(v, kb, t, !collapse_missing && marks(v, kb, t) && !has_version(v, kb, t), rb_mark(old.modifies@, new.modifies@, kb, collapsed)) // [T3b-5 step 3c-ii]
            &&& rb_put_ok(v, kb, t, new.modifies@.last()->Put_2@) // [T3b-5 step 3c]
            &&& (!has_version(v, kb, t) ==> (protected_write(write_of(new.modifies@.last()->Put_2@).unwrap()) <==> !collapse_missing)) // [T3b-5 step 3c-ii]
        }
    }
}

/// What `cleanup` reports of key `kb` (`coupling.md` §3): the rollback shape, collapsing iff the rollback is not
/// protected (on both paths).
pub open spec fn cleanup_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>) -> bool
{
    rollback_shape_outcome(v, kb, start_ts, !protect, !protect, old, new, r)
}

// ---------------------------------------------------------------------------------------------------
// The bytes the actions charge the batch at most (the resource bound, `gate.md`)
// ---------------------------------------------------------------------------------------------------

/// A rollback record's bytes at most: the overhead and the one-byte marker; [T3b-5 step 3c-i] a flagged overlapped
/// record's, with its short value (at most 255 bytes, `view_ok`).
pub open spec fn rollback_record_cost() -> int { WRITE_BYTES_OVERHEAD + 255 } // [T3b-5 step 3c-i] or the flagged overlapped record, with its value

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

/// [T3b-5 step 3c-ii] The marks' clauses at the key after a record of `t` is written with the lock kept, unmarked: the old
/// marks name their records (at other versions, untouched); a protected `Rollback` at or above an async lock's minimum
/// is at another version, or at `t` the record is not such (the caller: no mark was owed).
pub proof fn lemma_lock_marks_record(v: MvccView, v_: MvccView, kb: Seq<u8>, t: int, b: Seq<u8>, record: bool, del_val: bool)
    requires
        view_ok(v), is_encoded(kb), v.lock.dom().contains(kb), record ==> !rolls_back(v, kb, t),
        v_ == abort_view(v, kb, t, b, record, false, del_val),
        record ==> write_of(b) is Some,
        record && lock_of(v.lock[kb]).unwrap().use_async_commit && lock_of(v.lock[kb]).unwrap().min_commit_ts.0 as int <= t
            && write_of(b).unwrap().write_type == WriteType::Rollback ==> !protected_write(write_of(b).unwrap()),
    ensures lock_marks_ok(v_, kb),
{
    let p = with_ts(kb, t);
    let l = lock_of(v.lock[kb]).unwrap();
    assert(lock_marks_ok(v, kb));
    assert(v_.lock[kb] == v.lock[kb]);
    assert forall|c2: int| c2 != t implies #[trigger] has_version(v_, kb, c2) == has_version(v, kb, c2) && write_at(v_, kb, c2) == write_at(v, kb, c2) by {
        axiom_with_ts(kb, c2); axiom_with_ts(kb, t);
        assert(ts_of(with_ts(kb, c2)) == Some(c2) && ts_of(with_ts(kb, t)) == Some(t));
        assert(with_ts(kb, c2) != p);
    }
    if !record { assert(v_.write == v.write); }
    assert forall|j: int| 0 <= j < l.rollback_ts@.len() implies
        rolls_back(v_, kb, (#[trigger] l.rollback_ts@[j]).0 as int) && !plain_rollback(v_, kb, l.rollback_ts@[j].0 as int) by {
        let c = l.rollback_ts@[j].0 as int;
        assert(rolls_back(v, kb, c) && !plain_rollback(v, kb, c));
        if record { assert(c != t); }
    }
    if l.use_async_commit {
        assert forall|c: int| #[trigger] has_version(v_, kb, c) && c >= l.min_commit_ts.0
            && write_at(v_, kb, c).unwrap().write_type == WriteType::Rollback && protected_write(write_at(v_, kb, c).unwrap())
            implies exists|j: int| 0 <= j < l.rollback_ts@.len() && (#[trigger] l.rollback_ts@[j]).0 as int == c by {
            if c == t && record {
                assert(write_at(v_, kb, t) == write_of(b));
                assert(false);
            } else {
                assert(has_version(v, kb, c) && write_at(v, kb, c) == write_at(v_, kb, c));
            }
        }
    }
}

/// [T3b-5 step 3c-ii] The marks' clauses at the key after the lock is rewritten with `t` marked and the protected record
/// of `t` is written: the old marks name their records (untouched), the new one the record at `t`; every protected
/// `Rollback` at or above the minimum is marked (at `t`: the new mark).
pub proof fn lemma_lock_marks_marked(v: MvccView, v_: MvccView, kb: Seq<u8>, t: int, b: Seq<u8>, mb: Seq<u8>, del_val: bool)
    requires
        view_ok(v), is_encoded(kb), v.lock.dom().contains(kb), !rolls_back(v, kb, t),
        lock_of(v.lock[kb]).unwrap().use_async_commit,
        lock_of(mb) is Some, crate::ports::tikv::surface::views::marks_lock(lock_of(v.lock[kb]).unwrap(), lock_of(mb).unwrap(), t),
        v_ == abort_view(push_view(v, kb, mb), kb, t, b, true, false, del_val),
        write_of(b) is Some, rolls_back(v_, kb, t), !plain_rollback(v_, kb, t), 0 < t <= u64::MAX,
    ensures lock_marks_ok(v_, kb),
{
    let p = with_ts(kb, t);
    let l0 = lock_of(v.lock[kb]).unwrap();
    let l1 = lock_of(mb).unwrap();
    assert(lock_marks_ok(v, kb));
    assert(v_.lock[kb] == mb && lock_of(v_.lock[kb]) == Some(l1));
    assert(l1.use_async_commit && l1.min_commit_ts == l0.min_commit_ts);
    assert forall|c2: int| c2 != t implies #[trigger] has_version(v_, kb, c2) == has_version(v, kb, c2) && write_at(v_, kb, c2) == write_at(v, kb, c2) by {
        axiom_with_ts(kb, c2); axiom_with_ts(kb, t);
        assert(ts_of(with_ts(kb, c2)) == Some(c2) && ts_of(with_ts(kb, t)) == Some(t));
        assert(with_ts(kb, c2) != p);
    }
    let n0 = l0.rollback_ts@.len() as int;
    assert(l1.rollback_ts@.len() == n0 + 1 && l1.rollback_ts@[n0].0 as int == t);
    assert forall|j: int| 0 <= j < l1.rollback_ts@.len() implies
        rolls_back(v_, kb, (#[trigger] l1.rollback_ts@[j]).0 as int) && !plain_rollback(v_, kb, l1.rollback_ts@[j].0 as int) by {
        if j < n0 {
            let c = l1.rollback_ts@[j].0 as int;
            assert(l1.rollback_ts@[j] == l0.rollback_ts@[j]);
            assert(rolls_back(v, kb, c) && !plain_rollback(v, kb, c));
            assert(c != t);
        }
    }
    assert forall|c: int| #[trigger] has_version(v_, kb, c) && c >= l1.min_commit_ts.0
        && write_at(v_, kb, c).unwrap().write_type == WriteType::Rollback && protected_write(write_at(v_, kb, c).unwrap())
        implies exists|j: int| 0 <= j < l1.rollback_ts@.len() && (#[trigger] l1.rollback_ts@[j]).0 as int == c by {
        if c == t {
            assert(l1.rollback_ts@[n0].0 as int == t);
        } else {
            assert(has_version(v, kb, c) && write_at(v, kb, c) == write_at(v_, kb, c));
            let j = choose|j: int| 0 <= j < l0.rollback_ts@.len() && (#[trigger] l0.rollback_ts@[j]).0 as int == c;
            assert(l1.rollback_ts@[j] == l0.rollback_ts@[j]);
        }
    }
}

/// The action a rollback of `t` on `k` is: `AbortPrimary{t}` on `t`'s primary, `ResolveAbort{t, k}` elsewhere — [C-2] and
/// on the primary too when the evidence is the decision against `t` (the store's abort authority: `t` is aborted
/// already, the record re-written, the lock — async or not — released without a fence).
pub open spec fn abort_action(cfg: TCfg, k: int, t: int, ev: Ev) -> Action {
    if k == cfg.c[t].primary && !ev.decided_against { Action::AbortPrimary { txn: t } } else { Action::ResolveAbort { txn: t, key: k } }
}

pub open spec fn abort_label(cfg: TCfg, k: int, t: int, ev: Ev) -> TLabel {
    TLabel { action: abort_action(cfg, k, t, ev), ev }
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
#[verifier::rlimit(200)] // [T3b-5 step 3c] the flag case
pub proof fn lemma_abort_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, t: int, ev: Ev, b: Seq<u8>,
    record: bool, unlock: bool, del_val: bool, mark: Option<Seq<u8>>)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, t), cfg.c[t].keys.contains(kid(kb)),
        0 < t <= u64::MAX,
        unlock == (lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t),
        record == !rolls_back(v, kb, t),
        record ==> rb_put_ok(v, kb, t, b), // [T3b-5 step 3c] a rollback record at a free slot, or the overlapped write flagged
        forall|c: int| !(#[trigger] installs(v, kb, t, c)),
        kid(kb) == cfg.c[t].primary ==> ev.begun && ev.above_sp, // [GC] above the safe point (`abort_ev`)
        kid(kb) != cfg.c[t].primary ==> ev.decided_against,
        // [T3b-5 step 3c-ii] the mark of a mismatching async lock: written exactly with a record at a free slot when the
        // lock's minimum is at or below `t`; it is that lock with `t` marked; without it, a `Rollback` record under such a
        // lock is unprotected (the resolver's), so no mark is owed (`view_ok`'s M2')
        mark is Some ==> record && !unlock && marks(v, kb, t) && !has_version(v, kb, t) && lock_of(mark.unwrap()) is Some
            && crate::ports::tikv::surface::views::marks_lock(lock_at(v, kb).unwrap(), lock_of(mark.unwrap()).unwrap(), t)
            && protected_write(write_of(b).unwrap()),
        mark is None && record && !unlock && marks(v, kb, t) && write_of(b).unwrap().write_type == WriteType::Rollback ==> !protected_write(write_of(b).unwrap()),
        // [T3b-4 step 2b-3] the transaction's own async lock at its primary is rolled back under the fence (the resolver) or
        // after the fallback (the client)
        kid(kb) == cfg.c[t].primary && async_own(v, kb, t) ==> ev.fenced || ev.not_all_mins || ev.decided_against, // [C-2] or the authority
        kid(kb) == cfg.c[t].primary && async_own(v, kb, t) ==> !s.decided.dom().contains(t), // (a fenced or authorized transaction is not decided; the chains derive it)
        kid(kb) == cfg.c[t].primary && ev.decided_against ==> s.abort_auth.contains(t), // [C-2] the claim is the store's own field
        // [PL-2] an unprotected rollback record written on the primary of a transaction not aborted before is the client's
        // give-up (`rb_gives_up`: the missing lock's unprotected path)
        kid(kb) == cfg.c[t].primary && record && write_of(b).unwrap().write_type == WriteType::Rollback
            && !protected_write(write_of(b).unwrap()) && !s.aborted.contains(t) ==> ev.gave_up && !ev.decided_against,
        // [PL-2] over the transaction's own lock on its primary the record is protected (the lock names its primary)
        kid(kb) == cfg.c[t].primary && unlock && record ==> !(write_of(b).unwrap().write_type == WriteType::Rollback && !protected_write(write_of(b).unwrap())),
    ensures
        local_cert(cfg, i, s, local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t, ev)), abort_label(cfg, kid(kb), t, ev)),
        couple(cfg, i, abort_view(mark_view_opt(v, kb, mark), kb, t, b, record, unlock, del_val), local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t, ev))),
        store_facts(cfg, i, local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t, ev))),
        view_ok(abort_view(mark_view_opt(v, kb, mark), kb, t, b, record, unlock, del_val)),
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t, ev)).rollback == s.rollback.insert((t, kid(kb))),
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t, ev)).installed == s.installed,
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t, ev)).commits == s.commits,
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t, ev)).commit_auth == s.commit_auth,
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t, ev)).pushed == s.pushed,
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t, ev)).abort_auth == s.abort_auth,
        local_apply(cfg, s, ev, abort_action(cfg, kid(kb), t, ev)).locks == (if unlock { s.locks.remove(kid(kb)) } else { s.locks }),
{
    let k = kid(kb);
    let a = abort_action(cfg, k, t, ev);
    let s_ = local_apply(cfg, s, ev, a);
    let vm = mark_view_opt(v, kb, mark); // [T3b-5 step 3c-ii] the view with the mark, which the Couple does not see
    let v_ = abort_view(vm, kb, t, b, record, unlock, del_val);
    let p = with_ts(kb, t);
    let prim = k == cfg.c[t].primary;
    assert(kof(k) == kb);
    if mark is Some {
        assert(v.lock.dom().contains(kb) && lock_of(v.lock[kb]) is Some);
        crate::ports::tikv::surface::couple::lemma_couple_marked(cfg, i, v, s, kb, mark.unwrap(), t);
        assert(vm == (MvccView { lock: v.lock.insert(kb, mark.unwrap()), ..v }));
        assert(couple(cfg, i, vm, s));
    }
    // the lock's fields the Couple and the view read, at the marked record as at the old one
    let l0 = if lock_at(v, kb) is Some { lock_at(v, kb).unwrap() } else { arbitrary() };
    let lm = if mark is Some { lock_of(mark.unwrap()).unwrap() } else { l0 };
    assert(mark is Some ==> lock_at(vm, kb) == Some(lm) && lock_txn(lm) == lock_txn(l0) && lock_floor(lm) == lock_floor(l0)
        && lm.use_async_commit == l0.use_async_commit && is_data_lock(lm) == is_data_lock(l0) && lm.lock_type == l0.lock_type
        && lm.min_commit_ts == l0.min_commit_ts && lm.ts == l0.ts && lm.short_value == l0.short_value && lm.secondaries@ == l0.secondaries@
        && lm.ttl == l0.ttl && lm.for_update_ts == l0.for_update_ts && lm.use_one_pc == l0.use_one_pc && lm.last_change == l0.last_change
        && lm.generation == l0.generation && lm.primary@ == l0.primary@);
    assert(mark is None ==> vm == v);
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
    // [T3b-3] a rollback record is the store's rollback or its fence; either is a record
    assert(s.rollback.contains((t, k)) ==> rolls_back(v, kb, t));
    assert(s.fence.contains((t, k)) ==> rolls_back(v, kb, t));
    assert(rolls_back(v, kb, t) ==> s.rollback.contains((t, k)) || s.fence.contains((t, k)));
    // --- the guard
    if prim {
        assert(primary_home(cfg, t) == i);
        // [T3b-4 step 2b-3] not decided: a decided transaction's primary is installed (not here) or async-locked by it, which the
        // premise covers; not committed then (the Couple: committed iff installed at the primary or decided)
        if s.decided.dom().contains(t) {
            assert(s.locks.dom().contains(k) && s.locks[k] == t && s.mins.dom().contains(k));
            assert(lock_at(v, kof(k)) is Some && lock_at(v, kof(k)).unwrap().use_async_commit);
            assert(async_own(v, kb, t));
            assert(false);
        }
        assert(!s.commits.dom().contains(t));
        if ev.decided_against {
            // [C-2] the authority: `t` is aborted at its own store (`store_facts`); the rollback is a `ResolveAbort` at the primary
            assert(s.aborted.contains(t));
            assert(a == Action::ResolveAbort { txn: t, key: k });
            assert(local_guard(cfg, i, s, ev, a));
        } else {
            // [T3b-4 step 2b-3] an async-locked primary of the transaction: the evidence (fenced, or fallen back) admits its rollback
            if s.mins.dom().contains(k) && s.locks.dom().contains(k) && s.locks[k] == t {
                assert(lock_at(v, kb) is Some && lock_at(v, kof(k)).unwrap().use_async_commit);
                assert(lock_txn(lock_at(v, kb).unwrap()) == t);
                assert(async_own(v, kb, t));
                assert(ev.fenced || ev.not_all_mins);
            }
            assert(ev.above_sp); // [GC] the evidence at the primary
            assert(local_guard(cfg, i, s, ev, a));
        }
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
    if prim && ev.decided_against { assert(s_.aborted == s.aborted); assert(s.aborted.insert(t) =~= s.aborted); } // [C-2] already aborted: the same set
    if prim { assert(s_.aborted == s.aborted.insert(t)); } else { assert(s_.aborted == s.aborted); }
    // --- the view after: the lock, the record, the other positions
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    if unlock { assert(lock_at(v_, kb) is None); } else { assert(lock_at(v_, kb) == lock_at(vm, kb)); assert(mark is None ==> lock_at(v_, kb) == lock_at(v, kb)); }
    assert forall|k2: int, c2: int| #[trigger] with_ts(kof(k2), c2) != p implies
        has_version(v_, kof(k2), c2) == has_version(v, kof(k2), c2) && write_at(v_, kof(k2), c2) == write_at(v, kof(k2), c2) by {}
    assert(rolls_back(v_, kb, t)) by {
        if record {
            assert(v_.write.dom().contains(p));
            assert(write_at(v_, kb, t) == write_of(b));
        }
    }
    // [T3b-5 step 3c] over the overlapped write the flagged record installs what the old one did (the same transaction,
    // the same kind); at a free slot the rollback record installs nothing
    assert forall|t2: int, c2: int| installs(v_, kb, t2, c2) == installs(v, kb, t2, c2) by {
        if with_ts(kb, c2) == p {
            assert(c2 == t);
            if record {
                assert(write_at(v_, kb, t) == write_of(b));
                if has_version(v, kb, t) {
                    let w0 = write_at(v, kb, t).unwrap();
                    assert(write_of(b).unwrap().start_ts == w0.start_ts && write_of(b).unwrap().write_type == w0.write_type);
                } else {
                    assert(!installs(v_, kb, t2, t));
                    assert(!installs(v, kb, t2, t));
                }
            }
        }
    }
    assert forall|k2: int, t2: int, c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {
        if k2 == k { assert(kof(k2) == kb); } else { assert(with_ts(kof(k2), c2) != p); }
    }

    // ---- the Couple, clause by clause ----
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {
        if k2 == k {
            if unlock { assert(!s_.locks.dom().contains(k)); } else { assert((lock_at(vm, kb) is Some) == (lock_at(v, kb) is Some)); }
        }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) implies
        s_.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s_.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by { // [T4b]
        assert(s.locks.dom().contains(k2));
        if k2 == k { assert(!unlock); assert(lock_at(v_, kb) == lock_at(vm, kb)); }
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
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {
        if t2 == t && k2 == k {
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {
        if t2 == t && k2 == k {
            // [T3b-3] a fence at the key is a record of `t` already: nothing is written over it
            if s_.fence.contains((t, k)) {
                assert(mine(cfg, i, k));
                assert(s.fence.contains((t, k)));
                assert(rolls_back(v, kof(k), t));
                assert(rolls_back(v, kb, t));
                assert(!record);
                assert(write_at(v_, kb, t) == write_at(v, kb, t));
            }
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
            assert(write_at(v_, kof(k2), t2) == write_at(v, kof(k2), t2));
        }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s_.rollback.contains((t2, k2)) || s_.fence.contains((t2, k2)) by {
        if t2 == t && k2 == k {
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i implies
        (#[trigger] s_.commits.dom().contains(t2) <==> s_.installed.dom().contains((t2, cfg.c[t2].primary)) || s_.decided.dom().contains(t2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.commits.dom().contains(t2) && s_.installed.dom().contains((t2, cfg.c[t2].primary)) implies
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
        && s_.locks[cfg.c[t2].primary] == t2 && s_.aborted.contains(t2) implies s_.gave_up.contains(t2) by {
        assert(s.locks.dom().contains(cfg.c[t2].primary) && s.locks[cfg.c[t2].primary] == t2);
        if t2 == t && prim { assert(unlock); assert(!s_.locks.dom().contains(k)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies // [T4b] a prewrite record's kind
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s_.locks[k2]].data_keys.contains(k2)) by {
        assert(s.locks.dom().contains(k2));
        if k2 == k { assert(!unlock); }
    }
    // [PL-2] the record clauses: `gave_up` and `aborted` grow, a written record is `t`'s at `kb`; an unprotected one on `t`'s
    // primary is the client's give-up (the premise), or `t` was aborted before with its record gone (`giveup_gone`)
    assert(s.gave_up.subset_of(s_.gave_up) && s.aborted.subset_of(s_.aborted));
    assert(prim && !ev.decided_against ==> s_.aborted.contains(t));
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] plain_rollback(v_, kof(cfg.c[t2].primary), t2)
        implies s_.gave_up.contains(t2) by {
        let p2 = kof(cfg.c[t2].primary);
        if record && with_ts(p2, t2) == p {
            assert(p2 == kb && t2 == t);
            assert(cfg.c[t].primary == k);
            assert(write_at(v_, kb, t) == write_of(b));
            if s.aborted.contains(t) {
                assert(!rolls_back(v, kb, t));
                assert(crate::ports::tikv::surface::couple::giveup_gone(cfg, i, v, s));
            } else {
                assert(ev.gave_up && !ev.decided_against);
            }
        } else {
            assert(write_at(v_, p2, t2) == write_at(vm, p2, t2));
            assert(plain_rollback(v, p2, t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2)
        && !rolls_back(v_, kof(cfg.c[t2].primary), t2) implies s_.gave_up.contains(t2) by {
        let p2 = kof(cfg.c[t2].primary);
        if t2 == t && prim {
            // the record is there: written, or it stood
            if record { assert(write_at(v_, kb, t) == write_of(b)); assert(rolls_back(v_, kb, t)); }
            else { assert(rolls_back(v, kb, t)); assert(has_version(v_, kb, t) && write_at(v_, kb, t) == write_at(v, kb, t)); }
        } else {
            assert(s.aborted.contains(t2));
            if rolls_back(v, p2, t2) {
                assert(with_ts(p2, t2) != p || (record && rolls_back(v_, p2, t2)));
                assert(rolls_back(v_, p2, t2));
            }
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        assert(installs(v, kof(k2), t2, c2));
        // [T3b-5] the position is not the new record's (a rollback record is no `installs`), or the column is as it was
        if with_ts(kof(k2), c2) == p {
            assert(user_of(with_ts(kof(k2), c2)) == kof(k2));
            assert(ts_of(with_ts(kof(k2), c2)) == Some(c2));
            if record {
                assert(write_at(v_, kb, t) == write_of(b));
                // [T3b-5 step 3c] over the overlapped write the kind is the old record's
                assert(has_version(v, kb, t));
                assert(is_data_write(write_at(v_, kb, t).unwrap()) == is_data_write(write_at(v, kb, t).unwrap()));
                assert(installs(v, kof(k2), t2, c2));
            } else { assert(v_.write == v.write); }
        } else {
            assert(write_at(v_, kof(k2), c2) == write_at(v, kof(k2), c2));
        }
    }

    // ---- the store's facts survive ----
    assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies
        tx_known(cfg, s_.locks[k2])
        && !s_.installed.dom().contains((s_.locks[k2], k2))
        && (k2 == cfg.c[s_.locks[k2]].primary ==> !s_.rollback.contains((s_.locks[k2], k2))) by {
        assert(s.locks.dom().contains(k2) && s_.locks[k2] == s.locks[k2]);
        if k2 == k { assert(!unlock); assert(s.locks[k] != t); }
    }
    // [T3b-4 step 2] a decided transaction keeps its primary's lock and minimum, or its record there
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {
        assert(s_.decided == s.decided);
        if !s.installed.dom().contains((t2, cfg.c[t2].primary)) {
            assert(s.locks.dom().contains(cfg.c[t2].primary) && s.locks[cfg.c[t2].primary] == t2 && s.mins.dom().contains(cfg.c[t2].primary));
            if cfg.c[t2].primary == k {
                // [T3b-5 step 3c-ii] the key's lock is `t2`'s async one with a minimum: another transaction's (kept, marked
                // or not), or the transaction's own at its primary (which a decided transaction's is not: the guard)
                assert(mine(cfg, i, k));
                if unlock { assert(s.locks[k] == t); assert(t2 == t); assert(prim); assert(false); }
                else { assert(s_.locks == s.locks && s_.mins == s.mins); }
            }
        }
    }

    // ---- the view stays well formed ----
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies v.lock.dom().contains(q) && (q != kb ==> v_.lock[q] == v.lock[q]) by {}
    // [T3b-5 step 3c-ii] at `kb` the lock is as it was, or rewritten with one more mark (the same lock otherwise)
    if !unlock && v_.lock.dom().contains(kb) {
        assert(v_.lock[kb] == vm.lock[kb]);
        if mark is Some { assert(v_.lock[kb] == mark.unwrap() && lock_of(v_.lock[kb]) == Some(lm)); } else { assert(v_.lock[kb] == v.lock[kb]); }
    }
    // [T3b-5] the locks keep their marks' clauses: at `kb` the old marks name their records (untouched) and the new mark,
    // if any, the protected record at `t`; elsewhere the records are untouched
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies lock_marks_ok(v_, q) by {
        if q == kb {
            assert(!unlock);
            assert(lock_txn(lock_at(v, kb).unwrap()) != t);
            if mark is Some {
                assert(write_at(v_, kb, t) == write_of(b));
                assert(write_of(b).unwrap().write_type == WriteType::Rollback && protected_write(write_of(b).unwrap()));
                assert(rolls_back(v_, kb, t) && !plain_rollback(v_, kb, t));
                lemma_lock_marks_marked(v, v_, kb, t, b, mark.unwrap(), del_val);
            } else {
                if record && marks(v, kb, t) && write_of(b).unwrap().write_type == WriteType::Rollback { assert(!protected_write(write_of(b).unwrap())); }
                lemma_lock_marks_record(v, v_, kb, t, b, record, del_val);
            }
        } else {
            assert forall|c2: int| #[trigger] has_version(v_, q, c2) == has_version(v, q, c2) by {
                if with_ts(q, c2) == p { assert(user_of(with_ts(q, c2)) == q); assert(user_of(p) == kb); }
            }
            assert forall|c2: int| #[trigger] write_at(v_, q, c2) == write_at(v, q, c2) by {
                if with_ts(q, c2) == p { assert(user_of(with_ts(q, c2)) == q); assert(user_of(p) == kb); }
            }
            assert(key_same(v, v_, q));
            lemma_lock_marks_of_key_same(v, v_, q);
        }
    }
    assert forall|q: Seq<u8>| #[trigger] v_.write.dom().contains(q) implies ts_of(q) is Some && is_encoded(user_of(q))
        && q == with_ts(user_of(q), ts_of(q).unwrap()) && 0 < ts_of(q).unwrap() <= u64::MAX && {
        let w2 = write_of(v_.write[q]);
        &&& w2 is Some
        &&& (w2.unwrap().gc_fence is Some ==> w2.unwrap().has_overlapped_rollback)
        &&& (w2.unwrap().has_overlapped_rollback ==> w2.unwrap().write_type != WriteType::Rollback)
        &&& (w2.unwrap().gc_fence is Some && w2.unwrap().gc_fence.unwrap().0 != 0 ==>
            fence_target(v_, user_of(q), ts_of(q).unwrap(), w2.unwrap().gc_fence.unwrap().0 as int))
        &&& w2.unwrap().last_change == LastChange::Unknown
        &&& short_len(w2.unwrap().short_value) <= 255 // [T3b-5 step 3c-i]
        &&& (w2.unwrap().write_type == WriteType::Rollback ==> w2.unwrap().start_ts.0 == ts_of(q).unwrap())
        &&& (w2.unwrap().write_type != WriteType::Rollback ==> w2.unwrap().start_ts.0 < ts_of(q).unwrap())
        &&& w2.unwrap().start_ts.0 > 0
    } by {
        if record && q == p {
            assert(v_.write[p] == b);
            // [T3b-5 step 3c-i] the value: a rollback record's marker, or the overlapped record's (bounded by `view_ok`)
            if has_version(v, kb, t) { assert(short_len(write_of(b).unwrap().short_value) == short_len(write_at(v, kb, t).unwrap().short_value)); }
            else { assert(short_len(write_of(b).unwrap().short_value) <= 1); }
            // [T3b-5 step 3c] the flagged record: its fence names a data version above `t`, untouched by the put
            if has_version(v, kb, t) {
                let w3 = write_of(b).unwrap();
                let w0 = write_at(v, kb, t).unwrap();
                assert(w3.start_ts == w0.start_ts && w3.write_type == w0.write_type && w3.last_change == w0.last_change);
                assert(w3.write_type != WriteType::Rollback && w3.has_overlapped_rollback);
                if w3.gc_fence.unwrap().0 != 0 {
                    let c2 = w3.gc_fence.unwrap().0 as int;
                    assert(fence_target(v, kb, t, c2));
                    assert(with_ts(kb, c2) != p);
                    assert(has_version(v_, kb, c2) && write_at(v_, kb, c2) == write_at(v, kb, c2));
                }
            }
        } else {
            assert(v.write.dom().contains(q) && v_.write[q] == v.write[q]);
            // [T3b-5] a GC fence's target stands: the new record's position was free, or the column is as it was
            let w3 = write_of(v.write[q]).unwrap();
            if w3.gc_fence is Some && w3.gc_fence.unwrap().0 != 0 {
                let c2 = w3.gc_fence.unwrap().0 as int;
                assert(fence_target(v, user_of(q), ts_of(q).unwrap(), c2));
                // [T3b-5 step 3c] the target stands: not the new record's position (free before), or that position's
                // record flagged (the same data kind), or the column as it was
                if record {
                    if with_ts(user_of(q), c2) == p {
                        assert(user_of(q) == kb && c2 == t);
                        assert(has_version(v, kb, t));
                        assert(write_at(v_, kb, t) == write_of(b));
                        assert(write_of(b).unwrap().write_type == write_at(v, kb, t).unwrap().write_type);
                    }
                } else { assert(v_.write == v.write); }
            }
        }
    }
    // [PL-2] the pushed transactions: only `t`'s own lock leaves the key, over a protected record on its primary
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] rolls_back(v, kb2, t2) && !plain_rollback(v, kb2, t2) implies rolls_back(v_, kb2, t2) && !plain_rollback(v_, kb2, t2) by {
        if record && with_ts(kb2, t2) == p { assert(kb2 == kb && t2 == t); }
        else { assert(write_at(v_, kb2, t2) == write_at(v, kb2, t2)); }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s.pushed.dom().contains(t2)
        && s.locks.dom().contains(cfg.c[t2].primary) && s.locks[cfg.c[t2].primary] == t2 && !s.pess.dom().contains(cfg.c[t2].primary) implies
        (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && !s_.pess.dom().contains(cfg.c[t2].primary))
        || s_.commits.dom().contains(t2)
        || (rolls_back(v_, kof(cfg.c[t2].primary), t2) && !plain_rollback(v_, kof(cfg.c[t2].primary), t2)) by {
        if cfg.c[t2].primary == k && unlock {
            assert(t2 == t && prim);
            if record { assert(write_at(v_, kb, t) == write_of(b)); }
            else { assert(rolls_back(v, kb, t)); }
        }
    }
    crate::ports::tikv::surface::couple::lemma_push_keep(cfg, i, v, s, v_, s_);
}

/// [T3b-5 step 3c (C)] The certificate of a rollback that writes no record: the transaction's own lock at a secondary
/// over another transaction's commit record at `t` (unflagged) — the lock goes, the long value too if the lock carried
/// one, and no record is written (TiKV: the version at `t` stops a stale prewrite of `t` as a rollback record would).
/// Two segments: `ResolveAbort{t, k}` (the rollback's entry), then `Collapse{t, k}` (the entry gone: the key holds no
/// rollback record of `t`); the Couple holds at the end of the pair alone.
pub proof fn lemma_abort_norec_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, t: int, ev: Ev, b: Seq<u8>, del_val: bool)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, t), cfg.c[t].keys.contains(kid(kb)), kid(kb) != cfg.c[t].primary,
        0 < t <= u64::MAX,
        lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t,
        has_version(v, kb, t), !rolls_back(v, kb, t),
        forall|c: int| !(#[trigger] installs(v, kb, t, c)),
        ev.decided_against,
    ensures ({
        let k = kid(kb);
        let s1 = local_apply(cfg, s, ev, Action::ResolveAbort { txn: t, key: k });
        let s2 = local_apply(cfg, s1, no_ev(), Action::Collapse { txn: t, key: k });
        let v_ = abort_view(v, kb, t, b, false, true, del_val);
        &&& local_cert(cfg, i, s, s1, abort_label(cfg, k, t, ev))
        &&& local_cert(cfg, i, s1, s2, collapse_label(k, t))
        &&& couple(cfg, i, v_, s2)
        &&& store_facts(cfg, i, s2)
        &&& view_ok(v_)
        &&& s2.locks == s.locks.remove(k) && s2.lock_min == s.lock_min.remove(k) && s2.mins == s.mins.remove(k)
        &&& s2.rollback == s.rollback && s2.installed == s.installed && s2.commits == s.commits && s2.commit_auth == s.commit_auth
        &&& s2.pushed == s.pushed && s2.abort_auth == s.abort_auth && s2.fence == s.fence && s2.decided == s.decided
        &&& s2.aborted == s.aborted && s2.reads == s.reads
    }),
{
    let k = kid(kb);
    let a1 = Action::ResolveAbort { txn: t, key: k };
    let s1 = local_apply(cfg, s, ev, a1);
    let a2 = Action::Collapse { txn: t, key: k };
    let s2 = local_apply(cfg, s1, no_ev(), a2);
    let v_ = abort_view(v, kb, t, b, false, true, del_val);
    let p = with_ts(kb, t);
    assert(kof(k) == kb);
    assert(abort_action(cfg, k, t, ev) == a1);
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    // --- the facts read, in the projection's terms
    assert(mine(cfg, i, k));
    assert(s.locks.dom().contains(k) <==> lock_at(v, kb) is Some);
    assert(s.locks.dom().contains(k));
    assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
    assert(s.locks[k] == t);
    assert(!s.installed.dom().contains((t, k))) by {
        if s.installed.dom().contains((t, k)) { let c = choose|c: int| #[trigger] installs(v, kof(k), t, c); }
    }
    assert(!s.rollback.contains((t, k))) by { if s.rollback.contains((t, k)) { assert(rolls_back(v, kof(k), t)); } }
    assert(!s.fence.contains((t, k))) by { if s.fence.contains((t, k)) { assert(rolls_back(v, kof(k), t)); } }
    // --- the two segments: the rollback's entry made, then collapsed
    assert(local_guard(cfg, i, s, ev, a1));
    assert(s1.locks == s.locks.remove(k));
    assert(s1.lock_min == s.lock_min.remove(k));
    assert(s1.mins == s.mins.remove(k));
    assert(s1.rollback == s.rollback.insert((t, k)));
    assert(s1.installed == s.installed && s1.commits == s.commits && s1.commit_auth == s.commit_auth && s1.pushed == s.pushed
        && s1.abort_auth == s.abort_auth && s1.fence == s.fence && s1.decided == s.decided && s1.aborted == s.aborted && s1.reads == s.reads);
    assert(s1.rollback.contains((t, k)));
    assert(local_guard(cfg, i, s1, no_ev(), a2));
    assert(s2 == (Proj { rollback: s1.rollback.remove((t, k)), ..s1 }));
    assert(s2.rollback =~= s.rollback);
    // --- the view after: the lock gone, the records as they were
    assert(v_.write == v.write);
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    assert(lock_at(v_, kb) is None);
    assert forall|k2: int, c2: int| #[trigger] has_version(v_, kof(k2), c2) == has_version(v, kof(k2), c2)
        && write_at(v_, kof(k2), c2) == write_at(v, kof(k2), c2) by {}
    assert forall|k2: int, t2: int, c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {}
    assert forall|k2: int, t2: int| #[trigger] rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2)
        && plain_rollback(v_, kof(k2), t2) == plain_rollback(v, kof(k2), t2) by {}
    // ---- the Couple, clause by clause ----
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s2.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {
        if k2 == k { assert(!s2.locks.dom().contains(k)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s2.locks.dom().contains(k2) implies
        s2.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s2.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s2.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by { // [T4b]
        assert(k2 != k && s.locks.dom().contains(k2));
    }
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s2.mins.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && crate::ports::tikv::surface::couple::has_min(cfg, k2, lock_at(v_, kof(k2)).unwrap()))) by { // [1PC-3]
        if k2 == k { assert(!s2.mins.dom().contains(k)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s2.mins.dom().contains(k2) implies s2.mins[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap()) by {
        assert(k2 != k && s.mins.dom().contains(k2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s2.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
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
        s2.installed.dom().contains((t2, k2)) && s2.installed[(t2, k2)] == c2 by {
        assert(installs(v, kof(k2), t2, c2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s2.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {
        if s2.rollback.contains((t2, k2)) { assert(s.rollback.contains((t2, k2))); assert(rolls_back(v, kof(k2), t2)); }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s2.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {
        if s2.fence.contains((t2, k2)) { assert(rolls_back(v, kof(k2), t2) && !plain_rollback(v, kof(k2), t2)); }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s2.rollback.contains((t2, k2)) || s2.fence.contains((t2, k2)) by {
        assert(rolls_back(v, kof(k2), t2));
        assert(s.rollback.contains((t2, k2)) || s.fence.contains((t2, k2)));
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i implies
        (#[trigger] s2.commits.dom().contains(t2) <==> s2.installed.dom().contains((t2, cfg.c[t2].primary)) || s2.decided.dom().contains(t2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s2.commits.dom().contains(t2) && s2.installed.dom().contains((t2, cfg.c[t2].primary)) implies
        s2.commits[t2] == s2.installed[(t2, cfg.c[t2].primary)] by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s2.aborted.contains(t2) by {
        assert(rolls_back(v, kof(cfg.c[t2].primary), t2));
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s2.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        assert(s.aborted.contains(t2));
        if !rolls_back(v, p2, t2) {
            let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
            assert(has_version(v_, p2, c));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s2.locks.dom().contains(cfg.c[t2].primary)
        && s2.locks[cfg.c[t2].primary] == t2 && s2.aborted.contains(t2) implies s2.gave_up.contains(t2) by {
        assert(s.locks.dom().contains(cfg.c[t2].primary) && s.locks[cfg.c[t2].primary] == t2);
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s2.locks.dom().contains(k2) && tx_known(cfg, s2.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies // [T4b] a prewrite record's kind
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s2.locks[k2]].data_keys.contains(k2)) by {
        assert(k2 != k && s.locks.dom().contains(k2) && s2.locks[k2] == s.locks[k2]);
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        assert(installs(v, kof(k2), t2, c2));
        assert(write_at(v_, kof(k2), c2) == write_at(v, kof(k2), c2));
    }
    // ---- the store's facts survive ----
    assert forall|k2: int| #[trigger] s2.locks.dom().contains(k2) implies
        tx_known(cfg, s2.locks[k2])
        && !s2.installed.dom().contains((s2.locks[k2], k2))
        && (k2 == cfg.c[s2.locks[k2]].primary ==> !s2.rollback.contains((s2.locks[k2], k2))) by {
        assert(s.locks.dom().contains(k2) && s2.locks[k2] == s.locks[k2]);
    }
    assert forall|q: (int, int)| #[trigger] s2.fence.contains(q) implies
        tx_known(cfg, q.0) && cfg.c[q.0].keys.contains(q.1) && q.1 != cfg.c[q.0].primary by {}
    // [T3b-4 step 2] a decided transaction keeps its primary's lock and minimum, or its record there: the released lock is a
    // secondary's (its transaction's primary is elsewhere)
    assert forall|t2: int| #[trigger] s2.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s2.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s2.locks.dom().contains(cfg.c[t2].primary) && s2.locks[cfg.c[t2].primary] == t2 && s2.mins.dom().contains(cfg.c[t2].primary))) by {
        assert(s.decided.dom().contains(t2));
        if !s.installed.dom().contains((t2, cfg.c[t2].primary)) {
            assert(s.locks.dom().contains(cfg.c[t2].primary) && s.locks[cfg.c[t2].primary] == t2 && s.mins.dom().contains(cfg.c[t2].primary));
            if cfg.c[t2].primary == k { assert(t2 == t); assert(false); }
        }
    }
    assert forall|k2: int| #[trigger] s2.mins.dom().contains(k2) implies s2.locks.dom().contains(k2) by {
        assert(k2 != k && s.mins.dom().contains(k2));
    }
    // ---- the view stays well formed: the lock gone, the records as they were ----
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies q != kb && v.lock.dom().contains(q) && v_.lock[q] == v.lock[q] by {}
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies lock_marks_ok(v_, q) by {
        assert forall|c2: int| #[trigger] has_version(v_, q, c2) == has_version(v, q, c2) by {}
        assert forall|c2: int| #[trigger] write_at(v_, q, c2) == write_at(v, q, c2) by {}
        assert(lock_at(v_, q) == lock_at(v, q));
        assert(key_same(v, v_, q));
        lemma_lock_marks_of_key_same(v, v_, q);
    }
    assert forall|q: Seq<u8>| #[trigger] v_.write.dom().contains(q) implies ts_of(q) is Some && is_encoded(user_of(q))
        && q == with_ts(user_of(q), ts_of(q).unwrap()) && 0 < ts_of(q).unwrap() <= u64::MAX && {
        let w2 = write_of(v_.write[q]);
        &&& w2 is Some
        &&& (w2.unwrap().gc_fence is Some ==> w2.unwrap().has_overlapped_rollback)
        &&& (w2.unwrap().has_overlapped_rollback ==> w2.unwrap().write_type != WriteType::Rollback)
        &&& (w2.unwrap().gc_fence is Some && w2.unwrap().gc_fence.unwrap().0 != 0 ==>
            fence_target(v_, user_of(q), ts_of(q).unwrap(), w2.unwrap().gc_fence.unwrap().0 as int))
        &&& w2.unwrap().last_change == LastChange::Unknown
        &&& short_len(w2.unwrap().short_value) <= 255
        &&& (w2.unwrap().write_type == WriteType::Rollback ==> w2.unwrap().start_ts.0 == ts_of(q).unwrap())
        &&& (w2.unwrap().write_type != WriteType::Rollback ==> w2.unwrap().start_ts.0 < ts_of(q).unwrap())
        &&& w2.unwrap().start_ts.0 > 0
    } by {
        assert(v.write.dom().contains(q) && v_.write[q] == v.write[q]);
        let w3 = write_of(v.write[q]).unwrap();
        if w3.gc_fence is Some && w3.gc_fence.unwrap().0 != 0 {
            let c2 = w3.gc_fence.unwrap().0 as int;
            assert(fence_target(v, user_of(q), ts_of(q).unwrap(), c2));
            assert(has_version(v_, user_of(q), c2) && write_at(v_, user_of(q), c2) == write_at(v, user_of(q), c2));
        }
    }
    // [PL-2] a secondary's rollback without a record: the write column as it was, `aborted` and `gave_up` too
    crate::ports::tikv::surface::couple::lemma_giveup_keep_writes(cfg, i, v, s, abort_view(v, kb, t, b, false, true, del_val),
        local_apply(cfg, local_apply(cfg, s, ev, Action::ResolveAbort { txn: t, key: kid(kb) }), no_ev(), Action::Collapse { txn: t, key: kid(kb) }));
    crate::ports::tikv::surface::couple::lemma_push_keep_writes(cfg, i, v, s, abort_view(v, kb, t, b, false, true, del_val),
        local_apply(cfg, local_apply(cfg, s, ev, Action::ResolveAbort { txn: t, key: kid(kb) }), no_ev(), Action::Collapse { txn: t, key: kid(kb) }));
}

/// The certificate of a collapse (roadmap §3.4): the rollback record at `(kb, c)` is deleted while a later
/// version stands on the key (the collapsing rollback's record), so the Couple's cover for `c`'s abort survives;
// ---------------------------------------------------------------------------------------------------
// [T3b-3] The fence: `check_secondary_locks`' protected rollback at a secondary
// ---------------------------------------------------------------------------------------------------

/// The batch of `check_secondary_locks` on `kb` when it fences: the record at `t` first, then the collapse of an
/// earlier rollback (if any) — the order the code writes them (`rollback_put` is the other order).
pub open spec fn fence_put(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, collapsed: Option<int>) -> bool {
    let n = old.len() as int;
    let jr = fence_rec_idx(old, new, kb); // [T3b-5 step 3c-ii] the mark first, if any
    &&& new.len() == jr + 1 + (if collapsed is Some { 1int } else { 0int }) && new.take(n) == old
    &&& is_put_rollback(new[jr], kb, t)
    &&& (collapsed is Some ==> is_del_version(new[jr + 1], CF_WRITE, kb, collapsed.unwrap()))
}

/// [T3b-5 step 3c-ii] Where the fence's record sits in the batch: after the mark, if any.
pub open spec fn fence_rec_idx(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>) -> int {
    old.len() as int + (if fence_mark(old, new, kb) is Some { 1int } else { 0int })
}

/// The batch of a fence on `kb`: `fence_put`'s shape, the record protected.
pub open spec fn fence_batch(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, collapsed: Option<int>) -> bool {
    let jr = fence_rec_idx(old, new, kb);
    &&& fence_put(old, new, kb, t, collapsed)
    // [T3b-5 step 3c-i] a rollback record is protected; the flagged overlapped record carries no marker
    &&& (write_of(new[jr]->Put_2@).unwrap().write_type == WriteType::Rollback ==> protected_write(write_of(new[jr]->Put_2@).unwrap()))
}

/// A fence batch's effect on the view: the record at `t`, then the collapse (`lemma_rollback_put_view` in the other order).
pub proof fn lemma_fence_put_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, collapsed: Option<int>)
    requires fence_put(old, new, kb, t, collapsed), collapsed is Some ==> collapsed.unwrap() != t,
    ensures ({
        let jr = fence_rec_idx(old, new, kb);
        let v1 = abort_view(mark_view_opt(view_after(v0, old), kb, fence_mark(old, new, kb)), kb, t, new[jr]->Put_2@, true, false, false);
        view_after(v0, new) == (if collapsed is Some { collapse_view(v1, kb, collapsed.unwrap()) } else { v1 })
    }),
{
    let n = old.len() as int;
    let suf = new.skip(n);
    let V = view_after(v0, old);
    let mk = fence_mark(old, new, kb);
    let jr = fence_rec_idx(old, new, kb);
    let m = jr - n;
    assert(new =~= old + suf);
    lemma_view_after_append(v0, old, suf);
    assert(suf.take(0) =~= Seq::<Modify>::empty());
    let b = new[jr]->Put_2@;
    // [T3b-5 step 3c-ii] the mark first, if any
    if mk is Some {
        lemma_view_after_take_step(V, suf, 0);
        assert(suf[0] == new[n]);
        lemma_apply_put_lock(V, suf[0], kb);
        assert(view_after(V, suf.take(1)) == push_view(V, kb, mk.unwrap()));
    }
    let Vm = mark_view_opt(V, kb, mk);
    assert(view_after(V, suf.take(m)) == Vm);
    lemma_view_after_take_step(V, suf, m);
    assert(suf[m] == new[jr]);
    lemma_apply_put_rollback(Vm, suf[m], kb, t);
    let v1 = view_after(V, suf.take(m + 1));
    if collapsed is Some {
        let c = collapsed.unwrap();
        lemma_view_after_take_step(V, suf, m + 1);
        assert(suf[m + 1] == new[jr + 1]);
        lemma_apply_del_write(v1, suf[m + 1], kb, c);
        assert(suf.take(m + 2) =~= suf);
    } else {
        assert(suf.take(m + 1) =~= suf);
    }
}

/// What `check_secondary_locks` wrote on `kb` when it fenced it: no record of the transaction was there; the batch
/// gained the fence after a collapse of an earlier unprotected rollback (if any).
pub open spec fn fence_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn) -> bool {
    let t = start_ts.0 as int;
    &&& no_record(v, kb, t)
    &&& exists|collapsed: Option<int>| #[trigger] fence_batch(old.modifies@, new.modifies@, kb, t, collapsed)
        && (collapsed is Some ==> rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
    &&& new.new_locks == old.new_locks
    // [T3b-5 step 3c-ii] the mark: when another transaction's async lock has its minimum at or below `t` (the fence is protected)
    &&& mark_ok(v, kb, t, marks(v, kb, t), fence_mark(old.modifies@, new.modifies@, kb))
    &&& rb_put_ok(v, kb, t, fence_bytes(old, new, kb)) // [T3b-5 step 3c]
}

/// The view after the fence's record.
pub open spec fn fence_view(v: MvccView, kb: Seq<u8>, t: int, b: Seq<u8>) -> MvccView { abort_view(v, kb, t, b, true, false, false) }

/// The evidence of a fence: the transaction begun (the request's start timestamp).
pub open spec fn fence_ev() -> Ev { Ev { begun: true, above_sp: true, ..no_ev() } } // [GC]

pub open spec fn fence_label(k: int, t: int) -> TLabel {
    TLabel { action: Action::FenceSecondary { txn: t, key: k }, ev: fence_ev() }
}

/// [T3b-3] The certificate of a fence on `kb`: `t`'s lock is not on the key and no record of `t` is (the facts read),
/// `k` is a secondary of `t`; the protected rollback record carries the Couple to `FenceSecondary{t, k}`'s effect.
pub proof fn lemma_fence_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, t: int, b: Seq<u8>, mark: Option<Seq<u8>>)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, t), cfg.c[t].keys.contains(kid(kb)), kid(kb) != cfg.c[t].primary,
        0 < t <= u64::MAX,
        !(lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t),
        no_record(v, kb, t),
        // [T3b-5 step 3c] a protected rollback record at a free slot, or the overlapped write flagged
        rb_put_ok(v, kb, t, b), !has_version(v, kb, t) ==> protected_write(write_of(b).unwrap()),
        // [T3b-5 step 3c-ii] the mark of a mismatching async lock whose minimum is at or below `t`: that lock with `t` marked
        mark_ok(v, kb, t, marks(v, kb, t), mark),
    ensures ({
        let s_ = local_apply(cfg, s, fence_ev(), Action::FenceSecondary { txn: t, key: kid(kb) });
        &&& local_cert(cfg, i, s, s_, fence_label(kid(kb), t))
        &&& couple(cfg, i, fence_view(mark_view_opt(v, kb, mark), kb, t, b), s_)
        &&& store_facts(cfg, i, s_)
        &&& view_ok(fence_view(mark_view_opt(v, kb, mark), kb, t, b))
        &&& s_ == (Proj { fence: s.fence.insert((t, kid(kb))), ..s })
    }),
{
    let k = kid(kb);
    let a = Action::FenceSecondary { txn: t, key: k };
    let ev = fence_ev();
    let s_ = local_apply(cfg, s, ev, a);
    let vm = mark_view_opt(v, kb, mark); // [T3b-5 step 3c-ii] the view with the mark, which the Couple does not see
    let v_ = fence_view(vm, kb, t, b);
    let p = with_ts(kb, t);
    assert(kof(k) == kb);
    if mark is Some {
        assert(v.lock.dom().contains(kb) && lock_of(v.lock[kb]) is Some);
        crate::ports::tikv::surface::couple::lemma_couple_marked(cfg, i, v, s, kb, mark.unwrap(), t);
        assert(vm == (MvccView { lock: v.lock.insert(kb, mark.unwrap()), ..v }));
        assert(couple(cfg, i, vm, s));
    }
    let l0 = if lock_at(v, kb) is Some { lock_at(v, kb).unwrap() } else { arbitrary() };
    let lm = if mark is Some { lock_of(mark.unwrap()).unwrap() } else { l0 };
    assert(mark is Some ==> lock_at(vm, kb) == Some(lm) && lock_txn(lm) == lock_txn(l0) && lock_floor(lm) == lock_floor(l0)
        && lm.use_async_commit == l0.use_async_commit && is_data_lock(lm) == is_data_lock(l0));
    assert(mark is None ==> vm == v);
    assert(vm.write == v.write && vm.default == v.default);
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    assert forall|k2: int, c2: int| with_ts(kof(k2), c2) == p implies k2 == k && c2 == t by {
        assert(user_of(with_ts(kof(k2), c2)) == kof(k2));
        assert(ts_of(with_ts(kof(k2), c2)) == Some(c2));
    }
    // --- the facts read, in the projection's terms
    assert(s.locks.dom().contains(k) <==> lock_at(v, kb) is Some);
    assert(!(s.locks.dom().contains(k) && s.locks[k] == t));
    assert(!s.installed.dom().contains((t, k))) by {
        if s.installed.dom().contains((t, k)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k), t, c);
        }
    }
    assert(local_guard(cfg, i, s, ev, a));
    assert(s_ == (Proj { fence: s.fence.insert((t, k)), ..s }));
    // --- the view after: the record at `p`, the rest as it was ([T3b-5 step 3c-ii] the lock at `kb` as marked)
    assert forall|k2: int| lock_at(v_, #[trigger] kof(k2)) == lock_at(vm, kof(k2)) by {}
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    assert forall|k2: int, c2: int| #[trigger] with_ts(kof(k2), c2) != p implies
        has_version(v_, kof(k2), c2) == has_version(v, kof(k2), c2) && write_at(v_, kof(k2), c2) == write_at(v, kof(k2), c2) by {}
    assert(rolls_back(v_, kb, t)) by {
        assert(v_.write.dom().contains(p));
        assert(write_at(v_, kb, t) == write_of(b));
    }
    assert(write_at(v_, kb, t) == write_of(b));
    assert(!rolls_back(v, kb, t)) by { if has_version(v, kb, t) { assert(write_at(v, kb, t).unwrap().start_ts.0 as int != t); } }
    // [T3b-5 step 3c] over the overlapped write the flagged record installs what the old one did; at a free slot the
    // protected rollback record installs nothing
    assert forall|t2: int, c2: int| installs(v_, kb, t2, c2) == installs(v, kb, t2, c2) by {
        if with_ts(kb, c2) == p {
            assert(c2 == t);
            if has_version(v, kb, t) {
                let w0 = write_at(v, kb, t).unwrap();
                assert(write_of(b).unwrap().start_ts == w0.start_ts && write_of(b).unwrap().write_type == w0.write_type);
            } else {
                assert(!installs(v_, kb, t2, t));
                assert(!installs(v, kb, t2, t));
            }
        }
    }
    assert forall|k2: int, t2: int, c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {
        if k2 == k { assert(kof(k2) == kb); } else { assert(with_ts(kof(k2), c2) != p); }
    }
    // ---- the Couple, clause by clause ----
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) implies
        s_.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s_.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by {} // [T4b]
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.mins.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && crate::ports::tikv::surface::couple::has_min(cfg, k2, lock_at(v_, kof(k2)).unwrap()))) by {} // [1PC-3]
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.mins.dom().contains(k2) implies s_.mins[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap()) by {}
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
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {
        if t2 == t && k2 == k {
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {
        if t2 == t && k2 == k {
            assert(rolls_back(v_, kb, t));
            assert(write_at(v_, kb, t) == write_of(b));
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
            assert(write_at(v_, kof(k2), t2) == write_at(v, kof(k2), t2));
        }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s_.rollback.contains((t2, k2)) || s_.fence.contains((t2, k2)) by {
        if t2 == t && k2 == k {
            assert(s_.fence.contains((t, k)));
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i implies
        (#[trigger] s_.commits.dom().contains(t2) <==> s_.installed.dom().contains((t2, cfg.c[t2].primary)) || s_.decided.dom().contains(t2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.commits.dom().contains(t2) && s_.installed.dom().contains((t2, cfg.c[t2].primary)) implies
        s_.commits[t2] == s_.installed[(t2, cfg.c[t2].primary)] by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s_.aborted.contains(t2) by {
        let p2 = kof(cfg.c[t2].primary);
        if with_ts(p2, t2) == p {
            assert(cfg.c[t2].primary == k && t2 == t);
            assert(false);
        } else {
            assert(rolls_back(v, p2, t2));
            assert(s.aborted.contains(t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        assert(s.aborted.contains(t2));
        if rolls_back(v, p2, t2) {
            assert(with_ts(p2, t2) != p);
            assert(rolls_back(v_, p2, t2));
        } else {
            let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
            assert(has_version(v_, p2, c)) by { if with_ts(p2, c) == p { assert(p2 == kb && c == t); } }
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.locks.dom().contains(cfg.c[t2].primary)
        && s_.locks[cfg.c[t2].primary] == t2 && s_.aborted.contains(t2) implies s_.gave_up.contains(t2) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies // [T4b] a prewrite record's kind
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s_.locks[k2]].data_keys.contains(k2)) by {}
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        assert(installs(v, kof(k2), t2, c2));
        // [T3b-5 step 3c] at the fenced position the flagged record's kind is the old record's
        if with_ts(kof(k2), c2) == p {
            assert(user_of(with_ts(kof(k2), c2)) == kof(k2));
            assert(ts_of(with_ts(kof(k2), c2)) == Some(c2));
            assert(has_version(v, kb, t));
            assert(is_data_write(write_at(v_, kb, t).unwrap()) == is_data_write(write_at(v, kb, t).unwrap()));
        } else {
            assert(write_at(v_, kof(k2), c2) == write_at(v, kof(k2), c2));
        }
    }
    // ---- the store's facts survive ----
    assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies
        tx_known(cfg, s_.locks[k2])
        && !s_.installed.dom().contains((s_.locks[k2], k2))
        && (k2 == cfg.c[s_.locks[k2]].primary ==> !s_.rollback.contains((s_.locks[k2], k2))) by {}
    assert forall|q: (int, int)| #[trigger] s_.fence.contains(q) implies
        tx_known(cfg, q.0) && cfg.c[q.0].keys.contains(q.1) && q.1 != cfg.c[q.0].primary by {}
    // [T3b-4 step 2] a decided transaction keeps its primary's lock and minimum, or its record there
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {
        assert(s_.decided == s.decided && s_.locks == s.locks && s_.mins == s.mins && s_.installed == s.installed);
    }
    // ---- the view stays well formed ----
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies v.lock.dom().contains(q) && (q != kb ==> v_.lock[q] == v.lock[q]) by {}
    // [T3b-5 step 3c-ii] at `kb` the lock is as it was, or rewritten with one more mark (the same lock otherwise); the old
    // marks name their records (untouched), the new one the protected record at `t`; elsewhere the records are untouched
    assert(rolls_back(v_, kb, t) && !plain_rollback(v_, kb, t)) by {
        assert(write_at(v_, kb, t) == write_of(b));
        if !has_version(v, kb, t) { assert(protected_write(write_of(b).unwrap())); } else { assert(write_of(b).unwrap().write_type != WriteType::Rollback); }
    }
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies lock_marks_ok(v_, q) by {
        if q == kb {
            if mark is Some {
                assert(marks(v, kb, t));
                lemma_lock_marks_marked(v, v_, kb, t, b, mark.unwrap(), false);
            } else {
                assert(!marks(v, kb, t));
                assert(lock_txn(lock_at(v, kb).unwrap()) != t);
                lemma_lock_marks_record(v, v_, kb, t, b, true, false);
            }
        } else {
            assert forall|c2: int| #[trigger] has_version(v_, q, c2) == has_version(v, q, c2) by {
                if with_ts(q, c2) == p { assert(user_of(with_ts(q, c2)) == q); assert(user_of(p) == kb); }
            }
            assert forall|c2: int| #[trigger] write_at(v_, q, c2) == write_at(v, q, c2) by {
                if with_ts(q, c2) == p { assert(user_of(with_ts(q, c2)) == q); assert(user_of(p) == kb); }
            }
            assert(key_same(v, v_, q));
            lemma_lock_marks_of_key_same(v, v_, q);
        }
    }
    assert forall|q: Seq<u8>| #[trigger] v_.write.dom().contains(q) implies ts_of(q) is Some && is_encoded(user_of(q))
        && q == with_ts(user_of(q), ts_of(q).unwrap()) && 0 < ts_of(q).unwrap() <= u64::MAX && {
        let w2 = write_of(v_.write[q]);
        &&& w2 is Some
        &&& (w2.unwrap().gc_fence is Some ==> w2.unwrap().has_overlapped_rollback)
        &&& (w2.unwrap().has_overlapped_rollback ==> w2.unwrap().write_type != WriteType::Rollback)
        &&& (w2.unwrap().gc_fence is Some && w2.unwrap().gc_fence.unwrap().0 != 0 ==>
            fence_target(v_, user_of(q), ts_of(q).unwrap(), w2.unwrap().gc_fence.unwrap().0 as int))
        &&& w2.unwrap().last_change == LastChange::Unknown
        &&& short_len(w2.unwrap().short_value) <= 255 // [T3b-5 step 3c-i]
        &&& (w2.unwrap().write_type == WriteType::Rollback ==> w2.unwrap().start_ts.0 == ts_of(q).unwrap())
        &&& (w2.unwrap().write_type != WriteType::Rollback ==> w2.unwrap().start_ts.0 < ts_of(q).unwrap())
        &&& w2.unwrap().start_ts.0 > 0
    } by {
        if q == p {
            assert(v_.write[p] == b);
            assert(ts_of(p) == Some(t) && user_of(p) == kb);
            // [T3b-5 step 3c-i] the value: a rollback record's marker, or the overlapped record's (bounded by `view_ok`)
            if has_version(v, kb, t) { assert(short_len(write_of(b).unwrap().short_value) == short_len(write_at(v, kb, t).unwrap().short_value)); }
            else { assert(short_len(write_of(b).unwrap().short_value) <= 1); }
            // [T3b-5 step 3c] the flagged record: its fence names a data version above `t`, untouched by the put
            if has_version(v, kb, t) {
                let w3 = write_of(b).unwrap();
                let w0 = write_at(v, kb, t).unwrap();
                assert(w3.start_ts == w0.start_ts && w3.write_type == w0.write_type && w3.last_change == w0.last_change);
                assert(w3.write_type != WriteType::Rollback && w3.has_overlapped_rollback);
                if w3.gc_fence.unwrap().0 != 0 {
                    let c2 = w3.gc_fence.unwrap().0 as int;
                    assert(fence_target(v, kb, t, c2));
                    assert(with_ts(kb, c2) != p);
                    assert(has_version(v_, kb, c2) && write_at(v_, kb, c2) == write_at(v, kb, c2));
                }
            }
        } else {
            assert(v.write.dom().contains(q) && v_.write[q] == v.write[q]);
            // [T3b-5] a GC fence's target (a data version) is not the fenced position (free, or a rollback record)
            let w3 = write_of(v.write[q]).unwrap();
            if w3.gc_fence is Some && w3.gc_fence.unwrap().0 != 0 {
                let c2 = w3.gc_fence.unwrap().0 as int;
                assert(fence_target(v, user_of(q), ts_of(q).unwrap(), c2));
                // [T3b-5 step 3c] the target stands: not the fenced position (free before), or that position's record
                // flagged (the same data kind)
                if with_ts(user_of(q), c2) == p {
                    assert(user_of(q) == kb && c2 == t);
                    assert(has_version(v, kb, t));
                    assert(write_at(v_, kb, t) == write_of(b));
                    assert(write_of(b).unwrap().write_type == write_at(v, kb, t).unwrap().write_type);
                }
            }
        }
    }
    // [PL-2] the fence's record is protected (or the overlapped write flagged): every rollback kept, no unprotected one added
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] rolls_back(v, kb2, t2) implies rolls_back(v_, kb2, t2) by {
        axiom_with_ts(kb2, t2); axiom_with_ts(kb, t);
        if with_ts(kb2, t2) == with_ts(kb, t) { assert(kb2 == kb && t2 == t); }
    }
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] plain_rollback(v_, kb2, t2) implies plain_rollback(v, kb2, t2) by {
        axiom_with_ts(kb2, t2); axiom_with_ts(kb, t);
        if with_ts(kb2, t2) == with_ts(kb, t) { assert(kb2 == kb && t2 == t); assert(write_at(v_, kb, t) == write_of(b)); }
    }
    crate::ports::tikv::surface::couple::lemma_giveup_keep(cfg, i, v, s, v_, s_);
    // [PL-2] the fence keeps every record; the locks and `pushed` as they were
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] rolls_back(v, kb2, t2) && !plain_rollback(v, kb2, t2) implies rolls_back(v_, kb2, t2) && !plain_rollback(v_, kb2, t2) by {
        axiom_with_ts(kb2, t2); axiom_with_ts(kb, t);
        if with_ts(kb2, t2) == with_ts(kb, t) { assert(kb2 == kb && t2 == t); }
    }
    crate::ports::tikv::surface::couple::lemma_push_keep(cfg, i, v, s, v_, s_);
}

/// [T3b-3] The fence's reading of its batch: the collapsed record, if any.
pub open spec fn fence_witness(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn) -> Option<int> {
    let t = start_ts.0 as int;
    choose|collapsed: Option<int>| #[trigger] fence_batch(old.modifies@, new.modifies@, kb, t, collapsed)
        && (collapsed is Some ==> rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
}

pub open spec fn fence_bytes(old: MvccTxn, new: MvccTxn, kb: Seq<u8>) -> Seq<u8> { new.modifies@[fence_rec_idx(old.modifies@, new.modifies@, kb)]->Put_2@ } // [T3b-5 step 3c-ii] after the mark, if any

/// The fence's stages: the record, then the collapse (if any).
pub open spec fn fence_stages(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn) -> int {
    if fence_witness(v, kb, start_ts, old, new) is Some { 2 } else { 1 }
}

pub open spec fn fence_view_j(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, j: int) -> MvccView {
    let t = start_ts.0 as int;
    let v1 = fence_view(mark_view_opt(v, kb, fence_mark(old.modifies@, new.modifies@, kb)), kb, t, fence_bytes(old, new, kb)); // [T3b-5 step 3c-ii]
    if j <= 0 { v } else if j == 1 { v1 } else { collapse_view(v1, kb, fence_witness(v, kb, start_ts, old, new).unwrap()) }
}

pub open spec fn fence_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, j: int) -> Seq<Entry> {
    let t = start_ts.0 as int;
    let k = kid(kb);
    let l1 = action_seg(cfg, log, fence_label(k, t));
    if j <= 0 { log } else if j == 1 { l1 } else { action_seg(cfg, l1, collapse_label(k, fence_witness(v, kb, start_ts, old, new).unwrap())) }
}

/// The witness exists (`fence_outcome`), and the batch's shape is its.
pub proof fn lemma_fence_witness(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn)
    requires fence_outcome(v, kb, start_ts, old, new),
    ensures ({
        let t = start_ts.0 as int;
        let w = fence_witness(v, kb, start_ts, old, new);
        &&& fence_batch(old.modifies@, new.modifies@, kb, t, w)
        &&& w is Some ==> rolls_back(v, kb, w.unwrap()) && w.unwrap() < t && plain_rollback(v, kb, w.unwrap())
        &&& rollback_bytes_ok(fence_bytes(old, new, kb), t)
        &&& (write_of(fence_bytes(old, new, kb)).unwrap().write_type == WriteType::Rollback ==> protected_write(write_of(fence_bytes(old, new, kb)).unwrap()))
    }),
{
    let t = start_ts.0 as int;
    let w = fence_witness(v, kb, start_ts, old, new);
    assert(fence_batch(old.modifies@, new.modifies@, kb, t, w));
    let jr = fence_rec_idx(old.modifies@, new.modifies@, kb);
    assert(is_put_rollback(new.modifies@[jr], kb, t));
}

/// The batch's effect from a running buffer: the view after the fence's stages.
pub proof fn lemma_fence_stages_view_at(v0: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn)
    requires fence_outcome(view_after(v0, old.modifies@), kb, start_ts, old, new),
    ensures ({
        let v = view_after(v0, old.modifies@);
        view_after(v0, new.modifies@) == fence_view_j(v, kb, start_ts, old, new, fence_stages(v, kb, start_ts, old, new))
    }),
{
    let v = view_after(v0, old.modifies@);
    let t = start_ts.0 as int;
    lemma_fence_witness(v, kb, start_ts, old, new);
    let w = fence_witness(v, kb, start_ts, old, new);
    lemma_fence_put_view(v0, old.modifies@, new.modifies@, kb, t, w);
}

/// [T3b-3] The fence's segments: `FenceSecondary{t, k}` (the record), then the collapse of an earlier unprotected
/// rollback (if any); as `lemma_rollback_segments` on the missing-lock path.
pub proof fn lemma_fence_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp,
    old: MvccTxn, new: MvccTxn, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        fence_outcome(v, kb, start_ts, old, new),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        kid(kb) != cfg.c[start_ts.0 as int].primary,
        start_ts.0 > 0,
        !(lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == start_ts.0 as int),
        0 <= j <= fence_stages(v, kb, start_ts, old, new),
    ensures
        log_inv(cfg, i, fence_log(cfg, log, v, kb, start_ts, old, new, j)),
        fully_closed(fence_log(cfg, log, v, kb, start_ts, old, new, j)),
        couple(cfg, i, fence_view_j(v, kb, start_ts, old, new, j), replay(fence_log(cfg, log, v, kb, start_ts, old, new, j))),
        view_ok(fence_view_j(v, kb, start_ts, old, new, j)),
        store_facts(cfg, i, replay(fence_log(cfg, log, v, kb, start_ts, old, new, j))),
        extends(log, fence_log(cfg, log, v, kb, start_ts, old, new, j)),
        replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).installed == replay(log).installed,
        replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).commits == replay(log).commits,
        replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).aborted == replay(log).aborted,
        replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).commit_auth == replay(log).commit_auth,
        replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).abort_auth == replay(log).abort_auth,
        replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).decided == replay(log).decided, // [T3b-4 step 2] the frame on the decisions
        replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).pushed == replay(log).pushed,
        replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).locks == replay(log).locks,
        replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).mins == replay(log).mins,
        replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).reads == replay(log).reads,
        j >= 1 ==> replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).fence == replay(log).fence.insert((start_ts.0 as int, kid(kb))),
        j == 0 ==> replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).fence == replay(log).fence,
        // the rollbacks only shrink (the collapse); the other keys' are as they were
        forall|p: (int, int)| #[trigger] replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).rollback.contains(p) ==> replay(log).rollback.contains(p),
        forall|p: (int, int)| p.1 != kid(kb) ==> (#[trigger] replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)).rollback.contains(p)
            == replay(log).rollback.contains(p)),
        // the frame on the freshness facts: a fence of `start_ts` alone is added (a collapse removes a rollback)
        forall|k2: int, c2: int| c2 != start_ts.0 as int && #[trigger] fresh_at(replay(log), k2, c2) ==>
            fresh_at(replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)), k2, c2),
        forall|k2: int, t2: int| #[trigger] fresh_start(replay(log), k2, t2) ==>
            fresh_start(replay(fence_log(cfg, log, v, kb, start_ts, old, new, j)), k2, t2),
        j >= 1 ==> fence_log(cfg, log, v, kb, start_ts, old, new, 1) == action_seg(cfg, log, fence_label(kid(kb), start_ts.0 as int)),
        j >= 2 ==> fence_log(cfg, log, v, kb, start_ts, old, new, 2)
            == action_seg(cfg, fence_log(cfg, log, v, kb, start_ts, old, new, 1), collapse_label(kid(kb), fence_witness(v, kb, start_ts, old, new).unwrap())),
    decreases j,
{
    let t = start_ts.0 as int;
    let k = kid(kb);
    let s = replay(log);
    let w = fence_witness(v, kb, start_ts, old, new);
    let b = fence_bytes(old, new, kb);
    assert(kof(k) == kb);
    lemma_fence_witness(v, kb, start_ts, old, new);
    if j == 0 {
        lemma_extends_refl(log);
    } else if j == 1 {
        let label = fence_label(k, t);
        assert(0 < t <= u64::MAX);
        let mk = fence_mark(old.modifies@, new.modifies@, kb); // [T3b-5 step 3c-ii]
        assert(mark_ok(v, kb, t, marks(v, kb, t), mk));
        lemma_fence_cert(cfg, i, v, s, kb, t, b, mk);
        lemma_action_seg(cfg, i, log, label);
        let l1 = action_seg(cfg, log, label);
        assert(fence_log(cfg, log, v, kb, start_ts, old, new, 1) == l1);
        assert(replay(l1) == local_apply(cfg, s, fence_ev(), Action::FenceSecondary { txn: t, key: k }));
        assert(fence_view_j(v, kb, start_ts, old, new, 1) == fence_view(mark_view_opt(v, kb, mk), kb, t, b));
        lemma_action_seg_extends(cfg, log, label);
        let s1 = replay(l1);
        assert(s1 == (Proj { fence: s.fence.insert((t, k)), ..s }));
        assert forall|k2: int, c2: int| c2 != t && #[trigger] fresh_at(s, k2, c2) implies fresh_at(s1, k2, c2) by {}
        assert forall|k2: int, t2: int| #[trigger] fresh_start(s, k2, t2) implies fresh_start(s1, k2, t2) by {}
    } else {
        lemma_fence_segments(cfg, i, log, v, kb, start_ts, old, new, 1);
        let l1 = fence_log(cfg, log, v, kb, start_ts, old, new, 1);
        let v1 = fence_view_j(v, kb, start_ts, old, new, 1);
        let s1 = replay(l1);
        let c = w.unwrap();
        assert(rolls_back(v, kb, c) && c < t);
        assert(with_ts(kb, c) != with_ts(kb, t));
        assert(has_version(v1, kb, c) && write_at(v1, kb, c) == write_at(v, kb, c));
        assert(rolls_back(v1, kb, c));
        assert(plain_rollback(v1, kb, c));
        assert(has_version(v1, kb, t));
        lemma_collapse_cert(cfg, i, v1, s1, kb, c, t);
        let label = collapse_label(k, c);
        lemma_action_seg(cfg, i, l1, label);
        assert(fence_log(cfg, log, v, kb, start_ts, old, new, 2) == action_seg(cfg, l1, label));
        assert(fence_view_j(v, kb, start_ts, old, new, 2) == collapse_view(v1, kb, c));
        lemma_action_seg_extends(cfg, l1, label);
        lemma_extends_trans(log, l1, action_seg(cfg, l1, label));
        let s2 = replay(action_seg(cfg, l1, label));
        assert(s2.installed == s1.installed);
        assert(s2 == (Proj { rollback: s1.rollback.remove((c, k)), ..s1 }));
        assert forall|p: (int, int)| #[trigger] s2.rollback.contains(p) implies s1.rollback.contains(p) by {}
        assert forall|k2: int, c2: int| c2 != t && #[trigger] fresh_at(s, k2, c2) implies fresh_at(s2, k2, c2) by {
            assert(fresh_at(s1, k2, c2));
        }
        assert forall|k2: int, t2: int| #[trigger] fresh_start(s, k2, t2) implies fresh_start(s2, k2, t2) by {
            assert(fresh_start(s1, k2, t2));
        }
    }
}

/// [T3b-3] A key's fence (or nothing written) leaves the other keys' entries untouched.
pub proof fn lemma_fence_keeps_untouched(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, other: Seq<u8>)
    requires new == old || fence_outcome(v, kb, start_ts, old, new), untouched(old.modifies@, other), other != kb,
    ensures untouched(new.modifies@, other),
{
    let t = start_ts.0 as int;
    let o = old.modifies@;
    let nw = new.modifies@;
    let n = o.len() as int;
    if new == old { return; }
    lemma_fence_witness(v, kb, start_ts, old, new);
    let w = fence_witness(v, kb, start_ts, old, new);
    assert forall|j: int| 0 <= j < nw.len() implies !concerns(#[trigger] nw[j], other) by {
        if j < n {
            assert(nw.take(n)[j] == nw[j]); assert(nw[j] == o[j]);
        } else {
            let m = nw[j];
            assert((m is Put || m is Delete) && concerns(m, kb)) by {
                let jr = fence_rec_idx(o, nw, kb); // [T3b-5 step 3c-ii] the mark first, if any
                if j < jr { assert(j == n && is_put_lock(m, kb)); }
                else if j == jr { assert(is_put_rollback(m, kb, t)); axiom_with_ts(kb, t); }
                else { assert(j == jr + 1 && w is Some); assert(is_del_version(m, CF_WRITE, kb, w.unwrap())); axiom_with_ts(kb, w.unwrap()); }
            }
            match m {
                Modify::Put(cf, k, _) => { if cf@ == CF_LOCK@ { } else { assert(user_of(k.0@) == kb); } },
                Modify::Delete(cf, k) => { if cf@ == CF_LOCK@ { } else { assert(user_of(k.0@) == kb); } },
                _ => {},
            }
        }
    }
}

// ---- [T3b-3] the chain of `check_secondary_locks` over its keys ----

/// The keys of a check-secondary-locks request: hosted, of the transaction, none its primary.
pub open spec fn csl_hosted(cfg: TCfg, i: int, keys: Seq<Key>, t: int) -> bool {
    &&& keys_hosted(cfg, i, keys, t)
    &&& forall|j: int| 0 <= j < keys.len() ==> kid((#[trigger] keys[j]).0@) != cfg.c[t].primary
}

/// A key's outcome reads the key alone: the same at a view agreeing on the key.
pub proof fn lemma_csl_outcome_stable_same(v: MvccView, v2: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, st: SecondaryLockStatus)
    requires csl_key_outcome(v, kb, start_ts, old, new, st), key_same(v, v2, kb),
    ensures csl_key_outcome(v2, kb, start_ts, old, new, st),
{
    let t = start_ts.0 as int;
    assert(lock_at(v2, kb) == lock_at(v, kb));
    assert forall|c: int| #[trigger] rolls_back(v2, kb, c) == rolls_back(v, kb, c) by {}
    assert forall|t2: int, c: int| #[trigger] installs(v2, kb, t2, c) == installs(v, kb, t2, c) by {}
    if st is RolledBack {
        if lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts && lock_at(v, kb).unwrap().lock_type == LockType::Pessimistic {
            // [T4c] the transaction's own pessimistic lock: the unlock, then the fence from the buffer after it
            let mid = choose|mid: MvccTxn| #[trigger] appended_del(old, mid, CF_LOCK, kb) && fence_outcome(v, kb, start_ts, mid, new);
            lemma_fence_outcome_same(v, v2, kb, start_ts, mid, new);
            assert(appended_del(old, mid, CF_LOCK, kb) && fence_outcome(v2, kb, start_ts, mid, new));
        } else if !(rolls_back(v, kb, t) && new == old) {
            lemma_fence_outcome_same(v, v2, kb, start_ts, old, new);
        }
    }
}

/// [T4c] A fence's outcome reads the key alone (`lemma_csl_outcome_stable_same`'s fence case, for a buffer that may
/// start with the unlock of the transaction's own pessimistic lock).
pub proof fn lemma_fence_outcome_same(v: MvccView, v2: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn)
    requires fence_outcome(v, kb, start_ts, old, new), key_same(v, v2, kb),
    ensures fence_outcome(v2, kb, start_ts, old, new),
{
    let t = start_ts.0 as int;
    assert(lock_at(v2, kb) == lock_at(v, kb));
    assert forall|c: int| #[trigger] rolls_back(v2, kb, c) == rolls_back(v, kb, c) by {}
    assert(no_record(v2, kb, t)) by {
        assert forall|c: int| #[trigger] has_version(v2, kb, c) implies write_at(v2, kb, c).unwrap().start_ts.0 as int != t by { assert(has_version(v, kb, c)); }
    }
    let w = fence_witness(v, kb, start_ts, old, new);
    lemma_fence_witness(v, kb, start_ts, old, new);
    assert(fence_batch(old.modifies@, new.modifies@, kb, t, w));
    if w is Some { assert(write_at(v2, kb, w.unwrap()) == write_at(v, kb, w.unwrap())); }
}

pub proof fn lemma_csl_outcome_stable(v: MvccView, delta: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, st: SecondaryLockStatus)
    requires csl_key_outcome(v, kb, start_ts, old, new, st), untouched(delta, kb),
    ensures csl_key_outcome(view_after(v, delta), kb, start_ts, old, new, st),
{
    lemma_untouched(v, delta, kb);
    lemma_csl_outcome_stable_same(v, view_after(v, delta), kb, start_ts, old, new, st);
}

/// [T4c] The transaction's own pessimistic lock on the key: `check_secondary_locks` removes it, then fences the key.
pub open spec fn csl_pess(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp) -> bool {
    lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts && lock_at(v, kb).unwrap().lock_type == LockType::Pessimistic
}

/// [T4c] The buffer between that unlock and the fence.
pub open spec fn csl_mid(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn) -> MvccTxn {
    choose|mid: MvccTxn| #[trigger] appended_del(old, mid, CF_LOCK, kb) && fence_outcome(v, kb, start_ts, mid, new)
}

/// The stages a key's outcome contributes: none when nothing was written, else the fence's ([T4c] after the
/// pessimistic rollback of the transaction's own pessimistic lock, the fence read at the unlocked view).
pub open spec fn csl_stages(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn) -> int {
    if new == old { 0 }
    else if csl_pess(v, kb, start_ts) {
        1 + fence_stages(crate::ports::tikv::surface::couple::pess_rollback_view(v, kb), kb, start_ts, csl_mid(v, kb, start_ts, old, new), new)
    } else { fence_stages(v, kb, start_ts, old, new) }
}

/// The log after the chain's first `j` keys: each key's fence stages, read at the running view.
pub open spec fn csl_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { log } else {
        let l = csl_log(cfg, log, v, keys, start_ts, states, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        let kb = keys[j - 1].0@;
        let stg = csl_stages(vv, kb, start_ts, states[j - 1], states[j]);
        if states[j] != states[j - 1] && csl_pess(vv, kb, start_ts) { // [T4c]
            fence_log(cfg, action_seg(cfg, l, crate::ports::tikv::surface::couple::pess_rollback_label(kid(kb), start_ts.0 as int)),
                crate::ports::tikv::surface::couple::pess_rollback_view(vv, kb), kb, start_ts, csl_mid(vv, kb, start_ts, states[j - 1], states[j]), states[j], stg - 1)
        } else { fence_log(cfg, l, vv, kb, start_ts, states[j - 1], states[j], stg) }
    }
}

/// [T4c] The fence after the transaction's own lock is removed: the same outcome at the unlocked view (the fence reads
/// the records, and the lock only for another transaction's marks).
pub proof fn lemma_fence_outcome_unlocked(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn)
    requires fence_outcome(v, kb, start_ts, old, new), lock_at(v, kb) is Some, lock_at(v, kb).unwrap().ts == start_ts,
    ensures fence_outcome(crate::ports::tikv::surface::couple::pess_rollback_view(v, kb), kb, start_ts, old, new),
{
    let t = start_ts.0 as int;
    let v2 = crate::ports::tikv::surface::couple::pess_rollback_view(v, kb);
    assert(lock_at(v2, kb) is None);
    assert(!marks(v, kb, t) && !marks(v2, kb, t));
    assert(v2.write == v.write);
    assert forall|c: int| #[trigger] has_version(v2, kb, c) == has_version(v, kb, c) by {}
    assert forall|c: int| #[trigger] write_at(v2, kb, c) == write_at(v, kb, c) by {}
    assert forall|c: int| #[trigger] rolls_back(v2, kb, c) == rolls_back(v, kb, c) by {}
    assert forall|c: int| #[trigger] plain_rollback(v2, kb, c) == plain_rollback(v, kb, c) by {}
    assert forall|c: int| #[trigger] fence_target(v2, kb, t, c) == fence_target(v, kb, t, c) by {}
    assert(no_record(v2, kb, t));
    lemma_fence_witness(v, kb, start_ts, old, new);
    let w = fence_witness(v, kb, start_ts, old, new);
    assert(fence_batch(old.modifies@, new.modifies@, kb, t, w));
    assert(rb_put_ok(v2, kb, t, fence_bytes(old, new, kb)));
}

pub open spec fn csl_sched(sched: Seq<int>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 { sched } else {
        let sc = csl_sched(sched, v, keys, start_ts, states, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        cleanup_sched(sc, csl_stages(vv, keys[j - 1].0@, start_ts, states[j - 1], states[j]))
    }
}

/// [T3b-3] The chain of a check-secondary-locks command, folded into the log key by key: a key reporting its lock or
/// its record adds nothing; a fenced key adds `FenceSecondary{t, k}` and the collapse. As `lemma_rollback_chain_segments`.
pub proof fn lemma_csl_chain_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp,
    states: Seq<MvccTxn>, sts: Seq<SecondaryLockStatus>, done: int, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        csl_chain(v, keys, start_ts, states, sts, done),
        csl_hosted(cfg, i, keys, start_ts.0 as int), tx_known(cfg, start_ts.0 as int), start_ts.0 > 0,
        0 <= j <= done,
    ensures
        log_inv(cfg, i, csl_log(cfg, log, v, keys, start_ts, states, j)),
        fully_closed(csl_log(cfg, log, v, keys, start_ts, states, j)),
        couple(cfg, i, rb_run_view(v, states, j), replay(csl_log(cfg, log, v, keys, start_ts, states, j))),
        view_ok(rb_run_view(v, states, j)),
        store_facts(cfg, i, replay(csl_log(cfg, log, v, keys, start_ts, states, j))),
        extends(log, csl_log(cfg, log, v, keys, start_ts, states, j)),
        forall|j2: int| j <= j2 < keys.len() ==> untouched(states[j].modifies@, #[trigger] keys[j2].0@),
        replay(csl_log(cfg, log, v, keys, start_ts, states, j)).installed == replay(log).installed,
        replay(csl_log(cfg, log, v, keys, start_ts, states, j)).commits == replay(log).commits,
        replay(csl_log(cfg, log, v, keys, start_ts, states, j)).aborted == replay(log).aborted,
        replay(csl_log(cfg, log, v, keys, start_ts, states, j)).commit_auth == replay(log).commit_auth,
        replay(csl_log(cfg, log, v, keys, start_ts, states, j)).abort_auth == replay(log).abort_auth,
        replay(csl_log(cfg, log, v, keys, start_ts, states, j)).decided == replay(log).decided, // [T3b-4 step 2] the frame on the decisions
        replay(csl_log(cfg, log, v, keys, start_ts, states, j)).pushed == replay(log).pushed,
        mins_shrink(replay(log), replay(csl_log(cfg, log, v, keys, start_ts, states, j))), // [T4c] a pessimistic rollback removes a lock
        replay(csl_log(cfg, log, v, keys, start_ts, states, j)).reads == replay(log).reads,
        forall|p: (int, int)| #[trigger] replay(log).fence.contains(p) ==> replay(csl_log(cfg, log, v, keys, start_ts, states, j)).fence.contains(p),
        forall|p: (int, int)| #[trigger] replay(csl_log(cfg, log, v, keys, start_ts, states, j)).fence.contains(p) ==>
            replay(log).fence.contains(p) || (p.0 == start_ts.0 as int && exists|j2: int| 0 <= j2 < j && p.1 == kid((#[trigger] keys[j2]).0@)),
        forall|p: (int, int)| #[trigger] replay(csl_log(cfg, log, v, keys, start_ts, states, j)).rollback.contains(p) ==> replay(log).rollback.contains(p),
        forall|k2: int, c2: int| c2 != start_ts.0 as int && #[trigger] fresh_at(replay(log), k2, c2) ==>
            fresh_at(replay(csl_log(cfg, log, v, keys, start_ts, states, j)), k2, c2),
        forall|k2: int, t2: int| #[trigger] fresh_start(replay(log), k2, t2) ==>
            fresh_start(replay(csl_log(cfg, log, v, keys, start_ts, states, j)), k2, t2),
    decreases j,
{
    let t = start_ts.0 as int;
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
        assert(rb_run_view(v, states, 0) == v);
        lemma_extends_refl(log);
        assert(mins_shrink(replay(log), replay(log)));
        assert forall|j2: int| 0 <= j2 < keys.len() implies untouched(states[0].modifies@, #[trigger] keys[j2].0@) by {}
    } else {
        lemma_csl_chain_segments(cfg, i, log, v, keys, start_ts, states, sts, done, j - 1);
        let l = csl_log(cfg, log, v, keys, start_ts, states, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        let kb = keys[j - 1].0@;
        let k = kid(kb);
        let old = states[j - 1];
        let new = states[j];
        let st = sts[j - 1];
        let stg = csl_stages(vv, kb, start_ts, old, new);
        assert(csl_key_outcome(v, kb, start_ts, old, new, st));
        assert(untouched(old.modifies@, kb));
        lemma_csl_outcome_stable(v, old.modifies@, kb, start_ts, old, new, st);
        assert(is_encoded(kb) && mine(cfg, i, k) && cfg.c[t].keys.contains(k) && k != cfg.c[t].primary);
        lemma_extends_trans(log, l, l); // (a no-op: `extends` is reflexive once proved)
        if new == old {
            assert(stg == 0);
            assert(csl_log(cfg, log, v, keys, start_ts, states, j) == l);
            assert(rb_run_view(v, states, j) == vv);
            assert forall|j2: int| j <= j2 < keys.len() implies untouched(new.modifies@, #[trigger] keys[j2].0@) by {}
        } else if csl_pess(vv, kb, start_ts) {
            // [T4c] the transaction's own pessimistic lock: its pessimistic rollback, then the fence at the unlocked view
            assert(st is RolledBack);
            let s = replay(l);
            let mid = csl_mid(vv, kb, start_ts, old, new);
            assert(appended_del(old, mid, CF_LOCK, kb) && fence_outcome(vv, kb, start_ts, mid, new));
            assert(kof(k) == kb);
            // the Couple at the running view, step by step
            assert(mine(cfg, i, k));
            assert(lock_at(vv, kof(k)) is Some);
            assert(s.locks.dom().contains(k));
            assert(s.locks[k] == lock_txn(lock_at(vv, kof(k)).unwrap()));
            assert(lock_txn(lock_at(vv, kb).unwrap()) == t);
            assert(crate::ports::tikv::surface::couple::is_pess_lock(lock_at(vv, kof(k)).unwrap()));
            assert(s.pess.dom().contains(k));
            assert(!crate::ports::tikv::surface::couple::has_min(cfg, k, lock_at(vv, kof(k)).unwrap()));
            assert(!s.mins.dom().contains(k));
            let label = crate::ports::tikv::surface::couple::pess_rollback_label(k, t);
            crate::ports::tikv::surface::couple::lemma_pess_rollback_cert(cfg, i, vv, s, kb, start_ts);
            let s1 = local_apply(cfg, s, no_ev(), Action::PessimisticRollback { txn: t, key: k });
            lemma_action_seg(cfg, i, l, label);
            let l1 = action_seg(cfg, l, label);
            assert(replay(l1) == s1);
            crate::ports::tikv::surface::couple::lemma_pess_rollback_keeps_facts(cfg, i, s, k, t);
            lemma_action_seg_extends(cfg, l, label);
            assert(s1.mins =~= s.mins);
            assert(mins_shrink(s, s1));
            let vu = crate::ports::tikv::surface::couple::pess_rollback_view(vv, kb);
            lemma_fence_outcome_unlocked(vv, kb, start_ts, mid, new);
            assert(lock_at(vu, kb) is None);
            let f = fence_stages(vu, kb, start_ts, mid, new);
            assert(stg == 1 + f);
            lemma_fence_segments(cfg, i, l1, vu, kb, start_ts, mid, new, f);
            let l2 = fence_log(cfg, l1, vu, kb, start_ts, mid, new, f);
            assert(csl_log(cfg, log, v, keys, start_ts, states, j) == l2);
            // the view: the unlock, then the fence
            assert(mid.modifies@ == old.modifies@.push(mid.modifies@.last()));
            assert(mid.modifies@.drop_last() == old.modifies@);
            lemma_apply_unlock(vv, mid.modifies@.last(), kb);
            assert(view_after(v, mid.modifies@) == vu);
            lemma_fence_stages_view_at(v, kb, start_ts, mid, new);
            assert(rb_run_view(v, states, j) == fence_view_j(vu, kb, start_ts, mid, new, f));
            lemma_extends_trans(log, l, l1);
            lemma_extends_trans(log, l1, l2);
            crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), s, s1);
            assert(mins_shrink(s1, replay(l2))) by {
                assert(replay(l2).mins == s1.mins && replay(l2).locks == s1.locks);
            }
            crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), s1, replay(l2));
            assert forall|j2: int| j <= j2 < keys.len() implies untouched(new.modifies@, #[trigger] keys[j2].0@) by {
                assert(keys[j2].0@ != kb);
                crate::ports::tikv::surface::couple::lemma_unlock_keeps_untouched(old, mid, kb, keys[j2].0@);
                lemma_fence_keeps_untouched(vu, kb, start_ts, mid, new, keys[j2].0@);
            }
            assert forall|k2: int, c2: int| c2 != t && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(replay(l2), k2, c2) by {
                assert(fresh_at(s, k2, c2));
                assert(fresh_at(s1, k2, c2));
            }
            assert forall|k2: int, t2: int| #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(replay(l2), k2, t2) by {
                assert(fresh_start(s, k2, t2));
                assert(fresh_start(s1, k2, t2));
            }
            assert(s1.fence == s.fence && s1.rollback == s.rollback);
            assert forall|p: (int, int)| #[trigger] replay(l2).fence.contains(p) implies
                replay(log).fence.contains(p) || (p.0 == t && exists|j2: int| 0 <= j2 < j && p.1 == kid((#[trigger] keys[j2]).0@)) by {
                if !replay(l).fence.contains(p) { assert(p == (t, k)); assert(keys[j - 1].0@ == kb); }
            }
        } else {
            assert(st is RolledBack);
            assert(!(rolls_back(vv, kb, t) && new == old));
            assert(fence_outcome(vv, kb, start_ts, old, new));
            assert(!(lock_at(vv, kb) is Some && lock_txn(lock_at(vv, kb).unwrap()) == t)) by {
                if lock_at(vv, kb) is Some { assert(lock_at(vv, kb).unwrap().ts != start_ts); }
            }
            lemma_fence_segments(cfg, i, l, vv, kb, start_ts, old, new, stg);
            let l2 = fence_log(cfg, l, vv, kb, start_ts, old, new, stg);
            assert(csl_log(cfg, log, v, keys, start_ts, states, j) == l2);
            lemma_fence_stages_view_at(v, kb, start_ts, old, new);
            assert(rb_run_view(v, states, j) == fence_view_j(vv, kb, start_ts, old, new, stg));
            lemma_extends_trans(log, l, l2);
            assert(mins_shrink(replay(l), replay(l2))) by { assert(replay(l2).mins == replay(l).mins && replay(l2).locks == replay(l).locks); }
            crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), replay(l), replay(l2));
            assert forall|j2: int| j <= j2 < keys.len() implies untouched(new.modifies@, #[trigger] keys[j2].0@) by {
                assert(keys[j2].0@ != kb);
                lemma_fence_keeps_untouched(vv, kb, start_ts, old, new, keys[j2].0@);
            }
            assert forall|k2: int, c2: int| c2 != t && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(replay(l2), k2, c2) by {
                assert(fresh_at(replay(l), k2, c2));
            }
            assert forall|k2: int, t2: int| #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(replay(l2), k2, t2) by {
                assert(fresh_start(replay(l), k2, t2));
            }
            assert forall|p: (int, int)| #[trigger] replay(l2).fence.contains(p) implies
                replay(log).fence.contains(p) || (p.0 == t && exists|j2: int| 0 <= j2 < j && p.1 == kid((#[trigger] keys[j2]).0@)) by {
                if !replay(l).fence.contains(p) { assert(p == (t, k)); assert(keys[j - 1].0@ == kb); }
            }
        }
    }
}

/// [T3b-3] A fence batch adds entries of `kb` alone (held).
pub proof fn lemma_fence_put_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, collapsed: Option<int>, dom: ISet<u64>)
    requires fence_put(old, new, kb, t, collapsed), batch_held(old, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new, dom),
{
    broadcast use crate::ports::tikv::surface::codec::axiom_with_ts;
    let n = old.len() as int;
    assert(CF_WRITE@ != CF_LOCK@);
    let jr = fence_rec_idx(old, new, kb); // [T3b-5 step 3c-ii] the mark first, if any
    assert forall|i: int| 0 <= i < new.len() implies held(#[trigger] new[i], dom) by {
        if i < n { assert(new.take(n)[i] == new[i]); assert(new[i] == old[i]); }
        else if i < jr { assert(i == n && is_put_lock(new[n], kb)); }
        else if i == jr { axiom_with_ts(kb, t); assert(user_of(with_ts(kb, t)) == kb); }
        else { assert(i == jr + 1 && collapsed is Some); axiom_with_ts(kb, collapsed.unwrap()); assert(user_of(with_ts(kb, collapsed.unwrap())) == kb); }
    }
}

pub proof fn lemma_csl_outcome_held(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, st: SecondaryLockStatus, dom: ISet<u64>)
    requires csl_key_outcome(v, kb, start_ts, old, new, st), batch_held(old.modifies@, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new.modifies@, dom),
{
    let t = start_ts.0 as int;
    if st is RolledBack && lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts && lock_at(v, kb).unwrap().lock_type == LockType::Pessimistic {
        // [T4c] the transaction's own pessimistic lock: the unlock, then the fence
        let mid = choose|mid: MvccTxn| #[trigger] appended_del(old, mid, CF_LOCK, kb) && fence_outcome(v, kb, start_ts, mid, new);
        crate::ports::tikv::surface::couple::lemma_unlock_batch_held(old, mid, kb, dom);
        lemma_fence_witness(v, kb, start_ts, mid, new);
        let w = fence_witness(v, kb, start_ts, mid, new);
        lemma_fence_put_held(mid.modifies@, new.modifies@, kb, t, w, dom);
    } else if new == old { } else {
        lemma_fence_witness(v, kb, start_ts, old, new);
        let w = fence_witness(v, kb, start_ts, old, new);
        lemma_fence_put_held(old.modifies@, new.modifies@, kb, t, w, dom);
    }
}

pub proof fn lemma_csl_chain_held(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, sts: Seq<SecondaryLockStatus>, dom: ISet<u64>, j: int)
    requires
        csl_chain(v, keys, start_ts, states, sts, states.len() as int - 1),
        forall|j2: int| 0 <= j2 < keys.len() ==> dom.contains(key_hash((#[trigger] keys[j2]).0@)),
        0 <= j < states.len(),
    ensures batch_held(states[j].modifies@, dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
        assert forall|i: int| 0 <= i < states[0].modifies@.len() implies held(#[trigger] states[0].modifies@[i], dom) by {}
    } else {
        lemma_csl_chain_held(v, keys, start_ts, states, sts, dom, j - 1);
        assert(csl_key_outcome(v, keys[j - 1].0@, start_ts, states[j - 1], states[j], sts[j - 1]));
        lemma_csl_outcome_held(v, keys[j - 1].0@, start_ts, states[j - 1], states[j], sts[j - 1], dom);
    }
}

/// [T3b-3] A chain certified at the snapshot holds at a view agreeing with it on the keys.
pub proof fn lemma_csl_chain_stable_same(v: MvccView, v2: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, sts: Seq<SecondaryLockStatus>, done: int)
    requires csl_chain(v, keys, start_ts, states, sts, done), forall|j: int| 0 <= j < keys.len() ==> key_same(v, v2, (#[trigger] keys[j]).0@),
    ensures csl_chain(v2, keys, start_ts, states, sts, done),
{
    assert forall|j: int| 0 <= j < done implies csl_key_outcome(v2, keys[j].0@, start_ts, states[j], states[j + 1], #[trigger] sts[j]) by {
        lemma_csl_outcome_stable_same(v, v2, keys[j].0@, start_ts, states[j], states[j + 1], sts[j]);
    }
}

/// `Collapse{c, k}`'s guard is the record itself (its transaction known: the store's facts).
pub proof fn lemma_collapse_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, c: int, above: int)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)),
        rolls_back(v, kb, c),
        plain_rollback(v, kb, c), // [T3b-3] an unprotected record (`collapse_prev_rollback` removes no other): not a fence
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
    // --- the guard: the record is the store's rollback `(c, k)`, of a known transaction ([T3b-3] not a fence: unprotected)
    assert(!s.fence.contains((c, k))) by { if s.fence.contains((c, k)) { assert(!plain_rollback(v, kof(k), c)); } }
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
        && s_.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by {} // [T4b]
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
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {
        if t2 == c && k2 == k {
            assert(!s_.rollback.contains((c, k)));
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {
        if t2 == c && k2 == k {
            assert(!s.fence.contains((c, k))); // [T3b-3] the collapsed record is unprotected: not a fence
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
            assert(write_at(v_, kof(k2), t2) == write_at(v, kof(k2), t2));
        }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s_.rollback.contains((t2, k2)) || s_.fence.contains((t2, k2)) by {
        if t2 == c && k2 == k {
            assert(!rolls_back(v_, kb, c));
        } else {
            assert(with_ts(kof(k2), t2) != p);
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i implies
        (#[trigger] s_.commits.dom().contains(t2) <==> s_.installed.dom().contains((t2, cfg.c[t2].primary)) || s_.decided.dom().contains(t2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.commits.dom().contains(t2) && s_.installed.dom().contains((t2, cfg.c[t2].primary)) implies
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
        && s_.locks[cfg.c[t2].primary] == t2 && s_.aborted.contains(t2) implies s_.gave_up.contains(t2) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies // [T4b] a prewrite record's kind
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
    // [T3b-4 step 2] a decided transaction keeps its primary's lock and minimum, or its record there
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {
        assert(s_.decided == s.decided && s_.locks == s.locks && s_.mins == s.mins && s_.installed == s.installed);
    }

    // ---- the view stays well formed (fewer records) ----
    assert forall|q: Seq<u8>| #[trigger] v_.write.dom().contains(q) implies v.write.dom().contains(q) && v_.write[q] == v.write[q] by {}
    // [T3b-5] the marks of the key's lock, if any: each names a non-plain record, not the collapsed plain one; the
    // protected records are as they were
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies lock_marks_ok(v_, q) by {
        assert(v.lock.dom().contains(q) && v_.lock[q] == v.lock[q]);
        assert(lock_marks_ok(v, q));
        let l = lock_of(v.lock[q]).unwrap();
        assert forall|j: int| 0 <= j < l.rollback_ts@.len() implies
            rolls_back(v_, q, (#[trigger] l.rollback_ts@[j]).0 as int) && !plain_rollback(v_, q, l.rollback_ts@[j].0 as int) by {
            let c2 = l.rollback_ts@[j].0 as int;
            assert(rolls_back(v, q, c2) && !plain_rollback(v, q, c2));
            assert(user_of(with_ts(q, c2)) == q && ts_of(with_ts(q, c2)) == Some(c2));
            assert(with_ts(q, c2) != p);
        }
        if l.use_async_commit {
            assert forall|c2: int| #[trigger] has_version(v_, q, c2) && c2 >= l.min_commit_ts.0
                && write_at(v_, q, c2).unwrap().write_type == WriteType::Rollback && protected_write(write_at(v_, q, c2).unwrap())
                implies exists|j: int| 0 <= j < l.rollback_ts@.len() && (#[trigger] l.rollback_ts@[j]).0 as int == c2 by {
                assert(user_of(with_ts(q, c2)) == q && ts_of(with_ts(q, c2)) == Some(c2));
                assert(with_ts(q, c2) != p);
                assert(has_version(v, q, c2) && write_at(v, q, c2) == write_at(v_, q, c2));
            }
        }
    }
    // [T3b-5] a GC fence's target (a data version) is not the collapsed rollback record
    assert forall|q: Seq<u8>| #[trigger] v_.write.dom().contains(q) && write_of(v_.write[q]).unwrap().gc_fence is Some
        && write_of(v_.write[q]).unwrap().gc_fence.unwrap().0 != 0 implies
        fence_target(v_, user_of(q), ts_of(q).unwrap(), write_of(v_.write[q]).unwrap().gc_fence.unwrap().0 as int) by {
        let c2 = write_of(v.write[q]).unwrap().gc_fence.unwrap().0 as int;
        assert(fence_target(v, user_of(q), ts_of(q).unwrap(), c2));
        assert(with_ts(user_of(q), c2) != p);
    }
    // [PL-2] the collapsed record is unprotected: on a transaction's primary it is its client's give-up (`giveup_plain`)
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] plain_rollback(v_, kof(cfg.c[t2].primary), t2)
        implies s_.gave_up.contains(t2) by {
        let p2 = kof(cfg.c[t2].primary);
        axiom_with_ts(p2, t2);
        assert(with_ts(p2, t2) != p);
        assert(v_.write[with_ts(p2, t2)] == v.write[with_ts(p2, t2)]);
        assert(has_version(v, p2, t2) && write_at(v_, p2, t2) == write_at(v, p2, t2));
        assert(plain_rollback(v, p2, t2));
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2)
        && !rolls_back(v_, kof(cfg.c[t2].primary), t2) implies s_.gave_up.contains(t2) by {
        let p2 = kof(cfg.c[t2].primary);
        axiom_with_ts(p2, t2);
        if with_ts(p2, t2) == p { assert(p2 == kb && t2 == c); assert(plain_rollback(v, p2, t2)); }
        else { assert(has_version(v_, p2, t2) == has_version(v, p2, t2) && write_at(v_, p2, t2) == write_at(v, p2, t2)); }
    }
    // [PL-2] a protected record is not collapsed; the locks and `pushed` as they were
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] rolls_back(v, kb2, t2) && !plain_rollback(v, kb2, t2) implies rolls_back(v_, kb2, t2) && !plain_rollback(v_, kb2, t2) by {
        axiom_with_ts(kb2, t2);
        if with_ts(kb2, t2) == p { assert(kb2 == kb && t2 == c); }
        else { assert(v_.write[with_ts(kb2, t2)] == v.write[with_ts(kb2, t2)]); }
    }
    crate::ports::tikv::surface::couple::lemma_push_keep(cfg, i, v, s, v_, s_);
}

// ---------------------------------------------------------------------------------------------------
// The check of a transaction's status at its primary (`check_txn_status_lock_exists`): the TTL rollback, or the
// push of the lock's minimum; its outcome and the push's certificate
// ---------------------------------------------------------------------------------------------------

/// The lock has expired at the request's clock: `lock.ts.physical() + lock.ttl < current_ts.physical()`.
pub open spec fn expired(lock: Lock, current_ts: TimeStamp) -> bool {
    ((lock.ts.0 >> TSO_PHYSICAL_SHIFT_BITS) as int) + (lock.ttl as int) < ((current_ts.0 >> TSO_PHYSICAL_SHIFT_BITS) as int)
}

/// The check pushes the minimum: the lock carries one, the caller's timestamp is a real one (not the point-get
/// marker) and reaches the minimum.
pub open spec fn pushes(lock: Lock, caller_start_ts: TimeStamp) -> bool {
    lock.min_commit_ts.0 != 0 && caller_start_ts.0 != u64::MAX && caller_start_ts.0 >= lock.min_commit_ts.0
}

/// The minimum the push sets: `caller_start_ts + 1`, raised to `current_ts` if that is later.
pub open spec fn pushed_min(caller_start_ts: TimeStamp, current_ts: TimeStamp) -> TimeStamp {
    let n = TimeStamp((caller_start_ts.0 + 1) as u64);
    if n.0 < current_ts.0 { current_ts } else { n }
}

/// The lock after the push: the minimum alone changes.
pub open spec fn pushed_lock(lock: Lock, caller_start_ts: TimeStamp, current_ts: TimeStamp) -> Lock {
    Lock { min_commit_ts: pushed_min(caller_start_ts, current_ts), ..lock }
}

/// The reply's flag: the minimum is above the caller (the caller may bypass the transaction's locks), or the caller
/// is a point get.
pub open spec fn min_pushed_flag(lock: Lock, caller_start_ts: TimeStamp) -> bool {
    (caller_start_ts.0 != 0 && lock.min_commit_ts.0 > caller_start_ts.0) || caller_start_ts.0 == u64::MAX
}

/// The batch gained the rewritten lock record of `kb` alone.
pub open spec fn push_batch(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, l2: Lock) -> bool {
    let n = old.len() as int;
    &&& new.len() == n + 1 && new == old.push(new[n])
    &&& new[n] is Put && new[n]->Put_0@ == CF_LOCK@ && new[n]->Put_1.0@ == kb && lock_of(new[n]->Put_2@) == Some(l2)
}

/// The bytes a push charges the batch at most: the lock record (its overhead, the primary, the short value).
pub open spec fn push_cost(kb: Seq<u8>, lock: Lock) -> int {
    cf_size(CF_LOCK) + kb.len() + LOCK_BYTES_OVERHEAD + lock.primary@.len() + short_len(lock.short_value)
}

/// What `check_txn_status_lock_exists` reports of the primary `kb`, locked by `start_ts` (`coupling.md` §3): the
/// TTL rollback (`TtlExpire`: `rollback_lock` with the collapse), or the transaction uncommitted: its minimum pushed
/// (the lock rewritten) or the lock as it was, with the reply's bypass flag.
pub open spec fn lock_exists_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, current_ts: TimeStamp, caller_start_ts: TimeStamp,
    old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>)) -> bool
{
    let lock = lock_at(v, kb).unwrap();
    match r.0 {
        // [T3b-4 step 2b-3] an async lock is never rolled back or pushed here (TiKV: "rollback of async-commit locks
        // are done during ResolveLock"): the status is `uncommitted`, nothing written — a stutter
        TxnStatus::TtlExpire => !lock.use_async_commit && expired(lock, current_ts) && rollback_outcome(v, kb, start_ts, false, true, old, new, r.1),
        TxnStatus::Uncommitted { lock: l2, min_commit_ts_pushed } => {
            if lock.use_async_commit {
                &&& r.1 is None && l2 == lock && new == old && !min_commit_ts_pushed
            } else {
                &&& !expired(lock, current_ts) && r.1 is None
                &&& if pushes(lock, caller_start_ts) {
                    l2 == pushed_lock(lock, caller_start_ts, current_ts) && push_batch(old.modifies@, new.modifies@, kb, l2)
                } else {
                    l2 == lock && new == old
                }
                &&& min_commit_ts_pushed == min_pushed_flag(l2, caller_start_ts)
            }
        },
        // [T4c] the transaction's pessimistic lock unlocked alone: stale (a lock-with-conflict over a decided
        // transaction, the status its record's) or expired under `resolving_pessimistic_lock` (`PessimisticRollBack`)
        _ => is_pess_lock(lock) && r.1 is Some && pess_unlock(kb, start_ts, old, new, r.1.unwrap()),
    }
}

/// [T4c] The transaction's pessimistic lock on `kb` deleted with no record (TiKV's pessimistic rollback inside the
/// abort-side commands): the released lock and the batch's one CF_LOCK deletion.
pub open spec fn pess_unlock(kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, rel: ReleasedLock) -> bool {
    &&& rel.start_ts == start_ts && rel.commit_ts.0 == 0 && rel.key.0@ == kb
    &&& appended_del(old, new, CF_LOCK, kb)
}

/// [T4c] What `check_txn_status_from_pessimistic_primary_lock` reports of the transaction's own pessimistic lock on
/// `kb`: unlocked alone (stale, or expired under `resolving_pessimistic_lock`), rolled back (expired otherwise:
/// `rollback_lock`), or nothing while the lock is alive (the caller goes on to the push).
pub open spec fn pess_primary_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, current_ts: TimeStamp, resolving: bool,
    old: MvccTxn, new: MvccTxn, r: (Option<TxnStatus>, Option<ReleasedLock>)) -> bool
{
    let lock = lock_at(v, kb).unwrap();
    ||| r.0 is Some && r.1 is Some && pess_unlock(kb, start_ts, old, new, r.1.unwrap()) && !(r.0.unwrap() is TtlExpire)
        && !(r.0.unwrap() is Uncommitted)
    ||| r.0 is Some && r.0.unwrap() is TtlExpire && expired(lock, current_ts) && rollback_outcome(v, kb, start_ts, true, true, old, new, r.1)
    ||| r.0 is None && r.1 is None && !expired(lock, current_ts) && new == old
}

/// What `CheckTxnStatus` reports of the primary `kb` (`coupling.md` §3): with the transaction's lock,
/// `lock_exists_outcome`; without it, the missing-lock reading (a protected rollback if asked for, an error
/// otherwise), nothing released.
pub open spec fn check_outcome(v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, current_ts: TimeStamp, caller_start_ts: TimeStamp,
    rollback_if_not_exist: bool, resolving: bool, old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>)) -> bool
{
    if cu_own(v, kb, lock_ts) {
        lock_exists_outcome(v, kb, lock_ts, current_ts, caller_start_ts, old, new, r)
    } else {
        r.1 is None && missing_lock_outcome(v, kb, lock_ts, MissingLockAction::rollback_spec(rollback_if_not_exist), resolving, old, new, r.0)
    }
}

/// The view after the push: the lock record rewritten.
pub open spec fn push_view(v: MvccView, kb: Seq<u8>, b: Seq<u8>) -> MvccView {
    MvccView { lock: v.lock.insert(kb, b), ..v }
}

pub open spec fn push_label(t: int, lower: int) -> TLabel {
    TLabel { action: Action::PushMin { txn: t, lower }, ev: Ev { begun: true, ..no_ev() } }
}

/// The certificate of a push (roadmap §3.4): the lock on `t`'s primary is `t`'s, so `t` is pending (its primary's
/// records: not committed; the Couple's invariant: not aborted) and holds its primary; the new record's minimum
/// is at least the old one's; `PushMin{t, lower}` with `lower` the new record's minimum holds of the projection,
/// the rewritten record carries the Couple to the action's effect, and the view stays well formed.
pub proof fn lemma_push_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, lock: Lock, l2: Lock, b: Seq<u8>)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, lock.ts.0 as int), kid(kb) == cfg.c[lock.ts.0 as int].primary,
        lock_at(v, kb) == Some(lock), !lock.use_async_commit, // [T3b-2] a classic lock is pushed (its minimum is not a spec `mins` entry)
        !is_pess_lock(lock), // [T4b] a pessimistic lock's push is physical only (pessimistic.md §4)
        l2 == (Lock { min_commit_ts: l2.min_commit_ts, ..lock }), lock_floor(l2) >= lock_floor(lock),
        lock_of(b) == Some(l2),
    ensures ({
        let t = lock.ts.0 as int;
        let lower = lock_floor(l2);
        let s_ = local_apply(cfg, s, push_label(t, lower).ev, Action::PushMin { txn: t, lower });
        &&& local_cert(cfg, i, s, s_, push_label(t, lower))
        &&& couple(cfg, i, push_view(v, kb, b), s_)
        &&& store_facts(cfg, i, s_)
        &&& view_ok(push_view(v, kb, b))
        &&& s_ == (Proj { pushed: s.pushed.insert(t, lower), lock_min: s.lock_min.insert(kid(kb), lower), ..s })
    }),
{
    let t = lock.ts.0 as int;
    let k = kid(kb);
    let lower = lock_floor(l2);
    let ev = push_label(t, lower).ev;
    let a = Action::PushMin { txn: t, lower };
    let s_ = local_apply(cfg, s, ev, a);
    let v_ = push_view(v, kb, b);
    assert(kof(k) == kb);
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert(primary_home(cfg, t) == i);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    // --- the facts read, in the projection's terms
    assert(lock_at(v, kof(k)) is Some);
    assert(s.locks.dom().contains(k));
    assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
    assert(s.locks[k] == t);
    assert(s.lock_min.dom().contains(k) && s.lock_min[k] == lock_floor(lock));
    assert(!s.installed.dom().contains((t, k)));
    assert(!s.commits.dom().contains(t)); // [PL-2] uncommitted is all the push asks (aborted or not)
    assert(!s.pess.dom().contains(k)); // [T4b-3c] the guard's: not a pessimistic lock (the Couple's mark)
    // --- the guard and the effect
    assert(local_guard(cfg, i, s, ev, a));
    assert(s_ == (Proj { pushed: s.pushed.insert(t, lower), lock_min: s.lock_min.insert(k, lower), ..s }));
    // --- the view after: the lock on `kb` is `l2`, the others as they were; the records untouched
    assert(lock_at(v_, kb) == Some(l2));
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    assert(v_.write == v.write);
    assert forall|kb2: Seq<u8>, c: int| #[trigger] write_at(v_, kb2, c) == write_at(v, kb2, c) by {}
    assert forall|kb2: Seq<u8>, c: int| #[trigger] has_version(v_, kb2, c) == has_version(v, kb2, c) by {}
    assert forall|kb2: Seq<u8>, t2: int, c: int| #[trigger] installs(v_, kb2, t2, c) == installs(v, kb2, t2, c) by {}
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] rolls_back(v_, kb2, t2) == rolls_back(v, kb2, t2) by {}
    assert(lock_txn(l2) == t && is_data_lock(l2) == is_data_lock(lock));
    assert(!s.mins.dom().contains(k)); // [T3b-2] the record is classic: no minimum recorded at the key (the Couple)
    assert(!l2.use_async_commit);

    // ---- the Couple, clause by clause ----
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) implies
        s_.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s_.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by { // [T4b]
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s_.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        if s.installed.dom().contains((t2, k2)) {
            let c3 = choose|c3: int| #[trigger] installs(v, kof(k2), t2, c3);
            assert(installs(v_, kof(k2), t2, c3));
        } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
            let c3 = choose|c3: int| #[trigger] installs(v_, kof(k2), t2, c3);
            assert(installs(v, kof(k2), t2, c3));
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        s_.installed.dom().contains((t2, k2)) && s_.installed[(t2, k2)] == c2 by { assert(installs(v, kof(k2), t2, c2)); }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s_.rollback.contains((t2, k2)) || s_.fence.contains((t2, k2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i implies
        (#[trigger] s_.commits.dom().contains(t2) <==> s_.installed.dom().contains((t2, cfg.c[t2].primary)) || s_.decided.dom().contains(t2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.commits.dom().contains(t2) && s_.installed.dom().contains((t2, cfg.c[t2].primary)) implies
        s_.commits[t2] == s_.installed[(t2, cfg.c[t2].primary)] by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s_.aborted.contains(t2) by { assert(rolls_back(v, kof(cfg.c[t2].primary), t2)); }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c2: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c2) && c2 > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        if !rolls_back(v, p2, t2) {
            let c3 = choose|c3: int| #[trigger] has_version(v, p2, c3) && c3 > t2;
            assert(has_version(v_, p2, c3));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.locks.dom().contains(cfg.c[t2].primary)
        && s_.locks[cfg.c[t2].primary] == t2 && s_.aborted.contains(t2) implies s_.gave_up.contains(t2) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies // [T4b] a prewrite record's kind
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s_.locks[k2]].data_keys.contains(k2)) by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); assert(lock_at(v, kof(k2)) == Some(lock)); }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by { assert(installs(v, kof(k2), t2, c2)); }

    // ---- the store's facts survive (the locks, the records as they were) ----
    assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies
        tx_known(cfg, s_.locks[k2])
        && !s_.installed.dom().contains((s_.locks[k2], k2))
        && (k2 == cfg.c[s_.locks[k2]].primary ==> !s_.rollback.contains((s_.locks[k2], k2))) by {}
    // [T3b-4 step 2] a decided transaction keeps its primary's lock and minimum, or its record there
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {
        assert(s_.decided == s.decided && s_.locks == s.locks && s_.mins == s.mins && s_.installed == s.installed);
    }

    // ---- the view stays well formed: the new record's fields are the old one's, but the minimum ----
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies is_encoded(q) && {
        let l3 = lock_of(v_.lock[q]);
        &&& l3 is Some
        &&& l3.unwrap().lock_type != LockType::Shared
        &&& (l3.unwrap().lock_type == LockType::Pessimistic ==>
            !l3.unwrap().use_async_commit && l3.unwrap().for_update_ts.0 >= l3.unwrap().ts.0) // [T4c] the widened view
        &&& (l3.unwrap().lock_type != LockType::Pessimistic ==> l3.unwrap().for_update_ts.0 == 0 || l3.unwrap().for_update_ts.0 >= l3.unwrap().ts.0)
        &&& !l3.unwrap().use_one_pc
        &&& lock_marks_ok(v_, q) // [T3b-5]
        &&& l3.unwrap().last_change == LastChange::Unknown
        &&& l3.unwrap().generation == 0
        &&& short_len(l3.unwrap().short_value) <= 255
        &&& l3.unwrap().ts.0 > 0
        &&& l3.unwrap().ttl < TTL_BOUND
        &&& (l3.unwrap().use_async_commit ==> l3.unwrap().min_commit_ts.0 > l3.unwrap().ts.0)
    } by {
        if q == kb {
            assert(v_.lock[kb] == b); assert(v.lock.dom().contains(kb));
            // [T3b-5] a classic lock carries no marks (`view_ok`), and the pushed record keeps the lock's list
            assert(lock_marks_ok(v, kb));
            assert(lock_of(v.lock[kb]) == Some(lock));
            assert(lock.rollback_ts@.len() == 0);
            assert(lock_of(v_.lock[kb]) == Some(l2));
            lemma_lock_marks_classic(v_, kb);
        } else {
            assert(v.lock.dom().contains(q));
            assert(key_same(v, v_, q));
            lemma_lock_marks_of_key_same(v, v_, q);
        }
    }
    crate::ports::tikv::surface::couple::lemma_giveup_keep_writes(cfg, i, v, s, v_, s_); // [PL-2]
    // [PL-2] the pushed transaction holds its primary with the pushed (prewrite) lock; the others as they were
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.pushed.dom().contains(t2) implies
        (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && !s_.pess.dom().contains(cfg.c[t2].primary))
        || s_.commits.dom().contains(t2)
        || (rolls_back(v_, kof(cfg.c[t2].primary), t2) && !plain_rollback(v_, kof(cfg.c[t2].primary), t2)) by {
        if t2 != t {
            assert(s.pushed.dom().contains(t2));
            assert(v_.write == v.write);
            assert(rolls_back(v_, kof(cfg.c[t2].primary), t2) == rolls_back(v, kof(cfg.c[t2].primary), t2));
            assert(plain_rollback(v_, kof(cfg.c[t2].primary), t2) == plain_rollback(v, kof(cfg.c[t2].primary), t2));
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The facts the certificates read, through the Couple (the composition's obligations, `coupling.md` §5)
// ---------------------------------------------------------------------------------------------------



/// A key's lock is consistent with its records (`store_facts`: a locker has no record installed on its key).
/// [T4c] The check's store fact at the transaction's lock on its primary: the lock names the key (the Couple's clause on a
/// transaction's primary).
pub proof fn lemma_pess_primary_named(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, t: TimeStamp)
    requires couple(cfg, i, v, s), is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, t.0 as int), kid(kb) == cfg.c[t.0 as int].primary,
    ensures lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == t ==>
        crate::ports::tikv::surface::codec::enc_key(lock_at(v, kb).unwrap().primary@) == kb,
{
    let k = kid(kb);
    assert(kof(k) == kb);
    if lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == t {
        assert(lock_at(v, kof(k)) is Some);
        assert(s.locks.dom().contains(k));
        assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
    }
}

/// [T4c] `check_secondary_locks`' store fact: the transaction's own pessimistic lock on a key carries no record of it
/// there (no commit record: `store_facts`; no rollback: the Couple).
pub proof fn lemma_csl_pess_clean_of(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, start_ts: TimeStamp)
    requires view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s), is_encoded(kb), mine(cfg, i, kid(kb)),
    ensures crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_pess_clean(v, kb, start_ts),
{
    let k = kid(kb);
    let t = start_ts.0 as int;
    assert(kof(k) == kb);
    if lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts && lock_at(v, kb).unwrap().lock_type == LockType::Pessimistic {
        assert(lock_at(v, kof(k)) is Some);
        assert(s.locks.dom().contains(k));
        assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()) && s.locks[k] == t);
        assert(s.pess.dom().contains(k));
        assert(!rolls_back(v, kb, t));
        assert(!s.installed.dom().contains((t, k)));
        assert forall|c: int| #[trigger] has_version(v, kb, c) implies write_at(v, kb, c).unwrap().start_ts.0 as int != t by {
            if write_at(v, kb, c).unwrap().start_ts.0 as int == t {
                if write_at(v, kb, c).unwrap().write_type == WriteType::Rollback {
                    lemma_rollback_own_ts(v, kb, c);
                    assert(rolls_back(v, kb, t));
                } else {
                    assert(installs(v, kof(k), t, c));
                }
            }
        }
    }
}

/// [T4c] `csl_pess_clean` reads the key alone.
pub proof fn lemma_csl_pess_clean_same(v: MvccView, v2: MvccView, kb: Seq<u8>, start_ts: TimeStamp)
    requires crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_pess_clean(v, kb, start_ts), key_same(v, v2, kb),
    ensures crate::ports::tikv::storage::txn::commands::check_secondary_locks::csl_pess_clean(v2, kb, start_ts),
{
    let t = start_ts.0 as int;
    assert(lock_at(v2, kb) == lock_at(v, kb));
    if lock_at(v2, kb) is Some && lock_at(v2, kb).unwrap().ts == start_ts && lock_at(v2, kb).unwrap().lock_type == LockType::Pessimistic {
        assert(no_record(v, kb, t));
        assert(rolls_back(v2, kb, t) == rolls_back(v, kb, t));
        assert forall|c: int| #[trigger] has_version(v2, kb, c) implies write_at(v2, kb, c).unwrap().start_ts.0 as int != t by {
            assert(has_version(v, kb, c));
        }
    }
}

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

/// [T3b-5 step 3c (C)] A `rollback_batch_norec`'s effect: the lock gone (and the long value), the collapse if any, no record.
pub proof fn lemma_rollback_batch_norec_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, b: Seq<u8>, del_val: bool, collapsed: Option<int>)
    requires rollback_batch_norec(old, new, kb, t, del_val, collapsed),
    ensures view_after(v0, new) == abort_collapse_view(view_after(v0, old), kb, t, b, false, true, del_val, collapsed),
{
    let n = old.len() as int;
    let suf = new.skip(n);
    let V = view_after(v0, old);
    assert(new =~= old + suf);
    lemma_view_after_append(v0, old, suf);
    assert(suf.take(0) =~= Seq::<Modify>::empty());
    assert(view_after(V, suf.take(0)) == V);
    let jc = n + (if del_val { 1int } else { 0int });
    let jl = jc + (if collapsed is Some { 1int } else { 0int });
    let v1 = if del_val {
        lemma_view_after_take_step(V, suf, 0);
        lemma_apply_del_default(V, suf[0], kb, t);
        view_after(V, suf.take(1))
    } else { V };
    let a0 = if del_val { 1int } else { 0int };
    assert(v1 == view_after(V, suf.take(a0)));
    assert(v1 == (MvccView { default: if del_val { V.default.remove(with_ts(kb, t)) } else { V.default }, ..V }));
    let v3 = if collapsed is Some {
        lemma_view_after_take_step(V, suf, a0);
        assert(suf[a0] == new[jc]);
        lemma_apply_del_write(v1, suf[a0], kb, collapsed.unwrap());
        view_after(V, suf.take(a0 + 1))
    } else { v1 };
    let a2 = a0 + (if collapsed is Some { 1int } else { 0int });
    assert(v3 == view_after(V, suf.take(a2)));
    lemma_view_after_take_step(V, suf, a2);
    assert(suf[a2] == new[jl]);
    lemma_apply_unlock(v3, suf[a2], kb);
    assert(suf.take(a2 + 1) =~= suf);
    let v4 = view_after(V, suf);
    assert(v4 == (MvccView { lock: v3.lock.remove(kb), ..v3 }));
    assert(v4 == abort_collapse_view(V, kb, t, b, false, true, del_val, collapsed));
}

/// [T3b-5 step 3c (C)] A `rollback_put_norec`'s effect: the collapse if any, nothing else.
pub proof fn lemma_rollback_put_norec_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, collapsed: Option<int>)
    requires rollback_put_norec(old, new, kb, collapsed),
    ensures view_after(v0, new) == (if collapsed is Some { collapse_view(view_after(v0, old), kb, collapsed.unwrap()) } else { view_after(v0, old) }),
{
    let n = old.len() as int;
    let V = view_after(v0, old);
    if collapsed is Some {
        assert(new.drop_last() =~= old);
        assert(new.last() == new[n]);
        lemma_apply_del_write(V, new[n], kb, collapsed.unwrap());
    } else {
        assert(new =~= old);
    }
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
    ensures view_after(v0, new) == abort_collapse_view(mark_view_opt(view_after(v0, old), kb, rb_mark(old, new, kb, collapsed)), kb, t,
        new.last()->Put_2@, true, false, false, collapsed), // [T3b-5 step 3c-ii] the mark between the collapse and the record
{
    let n = old.len() as int;
    let suf = new.skip(n);
    let V = view_after(v0, old);
    let mk = rb_mark(old, new, kb, collapsed);
    let jc = if collapsed is Some { 1int } else { 0int };
    let m = if mk is Some { 1int } else { 0int };
    assert(new =~= old + suf);
    lemma_view_after_append(v0, old, suf);
    assert(suf.take(0) =~= Seq::<Modify>::empty());
    let b = new.last()->Put_2@;
    // the collapse, if any
    if collapsed is Some {
        lemma_view_after_take_step(V, suf, 0);
        lemma_apply_del_write(V, suf[0], kb, collapsed.unwrap());
    }
    let v1 = view_after(V, suf.take(jc));
    assert(v1 == (if collapsed is Some { MvccView { write: V.write.remove(with_ts(kb, collapsed.unwrap())), ..V } } else { V }));
    // the mark, if any
    if mk is Some {
        lemma_view_after_take_step(V, suf, jc);
        assert(suf[jc] == new[n + jc]);
        lemma_apply_put_lock(v1, suf[jc], kb);
    }
    let v2 = view_after(V, suf.take(jc + m));
    assert(v2 == mark_view_opt(v1, kb, mk));
    // the record
    lemma_view_after_take_step(V, suf, jc + m);
    assert(suf[jc + m] == new.last());
    lemma_apply_put_rollback(v2, suf[jc + m], kb, t);
    assert(suf.take(jc + m + 1) =~= suf);
    let vf = view_after(V, suf);
    let target = abort_collapse_view(mark_view_opt(V, kb, mk), kb, t, b, true, false, false, collapsed);
    if collapsed is Some {
        let c = collapsed.unwrap();
        axiom_with_ts(kb, c);
        axiom_with_ts(kb, t);
        assert(ts_of(with_ts(kb, c)) == Some(c) && ts_of(with_ts(kb, t)) == Some(t));
        assert(with_ts(kb, c) != with_ts(kb, t));
        assert(vf.write =~= target.write);
    }
    assert(vf.lock =~= target.lock);
    assert(vf.default =~= target.default);
    assert(vf.write =~= target.write);
    assert(vf == target);
}

/// [T3b-5 step 3c-ii] A lock put's effect: the lock record rewritten.
pub proof fn lemma_apply_put_lock(v: MvccView, m: Modify, kb: Seq<u8>)
    requires is_put_lock(m, kb),
    ensures apply_modify(v, m) == push_view(v, kb, m->Put_2@),
{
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
/// [T3b-4 step 2b-3] The transaction's own async lock at `kb` (its minimum recorded): what the resolver rolls back at
/// the primary under the fence alone.
pub open spec fn async_own(v: MvccView, kb: Seq<u8>, t: int) -> bool {
    lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t && lock_at(v, kb).unwrap().use_async_commit
}

/// The evidence a rollback at `kb` carries: at the primary the transaction begun — and, [T3b-4 step 2b-3] when the
/// primary's lock is the transaction's own async one, that it is fenced (the resolver's knowledge: a secondary's
/// fence record); elsewhere the decision against it.
/// [C-2] At the primary, the store's abort authority (`decided_against`: `CheckTxnStatus` wrote or found the rollback
/// record — the resolver's evidence that survives the transaction's own late async prewrite) makes the rollback a
/// `ResolveAbort`; the fence claim is made only without it.
/// [PL-2] `g`: the rollback is an unprotected one over a missing lock (`cleanup(.., protect_rollback = false)` without
/// the transaction's lock: `rb_gives_up`), the only one that leaves an unprotected record on a primary. Its
/// `AbortPrimary` records that the client gave the transaction up (`Ev::gave_up`) when the transaction was not aborted
/// before: the resolvers roll a primary back only after its abort, or over its lock (a protected record).
pub open spec fn abort_ev(cfg: TCfg, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, t: int, g: bool) -> Ev {
    let auth = replay(log).abort_auth.contains(t);
    if kid(kb) == cfg.c[t].primary { Ev { begun: true, decided_against: auth, fenced: async_own(v, kb, t) && !auth, above_sp: true, gave_up: g, ..no_ev() } } else { Ev { decided_against: true, ..no_ev() } } // [GC] at the primary: above the safe point (`begun`)
}

/// [PL-2] A rollback of `start_ts` at `kb` gives the transaction up: unprotected (`collapse_missing`, the
/// `cleanup(.., false)` callers) and over a missing lock.
pub open spec fn rb_gives_up(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_missing: bool) -> bool {
    collapse_missing && !cu_own(v, kb, start_ts)
}

/// The lock on `kb` is the transaction's own.
pub open spec fn cu_own(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp) -> bool {
    lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts
}

/// The witness of a rollback shape's batch: the long value's deletion and the collapse (`false, None` when the
/// batch wrote no record).
pub open spec fn rb_witness(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool, old: MvccTxn, new: MvccTxn) -> (bool, Option<int>) {
    let t = start_ts.0 as int;
    if rolls_back(v, kb, t) {
        (false, None)
    } else if rb_norec(v, kb, start_ts, collapse_missing) {
        // [T3b-5 step 3c (C)] no record: the lock's deletion and the collapse, or the collapse alone
        if cu_own(v, kb, start_ts) {
            let lock = lock_at(v, kb).unwrap();
            choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch_norec(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
                && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
                && (collapsed is Some ==> collapse_own && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
        } else {
            (false, choose|collapsed: Option<int>| #[trigger] rollback_put_norec(old.modifies@, new.modifies@, kb, collapsed)
                && (collapsed is Some ==> rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap())))
        }
    } else if cu_own(v, kb, start_ts) {
        let lock = lock_at(v, kb).unwrap();
        choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
            && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
            && (collapsed is Some ==> collapse_own && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
    } else {
        (false, choose|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
            && (collapsed is Some ==> collapse_missing && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
            && mark_ok(v, kb, t, !collapse_missing && marks(v, kb, t) && !has_version(v, kb, t), rb_mark(old.modifies@, new.modifies@, kb, collapsed)))
    }
}

/// [T3b-5 step 3c-ii] The mark the shape's batch wrote (the missing-lock path alone; never with the transaction's own lock).
pub open spec fn rb_mark_of(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool, old: MvccTxn, new: MvccTxn) -> Option<Seq<u8>> {
    if cu_own(v, kb, start_ts) || rolls_back(v, kb, start_ts.0 as int) || rb_norec(v, kb, start_ts, collapse_missing) { None }
    else { rb_mark(old.modifies@, new.modifies@, kb, rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new).1) }
}

/// The record's bytes the batch wrote (meaningful when it wrote one).
pub open spec fn rb_bytes(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool, old: MvccTxn, new: MvccTxn) -> Seq<u8> {
    if cu_own(v, kb, start_ts) { rollback_batch_bytes(old.modifies@, new.modifies@, rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new).0) }
    else { new.modifies@.last()->Put_2@ }
}

/// How many stages the rollback is: none (a duplicate without the lock; [T3b-5 step 3c (C)] a missing lock under the
/// unprotected action over another transaction's commit record, nothing to collapse), the rollback (or, without a
/// record: the collapse alone, or the lock's release as two segments), and the collapse of an earlier rollback.
pub open spec fn rb_stages(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool, old: MvccTxn, new: MvccTxn) -> int {
    let t = start_ts.0 as int;
    let w = rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new);
    if !cu_own(v, kb, start_ts) && rolls_back(v, kb, t) { 0 }
    else if !cu_own(v, kb, start_ts) && rb_norec(v, kb, start_ts, collapse_missing) { if w.1 is Some { 1 } else { 0 } }
    else if w.1 is Some { 2 }
    else { 1 }
}

/// [T3b-5 step 3c (C)] How many segments the first `j` stages are: the own lock's release without a record is two
/// (`ResolveAbort{t, k}`, then `Collapse{t, k}`), every other stage one.
pub open spec fn rb_segs(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool, old: MvccTxn, new: MvccTxn, j: int) -> int {
    if j <= 0 { 0 }
    else if cu_own(v, kb, start_ts) && rb_norec(v, kb, start_ts, collapse_missing) { j + 1 }
    else { j }
}

/// The view after the first `j` stages.
pub open spec fn rb_view(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool, old: MvccTxn, new: MvccTxn, j: int) -> MvccView {
    let t = start_ts.0 as int;
    let w = rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new);
    let norec = rb_norec(v, kb, start_ts, collapse_missing); // [T3b-5 step 3c (C)]
    if norec && !cu_own(v, kb, start_ts) {
        if j <= 0 { v } else { collapse_view(v, kb, w.1.unwrap()) }
    } else {
        let vm = mark_view_opt(v, kb, rb_mark_of(v, kb, start_ts, collapse_own, collapse_missing, old, new)); // [T3b-5 step 3c-ii]
        let v1 = abort_view(vm, kb, t, rb_bytes(v, kb, start_ts, collapse_own, collapse_missing, old, new), !rolls_back(v, kb, t) && !norec, cu_own(v, kb, start_ts), w.0);
        if j <= 0 { v } else if j == 1 { v1 } else { collapse_view(v1, kb, w.1.unwrap()) }
    }
}

/// The log after the first `j` stages ([T3b-5 step 3c (C)]: without a record, the own lock's stage is the rollback's
/// segment followed by its entry's collapse; the missing lock's is the collapse of the earlier rollback alone).
pub open spec fn rb_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool,
    old: MvccTxn, new: MvccTxn, j: int) -> Seq<Entry>
{
    let t = start_ts.0 as int;
    let k = kid(kb);
    let w = rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new);
    let norec = rb_norec(v, kb, start_ts, collapse_missing);
    let la = action_seg(cfg, log, abort_label(cfg, k, t, abort_ev(cfg, log, v, kb, t, rb_gives_up(v, kb, start_ts, collapse_missing))));
    let l1 = if norec && !cu_own(v, kb, start_ts) { action_seg(cfg, log, collapse_label(k, w.1.unwrap())) }
        else if norec { action_seg(cfg, la, collapse_label(k, t)) }
        else { la };
    if j <= 0 { log } else if j == 1 { l1 } else { action_seg(cfg, l1, collapse_label(k, w.1.unwrap())) }
}

/// The schedule after `n` store segments (at most three: [T3b-5 step 3c (C)] the own lock's release without a record is
/// two, its earlier rollback's collapse a third; spelled out, so that no unfolding is needed).
pub open spec fn cleanup_sched(sched: Seq<int>, n: int) -> Seq<int> {
    if n <= 0 { sched } else if n == 1 { sched.push(0) } else if n == 2 { sched.push(0).push(0) } else { sched.push(0).push(0).push(0) }
}

// the cleanup's reading of the rollback shape: the collapse iff the rollback is not protected
pub open spec fn cu_witness(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn) -> (bool, Option<int>) {
    rb_witness(v, kb, start_ts, !protect, !protect, old, new)
}
pub open spec fn cu_stages(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn) -> int {
    rb_stages(v, kb, start_ts, !protect, !protect, old, new)
}

/// [T3b-5 step 3c (C)] The segments of all the cleanup's stages.
pub open spec fn cu_segs(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn) -> int {
    rb_segs(v, kb, start_ts, !protect, !protect, old, new, cu_stages(v, kb, start_ts, protect, old, new))
}
pub open spec fn cleanup_view(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn, j: int) -> MvccView {
    rb_view(v, kb, start_ts, !protect, !protect, old, new, j)
}
pub open spec fn cleanup_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn, j: int) -> Seq<Entry> {
    rb_log(cfg, log, v, kb, start_ts, !protect, !protect, old, new, j)
}

/// The witness has the properties the outcome states.
pub proof fn lemma_rb_witness(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool, old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires rollback_shape_outcome(v, kb, start_ts, collapse_own, collapse_missing, old, new, r), !rolls_back(v, kb, start_ts.0 as int),
    ensures ({
        let t = start_ts.0 as int;
        let w = rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new);
        let norec = rb_norec(v, kb, start_ts, collapse_missing);
        &&& w.1 is Some ==> rolls_back(v, kb, w.1.unwrap()) && w.1.unwrap() < t && plain_rollback(v, kb, w.1.unwrap())
        // [T3b-5 step 3c (C)] without a record: the lock's release (the long value's deletion as the lock says) and the collapse,
        // or the collapse alone
        &&& norec && cu_own(v, kb, start_ts) ==> rollback_batch_norec(old.modifies@, new.modifies@, kb, t, w.0, w.1)
            && w.0 == (lock_at(v, kb).unwrap().short_value is None && lock_at(v, kb).unwrap().lock_type == LockType::Put)
        &&& norec && !cu_own(v, kb, start_ts) ==> rollback_put_norec(old.modifies@, new.modifies@, kb, w.1) && !w.0
        &&& !norec ==> {
            &&& cu_own(v, kb, start_ts) ==> rollback_batch(old.modifies@, new.modifies@, kb, t, w.0, w.1)
            &&& !cu_own(v, kb, start_ts) ==> rollback_put(old.modifies@, new.modifies@, kb, t, w.1) && !w.0
            &&& rollback_bytes_ok(rb_bytes(v, kb, start_ts, collapse_own, collapse_missing, old, new), t)
            &&& rb_put_ok(v, kb, t, rb_bytes(v, kb, start_ts, collapse_own, collapse_missing, old, new)) // [T3b-5 step 3c]
            // [T3b-5 step 3c-ii] the mark, and the record's protection at a free slot (the missing-lock path)
            &&& !cu_own(v, kb, start_ts) ==> mark_ok(v, kb, t, !collapse_missing && marks(v, kb, t) && !has_version(v, kb, t),
                rb_mark_of(v, kb, start_ts, collapse_own, collapse_missing, old, new))
            &&& !cu_own(v, kb, start_ts) && !has_version(v, kb, t) ==>
                (protected_write(write_of(rb_bytes(v, kb, start_ts, collapse_own, collapse_missing, old, new)).unwrap()) <==> !collapse_missing)
            // [PL-2] over the transaction's own lock: protected iff the lock names the key as its primary
            &&& cu_own(v, kb, start_ts) && !has_version(v, kb, t) ==>
                (protected_write(write_of(rb_bytes(v, kb, start_ts, collapse_own, collapse_missing, old, new)).unwrap()) <==> own_protected(v, kb))
        }
    }),
{
    let t = start_ts.0 as int;
    let w = rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new);
    if rb_norec(v, kb, start_ts, collapse_missing) {
        // [T3b-5 step 3c (C)]
        if cu_own(v, kb, start_ts) {
            let lock = lock_at(v, kb).unwrap();
            assert(has_version(v, kb, t) && !own_protected(v, kb));
            assert(exists|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch_norec(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
                && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
                && (collapsed is Some ==> collapse_own && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap())));
            assert(rollback_batch_norec(old.modifies@, new.modifies@, kb, t, w.0, w.1));
        } else {
            assert(has_version(v, kb, t) && collapse_missing);
            assert(exists|collapsed: Option<int>| #[trigger] rollback_put_norec(old.modifies@, new.modifies@, kb, collapsed)
                && (collapsed is Some ==> rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap())));
            assert(rollback_put_norec(old.modifies@, new.modifies@, kb, w.1));
        }
    } else if cu_own(v, kb, start_ts) {
        assert(!(has_version(v, kb, t) && !own_protected(v, kb)));
        let lock = lock_at(v, kb).unwrap();
        assert(exists|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
            && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
            && (collapsed is Some ==> collapse_own && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap())));
        assert(rollback_batch(old.modifies@, new.modifies@, kb, t, w.0, w.1));
        let n = old.modifies@.len() as int;
        let j = n + (if w.0 { 1int } else { 0int });
        assert(is_put_rollback(new.modifies@[j], kb, t));
        assert(rb_put_ok(v, kb, t, rollback_batch_bytes(old.modifies@, new.modifies@, w.0)));
        // [PL-2] the outcome's protection clause, at the witness (the deletion flag is the lock's)
        assert(!has_version(v, kb, t) ==> (protected_write(write_of(rollback_batch_bytes(old.modifies@, new.modifies@, w.0)).unwrap()) <==> own_protected(v, kb)));
    } else {
        assert(!(has_version(v, kb, t) && collapse_missing));
        assert(exists|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
            && (collapsed is Some ==> collapse_missing && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
            && mark_ok(v, kb, t, !collapse_missing && marks(v, kb, t) && !has_version(v, kb, t), rb_mark(old.modifies@, new.modifies@, kb, collapsed)));
        assert(rollback_put(old.modifies@, new.modifies@, kb, t, w.1));
        let n = old.modifies@.len() as int;
        let jc = n + (if w.1 is Some { 1int } else { 0int });
        let j = jc + (if rb_mark(old.modifies@, new.modifies@, kb, w.1) is Some { 1int } else { 0int });
        assert(is_put_rollback(new.modifies@[j], kb, t));
        assert(new.modifies@[j] == new.modifies@.last());
    }
}

/// The segments of a rollback, folded into the log stage by stage (roadmap §3.4): from a certified log whose replay
/// the snapshot's view represents and the outcome the action certified at that view, the log after `j` stages is
/// certified, its replay is represented by the view after those stages, and the store's facts hold of it.
#[verifier::rlimit(60)] // [T3b-5 step 3c (C)] the two no-record stages
pub proof fn lemma_rollback_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp,
    collapse_own: bool, collapse_missing: bool, old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        rollback_shape_outcome(v, kb, start_ts, collapse_own, collapse_missing, old, new, r),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        start_ts.0 > 0,
        kid(kb) == cfg.c[start_ts.0 as int].primary && async_own(v, kb, start_ts.0 as int) ==> !replay(log).decided.dom().contains(start_ts.0 as int), // [T3b-4 step 2b-3]
        0 <= j <= rb_stages(v, kb, start_ts, collapse_own, collapse_missing, old, new),
    ensures
        log_inv(cfg, i, rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)),
        fully_closed(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)),
        couple(cfg, i, rb_view(v, kb, start_ts, collapse_own, collapse_missing, old, new, j),
            replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j))),
        view_ok(rb_view(v, kb, start_ts, collapse_own, collapse_missing, old, new, j)),
        store_facts(cfg, i, replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j))),
        extends(log, rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)),
        // the evidence fields the composition reads are untouched; nothing is installed or committed
        replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)).installed == replay(log).installed,
        // [T4c-H3i] an abort appears for `start_ts` alone (the transaction frame)
        forall|t2: int| t2 != start_ts.0 as int && #[trigger] replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)).aborted.contains(t2)
            ==> replay(log).aborted.contains(t2),
        // [PL-2] and a give-up likewise
        forall|t2: int| t2 != start_ts.0 as int && #[trigger] replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)).gave_up.contains(t2)
            ==> replay(log).gave_up.contains(t2),
        replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)).fence == replay(log).fence, // [T3b-3] the frame on the fences
        mins_shrink(replay(log), replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j))), // [T3b-4 step 2b-3]
        replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)).commits == replay(log).commits,
        replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)).commit_auth == replay(log).commit_auth,
        replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)).pushed == replay(log).pushed,
        replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)).abort_auth == replay(log).abort_auth,
        replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)).decided == replay(log).decided, // [T3b-4 step 2] the frame on the decisions
        // the other keys' rollbacks are as they were
        forall|p: (int, int)| p.1 != kid(kb) ==> (#[trigger] replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)).rollback.contains(p)
            == replay(log).rollback.contains(p)),
        // [T2-3d] the frame on the freshness facts: a rollback entry of `start_ts` alone is added (a collapse removes one)
        forall|k2: int, c2: int| c2 != start_ts.0 as int && #[trigger] fresh_at(replay(log), k2, c2) ==>
            fresh_at(replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)), k2, c2),
        forall|k2: int, t2: int| #[trigger] fresh_start(replay(log), k2, t2) ==>
            fresh_start(replay(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j)), k2, t2),
        // the first stage is the rollback's segment, the second the collapse's; [T3b-5 step 3c (C)] without a record the
        // first is the rollback's segment followed by its entry's collapse (the own lock) or the earlier rollback's
        // collapse alone (a missing lock)
        j >= 1 && !rb_norec(v, kb, start_ts, collapse_missing) ==> rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1)
            == action_seg(cfg, log, abort_label(cfg, kid(kb), start_ts.0 as int, abort_ev(cfg, log, v, kb, start_ts.0 as int, rb_gives_up(v, kb, start_ts, collapse_missing)))),
        j >= 1 && rb_norec(v, kb, start_ts, collapse_missing) && cu_own(v, kb, start_ts) ==>
            rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1)
            == action_seg(cfg, action_seg(cfg, log, abort_label(cfg, kid(kb), start_ts.0 as int, abort_ev(cfg, log, v, kb, start_ts.0 as int, rb_gives_up(v, kb, start_ts, collapse_missing)))),
                collapse_label(kid(kb), start_ts.0 as int))
            && log_inv(cfg, i, action_seg(cfg, log, abort_label(cfg, kid(kb), start_ts.0 as int, abort_ev(cfg, log, v, kb, start_ts.0 as int, rb_gives_up(v, kb, start_ts, collapse_missing)))))
            && fully_closed(action_seg(cfg, log, abort_label(cfg, kid(kb), start_ts.0 as int, abort_ev(cfg, log, v, kb, start_ts.0 as int, rb_gives_up(v, kb, start_ts, collapse_missing))))), // the pair's first segment certified
        j >= 1 && rb_norec(v, kb, start_ts, collapse_missing) && !cu_own(v, kb, start_ts) ==>
            rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1)
            == action_seg(cfg, log, collapse_label(kid(kb), rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new).1.unwrap())),
        j >= 2 ==> rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 2)
            == action_seg(cfg, rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1),
                collapse_label(kid(kb), rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new).1.unwrap())),
    decreases j,
{
    let t = start_ts.0 as int;
    let k = kid(kb);
    let s = replay(log);
    let own = cu_own(v, kb, start_ts);
    let record = !rolls_back(v, kb, t);
    let w = rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new);
    let b = rb_bytes(v, kb, start_ts, collapse_own, collapse_missing, old, new);
    let ev = abort_ev(cfg, log, v, kb, t, rb_gives_up(v, kb, start_ts, collapse_missing));
    let norec = rb_norec(v, kb, start_ts, collapse_missing); // [T3b-5 step 3c (C)]
    assert(kof(k) == kb);
    lemma_lock_consistent_of(cfg, i, v, s, kb);
    if j == 0 {
        lemma_extends_refl(log);
    } else if j == 1 && norec && !own {
        // [T3b-5 step 3c (C)] a missing lock under the unprotected action over another transaction's commit record at `t`:
        // the earlier rollback's collapse alone (the stage exists only with one)
        assert(record);
        lemma_rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new, r);
        let c = w.1.unwrap();
        assert(rolls_back(v, kb, c) && c < t && plain_rollback(v, kb, c));
        assert(has_version(v, kb, t));
        lemma_collapse_cert(cfg, i, v, s, kb, c, t);
        let label = collapse_label(k, c);
        lemma_action_seg(cfg, i, log, label);
        let l1 = action_seg(cfg, log, label);
        assert(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == l1);
        assert(rb_view(v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == collapse_view(v, kb, c));
        lemma_action_seg_extends(cfg, log, label);
        let s1 = replay(l1);
        assert(s1 == (Proj { rollback: s.rollback.remove((c, k)), ..s }));
        assert(mins_shrink(s, s1)) by { assert(s1.locks == s.locks && s1.mins == s.mins); }
        assert forall|p: (int, int)| #[trigger] s1.rollback.contains(p) implies s.rollback.contains(p) by {}
        assert forall|k2: int, c2: int| c2 != t && #[trigger] fresh_at(s, k2, c2) implies fresh_at(s1, k2, c2) by {}
    } else if j == 1 && norec {
        // [T3b-5 step 3c (C)] the transaction's own lock at a secondary over another transaction's commit record at `t`: the
        // lock goes without a record — `ResolveAbort{t, k}` then `Collapse{t, k}`, one stage
        assert(record);
        lemma_rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new, r);
        assert(lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t) by {
            assert(lock_at(v, kb).unwrap().ts == start_ts);
        }
        assert forall|c: int| !(#[trigger] installs(v, kb, t, c)) by {
            assert(!installs(v, kb, lock_txn(lock_at(v, kb).unwrap()), c));
        }
        // the own lock at the primary is protected (the Couple's clause: it names the key): the stage is a secondary's
        if k == cfg.c[t].primary { lemma_own_protected_of_couple(cfg, i, v, s, kb, start_ts); assert(false); }
        assert(ev.decided_against);
        lemma_abort_norec_cert(cfg, i, v, s, kb, t, ev, b, w.0);
        let label1 = abort_label(cfg, k, t, ev);
        lemma_action_seg(cfg, i, log, label1);
        let la = action_seg(cfg, log, label1);
        let s1 = replay(la);
        assert(s1 == local_apply(cfg, s, ev, Action::ResolveAbort { txn: t, key: k }));
        let label2 = collapse_label(k, t);
        lemma_action_seg(cfg, i, la, label2);
        let l1 = action_seg(cfg, la, label2);
        assert(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == l1);
        assert(rb_mark_of(v, kb, start_ts, collapse_own, collapse_missing, old, new) is None);
        assert(rb_view(v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == abort_view(v, kb, t, b, false, true, w.0));
        lemma_action_seg_extends(cfg, log, label1);
        lemma_action_seg_extends(cfg, la, label2);
        lemma_extends_trans(log, la, l1);
        let s2 = replay(l1);
        assert(s2 == local_apply(cfg, s1, no_ev(), Action::Collapse { txn: t, key: k }));
        assert(mins_shrink(s, s2)) by { assert(s2.locks == s.locks.remove(k)); assert(s2.mins == s.mins.remove(k)); }
        assert forall|p: (int, int)| #[trigger] s2.rollback.contains(p) implies s.rollback.contains(p) by {}
        assert forall|k2: int, c2: int| c2 != t && #[trigger] fresh_at(s, k2, c2) implies fresh_at(s2, k2, c2) by {}
    } else if j == 1 {
        assert(!norec);
        let a = abort_action(cfg, k, t, ev);
        let label = abort_label(cfg, k, t, ev);
        // the flags, from the outcome
        assert(own == (lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t)) by {
            if lock_at(v, kb) is Some { assert(lock_at(v, kb).unwrap().ts == start_ts <==> lock_at(v, kb).unwrap().ts.0 as int == t); }
        }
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
        if record { lemma_rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new, r); } else { assert(!w.0); }
        // [T3b-5 step 3c-ii] the mark, from the witness: written exactly under the protected action at a free slot
        let mk = rb_mark_of(v, kb, start_ts, collapse_own, collapse_missing, old, new);
        if !own && record {
            assert(mark_ok(v, kb, t, !collapse_missing && marks(v, kb, t) && !has_version(v, kb, t), mk));
            assert(!has_version(v, kb, t) ==> (protected_write(write_of(b).unwrap()) <==> !collapse_missing));
            if mk is Some { assert(!collapse_missing && marks(v, kb, t) && !has_version(v, kb, t)); }
            else if marks(v, kb, t) && write_of(b).unwrap().write_type == WriteType::Rollback {
                assert(collapse_missing || has_version(v, kb, t));
                if has_version(v, kb, t) { assert(write_of(b).unwrap().write_type != WriteType::Rollback); }
                assert(!protected_write(write_of(b).unwrap()));
            }
        } else { assert(mk is None); }
        // [PL-2] an unprotected record on the primary of a transaction not aborted before is the client's give-up: over the
        // transaction's own lock the record is protected (the lock names its primary, the Couple); without it the record is
        // unprotected only under the unprotected action (`rb_gives_up`), and the authority is of aborted transactions
        if k == cfg.c[t].primary && record && write_of(b).unwrap().write_type == WriteType::Rollback
            && !protected_write(write_of(b).unwrap()) && !s.aborted.contains(t) {
            assert(!has_version(v, kb, t)) by {
                if has_version(v, kb, t) { assert(rb_put_ok(v, kb, t, b)); }
            }
            if own {
                lemma_own_protected_of_couple(cfg, i, v, s, kb, start_ts);
                assert(protected_write(write_of(b).unwrap()));
            }
            assert(collapse_missing);
            assert(rb_gives_up(v, kb, start_ts, collapse_missing));
            assert(!s.abort_auth.contains(t));
        }
        // [PL-2] over the transaction's own lock on its primary the record is protected, or the overlapped write flagged
        if k == cfg.c[t].primary && own && record {
            lemma_own_protected_of_couple(cfg, i, v, s, kb, start_ts);
            if has_version(v, kb, t) { assert(rb_put_ok(v, kb, t, b)); }
            else { assert(protected_write(write_of(b).unwrap())); }
        }
        lemma_abort_cert(cfg, i, v, s, kb, t, ev, b, record, own, w.0, mk);
        lemma_action_seg(cfg, i, log, label);
        let l1 = action_seg(cfg, log, label);
        assert(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == l1);
        assert(replay(l1) == local_apply(cfg, s, ev, a));
        assert(rb_view(v, kb, start_ts, collapse_own, collapse_missing, old, new, 1) == abort_view(mark_view_opt(v, kb, mk), kb, t, b, record, own, w.0));
        lemma_action_seg_extends(cfg, log, label);
        // [T2-3d] the frame: the abort adds the rollback entry `(t, k)` and installs nothing
        let s1 = replay(l1);
        assert(s1.installed == s.installed);
        // [T3b-4 step 2b-3] the minima: the lock released takes its minimum, nothing else moves
        if own {
            assert(lock_at(v, kof(k)) is Some && lock_at(v, kof(k)).unwrap().ts == start_ts);
            assert(s.locks.dom().contains(k));
            assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
            assert(s.locks[k] == t);
        } else {
            if s.locks.dom().contains(k) { assert(lock_at(v, kof(k)) is Some); assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap())); }
            assert(!(s.locks.dom().contains(k) && s.locks[k] == t));
        }
        assert(mins_shrink(s, s1)) by {
            if own { assert(s1.locks == s.locks.remove(k)); assert(s1.mins == s.mins.remove(k)); }
            else { assert(s1.locks == s.locks); assert(s1.mins == s.mins); }
        }
        assert forall|p: (int, int)| #[trigger] s1.rollback.contains(p) implies s.rollback.contains(p) || p == (t, k) by {}
        assert forall|k2: int, c2: int| c2 != t && #[trigger] fresh_at(s, k2, c2) implies fresh_at(s1, k2, c2) by {
            assert(!s1.rollback.contains((c2, k2)));
        }
    } else {
        lemma_rollback_segments(cfg, i, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, r, 1);
        let l1 = rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 1);
        let v1 = rb_view(v, kb, start_ts, collapse_own, collapse_missing, old, new, 1);
        let s1 = replay(l1);
        let c = w.1.unwrap();
        assert(record); // a collapse comes with a record ([T3b-5 step 3c (C)] or with another transaction's at `t`)
        assert(own || !norec); // a missing lock without a record has one stage
        lemma_rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new, r);
        assert(rolls_back(v, kb, c) && c < t);
        // the collapsed record is still there after the rollback's segment, and the rollback's record stands above it
        assert(with_ts(kb, c) != with_ts(kb, t));
        assert(has_version(v1, kb, c) && write_at(v1, kb, c) == write_at(v, kb, c));
        assert(rolls_back(v1, kb, c));
        assert(plain_rollback(v1, kb, c)); // [T3b-3]
        assert(has_version(v1, kb, t));
        lemma_collapse_cert(cfg, i, v1, s1, kb, c, t);
        let label = collapse_label(k, c);
        lemma_action_seg(cfg, i, l1, label);
        assert(rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, 2) == action_seg(cfg, l1, label));
        assert(rb_view(v, kb, start_ts, collapse_own, collapse_missing, old, new, 2) == collapse_view(v1, kb, c));
        lemma_action_seg_extends(cfg, l1, label);
        lemma_extends_trans(log, l1, action_seg(cfg, l1, label));
        // [T2-3d] the frame: the collapse removes a rollback entry and installs nothing
        let s2 = replay(action_seg(cfg, l1, label));
        assert(s2.installed == s1.installed);
        assert(s2.mins == s1.mins && s2.locks == s1.locks); // [T3b-4 step 2b-3]
        crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(s, s1, s2);
        assert forall|p: (int, int)| #[trigger] s2.rollback.contains(p) implies s1.rollback.contains(p) by {}
        assert forall|k2: int, c2: int| c2 != t && #[trigger] fresh_at(s, k2, c2) implies fresh_at(s2, k2, c2) by {
            assert(fresh_at(s1, k2, c2));
        }
    }
}

/// The batch's effect from a running buffer: the view after all the stages of the shape, read at the view the
/// buffer so far produced (the chain's running view).
pub proof fn lemma_rollback_stages_view_at(v0: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires rollback_shape_outcome(view_after(v0, old.modifies@), kb, start_ts, collapse_own, collapse_missing, old, new, r),
    ensures ({
        let v = view_after(v0, old.modifies@);
        view_after(v0, new.modifies@) == rb_view(v, kb, start_ts, collapse_own, collapse_missing, old, new,
            rb_stages(v, kb, start_ts, collapse_own, collapse_missing, old, new))
    }),
{
    let v = view_after(v0, old.modifies@);
    let t = start_ts.0 as int;
    let own = cu_own(v, kb, start_ts);
    let w = rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new);
    let b = rb_bytes(v, kb, start_ts, collapse_own, collapse_missing, old, new);
    let norec = rb_norec(v, kb, start_ts, collapse_missing); // [T3b-5 step 3c (C)]
    if own {
        if rolls_back(v, kb, t) {
            lemma_unlock_batch_view(v0, old.modifies@, new.modifies@, kb, t, b);
        } else if norec {
            lemma_rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new, r);
            lemma_rollback_batch_norec_view(v0, old.modifies@, new.modifies@, kb, t, b, w.0, w.1);
        } else {
            lemma_rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new, r);
            lemma_rollback_batch_view(v0, old.modifies@, new.modifies@, kb, t, w.0, w.1);
        }
    } else {
        if rolls_back(v, kb, t) {
            assert(new == old);
        } else if norec {
            lemma_rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new, r);
            lemma_rollback_put_norec_view(v0, old.modifies@, new.modifies@, kb, w.1);
        } else {
            lemma_rb_witness(v, kb, start_ts, collapse_own, collapse_missing, old, new, r);
            lemma_rollback_put_view(v0, old.modifies@, new.modifies@, kb, t, w.1);
        }
    }
}

/// The batch's effect is the view after all the stages (a single-key command: the batch starts empty).
pub proof fn lemma_rollback_stages_view(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires rollback_shape_outcome(v, kb, start_ts, collapse_own, collapse_missing, old, new, r), old.modifies@.len() == 0,
    ensures view_after(v, new.modifies@) == rb_view(v, kb, start_ts, collapse_own, collapse_missing, old, new,
        rb_stages(v, kb, start_ts, collapse_own, collapse_missing, old, new)),
{
    assert(view_after(v, old.modifies@) == v);
    lemma_rollback_stages_view_at(v, kb, start_ts, collapse_own, collapse_missing, old, new, r);
}

/// The cleanup's segments: the rollback shape with the collapse iff unprotected.
pub proof fn lemma_cleanup_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        cleanup_outcome(v, kb, start_ts, protect, old, new, r),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        start_ts.0 > 0,
        kid(kb) == cfg.c[start_ts.0 as int].primary && async_own(v, kb, start_ts.0 as int) ==> !replay(log).decided.dom().contains(start_ts.0 as int), // [T3b-4 step 2b-3]
        0 <= j <= cu_stages(v, kb, start_ts, protect, old, new),
    ensures
        log_inv(cfg, i, cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)),
        fully_closed(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)),
        couple(cfg, i, cleanup_view(v, kb, start_ts, protect, old, new, j), replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j))),
        view_ok(cleanup_view(v, kb, start_ts, protect, old, new, j)),
        store_facts(cfg, i, replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j))),
        extends(log, cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)),
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).installed == replay(log).installed,
        // [T4c-H3i] an abort appears for `start_ts` alone (the transaction frame)
        forall|t2: int| t2 != start_ts.0 as int && #[trigger] replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).aborted.contains(t2)
            ==> replay(log).aborted.contains(t2),
        // [PL-2] and a give-up likewise
        forall|t2: int| t2 != start_ts.0 as int && #[trigger] replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).gave_up.contains(t2)
            ==> replay(log).gave_up.contains(t2),
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).fence == replay(log).fence, // [T3b-3] the frame on the fences
        mins_shrink(replay(log), replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j))), // [T3b-4 step 2b-3]
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).commits == replay(log).commits,
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).commit_auth == replay(log).commit_auth,
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).pushed == replay(log).pushed,
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).abort_auth == replay(log).abort_auth,
        replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).decided == replay(log).decided, // [T3b-4 step 2] the frame on the decisions
        forall|p: (int, int)| p.1 != kid(kb) ==> (#[trigger] replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)).rollback.contains(p)
            == replay(log).rollback.contains(p)),
        // [T2-3d] the frame on the freshness facts (`lemma_rollback_segments`)
        forall|k2: int, c2: int| c2 != start_ts.0 as int && #[trigger] fresh_at(replay(log), k2, c2) ==>
            fresh_at(replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)), k2, c2),
        forall|k2: int, t2: int| #[trigger] fresh_start(replay(log), k2, t2) ==>
            fresh_start(replay(cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j)), k2, t2),
        // [T3b-5 step 3c (C)] the first stage's segments: the rollback's (with a record), the rollback's and its entry's
        // collapse (the own lock without a record), the earlier rollback's collapse (a missing lock without a record)
        j >= 1 && !rb_norec(v, kb, start_ts, !protect) ==> cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 1)
            == action_seg(cfg, log, abort_label(cfg, kid(kb), start_ts.0 as int, abort_ev(cfg, log, v, kb, start_ts.0 as int, rb_gives_up(v, kb, start_ts, !protect)))),
        j >= 1 && rb_norec(v, kb, start_ts, !protect) && cu_own(v, kb, start_ts) ==> cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 1)
            == action_seg(cfg, action_seg(cfg, log, abort_label(cfg, kid(kb), start_ts.0 as int, abort_ev(cfg, log, v, kb, start_ts.0 as int, rb_gives_up(v, kb, start_ts, !protect)))),
                collapse_label(kid(kb), start_ts.0 as int)),
        j >= 1 && rb_norec(v, kb, start_ts, !protect) && !cu_own(v, kb, start_ts) ==> cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 1)
            == action_seg(cfg, log, collapse_label(kid(kb), cu_witness(v, kb, start_ts, protect, old, new).1.unwrap())),
        j >= 2 ==> cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 2)
            == action_seg(cfg, cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, 1),
                collapse_label(kid(kb), cu_witness(v, kb, start_ts, protect, old, new).1.unwrap())),
{
    lemma_rollback_segments(cfg, i, log, v, kb, start_ts, !protect, !protect, old, new, r, j);
}

pub proof fn lemma_cleanup_batch_view(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires cleanup_outcome(v, kb, start_ts, protect, old, new, r), old.modifies@.len() == 0,
    ensures view_after(v, new.modifies@) == cleanup_view(v, kb, start_ts, protect, old, new, cu_stages(v, kb, start_ts, protect, old, new)),
{
    lemma_rollback_stages_view(v, kb, start_ts, !protect, !protect, old, new, r);
}

// ---------------------------------------------------------------------------------------------------
// The segments of a check (`CheckTxnStatus`): the TTL rollback's (the shape, collapsing on the lock path, protected
// on the missing-lock path), the push's, or none
// ---------------------------------------------------------------------------------------------------

/// A push batch's effect: the lock record rewritten.
pub proof fn lemma_push_batch_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, l2: Lock)
    requires push_batch(old, new, kb, l2),
    ensures view_after(v0, new) == push_view(view_after(v0, old), kb, new[old.len() as int]->Put_2@),
{
    let n = old.len() as int;
    assert(new.drop_last() =~= old);
    assert(new.last() == new[n]);
}

/// The push's one segment: `PushMin{t, lower}` with the rewritten record's minimum.
pub proof fn lemma_push_segment(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, lock: Lock, l2: Lock, b: Seq<u8>)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, lock.ts.0 as int), kid(kb) == cfg.c[lock.ts.0 as int].primary,
        lock_at(v, kb) == Some(lock), !lock.use_async_commit, // [T3b-2]
        !is_pess_lock(lock), // [T4b]
        l2 == (Lock { min_commit_ts: l2.min_commit_ts, ..lock }), lock_floor(l2) >= lock_floor(lock),
        lock_of(b) == Some(l2),
    ensures ({
        let label = push_label(lock.ts.0 as int, lock_floor(l2));
        let l1 = action_seg(cfg, log, label);
        &&& log_inv(cfg, i, l1) && fully_closed(l1)
        &&& couple(cfg, i, push_view(v, kb, b), replay(l1))
        &&& view_ok(push_view(v, kb, b))
        &&& store_facts(cfg, i, replay(l1))
        &&& extends(log, l1)
        &&& replay(l1) == (Proj { pushed: replay(log).pushed.insert(lock.ts.0 as int, lock_floor(l2)),
            lock_min: replay(log).lock_min.insert(kid(kb), lock_floor(l2)), ..replay(log) })
    }),
{
    let t = lock.ts.0 as int;
    let label = push_label(t, lock_floor(l2));
    lemma_push_cert(cfg, i, v, replay(log), kb, lock, l2, b);
    lemma_action_seg(cfg, i, log, label);
    lemma_action_seg_extends(cfg, log, label);
}

/// The check's reading of its outcome: the TTL rollback is the rollback shape collapsing on the lock path and
/// protected on the missing-lock path; the status and the release are the reply's.
pub open spec fn ck_rollback(v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, r: (TxnStatus, Option<ReleasedLock>)) -> bool {
    (cu_own(v, kb, lock_ts) && r.0 is TtlExpire) || (!cu_own(v, kb, lock_ts) && r.0 is LockNotExist)
}
pub open spec fn ck_pushes(v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, caller_start_ts: TimeStamp, r: (TxnStatus, Option<ReleasedLock>)) -> bool {
    cu_own(v, kb, lock_ts) && r.0 is Uncommitted && !lock_at(v, kb).unwrap().use_async_commit && pushes(lock_at(v, kb).unwrap(), caller_start_ts) // [T3b-4 step 2b-3] a classic lock's
        && !is_pess_lock(lock_at(v, kb).unwrap()) // [T4b] a pessimistic lock's push is a stutter
}

/// How many segments the check is.
/// [T4c] The check pushed the transaction's pessimistic primary: a stutter (the record's minimum is not coupled, the T4b
/// decision), the view's record rewritten.
pub open spec fn ck_pess_push(v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, caller_start_ts: TimeStamp, r: (TxnStatus, Option<ReleasedLock>)) -> bool {
    cu_own(v, kb, lock_ts) && r.0 is Uncommitted && is_pess_lock(lock_at(v, kb).unwrap()) && pushes(lock_at(v, kb).unwrap(), caller_start_ts)
}

/// [T4c] The check removed the transaction's stale pessimistic primary (a lock-with-conflict over a decided transaction):
/// its pessimistic rollback.
pub open spec fn ck_pess_unlock(v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, r: (TxnStatus, Option<ReleasedLock>)) -> bool {
    cu_own(v, kb, lock_ts) && is_pess_lock(lock_at(v, kb).unwrap()) && !(r.0 is TtlExpire) && !(r.0 is Uncommitted)
}

pub open spec fn ck_stages(v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, caller_start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>)) -> int {
    if ck_rollback(v, kb, lock_ts, r) { rb_stages(v, kb, lock_ts, true, false, old, new) }
    else if ck_pushes(v, kb, lock_ts, caller_start_ts, r) { 1 }
    else if ck_pess_unlock(v, kb, lock_ts, r) { 1 } // [T4c]
    else { 0 }
}

/// The log after the first `j` stages of the check.
pub open spec fn ck_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, caller_start_ts: TimeStamp, old: MvccTxn, new: MvccTxn,
    r: (TxnStatus, Option<ReleasedLock>), j: int) -> Seq<Entry>
{
    if ck_rollback(v, kb, lock_ts, r) { rb_log(cfg, log, v, kb, lock_ts, true, false, old, new, j) }
    else if ck_pushes(v, kb, lock_ts, caller_start_ts, r) && j >= 1 {
        action_seg(cfg, log, push_label(lock_ts.0 as int, lock_floor(r.0->Uncommitted_lock)))
    } else if ck_pess_unlock(v, kb, lock_ts, r) && j >= 1 { // [T4c]
        action_seg(cfg, log, crate::ports::tikv::surface::couple::pess_rollback_label(kid(kb), lock_ts.0 as int))
    } else { log }
}

/// The view after the first `j` stages of the check.
pub open spec fn ck_view(v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, caller_start_ts: TimeStamp, old: MvccTxn, new: MvccTxn,
    r: (TxnStatus, Option<ReleasedLock>), j: int) -> MvccView
{
    if ck_rollback(v, kb, lock_ts, r) { rb_view(v, kb, lock_ts, true, false, old, new, j) }
    else if ck_pushes(v, kb, lock_ts, caller_start_ts, r) && j >= 1 { push_view(v, kb, new.modifies@.last()->Put_2@) }
    else if ck_pess_unlock(v, kb, lock_ts, r) && j >= 1 { crate::ports::tikv::surface::couple::pess_rollback_view(v, kb) } // [T4c]
    else if ck_pess_push(v, kb, lock_ts, caller_start_ts, r) { push_view(v, kb, new.modifies@.last()->Put_2@) } // [T4c] a stutter
    else { v }
}

/// A check's outcome on a rollback path is the rollback shape.
pub proof fn lemma_check_is_rollback(v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, current_ts: TimeStamp, caller_start_ts: TimeStamp,
    rollback_if_not_exist: bool, resolving: bool, old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>))
    requires
        view_ok(v), is_encoded(kb),
        check_outcome(v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r),
        ck_rollback(v, kb, lock_ts, r),
    ensures rollback_shape_outcome(v, kb, lock_ts, true, false, old, new, r.1),
{
    let t = lock_ts.0 as int;
    if !cu_own(v, kb, lock_ts) {
        // `LockNotExist`: the protected rollback (no collapse) of the missing-lock path
        assert(missing_lock_outcome(v, kb, lock_ts, MissingLockAction::rollback_spec(rollback_if_not_exist), resolving, old, new, r.0));
        assert(!(MissingLockAction::rollback_spec(rollback_if_not_exist) is ReturnError));
        assert(no_record(v, kb, t));
        let act = MissingLockAction::rollback_spec(rollback_if_not_exist);
        let collapsed = choose|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
            && (collapsed is Some ==> act is Rollback && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
            && mark_ok(v, kb, t, act is ProtectedRollback && marks(v, kb, t) && !has_version(v, kb, t), rb_mark(old.modifies@, new.modifies@, kb, collapsed));
        assert(collapsed is None);
        assert(act is ProtectedRollback);
        assert(rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
            && (collapsed is Some ==> false && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
            && mark_ok(v, kb, t, true && marks(v, kb, t) && !has_version(v, kb, t), rb_mark(old.modifies@, new.modifies@, kb, collapsed))); // [T3b-5 step 3c-ii]
        // no record of `t`: in particular no rollback of `t` (`view_ok`)
        if rolls_back(v, kb, t) { lemma_rollback_own_ts(v, kb, t); }
    }
}

/// The segments of a check, folded into the log stage by stage.
pub proof fn lemma_check_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, current_ts: TimeStamp,
    caller_start_ts: TimeStamp, rollback_if_not_exist: bool, resolving: bool, old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>), j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        check_outcome(v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r),
        tcfg_ok(cfg), is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, lock_ts.0 as int), kid(kb) == cfg.c[lock_ts.0 as int].primary,
        lock_ts.0 > 0,
        0 <= j <= ck_stages(v, kb, lock_ts, caller_start_ts, old, new, r),
    ensures
        log_inv(cfg, i, ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)),
        fully_closed(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)),
        couple(cfg, i, ck_view(v, kb, lock_ts, caller_start_ts, old, new, r, j), replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j))),
        view_ok(ck_view(v, kb, lock_ts, caller_start_ts, old, new, r, j)),
        store_facts(cfg, i, replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j))),
        extends(log, ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)),
        // [T2-3d] the frame on the freshness facts and the evidence fields: a rollback entry of `lock_ts` alone is
        // added (the TTL path), or the push rewrites the minimum alone
        forall|k2: int, c2: int| c2 != lock_ts.0 as int && #[trigger] fresh_at(replay(log), k2, c2) ==>
            fresh_at(replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)), k2, c2),
        forall|k2: int, t2: int| #[trigger] fresh_start(replay(log), k2, t2) ==>
            fresh_start(replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)), k2, t2),
        replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)).commit_auth == replay(log).commit_auth,
        replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)).abort_auth == replay(log).abort_auth,
        replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)).decided == replay(log).decided, // [T3b-4 step 2] the frame on the decisions
        replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)).fence == replay(log).fence, // [T3b-3]
        mins_shrink(replay(log), replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j))), // [T3b-4 step 2b-3]
        // [T4c-H3i] the transaction frame: no commit, no record; an abort of `lock_ts` alone
        replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)).commits == replay(log).commits,
        replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)).installed == replay(log).installed,
        forall|t2: int| t2 != lock_ts.0 as int && #[trigger] replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j)).aborted.contains(t2)
            ==> replay(log).aborted.contains(t2),
{
    let t = lock_ts.0 as int;
    let k = kid(kb);
    assert(cfg.c.dom().contains(t));
    assert(cfg.c[t].keys.contains(cfg.c[t].primary)); // the primary is one of the transaction's keys (`config_ok`)
    if ck_rollback(v, kb, lock_ts, r) {
        lemma_check_is_rollback(v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r);
        lemma_rollback_segments(cfg, i, log, v, kb, lock_ts, true, false, old, new, r.1, j);
    } else if ck_pushes(v, kb, lock_ts, caller_start_ts, r) && j >= 1 {
        let lock = lock_at(v, kb).unwrap();
        let l2 = r.0->Uncommitted_lock;
        assert(lock.ts == lock_ts);
        assert(l2 == pushed_lock(lock, caller_start_ts, current_ts));
        assert(push_batch(old.modifies@, new.modifies@, kb, l2));
        let b = new.modifies@.last()->Put_2@;
        assert(lock_of(b) == Some(l2));
        // the new minimum is at least the old one's: `caller_start_ts + 1 > caller_start_ts >= min_commit_ts`
        assert(l2.min_commit_ts.0 >= lock.min_commit_ts.0);
        assert(lock_floor(l2) >= lock_floor(lock));
        assert(!lock.use_async_commit); // [T3b-4 step 2b-3] `ck_pushes`: a classic lock's push
        crate::ports::tikv::surface::views::lemma_classic_of_not_async(v, kb);
        lemma_push_segment(cfg, i, log, v, kb, lock, l2, b);
        // [T2-3d] the push changes the minimum alone
        let s1 = replay(ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j));
        assert(s1.installed == replay(log).installed && s1.rollback == replay(log).rollback);
        assert(s1.mins == replay(log).mins && s1.locks == replay(log).locks); // [T3b-4 step 2b-3] the push moves the floor alone
    } else if ck_pess_unlock(v, kb, lock_ts, r) && j >= 1 {
        // [T4c] the transaction's stale pessimistic primary removed: its pessimistic rollback
        let s = replay(log);
        let l0 = lock_at(v, kb).unwrap();
        assert(kof(k) == kb);
        assert(lock_at(v, kof(k)) is Some);
        assert(!crate::ports::tikv::surface::couple::has_min(cfg, k, l0));
        assert(!s.mins.dom().contains(k));
        assert(s.locks.dom().contains(k) && s.locks[k] == t && s.pess.dom().contains(k));
        crate::ports::tikv::surface::couple::lemma_pess_rollback_cert(cfg, i, v, s, kb, lock_ts);
        let label = crate::ports::tikv::surface::couple::pess_rollback_label(k, t);
        lemma_action_seg(cfg, i, log, label);
        lemma_action_seg_extends(cfg, log, label);
        crate::ports::tikv::surface::couple::lemma_pess_rollback_keeps_facts(cfg, i, s, k, t);
        let s1 = local_apply(cfg, s, no_ev(), Action::PessimisticRollback { txn: t, key: k });
        assert(replay(action_seg(cfg, log, label)) == s1);
        assert(s1.mins =~= s.mins);
        assert(mins_shrink(s, s1));
    } else if ck_pess_push(v, kb, lock_ts, caller_start_ts, r) {
        // [T4c] the push of the transaction's pessimistic primary: a stutter, the record's minimum rewritten
        let lock = lock_at(v, kb).unwrap();
        let l2 = r.0->Uncommitted_lock;
        assert(l2 == pushed_lock(lock, caller_start_ts, current_ts));
        assert(push_batch(old.modifies@, new.modifies@, kb, l2));
        let b = new.modifies@.last()->Put_2@;
        assert(lock_of(b) == Some(l2));
        assert(crate::ports::tikv::surface::couple::lock_txn(lock) == lock_ts.0 as int); // [T4c-H3l] the check's key, the primary
        crate::ports::tikv::surface::couple::lemma_pess_push_couple(cfg, i, v, replay(log), kb, l2, b);
        lemma_extends_refl(log);
        assert(mins_shrink(replay(log), replay(log)));
    } else {
        lemma_extends_refl(log);
        assert(mins_shrink(replay(log), replay(log))); // [T3b-4 step 2b-3]
    }
}

/// The check's batch is the view after all its stages (the batch starts empty).
pub proof fn lemma_check_batch_view(v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, current_ts: TimeStamp, caller_start_ts: TimeStamp,
    rollback_if_not_exist: bool, resolving: bool, old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>))
    requires view_ok(v), is_encoded(kb), check_outcome(v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r), old.modifies@.len() == 0,
    ensures view_after(v, new.modifies@) == ck_view(v, kb, lock_ts, caller_start_ts, old, new, r, ck_stages(v, kb, lock_ts, caller_start_ts, old, new, r)),
{
    assert(view_after(v, old.modifies@) == v);
    if ck_rollback(v, kb, lock_ts, r) {
        lemma_check_is_rollback(v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r);
        lemma_rollback_stages_view(v, kb, lock_ts, true, false, old, new, r.1);
    } else if ck_pushes(v, kb, lock_ts, caller_start_ts, r) || ck_pess_push(v, kb, lock_ts, caller_start_ts, r) { // [T4c] or the pessimistic primary's
        let l2 = r.0->Uncommitted_lock;
        assert(push_batch(old.modifies@, new.modifies@, kb, l2));
        lemma_push_batch_view(v, old.modifies@, new.modifies@, kb, l2);
        assert(new.modifies@[old.modifies@.len() as int] == new.modifies@.last());
    } else if ck_pess_unlock(v, kb, lock_ts, r) {
        // [T4c] the unlock alone
        assert(r.1 is Some && pess_unlock(kb, lock_ts, old, new, r.1.unwrap()));
        assert(new.modifies@ == old.modifies@.push(new.modifies@.last()));
        assert(new.modifies@.drop_last() == old.modifies@);
        lemma_apply_unlock(v, new.modifies@.last(), kb);
    } else {
        // nothing written: the lock stands unpushed, or a record decided the status
        assert(new == old);
    }
}


// ---------------------------------------------------------------------------------------------------
// The chain of a rollback command over its keys (`commands/rollback.rs`): each key a cleanup with the unprotected
// rollback, from an empty buffer; folded key by key with the running view
// ---------------------------------------------------------------------------------------------------

/// The bytes a rollback command's keys charge at most, in order.
pub open spec fn rollback_keys_cost(keys: Seq<Key>) -> int
    decreases keys.len(),
{
    if keys.len() == 0 { 0 } else { rollback_keys_cost(keys.drop_last()) + rollback_cost(keys.last().0@) }
}

pub proof fn lemma_rb_cost_step(keys: Seq<Key>, i: int)
    requires 0 <= i < keys.len(),
    ensures rollback_keys_cost(keys.take(i + 1)) == rollback_keys_cost(keys.take(i)) + rollback_cost(keys[i].0@),
{
    assert(keys.take(i + 1).drop_last() =~= keys.take(i));
    assert(keys.take(i + 1).last() == keys[i]);
}

pub proof fn lemma_rb_cost_prefix(keys: Seq<Key>, i: int)
    requires 0 <= i <= keys.len(),
    ensures rollback_keys_cost(keys.take(i)) <= rollback_keys_cost(keys),
    decreases keys.len() - i,
{
    if i < keys.len() {
        lemma_rb_cost_step(keys, i);
        lemma_rb_cost_prefix(keys, i + 1);
    } else {
        assert(keys.take(i) =~= keys);
    }
}

/// The chain of a rollback command over its keys: the buffer states between the keys and each key's outcome (the
/// unprotected cleanup), from an empty buffer of the transaction.
/// Key `j`'s outcome in a rollback chain (named by its index: the chain's trigger).
pub open spec fn cleanup_outcome_at(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int) -> bool {
    cleanup_outcome(v, keys[j].0@, start_ts, false, states[j], states[j + 1], outs[j])
}

pub open spec fn rollback_chain(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>) -> bool {
    &&& states.len() == keys.len() + 1 && outs.len() == keys.len()
    &&& states[0].modifies@.len() == 0 && states[0].start_ts == start_ts
    &&& forall|j: int| 0 <= j < keys.len() ==> #[trigger] cleanup_outcome_at(v, keys, start_ts, states, outs, j)
}

/// A cleanup's entries all concern its key: the other keys are untouched.
pub proof fn lemma_cleanup_keeps_untouched(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn,
    r: Option<ReleasedLock>, other: Seq<u8>)
    requires cleanup_outcome(v, kb, start_ts, protect, old, new, r), untouched(old.modifies@, other), other != kb,
    ensures untouched(new.modifies@, other),
{
    let t = start_ts.0 as int;
    let o = old.modifies@;
    let nw = new.modifies@;
    let n = o.len() as int;
    if (cu_own(v, kb, start_ts) || !rolls_back(v, kb, t)) && !(cu_own(v, kb, start_ts) && rolls_back(v, kb, t)) {
        lemma_rb_witness(v, kb, start_ts, !protect, !protect, old, new, r);
    }
    assert forall|j: int| 0 <= j < nw.len() implies !concerns(#[trigger] nw[j], other) by {
        if j < n {
            // the prefix is the old buffer
            if cu_own(v, kb, start_ts) {
                if rolls_back(v, kb, t) { assert(nw[j] == o[j]); } else { assert(nw.take(n)[j] == nw[j]); assert(nw[j] == o[j]); }
            } else {
                if rolls_back(v, kb, t) { assert(nw[j] == o[j]); } else { assert(nw.take(n)[j] == nw[j]); assert(nw[j] == o[j]); }
            }
        } else {
            // a new entry: one of the rollback's, on `kb`
            let m = nw[j];
            let kind_ok = m is Put || m is Delete;
            assert(kind_ok && concerns(m, kb)) by {
                if cu_own(v, kb, start_ts) && rolls_back(v, kb, t) {
                    assert(is_unlock(m, kb));
                } else if rb_norec(v, kb, start_ts, !protect) && cu_own(v, kb, start_ts) {
                    // [T3b-5 step 3c (C)] no record: the long value's deletion, the collapse, the unlock
                    let w = rb_witness(v, kb, start_ts, !protect, !protect, old, new);
                    let jc = n + (if w.0 { 1int } else { 0int });
                    let jl = jc + (if w.1 is Some { 1int } else { 0int });
                    if j == n && w.0 { assert(is_del_version(m, CF_DEFAULT, kb, t)); axiom_with_ts(kb, t); }
                    else if j == jc && w.1 is Some { assert(is_del_version(m, CF_WRITE, kb, w.1.unwrap())); axiom_with_ts(kb, w.1.unwrap()); }
                    else { assert(j == jl); assert(is_unlock(m, kb)); }
                } else if rb_norec(v, kb, start_ts, !protect) {
                    // [T3b-5 step 3c (C)] no record: the collapse alone
                    let w = rb_witness(v, kb, start_ts, !protect, !protect, old, new);
                    assert(j == n && w.1 is Some);
                    assert(is_del_version(m, CF_WRITE, kb, w.1.unwrap())); axiom_with_ts(kb, w.1.unwrap());
                } else if cu_own(v, kb, start_ts) {
                    let w = rb_witness(v, kb, start_ts, !protect, !protect, old, new);
                    let jj = n + (if w.0 { 1int } else { 0int });
                    let jc = jj + 1;
                    let jl = jc + (if w.1 is Some { 1int } else { 0int });
                    if j == n && w.0 { assert(is_del_version(m, CF_DEFAULT, kb, t)); axiom_with_ts(kb, t); }
                    else if j == jj { assert(is_put_rollback(m, kb, t)); axiom_with_ts(kb, t); }
                    else if j == jc && w.1 is Some { assert(is_del_version(m, CF_WRITE, kb, w.1.unwrap())); axiom_with_ts(kb, w.1.unwrap()); }
                    else { assert(j == jl); assert(is_unlock(m, kb)); }
                } else {
                    let w = rb_witness(v, kb, start_ts, !protect, !protect, old, new);
                    let jc = n + (if w.1 is Some { 1int } else { 0int });
                    let jj = jc + (if rb_mark(o, nw, kb, w.1) is Some { 1int } else { 0int }); // [T3b-5 step 3c-ii] the mark, if any
                    if j == n && w.1 is Some { assert(is_del_version(m, CF_WRITE, kb, w.1.unwrap())); axiom_with_ts(kb, w.1.unwrap()); }
                    else if j == jc && rb_mark(o, nw, kb, w.1) is Some { assert(is_put_lock(m, kb)); }
                    else { assert(j == jj); assert(is_put_rollback(m, kb, t)); axiom_with_ts(kb, t); }
                }
            }
            match m {
                Modify::Put(cf, k, _) => { if cf@ == CF_LOCK@ { } else { assert(user_of(k.0@) == kb); } },
                Modify::Delete(cf, k) => { if cf@ == CF_LOCK@ { } else { assert(user_of(k.0@) == kb); } },
                _ => {},
            }
        }
    }
}

/// [T2-3d] The same from the keys' agreement alone (`key_same`, what a held token gives): the certificate holds at any
/// view that agrees with the snapshot's on its keys.
/// A cleanup's outcome reads its key alone: it holds at any view that differs from the snapshot's on other keys
/// (the chain's running view).
pub proof fn lemma_cleanup_outcome_stable_same(v: MvccView, v2: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires cleanup_outcome(v, kb, start_ts, protect, old, new, r), key_same(v, v2, kb),
    ensures cleanup_outcome(v2, kb, start_ts, protect, old, new, r),
{
    let t = start_ts.0 as int;
    assert(lock_at(v2, kb) == lock_at(v, kb));
    assert(cu_own(v2, kb, start_ts) == cu_own(v, kb, start_ts));
    assert forall|c: int| #[trigger] rolls_back(v2, kb, c) == rolls_back(v, kb, c) by {}
    assert(no_record(v2, kb, t) == no_record(v, kb, t)) by {
        if no_record(v, kb, t) {
            assert forall|c: int| #[trigger] has_version(v2, kb, c) implies write_at(v2, kb, c).unwrap().start_ts.0 as int != t by {
                assert(has_version(v, kb, c));
            }
        }
        if no_record(v2, kb, t) {
            assert forall|c: int| #[trigger] has_version(v, kb, c) implies write_at(v, kb, c).unwrap().start_ts.0 as int != t by {
                assert(has_version(v2, kb, c));
            }
        }
    }
    if cu_own(v, kb, start_ts) {
        if !rolls_back(v, kb, t) {
            let lock = lock_at(v, kb).unwrap();
            assert(own_protected(v2, kb) == own_protected(v, kb)); // [T3b-5 step 3c (C)] the lock is the key's
            if has_version(v, kb, t) && !own_protected(v, kb) {
                let (dv, c) = choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch_norec(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
                    && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
                    && (collapsed is Some ==> !protect && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
                assert(rollback_batch_norec(old.modifies@, new.modifies@, kb, t, dv, c)
                    && dv == (lock.short_value is None && lock.lock_type == LockType::Put)
                    && (c is Some ==> !protect && rolls_back(v2, kb, c.unwrap()) && c.unwrap() < t));
            } else {
                let (dv, c) = choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
                    && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
                    && (collapsed is Some ==> !protect && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
                assert(rollback_batch(old.modifies@, new.modifies@, kb, t, dv, c)
                    && dv == (lock.short_value is None && lock.lock_type == LockType::Put)
                    && (c is Some ==> !protect && rolls_back(v2, kb, c.unwrap()) && c.unwrap() < t));
            }
        }
    } else {
        if !rolls_back(v, kb, t) {
            if has_version(v, kb, t) && !protect { // [T3b-5 step 3c (C)]
                let c = choose|collapsed: Option<int>| #[trigger] rollback_put_norec(old.modifies@, new.modifies@, kb, collapsed)
                    && (collapsed is Some ==> rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
                assert(rollback_put_norec(old.modifies@, new.modifies@, kb, c)
                    && (c is Some ==> rolls_back(v2, kb, c.unwrap()) && c.unwrap() < t));
            } else {
                let c = choose|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
                    && (collapsed is Some ==> !protect && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
                assert(rollback_put(old.modifies@, new.modifies@, kb, t, c)
                    && (c is Some ==> !protect && rolls_back(v2, kb, c.unwrap()) && c.unwrap() < t));
            }
        }
    }
}

/// A cleanup's outcome reads its key alone: it holds at any view that differs from the snapshot's on other keys
/// (the chain's running view).
pub proof fn lemma_cleanup_outcome_stable(v: MvccView, delta: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, protect: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires cleanup_outcome(v, kb, start_ts, protect, old, new, r), untouched(delta, kb),
    ensures cleanup_outcome(view_after(v, delta), kb, start_ts, protect, old, new, r),
{
    lemma_untouched(v, delta, kb);
    lemma_cleanup_outcome_stable_same(v, view_after(v, delta), kb, start_ts, protect, old, new, r);
}

/// The running view of the chain before key `j`.
pub open spec fn rb_run_view(v: MvccView, states: Seq<MvccTxn>, j: int) -> MvccView { view_after(v, states[j].modifies@) }

/// The log after the chain's first `j` keys: each key's cleanup stages, read at the running view.
pub open spec fn rollback_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { log } else {
        let l = rollback_log(cfg, log, v, keys, start_ts, states, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        let kb = keys[j - 1].0@;
        cleanup_log(cfg, l, vv, kb, start_ts, false, states[j - 1], states[j], cu_stages(vv, kb, start_ts, false, states[j - 1], states[j]))
    }
}

/// The schedule after the chain's first `j` keys.
pub open spec fn rollback_sched(sched: Seq<int>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 { sched } else {
        let sc = rollback_sched(sched, v, keys, start_ts, states, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        cleanup_sched(sc, cu_segs(vv, keys[j - 1].0@, start_ts, false, states[j - 1], states[j])) // [T3b-5 step 3c (C)] segments
    }
}

/// The chain of a rollback command, folded into the log key by key (roadmap §3.4): from a certified log whose replay
/// the snapshot's view represents and the chain the command certified at that view, the log with the segments of
/// the first `j` keys is certified, its replay is represented by the view after the batch so far, the store's facts
/// hold of it, every key stays fresh for the transaction, and the remaining keys are untouched by the batch.
pub proof fn lemma_rollback_chain_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        rollback_chain(v, keys, start_ts, states, outs),
        keys_hosted(cfg, i, keys, start_ts.0 as int), tx_known(cfg, start_ts.0 as int), start_ts.0 > 0,
        // [T3b-4 step 2b-3] the transaction's own async lock at its primary is not a decided one's
        forall|j2: int| 0 <= j2 < keys.len() && kid((#[trigger] keys[j2]).0@) == cfg.c[start_ts.0 as int].primary && async_own(v, keys[j2].0@, start_ts.0 as int) ==>
            !replay(log).decided.dom().contains(start_ts.0 as int),
        0 <= j <= keys.len(),
    ensures
        log_inv(cfg, i, rollback_log(cfg, log, v, keys, start_ts, states, j)),
        fully_closed(rollback_log(cfg, log, v, keys, start_ts, states, j)),
        couple(cfg, i, rb_run_view(v, states, j), replay(rollback_log(cfg, log, v, keys, start_ts, states, j))),
        view_ok(rb_run_view(v, states, j)),
        store_facts(cfg, i, replay(rollback_log(cfg, log, v, keys, start_ts, states, j))),
        extends(log, rollback_log(cfg, log, v, keys, start_ts, states, j)),
        forall|j2: int| j <= j2 < keys.len() ==> untouched(states[j].modifies@, #[trigger] keys[j2].0@),
        replay(rollback_log(cfg, log, v, keys, start_ts, states, j)).installed == replay(log).installed,
        // [T4c-H3i] an abort appears for `start_ts` alone (the transaction frame)
        forall|t2: int| t2 != start_ts.0 as int && #[trigger] replay(rollback_log(cfg, log, v, keys, start_ts, states, j)).aborted.contains(t2)
            ==> replay(log).aborted.contains(t2),
        // [PL-2] and a give-up likewise
        forall|t2: int| t2 != start_ts.0 as int && #[trigger] replay(rollback_log(cfg, log, v, keys, start_ts, states, j)).gave_up.contains(t2)
            ==> replay(log).gave_up.contains(t2),
        replay(rollback_log(cfg, log, v, keys, start_ts, states, j)).fence == replay(log).fence, // [T3b-3] the frame on the fences
        mins_shrink(replay(log), replay(rollback_log(cfg, log, v, keys, start_ts, states, j))), // [T3b-4 step 2b-3]
        replay(rollback_log(cfg, log, v, keys, start_ts, states, j)).commits == replay(log).commits,
        replay(rollback_log(cfg, log, v, keys, start_ts, states, j)).commit_auth == replay(log).commit_auth,
        replay(rollback_log(cfg, log, v, keys, start_ts, states, j)).abort_auth == replay(log).abort_auth,
        replay(rollback_log(cfg, log, v, keys, start_ts, states, j)).decided == replay(log).decided, // [T3b-4 step 2] the frame on the decisions
        replay(rollback_log(cfg, log, v, keys, start_ts, states, j)).pushed == replay(log).pushed,
        // [T2-3d] the frame on the freshness facts: rollback entries of `start_ts` alone are added
        forall|k2: int, c2: int| c2 != start_ts.0 as int && #[trigger] fresh_at(replay(log), k2, c2) ==>
            fresh_at(replay(rollback_log(cfg, log, v, keys, start_ts, states, j)), k2, c2),
        forall|k2: int, t2: int| #[trigger] fresh_start(replay(log), k2, t2) ==>
            fresh_start(replay(rollback_log(cfg, log, v, keys, start_ts, states, j)), k2, t2),
    decreases j,
{
    let t = start_ts.0 as int;
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
        assert(rb_run_view(v, states, 0) == v);
        lemma_extends_refl(log);
        assert forall|j2: int| 0 <= j2 < keys.len() implies untouched(states[0].modifies@, #[trigger] keys[j2].0@) by {}
    } else {
        lemma_rollback_chain_segments(cfg, i, log, v, keys, start_ts, states, outs, j - 1);
        let l = rollback_log(cfg, log, v, keys, start_ts, states, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        let kb = keys[j - 1].0@;
        let k = kid(kb);
        let old = states[j - 1];
        let new = states[j];
        let r = outs[j - 1];
        let st = cu_stages(vv, kb, start_ts, false, old, new);
        assert(cleanup_outcome_at(v, keys, start_ts, states, outs, j - 1));
        assert(cleanup_outcome(v, kb, start_ts, false, old, new, r));
        assert(untouched(old.modifies@, kb));
        lemma_cleanup_outcome_stable(v, old.modifies@, kb, start_ts, false, old, new, r);
        assert(is_encoded(kb) && mine(cfg, i, k) && cfg.c[t].keys.contains(k));
        lemma_untouched(v, old.modifies@, kb); // [T3b-2] the key's lock at the running view is the start's
        assert(async_own(vv, kb, t) == async_own(v, kb, t));
        lemma_cleanup_segments(cfg, i, l, vv, kb, start_ts, false, old, new, r, st);
        let l2 = cleanup_log(cfg, l, vv, kb, start_ts, false, old, new, st);
        assert(rollback_log(cfg, log, v, keys, start_ts, states, j) == l2);
        crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), replay(l), replay(l2)); // [T3b-4 step 2b-3]
        lemma_rollback_stages_view_at(v, kb, start_ts, true, true, old, new, r);
        assert(rb_run_view(v, states, j) == cleanup_view(vv, kb, start_ts, false, old, new, st));
        lemma_extends_trans(log, l, l2);
        assert forall|j2: int| j <= j2 < keys.len() implies untouched(new.modifies@, #[trigger] keys[j2].0@) by {
            assert(keys[j2].0@ != kb);
            lemma_cleanup_keeps_untouched(v, kb, start_ts, false, old, new, r, keys[j2].0@);
        }
        // [T2-3d] the frame, through the stage
        assert forall|k2: int, c2: int| c2 != t && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(replay(l2), k2, c2) by {
            assert(fresh_at(replay(l), k2, c2));
        }
        assert forall|k2: int, t2: int| #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(replay(l2), k2, t2) by {
            assert(fresh_start(replay(l), k2, t2));
        }
    }
}

/// The chain's effect is the view after all its keys (the batch starts empty: `rb_run_view(v, states, 0) == v`).
pub proof fn lemma_rollback_chain_view(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>)
    requires rollback_chain(v, keys, start_ts, states, outs),
    ensures view_after(v, states.last().modifies@) == rb_run_view(v, states, keys.len() as int),
{
    assert(states.last() == states[keys.len() as int]);
}


// ---------------------------------------------------------------------------------------------------
// The chain of a resolve command over the locks it was given (`commands/resolve_lock.rs`): each lock's key is
// committed at the status map's commit timestamp or rolled back (the unprotected cleanup), each with its own
// transaction; folded key by key with the running view
// ---------------------------------------------------------------------------------------------------

/// [T2-3d] The same from the keys' agreement alone (`key_same`, what a held token gives): the certificate holds at any
/// view that agrees with the snapshot's on its keys.
/// A commit outcome reads its key alone: it holds at any view that differs from the snapshot's on other keys.
pub proof fn lemma_commit_outcome_stable_same(v: MvccView, v2: MvccView, kb: Seq<u8>, start_ts: TimeStamp, cts: TimeStamp,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires commit_outcome(v, kb, start_ts, cts, old, new, r), key_same(v, v2, kb),
    ensures commit_outcome(v2, kb, start_ts, cts, old, new, r),
{
    assert forall|u: int, c: int| #[trigger] installs(v2, kb, u, c) == installs(v, kb, u, c) by {}
    if r is None {
        let c = choose|c: int| #[trigger] installs(v, kb, start_ts.0 as int, c);
        assert(installs(v2, kb, start_ts.0 as int, c));
    } else if is_pess_lock(lock_at(v, kb).unwrap()) && kb == crate::ports::tikv::surface::codec::enc_key(lock_at(v, kb).unwrap().primary@) {
        // [fix T-3] the stale pessimistic lock at its primary: the transaction's commit record there, the same
        let c = choose|c: int| #[trigger] installs(v, kb, start_ts.0 as int, c);
        assert(installs(v2, kb, start_ts.0 as int, c));
    }
}

/// A commit outcome reads its key alone: it holds at any view that differs from the snapshot's on other keys.
pub proof fn lemma_commit_outcome_stable(v: MvccView, delta: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, cts: TimeStamp,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires commit_outcome(v, kb, start_ts, cts, old, new, r), untouched(delta, kb),
    ensures commit_outcome(view_after(v, delta), kb, start_ts, cts, old, new, r),
{
    lemma_untouched(v, delta, kb);
    lemma_commit_outcome_stable_same(v, view_after(v, delta), kb, start_ts, cts, old, new, r);
}

/// Lock `j`'s transaction and the commit timestamp the status map gives it (zero: a rollback).
pub open spec fn rl_txn(key_locks: Seq<(Key, Lock)>, j: int) -> TimeStamp { key_locks[j].1.ts }
pub open spec fn rl_cts(statuses: Map<TimeStamp, TimeStamp>, key_locks: Seq<(Key, Lock)>, j: int) -> TimeStamp { statuses[key_locks[j].1.ts] }
pub open spec fn rl_key(key_locks: Seq<(Key, Lock)>, j: int) -> Seq<u8> { key_locks[j].0.0@ }

/// The buffer key `j`'s action starts from: the chain's state with the transaction set to the lock's (the command
/// sets `txn.start_ts` per lock; the entries are the state's).
pub open spec fn rl_old(key_locks: Seq<(Key, Lock)>, states: Seq<MvccTxn>, j: int) -> MvccTxn {
    MvccTxn { start_ts: rl_txn(key_locks, j), ..states[j] }
}

/// Key `j`'s outcome in a resolve chain: the commit at its status, or the unprotected cleanup.
pub open spec fn resolve_outcome_at(v: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int) -> bool
{
    let kb = rl_key(key_locks, j);
    let t = rl_txn(key_locks, j);
    let cts = rl_cts(statuses, key_locks, j);
    if cts.0 != 0 {
        commit_outcome(v, kb, t, cts, rl_old(key_locks, states, j), states[j + 1], outs[j])
        // [T4c] a pessimistic lock the commit no longer finds (`TxnLockNotFound` on a pessimistic lock: TiKV skips it):
        // nothing written
        || (key_locks[j].1.lock_type == LockType::Pessimistic && outs[j] is None && states[j + 1] == rl_old(key_locks, states, j))
    }
    else { cleanup_outcome(v, kb, t, false, rl_old(key_locks, states, j), states[j + 1], outs[j]) }
}

/// The chain of a resolve command over its first `done` locks (the command stops early when the batch is large).
pub open spec fn resolve_chain(v: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, done: int) -> bool
{
    &&& 0 <= done <= key_locks.len()
    &&& states.len() == done + 1 && outs.len() == done
    &&& states[0].modifies@.len() == 0
    &&& forall|j: int| 0 <= j < done ==> #[trigger] resolve_outcome_at(v, key_locks, statuses, states, outs, j)
}

/// The locks a resolve is given, as the certificates read them: encoded, distinct keys, each hosted here and one of
/// its (known) transaction's keys; a TSO start timestamp; a commit status above the start timestamp.
pub open spec fn rl_hosted(cfg: TCfg, i: int, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>) -> bool {
    &&& forall|j: int| #![trigger rl_key(key_locks, j)] 0 <= j < key_locks.len() ==> {
        let kb = rl_key(key_locks, j);
        let t = rl_txn(key_locks, j).0 as int;
        &&& is_encoded(kb) && mine(cfg, i, kid(kb)) && tx_known(cfg, t) && cfg.c[t].keys.contains(kid(kb)) && t > 0
        &&& statuses.dom().contains(rl_txn(key_locks, j))
        &&& rl_cts(statuses, key_locks, j).0 != 0 ==> t < rl_cts(statuses, key_locks, j).0
    }
    &&& forall|j: int, j2: int| 0 <= j < j2 < key_locks.len() ==> #[trigger] rl_key(key_locks, j) != #[trigger] rl_key(key_locks, j2)
}

/// [T3b-2] One lock's facts from `rl_hosted` (read per lock: the quantified forms assemble unreliably).
pub proof fn lemma_rl_hosted_at(cfg: TCfg, i: int, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, j: int)
    requires rl_hosted(cfg, i, key_locks, statuses), 0 <= j < key_locks.len(),
    ensures
        is_encoded(rl_key(key_locks, j)), rl_txn(key_locks, j).0 > 0, statuses.contains_key(rl_txn(key_locks, j)),
        rl_cts(statuses, key_locks, j).0 != 0 ==> rl_txn(key_locks, j).0 < rl_cts(statuses, key_locks, j).0,
{
    assert(rl_key(key_locks, j) == key_locks[j].0.0@);
}

/// Each remaining lock's key is fresh for its action: for a commit, no record of the key carries the commit
/// timestamp and no rollback sits at it; for a rollback, no record of the key carries the start timestamp.
pub open spec fn rl_fresh(s: Proj, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, from: int) -> bool {
    forall|j: int| from <= j < key_locks.len() ==> {
        let k = kid(#[trigger] rl_key(key_locks, j));
        if rl_cts(statuses, key_locks, j).0 != 0 { fresh_at(s, k, rl_cts(statuses, key_locks, j).0 as int) }
        else { true } // [T3b-5 step 3c-i] a rollback needs no freshness of the projection
    }
}

/// The log after the chain's first `j` locks: a commit's segment (if it wrote), or the cleanup's stages, each read
/// at the running view.
/// [T2-3d] The timestamps a resolve of the first `j` locks writes: the commit timestamps it installs (a lock with a
/// commit status) and the transactions it rolls back (a lock without) — what the other commands' freshness facts
/// must avoid.
/// [T2-4e] The freshness a resolve's chain needs: of a lock committed by the chain (`outs[j] is Some`), its key's
/// freshness for the commit timestamp; of a lock rolled back, its key's freshness for the start timestamp (a lock
/// already committed — the duplicate's `None` — gets no segment and needs no freshness).
pub open spec fn rl_fresh_of(s: Proj, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, outs: Seq<Option<ReleasedLock>>, from: int) -> bool {
    forall|j: int| from <= j < key_locks.len() ==> {
        let k = kid(#[trigger] rl_key(key_locks, j));
        if rl_cts(statuses, key_locks, j).0 != 0 { outs[j] is Some ==> fresh_at(s, k, rl_cts(statuses, key_locks, j).0 as int) }
        else { true } // [T3b-5 step 3c-i] a rollback needs no freshness of the projection
    }
}
/// [PL-9] The resolve's committed locks as a commit needs them (`commit_key_ok`: no installed record at the status's
/// commit timestamp, a rollback there marked on the lock), from the `from`-th on.
pub open spec fn rl_key_ok_of(s: Proj, v: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, outs: Seq<Option<ReleasedLock>>, from: int) -> bool {
    forall|j: int| from <= j < key_locks.len() ==> {
        let kb = #[trigger] rl_key(key_locks, j);
        rl_cts(statuses, key_locks, j).0 != 0 && outs[j] is Some ==>
            crate::ports::tikv::surface::segments::commit_key_ok(s, v, kb, rl_cts(statuses, key_locks, j).0 as int)
    }
}

/// [PL-9] The classic freshness gives the commit-ready form (`lemma_marked_of_fresh`).
pub proof fn lemma_rl_key_ok_of_fresh(cfg: TCfg, i: int, v: MvccView, s: Proj, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, outs: Seq<Option<ReleasedLock>>)
    requires view_ok(v), couple(cfg, i, v, s), rl_hosted(cfg, i, key_locks, statuses), rl_fresh_of(s, key_locks, statuses, outs, 0),
    ensures rl_key_ok_of(s, v, key_locks, statuses, outs, 0),
{
    assert forall|j: int| 0 <= j < key_locks.len() implies ({
        let kb = #[trigger] rl_key(key_locks, j);
        rl_cts(statuses, key_locks, j).0 != 0 && outs[j] is Some ==>
            crate::ports::tikv::surface::segments::commit_key_ok(s, v, kb, rl_cts(statuses, key_locks, j).0 as int)
    }) by {
        let kb = rl_key(key_locks, j);
        if rl_cts(statuses, key_locks, j).0 != 0 && outs[j] is Some {
            assert(is_encoded(kb) && mine(cfg, i, kid(kb)));
            lemma_marked_of_fresh(cfg, i, v, s, kb, rl_cts(statuses, key_locks, j).0 as int);
        }
    }
}

/// The uniform freshness implies the chain's.
pub proof fn lemma_rl_fresh_of(s: Proj, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, outs: Seq<Option<ReleasedLock>>)
    requires rl_fresh(s, key_locks, statuses, 0),
    ensures rl_fresh_of(s, key_locks, statuses, outs, 0),
{
}

pub open spec fn rl_excluded_at(key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, j: int, c2: int) -> bool {
    exists|j2: int| 0 <= j2 < j && ((#[trigger] rl_cts(statuses, key_locks, j2)).0 != 0 && rl_cts(statuses, key_locks, j2).0 as int == c2
        || rl_cts(statuses, key_locks, j2).0 == 0 && rl_txn(key_locks, j2).0 as int == c2)
}
pub open spec fn rl_excluded_start(key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, j: int, t2: int) -> bool {
    exists|j2: int| 0 <= j2 < j && (#[trigger] rl_cts(statuses, key_locks, j2)).0 != 0 && rl_cts(statuses, key_locks, j2).0 as int == t2
}
/// The exclusions grow with the locks resolved.
pub proof fn lemma_rl_excluded_mono(key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, j: int, x: int)
    ensures
        rl_excluded_at(key_locks, statuses, j - 1, x) ==> rl_excluded_at(key_locks, statuses, j, x),
        rl_excluded_start(key_locks, statuses, j - 1, x) ==> rl_excluded_start(key_locks, statuses, j, x),
{
    if rl_excluded_at(key_locks, statuses, j - 1, x) {
        let j2 = choose|j2: int| 0 <= j2 < j - 1 && ((#[trigger] rl_cts(statuses, key_locks, j2)).0 != 0 && rl_cts(statuses, key_locks, j2).0 as int == x
            || rl_cts(statuses, key_locks, j2).0 == 0 && rl_txn(key_locks, j2).0 as int == x);
        assert(0 <= j2 < j);
    }
    if rl_excluded_start(key_locks, statuses, j - 1, x) {
        let j2 = choose|j2: int| 0 <= j2 < j - 1 && (#[trigger] rl_cts(statuses, key_locks, j2)).0 != 0 && rl_cts(statuses, key_locks, j2).0 as int == x;
        assert(0 <= j2 < j);
    }
}

pub open spec fn resolve_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int) -> Seq<Entry>
    decreases j,
{
    if j <= 0 { log } else {
        let l = resolve_log(cfg, log, v, key_locks, statuses, states, outs, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        let kb = rl_key(key_locks, j - 1);
        let t = rl_txn(key_locks, j - 1);
        let cts = rl_cts(statuses, key_locks, j - 1);
        if cts.0 != 0 {
            if outs[j - 1] is Some {
                // [T4c] a stale pessimistic lock removed (the released lock carries no commit timestamp): its rollback
                if outs[j - 1].unwrap().commit_ts.0 == 0 { action_seg(cfg, l, crate::ports::tikv::surface::couple::pess_rollback_label(kid(kb), t.0 as int)) }
                else { action_seg(cfg, l, commit_label(cfg, replay(l), kid(kb), t.0 as int, cts.0 as int)) }
            } else { l }
        } else {
            let old = rl_old(key_locks, states, j - 1);
            cleanup_log(cfg, l, vv, kb, t, false, old, states[j], cu_stages(vv, kb, t, false, old, states[j]))
        }
    }
}

/// The schedule after the chain's first `j` locks.
pub open spec fn resolve_sched(sched: Seq<int>, v: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int) -> Seq<int>
    decreases j,
{
    if j <= 0 { sched } else {
        let sc = resolve_sched(sched, v, key_locks, statuses, states, outs, j - 1);
        let vv = rb_run_view(v, states, j - 1);
        let kb = rl_key(key_locks, j - 1);
        let t = rl_txn(key_locks, j - 1);
        if rl_cts(statuses, key_locks, j - 1).0 != 0 { if outs[j - 1] is Some { sc.push(0) } else { sc } }
        else { cleanup_sched(sc, cu_segs(vv, kb, t, false, rl_old(key_locks, states, j - 1), states[j])) } // [T3b-5 step 3c (C)] segments
    }
}

/// The chain of a resolve command, folded into the log lock by lock (roadmap §3.4): from a certified log whose
/// replay the snapshot's view represents and the chain the command certified at that view, the log with the
/// segments of the first `j` locks is certified, its replay is represented by the view after the batch so far, the
/// store's facts hold of it, the remaining locks' keys are fresh for their actions and untouched by the batch.
/// [T4c-H3i] `t` is the transaction of one of the first `j` resolved locks.
pub open spec fn rl_txn_among(key_locks: Seq<(Key, Lock)>, j: int, t: int) -> bool {
    exists|j2: int| 0 <= j2 < j && (#[trigger] rl_txn(key_locks, j2)).0 as int == t
}

/// [T4c-H3i] One resolved lock's step leaves the other transactions' status and records.
pub open spec fn rl_step_kept(s0: Proj, s1: Proj, t: int) -> bool {
    &&& forall|t2: int| t2 != t && #[trigger] s1.commits.dom().contains(t2) ==> s0.commits.dom().contains(t2)
    &&& forall|t2: int| t2 != t && #[trigger] s1.aborted.contains(t2) ==> s0.aborted.contains(t2)
    &&& forall|p: (int, int)| p.0 != t && #[trigger] s1.installed.dom().contains(p) ==> s0.installed.dom().contains(p)
}

pub proof fn lemma_resolve_chain_segments(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, key_locks: Seq<(Key, Lock)>,
    statuses: Map<TimeStamp, TimeStamp>, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, done: int, j: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        resolve_chain(v, key_locks, statuses, states, outs, done),
        rl_hosted(cfg, i, key_locks, statuses),
        rl_key_ok_of(replay(log), v, key_locks, statuses, outs, 0), // [T2-4e] the committed locks' freshness alone ([PL-9] as a commit needs it)
        forall|j2: int| 0 <= j2 < key_locks.len() && rl_cts(statuses, key_locks, j2).0 == 0 && kid(#[trigger] rl_key(key_locks, j2)) == cfg.c[rl_txn(key_locks, j2).0 as int].primary
            && async_own(v, rl_key(key_locks, j2), rl_txn(key_locks, j2).0 as int) ==> !replay(log).decided.dom().contains(rl_txn(key_locks, j2).0 as int), // [T3b-4 step 2b-3]
        // [T3b-4 step 2b] a committed lock's transaction, if decided, is decided and committed at the status
        forall|j2: int| 0 <= j2 < key_locks.len() && rl_cts(statuses, key_locks, j2).0 != 0 ==>
            decided_commit(replay(log), (#[trigger] rl_txn(key_locks, j2)).0 as int, rl_cts(statuses, key_locks, j2).0 as int),
        // [PL-2] a committed lock's transaction is not given up (the resolver's contract, `resolve_evidence_at`)
        forall|j2: int| 0 <= j2 < key_locks.len() && rl_cts(statuses, key_locks, j2).0 != 0 ==>
            !replay(log).gave_up.contains((#[trigger] rl_txn(key_locks, j2)).0 as int),
        0 <= j <= done,
    ensures
        // [PL-2] and stays so: the chain gives up only the transactions it rolls back
        forall|j2: int| 0 <= j2 < key_locks.len() && rl_cts(statuses, key_locks, j2).0 != 0 ==>
            !replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)).gave_up.contains((#[trigger] rl_txn(key_locks, j2)).0 as int),
        replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)).decided == replay(log).decided, // [T3b-4 step 2]
        log_inv(cfg, i, resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)),
        fully_closed(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)),
        couple(cfg, i, rb_run_view(v, states, j), replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j))),
        view_ok(rb_run_view(v, states, j)),
        store_facts(cfg, i, replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j))),
        extends(log, resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)),
        rl_key_ok_of(replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)), v, key_locks, statuses, outs, j), // [PL-9]
        forall|j2: int| j <= j2 < key_locks.len() ==> untouched(states[j].modifies@, #[trigger] rl_key(key_locks, j2)),
        replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)).commit_auth == replay(log).commit_auth,
        replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)).abort_auth == replay(log).abort_auth,
        replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)).decided == replay(log).decided, // [T3b-4 step 2] the frame on the decisions
        // [T3b-4 step 2b] a decided transaction's commit is untouched (`ResolveCommit` for a decided one; `CommitPrimary` only for an undecided one)
        forall|t2: int, c2: int| #[trigger] decided_commit(replay(log), t2, c2) ==> decided_commit(replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)), t2, c2),
        replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)).fence == replay(log).fence, // [T3b-3]
        mins_shrink(replay(log), replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j))), // [T3b-4 step 2b-3]
        // [T2-3d] the frame on the freshness facts: the commit timestamps installed and the transactions rolled back are
        // the resolved locks' (`rl_excluded_at` / `rl_excluded_start`)
        forall|k2: int, c2: int| !rl_excluded_at(key_locks, statuses, j, c2) && #[trigger] fresh_at(replay(log), k2, c2) ==>
            fresh_at(replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)), k2, c2),
        forall|k2: int, t2: int| !rl_excluded_start(key_locks, statuses, j, t2) && #[trigger] fresh_start(replay(log), k2, t2) ==>
            fresh_start(replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)), k2, t2),
        // [T4c-H3i] the transaction frame: a commit, an abort or a record appears for a resolved lock's transaction alone
        forall|t2: int| !rl_txn_among(key_locks, j, t2) && #[trigger] replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)).commits.dom().contains(t2) ==> replay(log).commits.dom().contains(t2),
        forall|t2: int| !rl_txn_among(key_locks, j, t2) && #[trigger] replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)).aborted.contains(t2) ==> replay(log).aborted.contains(t2),
        forall|p: (int, int)| !rl_txn_among(key_locks, j, p.0) && #[trigger] replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)).installed.dom().contains(p) ==> replay(log).installed.dom().contains(p),
    decreases j,
{
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
        assert(rb_run_view(v, states, 0) == v);
        lemma_extends_refl(log);
        assert forall|j2: int| 0 <= j2 < key_locks.len() implies untouched(states[0].modifies@, #[trigger] rl_key(key_locks, j2)) by {}
    } else {
        lemma_resolve_chain_segments(cfg, i, log, v, key_locks, statuses, states, outs, done, j - 1);
        let l = resolve_log(cfg, log, v, key_locks, statuses, states, outs, j - 1);
        let s = replay(l);
        let vv = rb_run_view(v, states, j - 1);
        let kb = rl_key(key_locks, j - 1);
        let k = kid(kb);
        let t = rl_txn(key_locks, j - 1);
        let tt = t.0 as int;
        let cts = rl_cts(statuses, key_locks, j - 1);
        let old = rl_old(key_locks, states, j - 1);
        let new = states[j];
        let r = outs[j - 1];
        assert(resolve_outcome_at(v, key_locks, statuses, states, outs, j - 1));
        assert(old.modifies@ == states[j - 1].modifies@);
        assert(vv == view_after(v, old.modifies@));
        assert(untouched(old.modifies@, kb));
        assert(is_encoded(kb) && mine(cfg, i, k) && tx_known(cfg, tt) && cfg.c[tt].keys.contains(k));
        assert(kof(k) == kb);
        if cts.0 != 0 {
            let c = cts.0 as int;
            if commit_outcome(v, kb, t, cts, old, new, r) {
                lemma_commit_outcome_stable(v, old.modifies@, kb, t, cts, old, new, r);
            } else {
                assert(r is None && new == old); // [T4c] a stale pessimistic lock the commit no longer finds: skipped
            }
            if r is Some && crate::ports::tikv::surface::couple::is_pess_lock(lock_at(vv, kb).unwrap()) {
                // [T4c] a stale pessimistic lock of the transaction, removed with no record: its pessimistic rollback
                let label = crate::ports::tikv::surface::couple::pess_rollback_label(k, tt);
                crate::ports::tikv::surface::couple::lemma_pess_rollback_cert(cfg, i, vv, s, kb, t);
                let s_ = local_apply(cfg, s, no_ev(), Action::PessimisticRollback { txn: tt, key: k });
                lemma_action_seg(cfg, i, l, label);
                let l2 = action_seg(cfg, l, label);
                assert(r.unwrap().commit_ts.0 == 0);
                assert(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j) == l2);
                assert(replay(l2) == s_);
                // the view after: the unlock alone
                assert(new.modifies@ == old.modifies@.push(new.modifies@.last()));
                assert(new.modifies@.drop_last() == old.modifies@);
                lemma_apply_unlock(vv, new.modifies@.last(), kb);
                assert(rb_run_view(v, states, j) == crate::ports::tikv::surface::couple::pess_rollback_view(vv, kb));
                crate::ports::tikv::surface::couple::lemma_pess_rollback_keeps_facts(cfg, i, s, k, tt);
                lemma_action_seg_extends(cfg, l, label);
                lemma_extends_trans(log, l, l2);
                assert(s_.decided == s.decided && s_.commits == s.commits && s_.installed == s.installed && s_.mins == s.mins);
                assert(mins_shrink(s, s_));
                crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), s, s_);
                assert forall|t2: int, c2: int| #[trigger] decided_commit(replay(log), t2, c2) implies decided_commit(s_, t2, c2) by {
                    assert(decided_commit(s, t2, c2));
                }
                assert forall|k2: int, c2: int| !rl_excluded_at(key_locks, statuses, j, c2) && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(replay(l2), k2, c2) by {
                    lemma_rl_excluded_mono(key_locks, statuses, j, c2);
                    assert(!rl_excluded_at(key_locks, statuses, j - 1, c2));
                    assert(fresh_at(s, k2, c2));
                }
                assert forall|k2: int, t2: int| !rl_excluded_start(key_locks, statuses, j, t2) && #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(replay(l2), k2, t2) by {
                    lemma_rl_excluded_mono(key_locks, statuses, j, t2);
                    assert(!rl_excluded_start(key_locks, statuses, j - 1, t2));
                    assert(fresh_start(s, k2, t2));
                }
                assert forall|j2: int| j <= j2 < key_locks.len() implies untouched(new.modifies@, #[trigger] rl_key(key_locks, j2)) by {
                    assert(rl_key(key_locks, j2) != kb);
                    crate::ports::tikv::surface::couple::lemma_unlock_keeps_untouched(old, new, kb, rl_key(key_locks, j2));
                }
                assert forall|j2: int| j <= j2 < key_locks.len() implies ({
                    let kb2 = #[trigger] rl_key(key_locks, j2);
                    rl_cts(statuses, key_locks, j2).0 != 0 && outs[j2] is Some ==>
                        crate::ports::tikv::surface::segments::commit_key_ok(replay(l2), v, kb2, rl_cts(statuses, key_locks, j2).0 as int)
                }) by {
                    assert(rl_key(key_locks, j2) != kb);
                    lemma_kid_distinct(rl_key(key_locks, j2), kb);
                }
                assert(rl_step_kept(s, replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)), tt)); // [T4c-H3i]
            } else if r is Some {
                let lock = lock_at(vv, kb).unwrap();
                let b = commit_bytes(old.modifies@, new.modifies@);
                let label = commit_label(cfg, s, k, tt, c);
                // [PL-9] the key as the commit needs it: no installed record at `c` (carried), a rollback there marked on
                // the lock (read at the chain's view: the key is untouched so far)
                assert(crate::ports::tikv::surface::segments::commit_key_ok(s, v, kb, c));
                lemma_untouched(v, old.modifies@, kb);
                assert(lock_at(v, kb) == Some(lock) && !crate::ports::tikv::surface::couple::is_pess_lock(lock));
                assert(rolls_back(vv, kb, c) == rolls_back(v, kb, c));
                assert(crate::ports::tikv::surface::couple::commit_marked(vv, kb, c));
                assert(decided_commit(s, tt, c)); // [T3b-4 step 2b] the frame at the previous stage
                assert(r.unwrap().commit_ts == cts);
                lemma_commit_cert(cfg, i, vv, s, kb, lock, t, c, b);
                lemma_action_seg(cfg, i, l, label);
                let l2 = action_seg(cfg, l, label);
                assert(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j) == l2);
                lemma_commit_batch_view(v, old.modifies@, new.modifies@, kb, c);
                assert(rb_run_view(v, states, j) == commit_view(vv, kb, c, b));
                assert(k == cfg.c[tt].primary && !s.decided.dom().contains(tt) ==> !s.commits.dom().contains(tt)) by { // [T3b-4 step 2b] the Couple
                    if k == cfg.c[tt].primary { assert(primary_home(cfg, tt) == i); assert(!s.installed.dom().contains((tt, k))); }
                }
                lemma_commit_keeps_facts(cfg, i, s, k, tt, c);
                lemma_action_seg_extends(cfg, l, label);
                lemma_extends_trans(log, l, l2);
                // [T3b-4 step 2b] the decided commits are untouched by this commit segment
                let s_ = local_apply(cfg, s, commit_ev(c), commit_action(cfg, s, k, tt));
                assert(replay(l2) == s_);
                assert(s_.decided == s.decided);
                assert(s_.locks == s.locks.remove(k) && s_.mins == s.mins.remove(k)); // [T3b-4 step 2b-3] the minima frame
                assert(mins_shrink(s, s_));
                crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), s, s_);
                assert forall|t2: int, c2: int| #[trigger] decided_commit(replay(log), t2, c2) implies decided_commit(s_, t2, c2) by {
                    assert(decided_commit(s, t2, c2));
                    if s_.decided.dom().contains(t2) {
                        if t2 == tt { assert(s_.commits == s.commits); }
                        else if k == cfg.c[tt].primary && !s.decided.dom().contains(tt) { assert(s_.commits == s.commits.insert(tt, c)); }
                        else { assert(s_.commits == s.commits); }
                    }
                }
                // [T2-3d] the frame, through this lock's commit segment
                assert forall|k2: int, c2: int| !rl_excluded_at(key_locks, statuses, j, c2) && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(replay(l2), k2, c2) by {
                    lemma_rl_excluded_mono(key_locks, statuses, j, c2);
                assert(!rl_excluded_at(key_locks, statuses, j - 1, c2));
                    assert(fresh_at(s, k2, c2));
                    assert(c2 != c);
                }
                assert forall|k2: int, t2: int| !rl_excluded_start(key_locks, statuses, j, t2) && #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(replay(l2), k2, t2) by {
                    lemma_rl_excluded_mono(key_locks, statuses, j, t2);
                assert(!rl_excluded_start(key_locks, statuses, j - 1, t2));
                    assert(fresh_start(s, k2, t2));
                    assert(t2 != c);
                }
                // the remaining locks' keys are other keys: their freshness survives, their entries untouched
                assert forall|j2: int| j <= j2 < key_locks.len() implies untouched(new.modifies@, #[trigger] rl_key(key_locks, j2)) by {
                    assert(rl_key(key_locks, j2) != kb);
                    lemma_commit_keeps_untouched(old.modifies@, new.modifies@, kb, c, rl_key(key_locks, j2));
                }
                assert forall|j2: int| j <= j2 < key_locks.len() implies ({
                    let kb2 = #[trigger] rl_key(key_locks, j2);
                    rl_cts(statuses, key_locks, j2).0 != 0 && outs[j2] is Some ==>
                        crate::ports::tikv::surface::segments::commit_key_ok(replay(l2), v, kb2, rl_cts(statuses, key_locks, j2).0 as int)
                }) by {
                    assert(rl_key(key_locks, j2) != kb);
                    lemma_kid_distinct(rl_key(key_locks, j2), kb);
                }
                assert(rl_step_kept(s, replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)), tt)); // [T4c-H3i] the commit's record and status are `tt`'s
            } else {
                assert(new == old);
                assert(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j) == l);
                assert(rl_step_kept(s, replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)), tt)); // [T4c-H3i]
                assert(rb_run_view(v, states, j) == vv);
                assert forall|k2: int, c2: int| !rl_excluded_at(key_locks, statuses, j, c2) && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(replay(l), k2, c2) by {
                    lemma_rl_excluded_mono(key_locks, statuses, j, c2);
                assert(!rl_excluded_at(key_locks, statuses, j - 1, c2));
                }
                assert forall|k2: int, t2: int| !rl_excluded_start(key_locks, statuses, j, t2) && #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(replay(l), k2, t2) by {
                    lemma_rl_excluded_mono(key_locks, statuses, j, t2);
                assert(!rl_excluded_start(key_locks, statuses, j - 1, t2));
                }
            }
        } else {
            assert(cleanup_outcome(v, kb, t, false, old, new, r));
            lemma_cleanup_outcome_stable(v, old.modifies@, kb, t, false, old, new, r);
            let st = cu_stages(vv, kb, t, false, old, new);
            lemma_untouched(v, old.modifies@, kb); // [T3b-2]
            assert(async_own(vv, kb, tt) == async_own(v, kb, tt));
            lemma_cleanup_segments(cfg, i, l, vv, kb, t, false, old, new, r, st);
            let l2 = cleanup_log(cfg, l, vv, kb, t, false, old, new, st);
            assert(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j) == l2);
            crate::ports::tikv::surface::couple::lemma_mins_shrink_trans(replay(log), replay(l), replay(l2)); // [T3b-4 step 2b-3]
            // [T3b-4 step 2b] a rollback stage touches neither the commits nor the decisions
            assert forall|t2: int, c2: int| #[trigger] decided_commit(replay(log), t2, c2) implies decided_commit(replay(l2), t2, c2) by {
                assert(decided_commit(replay(l), t2, c2));
                assert(replay(l2).commits == replay(l).commits && replay(l2).decided == replay(l).decided);
            }
            lemma_rollback_stages_view_at(v, kb, t, true, true, old, new, r);
            assert(rb_run_view(v, states, j) == cleanup_view(vv, kb, t, false, old, new, st));
            lemma_extends_trans(log, l, l2);
            assert forall|j2: int| j <= j2 < key_locks.len() implies untouched(new.modifies@, #[trigger] rl_key(key_locks, j2)) by {
                assert(rl_key(key_locks, j2) != kb);
                lemma_cleanup_keeps_untouched(v, kb, t, false, old, new, r, rl_key(key_locks, j2));
            }
            assert forall|j2: int| j <= j2 < key_locks.len() implies ({
                let kb2 = #[trigger] rl_key(key_locks, j2);
                rl_cts(statuses, key_locks, j2).0 != 0 && outs[j2] is Some ==>
                    crate::ports::tikv::surface::segments::commit_key_ok(replay(l2), v, kb2, rl_cts(statuses, key_locks, j2).0 as int)
            }) by {
                let k2 = kid(rl_key(key_locks, j2));
                assert(rl_key(key_locks, j2) != kb);
                lemma_kid_distinct(rl_key(key_locks, j2), kb);
                assert(replay(l2).installed == replay(l).installed);
                if rl_cts(statuses, key_locks, j2).0 != 0 && outs[j2] is Some {
                    let c2 = rl_cts(statuses, key_locks, j2).0 as int;
                    assert(crate::ports::tikv::surface::segments::commit_key_ok(s, v, rl_key(key_locks, j2), c2));
                }
            }
            // [T2-3d] the frame, through this lock's rollback segment(s)
            assert forall|k2: int, c2: int| !rl_excluded_at(key_locks, statuses, j, c2) && #[trigger] fresh_at(replay(log), k2, c2) implies fresh_at(replay(l2), k2, c2) by {
                lemma_rl_excluded_mono(key_locks, statuses, j, c2);
                assert(!rl_excluded_at(key_locks, statuses, j - 1, c2));
                assert(fresh_at(s, k2, c2));
                assert(c2 != tt);
            }
            assert forall|k2: int, t2: int| !rl_excluded_start(key_locks, statuses, j, t2) && #[trigger] fresh_start(replay(log), k2, t2) implies fresh_start(replay(l2), k2, t2) by {
                lemma_rl_excluded_mono(key_locks, statuses, j, t2);
                assert(!rl_excluded_start(key_locks, statuses, j - 1, t2));
                assert(fresh_start(s, k2, t2));
            }
            assert(rl_step_kept(s, replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j)), tt)); // [T4c-H3i] the rollback's abort is `tt`'s
        }
        // [T4c-H3i] the transaction frame: this step's (`rl_step_kept`, `tt` among the resolved locks') and the earlier ones'
        let sn = replay(resolve_log(cfg, log, v, key_locks, statuses, states, outs, j));
        assert(rl_txn(key_locks, j - 1).0 as int == tt);
        assert forall|t2: int| !rl_txn_among(key_locks, j, t2) implies t2 != tt && !rl_txn_among(key_locks, j - 1, t2) by {
            if t2 == tt { assert(rl_txn_among(key_locks, j, t2)); }
            if rl_txn_among(key_locks, j - 1, t2) {
                let j2 = choose|j2: int| 0 <= j2 < j - 1 && (#[trigger] rl_txn(key_locks, j2)).0 as int == t2;
                assert(rl_txn_among(key_locks, j, t2));
            }
        }
        assert forall|t2: int| !rl_txn_among(key_locks, j, t2) && #[trigger] sn.commits.dom().contains(t2) implies replay(log).commits.dom().contains(t2) by {
            assert(s.commits.dom().contains(t2));
        }
        assert forall|t2: int| !rl_txn_among(key_locks, j, t2) && #[trigger] sn.aborted.contains(t2) implies replay(log).aborted.contains(t2) by {
            assert(s.aborted.contains(t2));
        }
        assert forall|p: (int, int)| !rl_txn_among(key_locks, j, p.0) && #[trigger] sn.installed.dom().contains(p) implies replay(log).installed.dom().contains(p) by {
            assert(s.installed.dom().contains(p));
        }
    }
}


/// The bytes a resolve's locks charge at most, in order: a commit's two entries or a rollback's four, by the status.
pub open spec fn rl_cost(key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, j: int) -> int {
    if rl_cts(statuses, key_locks, j).0 != 0 { per_key_cost(rl_key(key_locks, j)) } else { rollback_cost(rl_key(key_locks, j)) }
}
pub open spec fn resolve_keys_cost(key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { resolve_keys_cost(key_locks, statuses, n - 1) + rl_cost(key_locks, statuses, n - 1) }
}
pub proof fn lemma_rl_cost_prefix(key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, i: int, n: int)
    requires 0 <= i <= n,
    ensures resolve_keys_cost(key_locks, statuses, i) <= resolve_keys_cost(key_locks, statuses, n),
    decreases n - i,
{
    if i < n {
        lemma_rl_cost_prefix(key_locks, statuses, i + 1, n);
        assert(rl_cost(key_locks, statuses, i) >= 0);
    }
}

/// The chain's effect is the view after all its locks (the batch starts empty).
pub proof fn lemma_resolve_chain_view(v: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, done: int)
    requires resolve_chain(v, key_locks, statuses, states, outs, done),
    ensures view_after(v, states.last().modifies@) == rb_run_view(v, states, done),
{
    assert(states.last() == states[done]);
}


// ---------------------------------------------------------------------------------------------------
// Certificate stability for the T1c commands (roadmap §3.4): a chain certified at the snapshot holds at any view
// that differs from the snapshot's on other keys (the batches other commands append between the snapshot and the
// effect, under the latches on the command's keys)
// ---------------------------------------------------------------------------------------------------

/// [T2-3d] The same from the keys' agreement alone (`key_same`, what a held token gives): the certificate holds at any
/// view that agrees with the snapshot's on its keys.
/// A rollback chain reads its keys only.
pub proof fn lemma_rollback_chain_stable_same(v: MvccView, v2: MvccView, keys: Seq<Key>, start_ts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>)
    requires
        rollback_chain(v, keys, start_ts, states, outs),
        forall|j: int| 0 <= j < keys.len() ==> key_same(v, v2, (#[trigger] keys[j]).0@),
    ensures rollback_chain(v2, keys, start_ts, states, outs),
{
    assert forall|j: int| 0 <= j < keys.len() implies #[trigger] cleanup_outcome_at(v2, keys, start_ts, states, outs, j) by {
        assert(cleanup_outcome_at(v, keys, start_ts, states, outs, j));
        lemma_cleanup_outcome_stable_same(v, v2, keys[j].0@, start_ts, false, states[j], states[j + 1], outs[j]);
    }
}

/// A rollback chain reads its keys only.
pub proof fn lemma_rollback_chain_stable(v: MvccView, delta: Seq<Modify>, keys: Seq<Key>, start_ts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>)
    requires
        rollback_chain(v, keys, start_ts, states, outs),
        forall|j: int| 0 <= j < keys.len() ==> untouched(delta, #[trigger] keys[j].0@),
    ensures rollback_chain(view_after(v, delta), keys, start_ts, states, outs),
{
    assert forall|j: int| 0 <= j < keys.len() implies key_same(v, view_after(v, delta), #[trigger] keys[j].0@) by {
        lemma_untouched(v, delta, keys[j].0@);
    }
    lemma_rollback_chain_stable_same(v, view_after(v, delta), keys, start_ts, states, outs);
}

/// [T2-3d] The same from the keys' agreement alone (`key_same`, what a held token gives): the certificate holds at any
/// view that agrees with the snapshot's on its keys.
/// A resolve chain reads its locks' keys only.
pub proof fn lemma_resolve_chain_stable_same(v: MvccView, v2: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, done: int)
    requires
        resolve_chain(v, key_locks, statuses, states, outs, done),
        forall|j: int| 0 <= j < key_locks.len() ==> key_same(v, v2, #[trigger] rl_key(key_locks, j)),
    ensures resolve_chain(v2, key_locks, statuses, states, outs, done),
{
    assert forall|j: int| 0 <= j < done implies #[trigger] resolve_outcome_at(v2, key_locks, statuses, states, outs, j) by {
        assert(resolve_outcome_at(v, key_locks, statuses, states, outs, j));
        let kb = rl_key(key_locks, j);
        let t = rl_txn(key_locks, j);
        let cts = rl_cts(statuses, key_locks, j);
        if cts.0 != 0 {
            if commit_outcome(v, kb, t, cts, rl_old(key_locks, states, j), states[j + 1], outs[j]) { // [T4c] else the stale pessimistic skip, view-free
                lemma_commit_outcome_stable_same(v, v2, kb, t, cts, rl_old(key_locks, states, j), states[j + 1], outs[j]);
            }
        } else {
            lemma_cleanup_outcome_stable_same(v, v2, kb, t, false, rl_old(key_locks, states, j), states[j + 1], outs[j]);
        }
    }
}

/// A resolve chain reads its locks' keys only.
pub proof fn lemma_resolve_chain_stable(v: MvccView, delta: Seq<Modify>, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, done: int)
    requires
        resolve_chain(v, key_locks, statuses, states, outs, done),
        forall|j: int| 0 <= j < key_locks.len() ==> untouched(delta, #[trigger] rl_key(key_locks, j)),
    ensures resolve_chain(view_after(v, delta), key_locks, statuses, states, outs, done),
{
    assert forall|j: int| 0 <= j < key_locks.len() implies key_same(v, view_after(v, delta), #[trigger] rl_key(key_locks, j)) by {
        lemma_untouched(v, delta, rl_key(key_locks, j));
    }
    lemma_resolve_chain_stable_same(v, view_after(v, delta), key_locks, statuses, states, outs, done);
}

/// [T2-3d] The same from the keys' agreement alone (`key_same`, what a held token gives): the certificate holds at any
/// view that agrees with the snapshot's on its keys.
/// A check's outcome reads its key alone (the lock, the records of the key).
pub proof fn lemma_check_outcome_stable_same(v: MvccView, v2: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, current_ts: TimeStamp,
    caller_start_ts: TimeStamp, rollback_if_not_exist: bool, resolving: bool, old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>))
    requires check_outcome(v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r), key_same(v, v2, kb),
    ensures check_outcome(v2, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r),
{
    let t = lock_ts.0 as int;
    assert(lock_at(v2, kb) == lock_at(v, kb));
    assert forall|c: int| #[trigger] rolls_back(v2, kb, c) == rolls_back(v, kb, c) by {}
    assert forall|u: int, c: int| #[trigger] installs(v2, kb, u, c) == installs(v, kb, u, c) by {}
    assert(no_record(v2, kb, t) == no_record(v, kb, t)) by {
        if no_record(v, kb, t) {
            assert forall|c: int| #[trigger] has_version(v2, kb, c) implies write_at(v2, kb, c).unwrap().start_ts.0 as int != t by { assert(has_version(v, kb, c)); }
        }
        if no_record(v2, kb, t) {
            assert forall|c: int| #[trigger] has_version(v, kb, c) implies write_at(v, kb, c).unwrap().start_ts.0 as int != t by { assert(has_version(v2, kb, c)); }
        }
    }
    if cu_own(v, kb, lock_ts) {
        // the lock path: `TtlExpire` is the rollback shape at the lock, `Uncommitted` reads the lock alone
        match r.0 {
            TxnStatus::TtlExpire => {
                lemma_cleanup_outcome_stable_core_same(v, v2, kb, lock_ts, old, new, r.1);
            },
            _ => {},
        }
    } else {
        // the missing-lock path: the records of `kb`
        match r.0 {
            TxnStatus::LockNotExist => {
                assert(!(MissingLockAction::rollback_spec(rollback_if_not_exist) is Rollback)); // [T3b-5 step 3c (C)]
                let c = choose|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
                    && (collapsed is Some ==> MissingLockAction::rollback_spec(rollback_if_not_exist) is Rollback && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
                assert(rollback_put(old.modifies@, new.modifies@, kb, t, c)
                    && (c is Some ==> MissingLockAction::rollback_spec(rollback_if_not_exist) is Rollback && rolls_back(v2, kb, c.unwrap()) && c.unwrap() < t));
            },
            _ => {},
        }
    }
}

/// A check's outcome reads its key alone (the lock, the records of the key).
pub proof fn lemma_check_outcome_stable(v: MvccView, delta: Seq<Modify>, kb: Seq<u8>, lock_ts: TimeStamp, current_ts: TimeStamp,
    caller_start_ts: TimeStamp, rollback_if_not_exist: bool, resolving: bool, old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>))
    requires check_outcome(v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r), untouched(delta, kb),
    ensures check_outcome(view_after(v, delta), kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r),
{
    lemma_untouched(v, delta, kb);
    lemma_check_outcome_stable_same(v, view_after(v, delta), kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r);
}

/// [T2-3d] The same from the keys' agreement alone (`key_same`, what a held token gives): the certificate holds at any
/// view that agrees with the snapshot's on its keys.
/// The own-lock rollback outcome with the collapse (`rollback_outcome(.., false, true, ..)`) is stable: the lock path's
/// facts are the key's.
proof fn lemma_cleanup_outcome_stable_core_same(v: MvccView, v2: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires cu_own(v, kb, start_ts), rollback_outcome(v, kb, start_ts, false, true, old, new, r), key_same(v, v2, kb),
    ensures rollback_outcome(v2, kb, start_ts, false, true, old, new, r),
{
    let t = start_ts.0 as int;
    assert(lock_at(v2, kb) == lock_at(v, kb));
    assert forall|c: int| #[trigger] rolls_back(v2, kb, c) == rolls_back(v, kb, c) by {}
    if !rolls_back(v, kb, t) {
        let lock = lock_at(v, kb).unwrap();
        assert(own_protected(v2, kb) == own_protected(v, kb)); // [T3b-5 step 3c (C)]
        if has_version(v, kb, t) && !own_protected(v, kb) {
            let (dv, c) = choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch_norec(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
                && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
                && (collapsed is Some ==> true && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
            assert(rollback_batch_norec(old.modifies@, new.modifies@, kb, t, dv, c)
                && dv == (lock.short_value is None && lock.lock_type == LockType::Put)
                && (c is Some ==> true && rolls_back(v2, kb, c.unwrap()) && c.unwrap() < t));
        } else {
            let (dv, c) = choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
                && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
                && (collapsed is Some ==> true && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
            assert(rollback_batch(old.modifies@, new.modifies@, kb, t, dv, c)
                && dv == (lock.short_value is None && lock.lock_type == LockType::Put)
                && (c is Some ==> true && rolls_back(v2, kb, c.unwrap()) && c.unwrap() < t));
        }
    }
}

/// The own-lock rollback outcome with the collapse (`rollback_outcome(.., false, true, ..)`) is stable: the lock path's
/// facts are the key's.
proof fn lemma_cleanup_outcome_stable_core(v: MvccView, delta: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>)
    requires cu_own(v, kb, start_ts), rollback_outcome(v, kb, start_ts, false, true, old, new, r), untouched(delta, kb),
    ensures rollback_outcome(view_after(v, delta), kb, start_ts, false, true, old, new, r),
{
    lemma_untouched(v, delta, kb);
    lemma_cleanup_outcome_stable_core_same(v, view_after(v, delta), kb, start_ts, old, new, r);
}


// ---------------------------------------------------------------------------------------------------
// [T2-3d] The batches write their keys' hashes alone (`batch_held`: what `Engine::write_held` asks of a command
// holding its keys' tokens), and the gates' facts carry across views that agree on the key
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_unlock_batch_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, dom: ISet<u64>)
    requires unlock_batch(old, new, kb), batch_held(old, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new, dom),
{
    let n = old.len() as int;
    assert forall|j: int| 0 <= j < new.len() implies held(#[trigger] new[j], dom) by {
        if j < n { assert(new[j] == old[j]); } else { assert(held(new[n], dom)); }
    }
}

/// [T3b-5 step 3c (C)] The no-record batches add entries of `kb` alone (held).
pub proof fn lemma_rollback_batch_norec_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, del_val: bool, collapsed: Option<int>, dom: ISet<u64>)
    requires rollback_batch_norec(old, new, kb, t, del_val, collapsed), batch_held(old, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new, dom),
{
    broadcast use crate::ports::tikv::surface::codec::axiom_with_ts;
    let n = old.len() as int;
    let jc = n + (if del_val { 1int } else { 0int });
    let jl = jc + (if collapsed is Some { 1int } else { 0int });
    assert(CF_WRITE@ != CF_LOCK@ && CF_DEFAULT@ != CF_LOCK@);
    assert forall|i: int| 0 <= i < new.len() implies held(#[trigger] new[i], dom) by {
        if i < n { assert(new[i] == old[i]); }
        else if del_val && i == n { axiom_with_ts(kb, t); assert(user_of(with_ts(kb, t)) == kb); }
        else if collapsed is Some && i == jc { axiom_with_ts(kb, collapsed.unwrap()); assert(user_of(with_ts(kb, collapsed.unwrap())) == kb); }
        else { assert(i == jl); assert(is_unlock(new[jl], kb)); }
    }
}

pub proof fn lemma_rollback_put_norec_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, collapsed: Option<int>, dom: ISet<u64>)
    requires rollback_put_norec(old, new, kb, collapsed), batch_held(old, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new, dom),
{
    broadcast use crate::ports::tikv::surface::codec::axiom_with_ts;
    let n = old.len() as int;
    assert(CF_WRITE@ != CF_LOCK@);
    assert forall|i: int| 0 <= i < new.len() implies held(#[trigger] new[i], dom) by {
        if i < n { assert(new[i] == old[i]); }
        else { assert(i == n && collapsed is Some); axiom_with_ts(kb, collapsed.unwrap()); assert(user_of(with_ts(kb, collapsed.unwrap())) == kb); }
    }
}

pub proof fn lemma_rollback_batch_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, del_val: bool, collapsed: Option<int>, dom: ISet<u64>)
    requires rollback_batch(old, new, kb, t, del_val, collapsed), batch_held(old, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new, dom),
{
    broadcast use crate::ports::tikv::surface::codec::axiom_with_ts;
    let n = old.len() as int;
    let j = n + (if del_val { 1int } else { 0int });
    let jc = j + 1;
    let jl = jc + (if collapsed is Some { 1int } else { 0int });
    assert(CF_WRITE@ != CF_LOCK@ && CF_DEFAULT@ != CF_LOCK@);
    assert forall|i: int| 0 <= i < new.len() implies held(#[trigger] new[i], dom) by {
        if i < n { assert(new[i] == old[i]); }
        else if del_val && i == n { axiom_with_ts(kb, t); assert(user_of(with_ts(kb, t)) == kb); }
        else if i == j { axiom_with_ts(kb, t); assert(user_of(with_ts(kb, t)) == kb); }
        else if collapsed is Some && i == jc { axiom_with_ts(kb, collapsed.unwrap()); assert(user_of(with_ts(kb, collapsed.unwrap())) == kb); }
        else { assert(i == jl); assert(is_unlock(new[jl], kb)); }
    }
}

pub proof fn lemma_rollback_put_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, t: int, collapsed: Option<int>, dom: ISet<u64>)
    requires rollback_put(old, new, kb, t, collapsed), batch_held(old, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new, dom),
{
    broadcast use crate::ports::tikv::surface::codec::axiom_with_ts;
    let n = old.len() as int;
    let jc = n + (if collapsed is Some { 1int } else { 0int });
    let j = jc + (if rb_mark(old, new, kb, collapsed) is Some { 1int } else { 0int }); // [T3b-5 step 3c-ii] the mark, if any
    assert(CF_WRITE@ != CF_LOCK@);
    assert forall|i: int| 0 <= i < new.len() implies held(#[trigger] new[i], dom) by {
        if i < n { assert(new[i] == old[i]); }
        else if collapsed is Some && i == n { axiom_with_ts(kb, collapsed.unwrap()); assert(user_of(with_ts(kb, collapsed.unwrap())) == kb); }
        else if i == jc && rb_mark(old, new, kb, collapsed) is Some { assert(is_put_lock(new[jc], kb)); }
        else { assert(i == j); axiom_with_ts(kb, t); assert(user_of(with_ts(kb, t)) == kb); }
    }
}

pub proof fn lemma_push_batch_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, l2: Lock, dom: ISet<u64>)
    requires push_batch(old, new, kb, l2), batch_held(old, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new, dom),
{
    let n = old.len() as int;
    assert forall|j: int| 0 <= j < new.len() implies held(#[trigger] new[j], dom) by {
        if j < n { assert(new[j] == old[j]); }
    }
}

/// A rollback-shaped outcome on `kb` writes `kb`'s hash alone.
pub proof fn lemma_rollback_shape_held(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>, dom: ISet<u64>)
    requires rollback_shape_outcome(v, kb, start_ts, collapse_own, collapse_missing, old, new, r), batch_held(old.modifies@, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new.modifies@, dom),
{
    let t = start_ts.0 as int;
    if cu_own(v, kb, start_ts) {
        if rolls_back(v, kb, t) {
            lemma_unlock_batch_held(old.modifies@, new.modifies@, kb, dom);
        } else if has_version(v, kb, t) && !own_protected(v, kb) { // [T3b-5 step 3c (C)]
            let lock = lock_at(v, kb).unwrap();
            let (dv, c) = choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch_norec(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
                && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
                && (collapsed is Some ==> collapse_own && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
            lemma_rollback_batch_norec_held(old.modifies@, new.modifies@, kb, t, dv, c, dom);
        } else {
            let lock = lock_at(v, kb).unwrap();
            let (dv, c) = choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
                && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
                && (collapsed is Some ==> collapse_own && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
            lemma_rollback_batch_held(old.modifies@, new.modifies@, kb, t, dv, c, dom);
        }
    } else {
        if rolls_back(v, kb, t) {
        } else if has_version(v, kb, t) && collapse_missing { // [T3b-5 step 3c (C)]
            let c = choose|collapsed: Option<int>| #[trigger] rollback_put_norec(old.modifies@, new.modifies@, kb, collapsed)
                && (collapsed is Some ==> rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
            lemma_rollback_put_norec_held(old.modifies@, new.modifies@, kb, c, dom);
        } else {
            let c = choose|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
                && (collapsed is Some ==> collapse_missing && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
            lemma_rollback_put_held(old.modifies@, new.modifies@, kb, t, c, dom);
        }
    }
}

pub proof fn lemma_cleanup_outcome_held(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool, old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>, dom: ISet<u64>)
    requires cleanup_outcome(v, kb, start_ts, protect, old, new, r), batch_held(old.modifies@, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new.modifies@, dom),
{
    lemma_rollback_shape_held(v, kb, start_ts, !protect, !protect, old, new, r, dom);
}

pub proof fn lemma_rollback_chain_held(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, dom: ISet<u64>, j: int)
    requires
        rollback_chain(v, keys, start_ts, states, outs),
        forall|j2: int| 0 <= j2 < keys.len() ==> dom.contains(key_hash((#[trigger] keys[j2]).0@)),
        0 <= j <= keys.len(),
    ensures batch_held(states[j].modifies@, dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
    } else {
        lemma_rollback_chain_held(v, keys, start_ts, states, outs, dom, j - 1);
        assert(cleanup_outcome_at(v, keys, start_ts, states, outs, j - 1));
        lemma_cleanup_outcome_held(v, keys[j - 1].0@, start_ts, false, states[j - 1], states[j], outs[j - 1], dom);
    }
}

pub proof fn lemma_check_outcome_held(v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, current_ts: TimeStamp, caller_start_ts: TimeStamp,
    rollback_if_not_exist: bool, resolving: bool, old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>), dom: ISet<u64>)
    requires check_outcome(v, kb, lock_ts, current_ts, caller_start_ts, rollback_if_not_exist, resolving, old, new, r), batch_held(old.modifies@, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new.modifies@, dom),
{
    let t = lock_ts.0 as int;
    if cu_own(v, kb, lock_ts) {
        let lock = lock_at(v, kb).unwrap();
        match r.0 {
            TxnStatus::TtlExpire => {
                // `rollback_outcome` with the lock: the unlock or the rollback batch ([T3b-5 step 3c (C)] or the no-record one)
                if rolls_back(v, kb, t) {
                    lemma_unlock_batch_held(old.modifies@, new.modifies@, kb, dom);
                } else if has_version(v, kb, t) && !own_protected(v, kb) {
                    let (dv, c) = choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch_norec(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
                        && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
                        && (collapsed is Some ==> true && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
                    lemma_rollback_batch_norec_held(old.modifies@, new.modifies@, kb, t, dv, c, dom);
                } else {
                    let (dv, c) = choose|del_val: bool, collapsed: Option<int>| #[trigger] rollback_batch(old.modifies@, new.modifies@, kb, t, del_val, collapsed)
                        && del_val == (lock.short_value is None && lock.lock_type == LockType::Put)
                        && (collapsed is Some ==> true && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
                    lemma_rollback_batch_held(old.modifies@, new.modifies@, kb, t, dv, c, dom);
                }
            },
            TxnStatus::Uncommitted { lock: l2, min_commit_ts_pushed } => {
                if !lock.use_async_commit && pushes(lock, caller_start_ts) { lemma_push_batch_held(old.modifies@, new.modifies@, kb, l2, dom); } // [T3b-4 step 2b-3] an async lock's status writes nothing
            },
            _ => {},
        }
    } else {
        match r.0 {
            TxnStatus::LockNotExist => {
                assert(!(MissingLockAction::rollback_spec(rollback_if_not_exist) is Rollback)); // [T3b-5 step 3c (C)] the check's record is protected
                let c = choose|collapsed: Option<int>| #[trigger] rollback_put(old.modifies@, new.modifies@, kb, t, collapsed)
                    && (collapsed is Some ==> MissingLockAction::rollback_spec(rollback_if_not_exist) is Rollback && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()));
                lemma_rollback_put_held(old.modifies@, new.modifies@, kb, t, c, dom);
            },
            _ => {},
        }
    }
}

pub proof fn lemma_resolve_chain_held(v: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, done: int, dom: ISet<u64>, j: int)
    requires
        resolve_chain(v, key_locks, statuses, states, outs, done),
        forall|j2: int| 0 <= j2 < key_locks.len() ==> dom.contains(key_hash(#[trigger] rl_key(key_locks, j2))),
        0 <= j <= done,
    ensures batch_held(states[j].modifies@, dom),
    decreases j,
{
    if j == 0 {
        assert(states[0].modifies@.len() == 0);
    } else {
        lemma_resolve_chain_held(v, key_locks, statuses, states, outs, done, dom, j - 1);
        assert(resolve_outcome_at(v, key_locks, statuses, states, outs, j - 1));
        let kb = rl_key(key_locks, j - 1);
        let t = rl_txn(key_locks, j - 1);
        let cts = rl_cts(statuses, key_locks, j - 1);
        let old = rl_old(key_locks, states, j - 1);
        assert(old.modifies@ == states[j - 1].modifies@);
        if cts.0 != 0 {
            if outs[j - 1] is Some {
                if crate::ports::tikv::surface::couple::is_pess_lock(lock_at(v, kb).unwrap()) { // [T4c] a stale pessimistic lock: the unlock alone
                    crate::ports::tikv::surface::couple::lemma_unlock_batch_held(old, states[j], kb, dom);
                } else {
                    crate::ports::tikv::surface::couple::lemma_commit_batch_held(old.modifies@, states[j].modifies@, kb, cts.0 as int, dom);
                }
            }
        } else {
            lemma_cleanup_outcome_held(v, kb, t, false, old, states[j], outs[j - 1], dom);
        }
    }
}

/// The gates' facts carry across views that agree on the key.
pub proof fn lemma_lock_consistent_same(v: MvccView, v2: MvccView, kb: Seq<u8>)
    requires lock_consistent(v, kb), key_same(v, v2, kb),
    ensures lock_consistent(v2, kb),
{
    if lock_at(v2, kb) is Some {
        assert forall|c: int| !(#[trigger] installs(v2, kb, lock_txn(lock_at(v2, kb).unwrap()), c)) by {
            assert(!installs(v, kb, lock_txn(lock_at(v, kb).unwrap()), c));
        }
    }
}

/// The exclusions of the first `j` locks are among those of all the locks.
pub proof fn lemma_rl_excluded_le(key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, j: int, n: int, x: int)
    requires 0 <= j <= n,
    ensures
        rl_excluded_at(key_locks, statuses, j, x) ==> rl_excluded_at(key_locks, statuses, n, x),
        rl_excluded_start(key_locks, statuses, j, x) ==> rl_excluded_start(key_locks, statuses, n, x),
    decreases n - j,
{
    if j < n {
        lemma_rl_excluded_mono(key_locks, statuses, j + 1, x);
        lemma_rl_excluded_le(key_locks, statuses, j + 1, n, x);
    }
}

} // verus!

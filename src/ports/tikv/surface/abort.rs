//! [T1c] The rollback of one key (`actions/cleanup.rs`, `actions/check_txn_status.rs`): what the actions report
//! (their outcomes over the snapshot's view and the write buffer), the batches they build, and their certificates
//! (the local guards of `AbortPrimary` / `ResolveAbort` / `Collapse` from the facts the actions read, the Couple
//! carried to the actions' effects, `coupling.md` §1.3, §2).

use vstd::prelude::*;
use crate::ports::tikv::surface::codec::{with_ts, write_of, short_len, WRITE_BYTES_OVERHEAD, is_encoded, ts_of, axiom_with_ts};
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok, write_matches};
use crate::ports::tikv::surface::couple::{installs, rolls_back, lock_txn};
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock, appended_del};
use crate::ports::tikv::storage::kv::{Modify, cf_size};
use crate::ports::tikv::shims::engine_traits::{CF_WRITE, CF_LOCK, CF_DEFAULT, CfName};
use crate::ports::tikv::txn_types::{TimeStamp, Write, WriteType, LockType, LastChange};
use crate::ports::tikv::storage::TxnStatus;
use crate::ports::tikv::storage::txn::MissingLockAction;

verus! {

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

} // verus!

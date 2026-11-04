//! Port of TiKV `src/storage/txn/actions/check_txn_status.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

use crate::ports::tikv::storage::kv::SnapshotExt;
// #[PerformanceCriticalPath]
use crate::ports::tikv::txn_types::{Key, Lock, SharedLocks, TimeStamp, Write, WriteType};

use crate::ports::tikv::storage::{
    Snapshot, TxnStatus,
    mvcc::{
        ErrorInner, LockType, MvccTxn, ReleasedLock, Result, SnapshotReader, TxnCommitRecord,
        metrics::MVCC_CHECK_TXN_STATUS_COUNTER_VEC, reader::OverlappedWrite,
    },
};
// [port, T1c] the specifications the contracts name
use vstd::prelude::*;
use crate::ports::tikv::surface::codec::{is_encoded, with_ts, axiom_with_ts, axiom_write_bytes_len, axiom_lock_bytes_len, lock_bytes_len, lock_of, short_len, write_of, WRITE_BYTES_OVERHEAD, LOCK_BYTES_OVERHEAD};
use crate::ports::tikv::surface::views::{view_ok, lock_at, write_at, has_version, write_matches, TTL_BOUND};
use crate::ports::tikv::surface::couple::{installs, rolls_back, plain_rollback, lock_txn};
use crate::ports::tikv::surface::abort::{cu_own, rb_put_ok, overlapped_ok, lemma_overlapped_below, lock_consistent, no_record, rollback_record, rollback_batch, rollback_put, unlock_batch,
    collapse_outcome, rollback_outcome, missing_lock_outcome, determined_status, collapse_cost, missing_lock_cost, rollback_cost,
    marks, mark_ok, rb_mark, is_put_lock, mark_cost, mark_due, lemma_mark_cost_nonneg, rollback_record_cost, // [T3b-5 step 3c-ii]
    rollback_put_norec, rollback_batch_norec, own_protected, // [T3b-5 step 3c (C)]
    is_put_rollback, is_del_version, is_unlock, lemma_single_rollback, lemma_no_record_not_rolled_back,
    lock_exists_outcome, expired, pushes, pushed_lock, push_batch, push_cost, min_pushed_flag,
    pess_unlock, pess_primary_outcome}; // [T4c]
use crate::ports::tikv::storage::mvcc::reader::{rwf, commit_record_result, seek_write_result};
use crate::ports::tikv::storage::mvcc::txn::{buffer_frame, appended_put, appended_del};
use crate::ports::tikv::storage::kv::cf_size;
use crate::ports::tikv::shims::engine_traits::{CF_WRITE, CF_LOCK, CF_DEFAULT};
use crate::ports::tikv::txn_types::{LastChange, protected_write};

verus! { // [port, T1c] the rollback of one key, with its certificate (`surface/abort.rs`)

broadcast use axiom_with_ts, axiom_write_bytes_len, axiom_lock_bytes_len;


// The returned `TxnStatus` is Some(..) if the transaction status is already
// determined.
fn check_txn_status_from_pessimistic_primary_lock( // [port, T4c] in the gate (was `external_body`, T1c)
    txn: &mut MvccTxn,
    reader: &mut SnapshotReader<impl Snapshot>,
    primary_key: Key,
    lock: &Lock,
    current_ts: TimeStamp,
    resolving_pessimistic_lock: bool,
) -> (r: Result<(Option<TxnStatus>, Option<ReleasedLock>)>)
    requires
        rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(primary_key.0@),
        lock_at(old(reader).reader.snapshot.mvcc_view(), primary_key.0@) == Some(*lock), lock.ts == old(reader).start_ts,
        lock.lock_type == LockType::Pessimistic,
        old(txn).start_ts == old(reader).start_ts,
        lock_consistent(old(reader).reader.snapshot.mvcc_view(), primary_key.0@),
        old(txn).write_size + rollback_cost(primary_key.0@) <= usize::MAX,
    ensures
        rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        buffer_frame(*old(txn), *txn), txn.new_locks == old(txn).new_locks,
        txn.write_size <= old(txn).write_size + rollback_cost(primary_key.0@),
        r is Ok ==> pess_primary_outcome(old(reader).reader.snapshot.mvcc_view(), primary_key.0@, old(reader).start_ts, current_ts,
            resolving_pessimistic_lock, *old(txn), *txn, r.unwrap()),
{
    let ghost v = reader.reader.snapshot.mvcc_view();
    let ghost kb = primary_key.0@;
    proof { assert(v.lock.dom().contains(kb)); assert(lock.ttl < TTL_BOUND); } // the gate's TTL bound: no overflow
    assert!(lock.is_pessimistic_lock());
    // Check the storage information first in case the force lock could be stale.
    // See https://github.com/pingcap/tidb/issues/43540 for more details.
    if lock.is_pessimistic_lock_with_conflict() {
        // Use `check_txn_status_missing_lock` to check if there exists a commit or
        // rollback record in the write CF, if so the current primary
        // pessimistic lock is stale. Otherwise the primary pessimistic lock is
        // regarded as valid, and the transaction status is determined by it.
        if let Some(txn_status) = check_determined_txn_status(reader, &primary_key)? {
            info!("unlock stale pessimistic primary lock";
                "primary_key" => ?&primary_key,
                "lock" => ?&lock,
                "current_ts" => current_ts,
                "resolving_pessimistic_lock" => ?resolving_pessimistic_lock,
            );
            let released = txn.unlock_key(primary_key, true, TimeStamp::zero());
            MVCC_CHECK_TXN_STATUS_COUNTER_VEC.pessimistic_rollback.inc();
            return Ok((Some(txn_status), released));
        }
    }

    // The primary pessimistic lock has expired, and this lock is regarded as valid
    // primary lock. If `resolving_pessimistic_lock` is false, it means the
    // secondary lock is a prewrite lock and the transaction must already be in
    // commit phase, thus the primary key must NOT change any more. In this case
    // if primary lock expires, unlock it and put a rollback record.
    // If `resolving_pessimistic_lock` is true. The transaction may still be ongoing
    // and it's not in commit phase, the primary key could still change. If the
    // primary lock expires, just pessimistically rollback it but do NOT put an
    // rollback record.
    if lock.ts.physical() + lock.ttl < current_ts.physical() {
        return if resolving_pessimistic_lock {
            let released = txn.unlock_key(primary_key, true, TimeStamp::zero());
            MVCC_CHECK_TXN_STATUS_COUNTER_VEC.pessimistic_rollback.inc();
            Ok((Some(TxnStatus::PessimisticRollBack), released))
        } else {
            let released = rollback_lock(txn, reader, primary_key, lock, true, true)?;
            MVCC_CHECK_TXN_STATUS_COUNTER_VEC.rollback.inc();
            Ok((Some(TxnStatus::TtlExpire), released))
        };
    }

    Ok((None, None))
}

/// Evaluate transaction status if a lock exists with the anticipated
/// 'start_ts'.
///
/// 1. Validate whether the existing lock indeed corresponds to the
///    primary lock. The primary key may switch under certain circumstances. If
///    it's a stale lock, the transaction status should not be determined by it.
///    Refer to https://github.com/pingcap/tidb/issues/42937 for additional information.
///    Note that the primary key should remain unaltered if the transaction is
///    already in the commit or 2PC phase.
///
/// 2. Manage the check in accordance with the primary lock type: 2.1 For the
///    pessimistic type: 2.1.1 If it's a forced lock, validate the storage data
///    initially to ensure the forced lock isn't stale. 2.1.2 If it's a regular
///    lock, verify the lock's TTL and the current timestamp to determine the
///    status. If the `resolving_pessimistic` parameter is true, perform a
///    pessimistic rollback, else carry out a real rollback. 2.2 For the
///    prewrite type, verify the lock's TTL and the current timestamp to decide
///    the status.
/// 3. Perform required operations on the valid primary lock, such as
///    incrementing `min_commit_ts`. The actual procedure for executing the
///    rollback differs based on the presence or absence of an overlapping write
///    record.
pub fn check_txn_status_lock_exists(
    txn: &mut MvccTxn,
    reader: &mut SnapshotReader<impl Snapshot>,
    primary_key: Key,
    mut lock: Lock,
    current_ts: TimeStamp,
    caller_start_ts: TimeStamp,
    force_sync_commit: bool,
    resolving_pessimistic_lock: bool,
    verify_is_primary: bool,
    rollback_if_not_exist: bool,
) -> (r: Result<(TxnStatus, Option<ReleasedLock>)>)
    requires
        rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(primary_key.0@), // [T4c] the widened view
        // the lock the command read is the key's, the transaction's own
        lock_at(old(reader).reader.snapshot.mvcc_view(), primary_key.0@) == Some(lock), lock.ts == old(reader).start_ts,
        // [T4c] a pessimistic lock checked as a primary for a prewrite lock's resolution names the key as its primary (the
        // Couple: the lock on a transaction's primary names it; the request's key is the transaction's primary)
        verify_is_primary && !resolving_pessimistic_lock && lock.lock_type == LockType::Pessimistic ==>
            crate::ports::tikv::surface::codec::enc_key(lock.primary@) == primary_key.0@,
        force_sync_commit ==> !lock.use_async_commit, // [T3b-4 step 2b-3] the fallback's premise: the client forces the classic path after its fallback (host-contract.md); an async lock otherwise stutters
        old(txn).start_ts == old(reader).start_ts,
        // [T1c] the store's facts through the Couple (`rollback_lock`'s)
        lock_consistent(old(reader).reader.snapshot.mvcc_view(), primary_key.0@),
        // [T1c] the batch's byte counter does not overflow (a resource bound, `gate.md`)
        old(txn).write_size + rollback_cost(primary_key.0@) <= usize::MAX,
        old(txn).write_size + push_cost(primary_key.0@, lock) <= usize::MAX,
    ensures
        rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        buffer_frame(*old(txn), *txn), txn.new_locks == old(txn).new_locks, // [T2-3d] no new lock (the push rewrites the record)
        txn.write_size <= old(txn).write_size + rollback_cost(primary_key.0@) + push_cost(primary_key.0@, lock),
        r is Ok ==> lock_exists_outcome(old(reader).reader.snapshot.mvcc_view(), primary_key.0@, old(reader).start_ts, current_ts,
            caller_start_ts, *old(txn), *txn, r.unwrap()),
{
    let ghost v = reader.reader.snapshot.mvcc_view();
    let ghost kb = primary_key.0@;
    let ghost start_ts = reader.start_ts;
    let ghost lock0 = lock;
    proof {
        // the gate's reading of the lock record: not pessimistic, not shared, not async-commit, bounded TTL
        assert(v.lock.dom().contains(kb));
        assert(lock_of(v.lock[kb]) == Some(lock0));
    }
    if verify_is_primary && !primary_key.is_encoded_from(&lock.primary) {
        // If the resolving lock is a prewrite lock and the current lock is a
        // pessimistic lock, the primary key in the prewrite lock must be valid.
        // So if the current lock dose not match it must be invalid, unlock the
        // invalid lock and check the transaction status with the lock missing path.
        return match (resolving_pessimistic_lock, lock.is_pessimistic_lock()) {
            (false, true) => {
                info!("unlock invalid pessimistic primary lock";
                    "primary_key" => ?&primary_key,
                    "lock" => ?&lock,
                    "current_ts" => current_ts,
                    "resolving_pessimistic_lock" => ?resolving_pessimistic_lock,
                );
                proof { assert(!marks(v, kb, start_ts.0 as int)); } // [T3b-5 step 3c-ii] the key's lock is the transaction's own: nothing to mark
                let txn_status = check_txn_status_missing_lock(
                    txn,
                    reader,
                    primary_key.clone(),
                    None,
                    MissingLockAction::rollback(rollback_if_not_exist),
                    resolving_pessimistic_lock,
                )?;
                let released = txn.unlock_key(primary_key, true, TimeStamp::zero());
                MVCC_CHECK_TXN_STATUS_COUNTER_VEC.pessimistic_rollback.inc();
                Ok((txn_status, released))
            }
            _ => {
                warn!("mismatch primary key and lock";
                    "primary_key" => ?&primary_key,
                    "lock" => ?&lock,
                    "current_ts" => current_ts,
                    "resolving_pessimistic_lock" => ?resolving_pessimistic_lock,
                    "rollback_if_not_exist" => rollback_if_not_exist,
                );
                // Return the current lock info to tell the client what the actual primary is.
                Err(
                    ErrorInner::PrimaryMismatch(lock.into_lock_info(primary_key.into_raw()?))
                        .into(),
                )
            }
        };
    }

    // Never rollback or push forward min_commit_ts in check_txn_status if it's
    // using async commit. Rollback of async-commit locks are done during
    // ResolveLock.
    if lock.use_async_commit {
        if force_sync_commit {
            info!(
                "fallback is set, check_txn_status treats it as a non-async-commit txn";
                "start_ts" => reader.start_ts,
                "primary_key" => ?primary_key,
            );
        } else {
            return Ok((TxnStatus::uncommitted(lock, false), None));
        }
    }
    proof {
        // [T3b-4 step 2b-3] from here the lock is a classic one (`view_ok`: no secondaries without the async flag)
        assert(!lock0.use_async_commit);
        assert(lock0.secondaries@.len() == 0);
    }

    let is_pessimistic_txn = !lock.for_update_ts.is_zero();
    if lock.is_pessimistic_lock() {
        let check_result = check_txn_status_from_pessimistic_primary_lock(
            txn,
            reader,
            primary_key.clone(),
            &lock,
            current_ts,
            resolving_pessimistic_lock,
        )?;
        // Return if the primary lock is stale or the transaction status is decided.
        if let (Some(txn_status), Some(released_lock)) = check_result {
            return Ok((txn_status, Some(released_lock)));
        }
        assert!(check_result.0.is_none() && check_result.1.is_none());
    } else if lock.ts.physical() + lock.ttl < current_ts.physical() {
        if lock.generation > 0 {
            warn!("flushed lock has been rolled back";
                "lock" => ?&lock,
                "current_ts" => current_ts,
                "caller_start_ts" => caller_start_ts,
            );
        }
        proof { assert(expired(lock0, current_ts)); }
        let released = rollback_lock(txn, reader, primary_key, &lock, is_pessimistic_txn, true)?;
        MVCC_CHECK_TXN_STATUS_COUNTER_VEC.rollback.inc();
        proof { assert(lock_exists_outcome(v, kb, start_ts, current_ts, caller_start_ts, *old(txn), *txn, (TxnStatus::TtlExpire, released))); }
        return Ok((TxnStatus::TtlExpire, released));
    }
    proof { assert(!expired(lock0, current_ts)); }

    // If lock.min_commit_ts is 0, it's not a large transaction and we can't push
    // forward its min_commit_ts otherwise the transaction can't be committed by
    // old version TiDB during rolling update.
    if !lock.min_commit_ts.is_zero()
        && !caller_start_ts.is_max()
        // Push forward the min_commit_ts so that reading won't be blocked by locks.
        && caller_start_ts >= lock.min_commit_ts
    {
        lock.min_commit_ts = caller_start_ts.next();

        if lock.min_commit_ts < current_ts {
            lock.min_commit_ts = current_ts;
        }

        proof {
            assert(lock == pushed_lock(lock0, caller_start_ts, current_ts));
            // the record's size: its overhead, the primary, the short value (no secondaries, no rollback timestamps)
            assert(lock_bytes_len(lock) <= LOCK_BYTES_OVERHEAD + lock.primary@.len() + short_len(lock.short_value));
        }
        txn.put_lock(primary_key, &lock, false);
        MVCC_CHECK_TXN_STATUS_COUNTER_VEC.update_ts.inc();
        proof { assert(push_batch(old(txn).modifies@, txn.modifies@, kb, lock)); }
    } else {
        proof { assert(!pushes(lock0, caller_start_ts)); }
    }

    // As long as the primary lock's min_commit_ts > caller_start_ts, locks belong
    // to the same transaction can't block reading. Return MinCommitTsPushed
    // result to the client to let it bypass locks.
    let min_commit_ts_pushed = (!caller_start_ts.is_zero() && lock.min_commit_ts > caller_start_ts)
        // If the caller_start_ts is max, it's a point get in the autocommit transaction.
        // We don't push forward lock's min_commit_ts and the point get can ignore the lock
        // next time because it's not committed yet.
        || caller_start_ts.is_max();

    proof {
        assert(min_commit_ts_pushed == min_pushed_flag(lock, caller_start_ts));
        assert(lock_exists_outcome(v, kb, start_ts, current_ts, caller_start_ts, *old(txn), *txn, (TxnStatus::Uncommitted { lock, min_commit_ts_pushed }, None::<ReleasedLock>)));
    }
    Ok((TxnStatus::uncommitted(lock, min_commit_ts_pushed), None))
}

// Check transaction status from storage for the primary key, this function
// would have no impact on the transaction status, it is read only and would not
// write anything. The returned `TxnStatus` is Some(..) if it's already
// determined.
pub fn check_determined_txn_status(
    reader: &mut SnapshotReader<impl Snapshot>,
    primary_key: &Key,
) -> (r: Result<Option<TxnStatus>>)
    requires rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(primary_key.0@),
    ensures
        rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        r is Ok ==> determined_status(old(reader).reader.snapshot.mvcc_view(), primary_key.0@, old(reader).start_ts, r.unwrap()),
{
    let ghost v = reader.reader.snapshot.mvcc_view();
    let ghost kb = primary_key.0@;
    let ghost start_ts = reader.start_ts;
    MVCC_CHECK_TXN_STATUS_COUNTER_VEC.get_commit_info.inc();
    match reader.get_txn_commit_record(primary_key)? {
        TxnCommitRecord::SingleRecord { commit_ts, write } => {
            if write.write_type == WriteType::Rollback {
                proof { lemma_single_rollback(v, kb, start_ts, commit_ts, write); }
                Ok(Some(TxnStatus::RolledBack))
            } else {
                proof { assert(installs(v, kb, start_ts.0 as int, commit_ts.0 as int)); }
                Ok(Some(TxnStatus::committed(commit_ts)))
            }
        }
        TxnCommitRecord::OverlappedRollback { .. } => Ok(Some(TxnStatus::RolledBack)),
        TxnCommitRecord::None { .. } => Ok(None),
    }
}

pub fn check_txn_status_missing_lock(
    txn: &mut MvccTxn,
    reader: &mut SnapshotReader<impl Snapshot>,
    primary_key: Key,
    mismatch_lock: Option<Lock>,
    action: MissingLockAction,
    resolving_pessimistic_lock: bool,
) -> (r: Result<TxnStatus>)
    requires
        rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(primary_key.0@),
        old(txn).start_ts == old(reader).start_ts,
        // the mismatching lock, if any, is the key's, another transaction's ([T3b-5 step 3c-ii] async-commit ones admitted:
        // the mark); none passed means none to mark
        mismatch_lock is Some ==> mismatch_lock.unwrap().ts != old(reader).start_ts
            && lock_at(old(reader).reader.snapshot.mvcc_view(), primary_key.0@) == mismatch_lock,
        mismatch_lock is None ==> !marks(old(reader).reader.snapshot.mvcc_view(), primary_key.0@, old(reader).start_ts.0 as int),
        // [T1c] the batch's byte counter does not overflow (a resource bound, `gate.md`); [T3b-5 step 3c-ii] with the mark's
        // bytes when the protected rollback marks the key's lock
        old(txn).write_size + missing_lock_cost(primary_key.0@) <= usize::MAX,
        action is ProtectedRollback && marks(old(reader).reader.snapshot.mvcc_view(), primary_key.0@, old(reader).start_ts.0 as int) ==>
            old(txn).write_size + missing_lock_cost(primary_key.0@)
                + mark_cost(primary_key.0@, lock_at(old(reader).reader.snapshot.mvcc_view(), primary_key.0@).unwrap()) <= usize::MAX,
    ensures
        rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        buffer_frame(*old(txn), *txn), txn.new_locks == old(txn).new_locks,
        txn.write_size <= old(txn).write_size + missing_lock_cost(primary_key.0@)
            + (if action is ProtectedRollback && marks(old(reader).reader.snapshot.mvcc_view(), primary_key.0@, old(reader).start_ts.0 as int)
                { mark_cost(primary_key.0@, lock_at(old(reader).reader.snapshot.mvcc_view(), primary_key.0@).unwrap()) } else { 0 }),
        r is Ok ==> missing_lock_outcome(old(reader).reader.snapshot.mvcc_view(), primary_key.0@, old(reader).start_ts, action,
            resolving_pessimistic_lock, *old(txn), *txn, r.unwrap()),
        r is Err ==> *txn == *old(txn),
{
    let ghost v = reader.reader.snapshot.mvcc_view();
    let ghost kb = primary_key.0@;
    let ghost start_ts = reader.start_ts;
    let ghost t = start_ts.0 as int;
    proof {
        assert(cf_size(CF_WRITE) >= 0 && cf_size(CF_LOCK) >= 0 && cf_size(CF_DEFAULT) >= 0);
        lemma_mark_cost_nonneg(kb, lock_at(v, kb)); // [T3b-5 step 3c-ii] the mark's cost is a cost
    }
    MVCC_CHECK_TXN_STATUS_COUNTER_VEC.get_commit_info.inc();

    match reader.get_txn_commit_record(&primary_key)? {
        TxnCommitRecord::SingleRecord { commit_ts, write } => {
            if write.write_type == WriteType::Rollback {
                proof { lemma_single_rollback(v, kb, start_ts, commit_ts, write); }
                Ok(TxnStatus::RolledBack)
            } else {
                proof { assert(installs(v, kb, t, commit_ts.0 as int)); }
                Ok(TxnStatus::committed(commit_ts))
            }
        }
        TxnCommitRecord::OverlappedRollback { .. } => Ok(TxnStatus::RolledBack),
        TxnCommitRecord::None { overlapped_write } => {
            let ghost ow = overlapped_write; // [T3b-5 step 3c]
            proof {
                assert(no_record(v, kb, t));
                lemma_no_record_not_rolled_back(v, kb, t);
                // [T3b-5 step 3c-i] the overlapped write: another transaction's record at `t`, below `t`, unflagged, with
                // the reader's fence; under the unprotected action the residual premise excludes it
                if ow is Some {
                    assert(overlapped_ok(v, kb, t, ow.unwrap()));
                    lemma_overlapped_below(v, kb, t, ow.unwrap());
                }
            }
            if MissingLockAction::ReturnError == action {
                return Err(ErrorInner::TxnNotFound {
                    start_ts: reader.start_ts,
                    key: primary_key.into_raw()?,
                }
                .into());
            }
            if resolving_pessimistic_lock {
                return Ok(TxnStatus::LockNotExistDoNothing);
            }

            let ts = reader.start_ts;

            // collapse previous rollback if exist.
            if action.collapse_rollback() {
                collapse_prev_rollback(txn, reader, &primary_key)?;
            }
            let ghost txn1 = *txn; // [port, T1c] the buffer after the collapse, for the postcondition

            // [port, T3b-5, T3] the protection flag bound before the call (the postcondition names it)
            let is_protected = action == MissingLockAction::ProtectedRollback;
            if let (Some(l), None) = (mismatch_lock, overlapped_write.as_ref()) {
                proof {
                    // [T3b-5 step 3c-ii] the lock is the key's record (`view_ok`: no shared lock); when the mark is due the
                    // key's lock marks (`marks`), and the premise leaves room for it after the collapse
                    assert(lock_at(v, kb) == Some(l) && v.lock.dom().contains(kb) && lock_of(v.lock[kb]) == Some(l));
                    assert(l.lock_type != crate::ports::tikv::txn_types::LockType::Shared);
                    if mark_due(l, start_ts, is_protected) {
                        assert(lock_txn(l) != t);
                        assert(marks(v, kb, t));
                        assert(action is ProtectedRollback);
                        assert(txn1.write_size <= old(txn).write_size + collapse_cost(kb));
                        assert(txn1.write_size + cf_size(CF_LOCK) + kb.len() + crate::ports::tikv::surface::codec::mark_lock_bytes(l) <= usize::MAX);
                    }
                }
                txn.mark_rollback_on_mismatching_lock(
                    &primary_key,
                    l,
                    is_protected,
                );
            }
            let ghost txn2 = *txn; // [port, T3b-5, T3] the buffer after the mark, for the postcondition
            let ghost marked = txn2 != txn1;
            proof {
                // [T3b-5 step 3c-ii] the mark, exactly when due of the key's lock at a free slot; its reading and its cost
                assert(marked <==> mismatch_lock is Some && ow is None && mark_due(mismatch_lock.unwrap(), start_ts, is_protected));
                if marked {
                    let l = mismatch_lock.unwrap();
                    assert(appended_put(txn1, txn2, CF_LOCK, kb, txn2.modifies@.last()->Put_2@));
                    assert(lock_of(txn2.modifies@.last()->Put_2@) is Some);
                    assert(crate::ports::tikv::surface::views::marks_lock(l, lock_of(txn2.modifies@.last()->Put_2@).unwrap(), t));
                    assert(txn2.write_size <= txn1.write_size + mark_cost(kb, l));
                    assert(action is ProtectedRollback && marks(v, kb, t) && !has_version(v, kb, t));
                } else {
                    assert(txn2 == txn1);
                }
                assert(txn2.write_size <= old(txn).write_size + collapse_cost(kb)
                    + (if action is ProtectedRollback && marks(v, kb, t) { mark_cost(kb, lock_at(v, kb).unwrap()) } else { 0 }));
                assert(txn2.write_size + cf_size(CF_WRITE) + kb.len() + 8 + rollback_record_cost() <= usize::MAX);
            }

            // Insert a Rollback to Write CF in case that a stale prewrite
            // command is received after a cleanup command.
            if let Some(write) = action.construct_write(ts, overlapped_write) {
                let bytes = write.as_ref().to_bytes(); // [port, T3b-5, T3] hoisted for the proof's bookkeeping
                proof {
                    // [T3b-5 step 3c-i] the put's reading of the view: a rollback record at a free slot, or the overlapped
                    // record flagged with the reader's fence; its value is bounded (`view_ok`)
                    let w3 = write_of(bytes@).unwrap();
                    if ow is None {
                        assert(!has_version(v, kb, t));
                        assert(rollback_record(w3, t));
                    } else {
                        let w0 = write_at(v, kb, t).unwrap();
                        assert(write == (Write { has_overlapped_rollback: true, gc_fence: Some(ow.unwrap().gc_fence), ..ow.unwrap().write }));
                        assert(w3.has_overlapped_rollback && w3.gc_fence == Some(ow.unwrap().gc_fence));
                        assert(w3.write_type == w0.write_type && w3.start_ts == w0.start_ts && w3.last_change == w0.last_change && w3.txn_source == w0.txn_source);
                        assert(write_matches(w3, Write { has_overlapped_rollback: true, gc_fence: w3.gc_fence, ..w0 }));
                    }
                    assert(rb_put_ok(v, kb, t, bytes@));
                    assert(short_len(w3.short_value) <= 255);
                    // [T3b-5 step 3c-ii] the record's bytes fit the room left after the mark
                    assert(crate::ports::tikv::surface::codec::write_bytes_len(write) <= WRITE_BYTES_OVERHEAD + 255);
                    assert(bytes@.len() <= rollback_record_cost());
                    // [T3b-5 step 3c-ii] the record at a free slot is protected iff the action is
                    assert(ow is None ==> (protected_write(w3) <==> action is ProtectedRollback));
                }
                txn.put_write(primary_key, ts, bytes);
            }
            MVCC_CHECK_TXN_STATUS_COUNTER_VEC.rollback.inc();
            proof {
                let ms0 = old(txn).modifies@;
                let ms2 = txn.modifies@;
                let n = ms0.len() as int;
                assert(CF_WRITE@ != CF_LOCK@);
                // [T3b-5 step 3c (C)] the unprotected action over another transaction's commit record: no record, the collapse alone
                if ow is Some && action is Rollback {
                    assert(has_version(v, kb, t));
                    assert(!marked && *txn == txn1);
                    let collapsed: Option<int> = if txn1 == *old(txn) { None } else {
                        Some(choose|c: int| #[trigger] appended_del(*old(txn), txn1, CF_WRITE, with_ts(kb, c)) && rolls_back(v, kb, c) && c <= t) };
                    assert(ms2.take(n) =~= ms0);
                    if collapsed is Some { assert(is_del_version(ms2[n], CF_WRITE, kb, collapsed.unwrap())); }
                    assert(rollback_put_norec(ms0, ms2, kb, collapsed));
                    assert(missing_lock_outcome(v, kb, start_ts, action, resolving_pessimistic_lock, *old(txn), *txn, TxnStatus::LockNotExist));
                } else {
                assert(!(has_version(v, kb, t) && action is Rollback));
                assert(is_put_rollback(ms2.last(), kb, t));
                // [T3b-5 step 3c] the put's reading of the view: at a free slot a rollback record
                assert(rb_put_ok(v, kb, t, ms2.last()->Put_2@)) by { if ow is None { assert(!has_version(v, kb, t)); } }
                // [T3b-5 step 3c-ii] the collapse (if any) first, then the mark (if any), then the record
                let collapsed: Option<int> = if txn1 == *old(txn) { None } else {
                    Some(choose|c: int| #[trigger] appended_del(*old(txn), txn1, CF_WRITE, with_ts(kb, c)) && rolls_back(v, kb, c) && c <= t) };
                let jc = n + (if collapsed is Some { 1int } else { 0int });
                assert(txn1.modifies@.len() == jc);
                assert(ms2.take(n) =~= ms0);
                if collapsed is Some { assert(is_del_version(ms2[n], CF_WRITE, kb, collapsed.unwrap())); }
                if marked {
                    assert(ms2[jc] == txn2.modifies@.last());
                    assert(is_put_lock(ms2[jc], kb));
                    assert(jc + 1 < ms2.len());
                    assert(rb_mark(ms0, ms2, kb, collapsed) == Some(ms2[jc]->Put_2@));
                } else {
                    assert(ms2[jc] == ms2.last());
                    assert(!is_put_lock(ms2[jc], kb));
                    assert(rb_mark(ms0, ms2, kb, collapsed) is None);
                }
                assert(rollback_put(ms0, ms2, kb, t, collapsed));
                assert(mark_ok(v, kb, t, action is ProtectedRollback && marks(v, kb, t) && !has_version(v, kb, t), rb_mark(ms0, ms2, kb, collapsed))) by {
                    if action is ProtectedRollback && marks(v, kb, t) && !has_version(v, kb, t) {
                        assert(mismatch_lock is Some);
                        assert(ow is None);
                        assert(mark_due(mismatch_lock.unwrap(), start_ts, is_protected));
                        assert(marked);
                    } else {
                        assert(!marked);
                    }
                }
                assert(!has_version(v, kb, t) ==> (protected_write(write_of(ms2.last()->Put_2@).unwrap()) <==> action is ProtectedRollback));
                // the cost: the collapse, the mark (if due), the record
                assert(txn.write_size <= txn2.write_size + cf_size(CF_WRITE) + kb.len() + 8 + rollback_record_cost());
                }
            }

            Ok(TxnStatus::LockNotExist)
        }
    }
}

/// [port, T1c, T3-panic] The original's `panic!` arm of `rollback_lock` (a commit record of the locker), as a function
/// the verifier shows unreachable (`lock_consistent`); the panic's text is the original's.
#[verifier::external_body]
fn unexpected_txn_record(write: &Write, commit_ts: TimeStamp, txn: &MvccTxn, lock: &Lock, reader: &SnapshotReader<impl Snapshot>)
    -> Result<Option<ReleasedLock>>
    requires false,
{
    panic!(
        "txn record found but not expected: {:?} {} {:?} {:?} [region_id={}]",
        write,
        commit_ts,
        txn,
        lock,
        reader.reader.snapshot_ext().get_region_id().unwrap_or(0)
    )
}

pub fn rollback_lock(
    txn: &mut MvccTxn,
    reader: &mut SnapshotReader<impl Snapshot>,
    key: Key,
    lock: &Lock,
    is_pessimistic_txn: bool,
    collapse_rollback: bool,
) -> (r: Result<Option<ReleasedLock>>)
    requires
        rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(key.0@),
        // the lock the caller read is the key's, the transaction's own
        lock_at(old(reader).reader.snapshot.mvcc_view(), key.0@) == Some(*lock), lock.ts == old(reader).start_ts,
        old(txn).start_ts == old(reader).start_ts,
        // [T1c] the store's facts through the Couple: the locker has no record on the key (the `panic!` arm is
        // dead); [T3b-5 step 3c-i] the overlapped write is admitted where the rollback is protected (the flag), [T3b-5 step
        // 3c (C)] and where it is not (no record)
        lock_consistent(old(reader).reader.snapshot.mvcc_view(), key.0@),
        // [T1c] the batch's byte counter does not overflow (a resource bound, `gate.md`)
        old(txn).write_size + rollback_cost(key.0@) <= usize::MAX,
    ensures
        rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        buffer_frame(*old(txn), *txn), txn.new_locks == old(txn).new_locks,
        txn.write_size <= old(txn).write_size + rollback_cost(key.0@),
        r is Ok ==> rollback_outcome(old(reader).reader.snapshot.mvcc_view(), key.0@, old(reader).start_ts, is_pessimistic_txn,
            collapse_rollback, *old(txn), *txn, r.unwrap()),
{
    let ghost v = reader.reader.snapshot.mvcc_view();
    let ghost kb = key.0@;
    let ghost start_ts = reader.start_ts;
    let ghost t = start_ts.0 as int;
    // Lock is never shared in the current branch's architecture - shared locks use
    // SharedLocks type
    // [port, T1c, T3] the record bound (`rec`) before the match: the proof names it in the fall-through arm
    let rec = reader.get_txn_commit_record(&key)?;
    let ghost rec0 = rec;
    let overlapped_write = match rec {
        TxnCommitRecord::None { overlapped_write } => overlapped_write,
        TxnCommitRecord::SingleRecord { write, commit_ts }
            if write.write_type != WriteType::Rollback =>
        {
            proof {
                // the locker's commit record on its own key: impossible (`lock_consistent`)
                assert(lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t);
                assert(installs(v, kb, t, commit_ts.0 as int));
                assert(!installs(v, kb, lock_txn(lock_at(v, kb).unwrap()), commit_ts.0 as int));
            }
            return unexpected_txn_record(&write, commit_ts, &*txn, lock, &*reader);
        }
        _ => {
            proof {
                match rec0 {
                    TxnCommitRecord::SingleRecord { write, commit_ts } => { lemma_single_rollback(v, kb, start_ts, commit_ts, write); },
                    _ => {},
                }
            }
            let r = txn.unlock_key(key, is_pessimistic_txn, TimeStamp::zero());
            proof { assert(unlock_batch(old(txn).modifies@, txn.modifies@, kb)); }
            return Ok(r);
        }
    };
    let ghost ow = overlapped_write; // [T3b-5 step 3c] the overlapped write, for the put's reading of the view
    proof {
        assert(no_record(v, kb, t));
        lemma_no_record_not_rolled_back(v, kb, t);
        // [T3b-5 step 3c-i] the overlapped write: another transaction's record at `t`, below `t`, unflagged, with the
        // reader's fence
        if ow is Some {
            match rec0 { TxnCommitRecord::None { overlapped_write: o } => { assert(o == ow); }, _ => {} }
            assert(overlapped_ok(v, kb, t, ow.unwrap()));
            lemma_overlapped_below(v, kb, t, ow.unwrap());
        }
    }

    // If prewrite type is DEL or LOCK or PESSIMISTIC, it is no need to delete
    // value.
    let del_val = lock.short_value.is_none() && lock.lock_type == LockType::Put; // [port, T1c, T3] the condition named, for the proof
    if del_val {
        txn.delete_value(key.clone(), lock.ts);
    }
    let ghost txn1 = *txn;

    // (1) The primary key of any transaction needs to be protected.
    //
    // (2) If the lock belongs to a pipelined-DML transaction, it must be protected.
    //
    // This is for avoiding false positive of assertion failures.
    // Consider the sequence of events happening on a same key:
    // 1. T0 commits at commit_ts=10
    // 2. T1(pipelined-DML) with start_ts=10 flushes, and assert exist. The
    //    assertion passes.
    // 3. T2 rolls back T1. The lock is removed, if this is not protected, there's
    //    no clue left that indicates T1 is rolled back.
    // 4. T1 flushes again, and assert not exist. It observes T0's commit and
    //    assertion failed.
    // If the lock is protected, the second flush will detect the conflict and
    // return a write conflict error.
    let protected: bool = key.is_encoded_from(&lock.primary) || (lock.generation > 0);
    // [T3b-5 step 3c (C)] the flag is the shape's `own_protected`; over the overlapped write an unprotected rollback writes nothing
    proof { assert(protected == own_protected(v, kb)); }
    if let Some(write) = make_rollback(reader.start_ts, protected, overlapped_write) {
        let bytes = write.as_ref().to_bytes(); // [port, T3b-5, T3] hoisted for the proof's bookkeeping
        proof {
            // [T3b-5 step 3c-i] the put's reading of the view (as `check_txn_status_missing_lock`)
            let w3 = write_of(bytes@).unwrap();
            if ow is None {
                assert(!has_version(v, kb, t));
                assert(rollback_record(w3, t));
            } else {
                let w0 = write_at(v, kb, t).unwrap();
                assert(write == (Write { has_overlapped_rollback: true, gc_fence: Some(ow.unwrap().gc_fence), ..ow.unwrap().write }));
                assert(w3.has_overlapped_rollback && w3.gc_fence == Some(ow.unwrap().gc_fence));
                assert(w3.write_type == w0.write_type && w3.start_ts == w0.start_ts && w3.last_change == w0.last_change && w3.txn_source == w0.txn_source);
                assert(write_matches(w3, Write { has_overlapped_rollback: true, gc_fence: w3.gc_fence, ..w0 }));
            }
            assert(rb_put_ok(v, kb, t, bytes@));
            assert(short_len(w3.short_value) <= 255);
        }
        txn.put_write(key.clone(), reader.start_ts, bytes);
    }
    let ghost txn2 = *txn;

    if collapse_rollback {
        collapse_prev_rollback(txn, reader, &key)?;
    }
    let ghost txn3 = *txn;

    let r = txn.unlock_key(key, is_pessimistic_txn, TimeStamp::zero()); // [port, T1c, T3] bound, for the proof
    proof {
        let ms0 = old(txn).modifies@;
        let ms = txn.modifies@;
        let n = ms0.len() as int;
        let j = n + (if del_val { 1int } else { 0int });
        // [T3b-5 step 3c (C)] no record over another transaction's commit record at `t` when unprotected: the long value's
        // deletion, the collapse, the unlock
        if ow is Some && !protected {
            assert(has_version(v, kb, t) && !own_protected(v, kb));
            assert(txn2 == txn1 && txn2.modifies@.len() == j);
            assert(is_unlock(ms.last(), kb));
            if txn3 == txn2 {
                assert(ms.take(n) =~= ms0);
                assert(rollback_batch_norec(ms0, ms, kb, t, del_val, None::<int>));
            } else {
                let c = choose|c: int| #[trigger] appended_del(txn2, txn3, CF_WRITE, with_ts(kb, c)) && rolls_back(v, kb, c) && c <= t;
                assert(ms.take(n) =~= ms0);
                assert(is_del_version(ms[j], CF_WRITE, kb, c));
                assert(rollback_batch_norec(ms0, ms, kb, t, del_val, Some(c)));
            }
            assert(rollback_outcome(v, kb, start_ts, is_pessimistic_txn, collapse_rollback, *old(txn), *txn, r));
        } else {
        assert(!(has_version(v, kb, t) && !own_protected(v, kb))) by {
            match rec0 {
                TxnCommitRecord::None { overlapped_write: o } => { assert(o == ow); if o is None { assert(!has_version(v, kb, t)); } },
                _ => {},
            }
        }
        assert(is_put_rollback(txn2.modifies@.last(), kb, t));
        // [T3b-5 step 3c] the put's reading of the view: at a free slot (the overlapped write none) a rollback record
        assert(rb_put_ok(v, kb, t, txn2.modifies@.last()->Put_2@)) by {
            match rec0 {
                TxnCommitRecord::None { overlapped_write: o } => { assert(o == ow); if o is None { assert(!has_version(v, kb, t)); } },
                _ => {},
            }
        }
        assert(txn2.modifies@.len() == j + 1);
        assert(is_unlock(ms.last(), kb));
        // [PL-2] at a free slot the record is protected iff the lock names the key as its primary (`make_rollback`'s flag)
        assert(!has_version(v, kb, t) ==> (protected_write(write_of(txn2.modifies@.last()->Put_2@).unwrap()) <==> own_protected(v, kb))) by {
            match rec0 {
                TxnCommitRecord::None { overlapped_write: o } => { assert(o == ow); },
                _ => {},
            }
        }
        if txn3 == txn2 {
            assert(ms.take(n) =~= ms0);
            assert(ms[j] == txn2.modifies@[j]);
            assert(rollback_batch(ms0, ms, kb, t, del_val, None::<int>));
        } else {
            let c = choose|c: int| #[trigger] appended_del(txn2, txn3, CF_WRITE, with_ts(kb, c)) && rolls_back(v, kb, c) && c <= t;
            assert(ms.take(n) =~= ms0);
            assert(ms[j] == txn2.modifies@[j]);
            assert(is_del_version(ms[j + 1], CF_WRITE, kb, c));
            assert(rollback_batch(ms0, ms, kb, t, del_val, Some(c)));
        }
        }
    }
    Ok(r)
}

/// `rollback_shared_lock` likes `rollback_lock` but for shared locks. It
/// considers reader.start_ts as the lock ts, removes the corresponding lock
/// from the `shared_lock`, and writes a rollback if necessary. It does not
/// write the `shared_lock` back to txn so that the caller can rollback multiple
/// sub-locks and then call `txn.update_shared_locked_key` once in the end.
#[verifier::external_body] // [port, T1c] shared locks: outside the gate (signature level)
pub fn rollback_shared_lock(
    txn: &mut MvccTxn,
    reader: &mut SnapshotReader<impl Snapshot>,
    key: Key,
    mut shared_locks: SharedLocks,
    lock_ts: TimeStamp,
    collapse_rollback: bool,
) -> Result<Option<ReleasedLock>> {
    let lock = match shared_locks.remove_lock(&lock_ts)? {
        Some(l) => l,
        None => {
            // misuse of rollback_shared_lock.
            unreachable!();
        }
    };

    let overlapped_write = match reader.get_txn_commit_record(&key)? {
        TxnCommitRecord::None { overlapped_write } => overlapped_write,
        TxnCommitRecord::SingleRecord { write, commit_ts }
            if write.write_type != WriteType::Rollback =>
        {
            panic!(
                "txn record found but not expected: {:?} {} {:?} {:?} [region_id={}]",
                write,
                commit_ts,
                txn,
                lock,
                reader.reader.snapshot_ext().get_region_id().unwrap_or(0)
            )
        }
        _ => {
            return if shared_locks.is_empty() {
                Ok(txn.unlock_key(key, true, TimeStamp::zero()))
            } else {
                txn.put_shared_locks(key.clone(), &shared_locks, false);
                Ok(None)
            };
        }
    };

    // `protected` is always false for a shared lock
    assert!(!key.is_encoded_from(&lock.primary));
    assert_eq!(lock.generation, 0);
    if let Some(write) = make_rollback(reader.start_ts, false, overlapped_write) {
        txn.put_write(key.clone(), reader.start_ts, write.as_ref().to_bytes());
    }

    if collapse_rollback {
        collapse_prev_rollback(txn, reader, &key)?;
    }

    if shared_locks.is_empty() {
        Ok(txn.unlock_key(key, true, TimeStamp::zero()))
    } else {
        txn.put_shared_locks(key.clone(), &shared_locks, false);
        Ok(None)
    }
}

pub fn collapse_prev_rollback(
    txn: &mut MvccTxn,
    reader: &mut SnapshotReader<impl Snapshot>,
    key: &Key,
) -> (r: Result<()>)
    requires
        rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(key.0@),
        old(txn).write_size + collapse_cost(key.0@) <= usize::MAX,
    ensures
        rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        buffer_frame(*old(txn), *txn), txn.new_locks == old(txn).new_locks,
        txn.write_size <= old(txn).write_size + collapse_cost(key.0@),
        r is Ok ==> collapse_outcome(old(reader).reader.snapshot.mvcc_view(), key.0@, old(reader).start_ts.0 as int, *old(txn), *txn),
        r is Err ==> *txn == *old(txn),
{
    let ghost v = reader.reader.snapshot.mvcc_view();
    let ghost kb = key.0@;
    let ghost start_ts = reader.start_ts;
    if let Some((commit_ts, write)) = reader.seek_write(key, reader.start_ts)? {
        if write.write_type == WriteType::Rollback && !write.as_ref().is_protected() {
            txn.delete_write(key.clone(), commit_ts);
            proof {
                assert(rolls_back(v, kb, commit_ts.0 as int));
                // [T3b-3] the record removed is unprotected (`is_protected` reads the record's marker)
                assert(plain_rollback(v, kb, commit_ts.0 as int));
                assert(appended_del(*old(txn), *txn, CF_WRITE, with_ts(kb, commit_ts.0 as int)));
            }
        }
    }
    Ok(())
}

/// Generate the Write record that should be written that means to perform a
/// specified rollback operation.
pub fn make_rollback(
    start_ts: TimeStamp,
    protected: bool,
    overlapped_write: Option<OverlappedWrite>,
) -> (r: Option<Write>)
    requires overlapped_write is Some ==> start_ts.0 > overlapped_write.unwrap().write.start_ts.0, // the original's `assert!`
    ensures
        overlapped_write is None ==> r is Some && rollback_record(r.unwrap(), start_ts.0 as int)
            && (protected_write(r.unwrap()) <==> protected),
        overlapped_write is Some && protected ==> r is Some
            && r.unwrap() == (Write { has_overlapped_rollback: true, gc_fence: Some(overlapped_write.unwrap().gc_fence), ..overlapped_write.unwrap().write }),
        overlapped_write is Some && !protected ==> r is None,
{
    match overlapped_write {
        Some(OverlappedWrite { write, gc_fence }) => {
            assert!(start_ts > write.start_ts);
            if protected {
                Some(write.set_overlapped_rollback(true, Some(gc_fence)))
            } else {
                // No need to update the original write.
                None
            }
        }
        None => Some(Write::new_rollback(start_ts, protected)),
    }
}

#[derive(Debug, Copy, Clone, PartialEq, Structural)] // [port, T1c, T9-derive] `Structural`: `==` is the specification's
pub enum MissingLockAction {
    Rollback,
    ProtectedRollback,
    ReturnError,
}

impl MissingLockAction {
    /// [T1c] `rollback_protect` as a specification.
    pub open spec fn rollback_protect_spec(protect_rollback: bool) -> MissingLockAction {
        if protect_rollback { MissingLockAction::ProtectedRollback } else { MissingLockAction::Rollback }
    }

    pub fn rollback_protect(protect_rollback: bool) -> (r: MissingLockAction)
        ensures r == Self::rollback_protect_spec(protect_rollback)
    {
        if protect_rollback {
            MissingLockAction::ProtectedRollback
        } else {
            MissingLockAction::Rollback
        }
    }

    /// [T1c] `rollback` as a specification.
    pub open spec fn rollback_spec(rollback_if_not_exist: bool) -> MissingLockAction {
        if rollback_if_not_exist { MissingLockAction::ProtectedRollback } else { MissingLockAction::ReturnError }
    }

    pub fn rollback(rollback_if_not_exist: bool) -> (r: MissingLockAction)
        ensures r == Self::rollback_spec(rollback_if_not_exist)
    {
        if rollback_if_not_exist {
            MissingLockAction::ProtectedRollback
        } else {
            MissingLockAction::ReturnError
        }
    }

    fn collapse_rollback(&self) -> (r: bool)
        requires !(*self is ReturnError), // the original's `unreachable!()`
        ensures r == (*self is Rollback)
    {
        match self {
            MissingLockAction::Rollback => true,
            MissingLockAction::ProtectedRollback => false,
            _ => unreachable!(),
        }
    }

    pub fn construct_write(
        &self,
        ts: TimeStamp,
        overlapped_write: Option<OverlappedWrite>,
    ) -> (r: Option<Write>)
        requires
            !(*self is ReturnError),
            overlapped_write is Some ==> ts.0 > overlapped_write.unwrap().write.start_ts.0,
        ensures
            overlapped_write is None ==> r is Some && rollback_record(r.unwrap(), ts.0 as int)
                && (protected_write(r.unwrap()) <==> !(*self is Rollback)),
            overlapped_write is Some && !(*self is Rollback) ==> r is Some
                && r.unwrap() == (Write { has_overlapped_rollback: true, gc_fence: Some(overlapped_write.unwrap().gc_fence), ..overlapped_write.unwrap().write }),
            overlapped_write is Some && *self is Rollback ==> r is None,
    {
        make_rollback(ts, !self.collapse_rollback(), overlapped_write)
    }
}

} // verus!

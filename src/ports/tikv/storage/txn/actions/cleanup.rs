//! Port of TiKV `src/storage/txn/actions/cleanup.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2021 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
use crate::ports::tikv::shims::tikv_util::Either;

use crate::ports::tikv::storage::{
    Snapshot, TxnStatus,
    mvcc::{
        ErrorInner, Key, MvccTxn, ReleasedLock, Result as MvccResult, SnapshotReader, TimeStamp,
        metrics::{MVCC_CONFLICT_COUNTER, MVCC_DUPLICATE_CMD_COUNTER_VEC},
    },
    txn::actions::check_txn_status::{
        MissingLockAction, check_txn_status_missing_lock, rollback_lock, rollback_shared_lock,
    },
};
// [port, T1c] the specifications the contract names
use vstd::prelude::*;
use crate::ports::tikv::surface::codec::is_encoded;
use crate::ports::tikv::surface::views::{view_ok_p, lock_at, TTL_BOUND, write_at, has_version};
use crate::ports::tikv::surface::couple::{rolls_back, plain_rollback};
use crate::ports::tikv::surface::abort::{cu_own, lock_consistent, cleanup_outcome, rollback_outcome, missing_lock_outcome, rollback_cost,
    rollback_fits, rollback_put, rollback_put_norec, lemma_no_record_not_rolled_back, marks, mark_ok, rb_mark, mark_cost, lemma_mark_cost_nonneg}; // [T3b-5 step 3c-ii, 3c (C)]
use crate::ports::tikv::storage::mvcc::reader::{rwf, load_lock_result};
use crate::ports::tikv::storage::mvcc::txn::{pending_lock, buffer_frame};
use crate::ports::tikv::storage::TxnStatus as _;

verus! { // [port, T1c] the cleanup of one key, with its certificate (`surface/abort.rs`)


/// Cleanup the lock if it's TTL has expired, comparing with `current_ts`. If
/// `current_ts` is 0, cleanup the lock without checking TTL. If the lock is the
/// primary lock of a pessimistic transaction, the rollback record is protected
/// from being collapsed.
///
/// Returns the released lock. Returns error if the key is locked or has already
/// been committed.
pub fn cleanup<S: Snapshot>(
    txn: &mut MvccTxn,
    reader: &mut SnapshotReader<S>,
    key: Key,
    current_ts: TimeStamp,
    protect_rollback: bool,
) -> (r: MvccResult<Option<ReleasedLock>>)
    requires
        rwf(old(reader).reader), view_ok_p(old(reader).reader.snapshot.mvcc_view()), is_encoded(key.0@), // [T4c] the widened view
        // the command's keys are distinct: nothing of this key is pending in the batch (`gate.md`)
        pending_lock(old(txn).modifies@, key) is None,
        old(txn).start_ts == old(reader).start_ts,
        // [T1c] the store's facts through the Couple (`coupling.md` §5): the locker of a key has no record on it;
        // [T3b-5 step 3c-i, 3c (C)] the overlapped write admitted everywhere: the flag where the rollback is protected, no
        // record where it is not
        lock_consistent(old(reader).reader.snapshot.mvcc_view(), key.0@),
        // [T1c] the batch's byte counter does not overflow (a resource bound, `gate.md`); [T3b-5 step 3c-ii] with the mark's
        // bytes when a protected rollback marks another transaction's async lock on the key
        rollback_fits(*old(txn), key.0@),
        marks(old(reader).reader.snapshot.mvcc_view(), key.0@, old(reader).start_ts.0 as int) && protect_rollback ==>
            old(txn).write_size + rollback_cost(key.0@) + mark_cost(key.0@, lock_at(old(reader).reader.snapshot.mvcc_view(), key.0@).unwrap()) <= usize::MAX,
    ensures
        rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        buffer_frame(*old(txn), *txn), txn.new_locks == old(txn).new_locks,
        txn.write_size <= old(txn).write_size + rollback_cost(key.0@)
            + (if marks(old(reader).reader.snapshot.mvcc_view(), key.0@, old(reader).start_ts.0 as int) && protect_rollback
                { mark_cost(key.0@, lock_at(old(reader).reader.snapshot.mvcc_view(), key.0@).unwrap()) } else { 0 }),
        r is Ok ==> cleanup_outcome(old(reader).reader.snapshot.mvcc_view(), key.0@, old(reader).start_ts, protect_rollback,
            *old(txn), *txn, r.unwrap()),
{
    let ghost v = reader.reader.snapshot.mvcc_view();
    let ghost kb = key.0@;
    let ghost start_ts = reader.start_ts;
    let ghost t = start_ts.0 as int;
    proof {
        use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_WRITE, CF_DEFAULT};
        assert(crate::ports::tikv::storage::kv::cf_size(CF_WRITE) >= 0 && crate::ports::tikv::storage::kv::cf_size(CF_LOCK) >= 0 && crate::ports::tikv::storage::kv::cf_size(CF_DEFAULT) >= 0);
        lemma_mark_cost_nonneg(kb, lock_at(v, kb)); // [T3b-5 step 3c-ii] the mark's cost is a cost
    }
    fail_point!("cleanup", |err| Err(
        crate::ports::tikv::storage::mvcc::txn::make_txn_error(err, &key, reader.start_ts).into()
    ));

    // Check for pending lock modifications first. This is important when
    // processing multiple sub-locks of the same key in a single batch (e.g.,
    // in resolve_lock). Each operation needs to see the pending writes from
    // previous operations in the same batch.
    let lock_state = match txn.get_pending_lock_bytes(&key) {
        Some(None) => {
            // Lock was deleted by a previous operation in this batch
            None
        }
        Some(Some(bytes)) => {
            // Use pending lock state
            Some(crate::ports::tikv::txn_types::parse_lock(bytes)?)
        }
        None => {
            // No pending modification, read from snapshot
            reader.load_lock(&key)?
        }
    };

    match lock_state {
        Some(Either::Left(ref lock)) if lock.ts == reader.start_ts => {
            // If current_ts is not 0, check the Lock's TTL.
            // If the lock is not expired, do not rollback it but report key is locked.
            if !current_ts.is_zero() {
                proof { assert(v.lock.dom().contains(kb)); assert(lock.ttl < TTL_BOUND); } // the gate's TTL bound: no overflow
                let expire_time = lock.ts.physical() + lock.ttl;
                if expire_time >= current_ts.physical() {
                    return Err(ErrorInner::KeyIsLocked(
                        lock.clone().into_lock_info(key.into_raw()?),
                    )
                    .into());
                }
            }
            proof { assert(v.lock.dom().contains(kb)); } // [T4c] a prewrite or a pessimistic lock (`view_ok_p`)
            proof { assert(cu_own(v, kb, start_ts)); }
            proof { assert(!marks(v, kb, t)); } // [T3b-5 step 3c-ii] the key's lock is the transaction's own: nothing to mark
            let r = rollback_lock( // [port, T1c, T3] bound, for the proof
                txn,
                reader,
                key,
                lock,
                lock.is_pessimistic_txn(),
                !protect_rollback,
            );
            proof {
                if r is Ok {
                    assert(rollback_outcome(v, kb, start_ts, false, !protect_rollback, *old(txn), *txn, r.unwrap()));
                    assert(cleanup_outcome(v, kb, start_ts, protect_rollback, *old(txn), *txn, r.unwrap()));
                }
            }
            r
        }
        Some(Either::Right(mut shared_locks))
            if shared_locks.contains_start_ts(reader.start_ts) =>
        {
            // If current_ts is not 0, check the Lock's TTL.
            // If the lock is not expired, do not rollback it but report key is locked.
            if !current_ts.is_zero() {
                let expire_time = match shared_locks.get_lock(&reader.start_ts)? {
                    Some(l) => l.ts.physical() + l.ttl,
                    _ => unreachable!(), // since contains_start_ts returned true
                };
                if expire_time >= current_ts.physical() {
                    return Err(ErrorInner::KeyIsLocked(
                        shared_locks.into_lock_info(key.into_raw()?),
                    )
                    .into());
                }
            }
            rollback_shared_lock(
                txn,
                reader,
                key,
                shared_locks,
                reader.start_ts,
                !protect_rollback,
            )
        }
        lock_or_shared_locks => {
            // [port, T1c, T3] `lock_or_shared_locks.and_then(|x| match x { Left(lock) => Some(lock), Right(_) => None })`
            // as a match (a closure's result is opaque to the verifier)
            let lock = match lock_or_shared_locks {
                Some(Either::Left(lock)) => Some(lock),
                _ => None,
            };
            proof {
                // [T3b-5 step 3c-ii] the lock, if any, is the key's record, another transaction's (the first arm took the own
                // one); none means nothing to mark
                if lock is Some { assert(v.lock.dom().contains(kb)); assert(lock_at(v, kb) == lock); assert(lock.unwrap().ts != start_ts); }
                else { assert(!marks(v, kb, t)); }
                // [T3b-5 step 3c-i] not the transaction's lock
                assert(!cu_own(v, kb, start_ts));
            }
            match check_txn_status_missing_lock(
                txn,
                reader,
                key.clone(),
                lock,
                MissingLockAction::rollback_protect(protect_rollback),
                false,
            )? {
                TxnStatus::Committed { commit_ts } => {
                    MVCC_CONFLICT_COUNTER.rollback_committed.inc();
                    Err(ErrorInner::Committed {
                        start_ts: reader.start_ts,
                        commit_ts,
                        key: key.into_raw()?,
                    }
                    .into())
                }
                TxnStatus::RolledBack => {
                    // Return Ok on Rollback already exist.
                    MVCC_DUPLICATE_CMD_COUNTER_VEC.rollback.inc();
                    proof { assert(cleanup_outcome(v, kb, start_ts, protect_rollback, *old(txn), *txn, None::<ReleasedLock>)); }
                    Ok(None)
                }
                TxnStatus::LockNotExist => {
                    proof {
                        lemma_no_record_not_rolled_back(v, kb, t);
                        let act = MissingLockAction::rollback_protect_spec(protect_rollback);
                        if has_version(v, kb, t) && !protect_rollback {
                            // [T3b-5 step 3c (C)] the unprotected rollback over another transaction's commit record: the collapse alone
                            assert(act is Rollback);
                            let collapsed = choose|c: Option<int>| #[trigger] rollback_put_norec(old(txn).modifies@, txn.modifies@, kb, c)
                                && (c is Some ==> rolls_back(v, kb, c.unwrap()) && c.unwrap() < t && plain_rollback(v, kb, c.unwrap()));
                            assert(rollback_put_norec(old(txn).modifies@, txn.modifies@, kb, collapsed)
                                && (collapsed is Some ==> rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap())));
                            assert(cleanup_outcome(v, kb, start_ts, protect_rollback, *old(txn), *txn, None::<ReleasedLock>));
                        } else {
                        assert(!(has_version(v, kb, t) && act is Rollback));
                        let collapsed = choose|c: Option<int>| #[trigger] rollback_put(old(txn).modifies@, txn.modifies@, kb, t, c)
                            && (c is Some ==> act is Rollback && rolls_back(v, kb, c.unwrap()) && c.unwrap() < t && plain_rollback(v, kb, c.unwrap()))
                            && mark_ok(v, kb, t, act is ProtectedRollback && marks(v, kb, t) && !has_version(v, kb, t), rb_mark(old(txn).modifies@, txn.modifies@, kb, c));
                        assert(rollback_put(old(txn).modifies@, txn.modifies@, kb, t, collapsed)
                            && (collapsed is Some ==> !protect_rollback && rolls_back(v, kb, collapsed.unwrap()) && collapsed.unwrap() < t && plain_rollback(v, kb, collapsed.unwrap()))
                            && mark_ok(v, kb, t, !(!protect_rollback) && marks(v, kb, t) && !has_version(v, kb, t), rb_mark(old(txn).modifies@, txn.modifies@, kb, collapsed))); // [T3b-5 step 3c-ii]
                        assert(!has_version(v, kb, t) ==> (crate::ports::tikv::txn_types::protected_write(crate::ports::tikv::surface::codec::write_of(txn.modifies@.last()->Put_2@).unwrap()) <==> !(!protect_rollback)));
                        assert(cleanup_outcome(v, kb, start_ts, protect_rollback, *old(txn), *txn, None::<ReleasedLock>));
                        }
                    }
                    Ok(None)
                }
                _ => unreachable!(),
            }
        }
    }
}

} // verus!

#[cfg(test)] // [port, T9-cfg] TiKV exposes its mvcc test helpers to other crates; here they compile only as tests
pub mod tests {
    use crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager;
    use crate::ports::tikv::shims::engine_traits::CF_WRITE;
    use crate::ports::tikv::shims::kvproto::kvrpcpb::Context;
    #[cfg(test)]
    use crate::ports::tikv::shims::kvproto::kvrpcpb::PrewriteRequestPessimisticAction::*;
    use crate::ports::tikv::txn_types::TimeStamp;
    #[cfg(test)]
    use crate::ports::tikv::txn_types::{Lock, LockType};

    use super::*;
    use crate::ports::tikv::storage::{
        Engine,
        mvcc::{
            Error as MvccError, WriteType,
            tests::{must_have_write, must_not_have_write, write},
        },
        txn::tests::{must_commit, must_prewrite_put},
    };
    #[cfg(test)]
    use crate::ports::tikv::storage::{
        TestEngineBuilder,
        mvcc::tests::{
            must_get_rollback_protected, must_get_rollback_ts, must_load_shared_lock, must_locked,
            must_unlocked, must_written,
        },
        txn::actions::tests::must_shared_prewrite_lock,
        txn::commands::txn_heart_beat,
        txn::tests::{
            must_acquire_pessimistic_lock, must_acquire_shared_pessimistic_lock,
            must_pessimistic_prewrite_put,
        },
    };

    pub fn must_succeed<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
        current_ts: impl Into<TimeStamp>,
    ) {
        let ctx = Context::default();
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let current_ts = current_ts.into();
        let cm = ConcurrencyManager::new(current_ts);
        let start_ts = start_ts.into();
        let mut txn = MvccTxn::new(start_ts, cm);
        let mut reader = SnapshotReader::new(start_ts, snapshot, true);
        cleanup(&mut txn, &mut reader, Key::from_raw(key), current_ts, true).unwrap();
        write(engine, &ctx, txn.into_modifies());
    }

    pub fn must_err<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
        current_ts: impl Into<TimeStamp>,
    ) -> MvccError {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let current_ts = current_ts.into();
        let cm = ConcurrencyManager::new(current_ts);
        let start_ts = start_ts.into();
        let mut txn = MvccTxn::new(start_ts, cm);
        let mut reader = SnapshotReader::new(start_ts, snapshot, true);
        cleanup(&mut txn, &mut reader, Key::from_raw(key), current_ts, true).unwrap_err()
    }

    pub fn must_cleanup_with_gc_fence<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
        current_ts: impl Into<TimeStamp>,
        gc_fence: impl Into<TimeStamp>,
        without_target_write: bool,
    ) {
        let ctx = Context::default();
        let gc_fence = gc_fence.into();
        let start_ts = start_ts.into();
        let current_ts = current_ts.into();

        if !gc_fence.is_zero() && without_target_write {
            // Put a dummy record and remove it after doing cleanup.
            must_not_have_write(engine, key, gc_fence);
            must_prewrite_put(engine, key, b"dummy_value", key, gc_fence.prev());
            must_commit(engine, key, gc_fence.prev(), gc_fence);
        }

        let cm = ConcurrencyManager::new(current_ts);
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut txn = MvccTxn::new(start_ts, cm);
        let mut reader = SnapshotReader::new(start_ts, snapshot, true);
        cleanup(&mut txn, &mut reader, Key::from_raw(key), current_ts, true).unwrap();

        write(engine, &ctx, txn.into_modifies());

        let w = must_have_write(engine, key, start_ts);
        assert_ne!(w.start_ts, start_ts, "no overlapping write record");
        assert!(
            w.write_type != WriteType::Rollback && w.write_type != WriteType::Lock,
            "unexpected write type {:?}",
            w.write_type
        );

        if !gc_fence.is_zero() && without_target_write {
            engine
                .delete_cf(&ctx, CF_WRITE, Key::from_raw(key).append_ts(gc_fence))
                .unwrap();
            must_not_have_write(engine, key, gc_fence);
        }
    }

    #[cfg(test)]
    fn make_shared_sub_lock(primary: &[u8], start_ts: TimeStamp) -> Lock {
        Lock::new(
            LockType::Lock,
            primary.to_vec(),
            start_ts,
            0,
            None,
            TimeStamp::zero(),
            0,
            TimeStamp::zero(),
            false,
        )
    }

    #[cfg(test)]
    fn put_shared_lock<E: Engine>(engine: &mut E, key: &[u8], locks: Vec<Lock>) {
        use crate::ports::tikv::txn_types::SharedLocks;

        let lock_count = locks.len();
        let mut shared_locks = SharedLocks::new();
        for lock in locks {
            shared_locks.insert_lock(lock).unwrap();
        }
        assert_eq!(shared_locks.len(), lock_count);

        let mut txn = MvccTxn::new(
            TimeStamp::zero(),
            ConcurrencyManager::new(TimeStamp::zero()),
        );
        txn.put_shared_locks(Key::from_raw(key), &shared_locks, true);
        write(engine, &Context::default(), txn.into_modifies());
    }

    #[test]
    fn test_must_cleanup_with_gc_fence() {
        // Tests the test util
        let mut engine = TestEngineBuilder::new().build().unwrap();
        must_prewrite_put(&mut engine, b"k", b"v", b"k", 10);
        must_commit(&mut engine, b"k", 10, 20);
        must_cleanup_with_gc_fence(&mut engine, b"k", 20, 0, 30, true);
        let w = must_written(&mut engine, b"k", 10, 20, WriteType::Put);
        assert!(w.has_overlapped_rollback);
        assert_eq!(w.gc_fence.unwrap(), 30.into());
    }

    #[test]
    fn test_cleanup() {
        // Cleanup's logic is mostly similar to rollback, except the TTL check. Tests
        // that not related to TTL check should be covered by other test cases.
        let mut engine = TestEngineBuilder::new().build().unwrap();

        // Shorthand for composing ts.
        let ts = TimeStamp::compose;

        let (k, v) = (b"k", b"v");

        must_prewrite_put(&mut engine, k, v, k, ts(10, 0));
        must_locked(&mut engine, k, ts(10, 0));
        txn_heart_beat::tests::must_success(&mut engine, k, ts(10, 0), 100, 100);
        // Check the last txn_heart_beat has set the lock's TTL to 100.
        txn_heart_beat::tests::must_success(&mut engine, k, ts(10, 0), 90, 100);

        // TTL not expired. Do nothing but returns an error.
        must_err(&mut engine, k, ts(10, 0), ts(20, 0));
        must_locked(&mut engine, k, ts(10, 0));

        // Try to cleanup another transaction's lock. Does nothing.
        must_succeed(&mut engine, k, ts(10, 1), ts(120, 0));
        // If there is no existing lock when cleanup, it may be a pessimistic
        // transaction, so the rollback should be protected.
        must_get_rollback_protected(&mut engine, k, ts(10, 1), true);
        must_locked(&mut engine, k, ts(10, 0));

        // TTL expired. The lock should be removed.
        must_succeed(&mut engine, k, ts(10, 0), ts(120, 0));
        must_unlocked(&mut engine, k);
        // Rollbacks of optimistic transactions need to be protected
        // See: https://github.com/tikv/tikv/issues/16620
        must_get_rollback_protected(&mut engine, k, ts(10, 0), true);
        must_get_rollback_ts(&mut engine, k, ts(10, 0));

        // Rollbacks of primary keys in pessimistic transactions should be protected
        must_acquire_pessimistic_lock(&mut engine, k, k, ts(11, 1), ts(12, 1));
        must_succeed(&mut engine, k, ts(11, 1), ts(120, 0));
        must_get_rollback_protected(&mut engine, k, ts(11, 1), true);

        must_acquire_pessimistic_lock(&mut engine, k, k, ts(13, 1), ts(14, 1));
        must_pessimistic_prewrite_put(
            &mut engine,
            k,
            v,
            k,
            ts(13, 1),
            ts(14, 1),
            DoPessimisticCheck,
        );
        must_succeed(&mut engine, k, ts(13, 1), ts(120, 0));
        must_get_rollback_protected(&mut engine, k, ts(13, 1), true);
    }

    #[test]
    fn test_cleanup_shared_lock() {
        let ts = TimeStamp::compose;
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let pk = b"pk";
        let shared_lock_key = b"shared";

        // Case 1: shared pessimistic lock cleaned up after TTL expiration.
        must_acquire_shared_pessimistic_lock(
            &mut engine,
            shared_lock_key,
            pk,
            ts(20, 0),
            ts(25, 0),
            10,
        );
        let shared_lock = must_load_shared_lock(&mut engine, shared_lock_key);
        assert_eq!(shared_lock.len(), 1);

        must_err(&mut engine, shared_lock_key, ts(20, 0), ts(30, 0));
        must_succeed(&mut engine, shared_lock_key, ts(20, 0), ts(40, 0));
        must_unlocked(&mut engine, shared_lock_key);
        must_get_rollback_protected(&mut engine, shared_lock_key, ts(20, 0), false);

        // Case 2: prewritten shared lock cleaned up after TTL expiration.
        must_acquire_shared_pessimistic_lock(
            &mut engine,
            shared_lock_key,
            pk,
            ts(30, 0),
            ts(35, 0),
            10,
        );
        must_shared_prewrite_lock(&mut engine, shared_lock_key, pk, ts(30, 0), ts(35, 0));

        let mut shared_lock = must_load_shared_lock(&mut engine, shared_lock_key);
        assert_eq!(shared_lock.len(), 1);
        let sub_lock = shared_lock.get_lock(&ts(30, 0)).unwrap().unwrap();
        assert_eq!(sub_lock.lock_type, crate::ports::tikv::txn_types::LockType::Lock);
        assert_eq!(sub_lock.ttl, 10);

        must_err(&mut engine, shared_lock_key, ts(30, 0), ts(40, 0));
        must_succeed(&mut engine, shared_lock_key, ts(30, 0), ts(45, 0));
        must_unlocked(&mut engine, shared_lock_key);
        must_get_rollback_protected(&mut engine, shared_lock_key, ts(30, 0), false);
    }

    #[test]
    fn test_cleanup_shared_lock_returns_released_lock() {
        let ts = TimeStamp::compose;
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let pk = b"pk";
        let shared_lock_key = b"shared-release";

        must_acquire_shared_pessimistic_lock(
            &mut engine,
            shared_lock_key,
            pk,
            ts(40, 0),
            ts(45, 0),
            10,
        );
        must_acquire_shared_pessimistic_lock(
            &mut engine,
            shared_lock_key,
            pk,
            ts(50, 0),
            ts(55, 0),
            10,
        );
        let shared_lock = must_load_shared_lock(&mut engine, shared_lock_key);
        assert_eq!(shared_lock.len(), 2);

        for start_ts in [40, 50] {
            let last_lock = start_ts == 50;
            let snapshot = engine.snapshot(Default::default()).unwrap();
            let current_ts = ts(start_ts + 20, 0);
            let start_ts = ts(start_ts, 0);
            let cm = ConcurrencyManager::new(current_ts);
            let mut txn = MvccTxn::new(start_ts, cm);
            let mut reader = SnapshotReader::new(start_ts, snapshot, true);
            let released = cleanup(
                &mut txn,
                &mut reader,
                Key::from_raw(shared_lock_key),
                current_ts,
                true,
            )
            .unwrap();
            write(&engine, &Context::default(), txn.into_modifies());
            must_get_rollback_protected(&mut engine, shared_lock_key, start_ts, false);

            if !last_lock {
                assert!(released.is_none());
                continue;
            }
            assert!(released.is_some());
            let released = released.unwrap();
            assert_eq!(released.start_ts, start_ts);
            assert!(released.commit_ts.is_zero());
            assert!(released.pessimistic);
        }
        must_unlocked(&mut engine, shared_lock_key);
    }

    #[test]
    fn test_cleanup_shared_lock_reads_pending_lock_bytes() {
        use crate::ports::tikv::shims::tikv_util::Either;

        let mut engine = TestEngineBuilder::new().build().unwrap();

        let raw_key = b"shared-cleanup-pending";
        let key = Key::from_raw(raw_key);
        let start_ts_1 = TimeStamp::new(10);
        let start_ts_2 = TimeStamp::new(20);

        put_shared_lock(
            &mut engine,
            raw_key,
            vec![
                make_shared_sub_lock(b"pk1", start_ts_1),
                make_shared_sub_lock(b"pk2", start_ts_2),
            ],
        );

        let snapshot = engine.snapshot(Default::default()).unwrap();
        let cm = ConcurrencyManager::new(TimeStamp::new(50));
        let mut txn = MvccTxn::new(TimeStamp::zero(), cm);
        let mut reader = SnapshotReader::new(TimeStamp::zero(), snapshot, true);

        txn.start_ts = start_ts_1;
        reader.start_ts = start_ts_1;
        assert!(
            cleanup(&mut txn, &mut reader, key.clone(), TimeStamp::zero(), true,)
                .unwrap()
                .is_none()
        );

        let pending_lock_bytes = txn
            .get_pending_lock_bytes(&key)
            .and_then(|pending| pending)
            .expect("missing pending shared lock after first cleanup");
        let mut pending_shared_locks = match crate::ports::tikv::txn_types::parse_lock(pending_lock_bytes).unwrap() {
            Either::Right(shared_locks) => shared_locks,
            Either::Left(_) => panic!("expected shared lock state after first cleanup"),
        };
        assert_eq!(pending_shared_locks.len(), 1);
        assert!(
            pending_shared_locks
                .get_lock(&start_ts_1)
                .unwrap()
                .is_none()
        );
        assert!(
            pending_shared_locks
                .get_lock(&start_ts_2)
                .unwrap()
                .is_some()
        );

        txn.start_ts = start_ts_2;
        reader.start_ts = start_ts_2;
        let released = cleanup(&mut txn, &mut reader, key.clone(), TimeStamp::zero(), true)
            .unwrap()
            .unwrap();
        assert_eq!(released.key, key);
        assert_eq!(released.start_ts, start_ts_2);
        assert!(released.commit_ts.is_zero());
        assert!(released.pessimistic);

        assert!(matches!(txn.get_pending_lock_bytes(&key), Some(None)));

        write(&engine, &Context::default(), txn.into_modifies());
        must_get_rollback_ts(&mut engine, raw_key, start_ts_1);
        must_get_rollback_ts(&mut engine, raw_key, start_ts_2);
        must_unlocked(&mut engine, raw_key);
    }
}

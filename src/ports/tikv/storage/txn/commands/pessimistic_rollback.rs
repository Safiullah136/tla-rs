//! Port of TiKV `src/storage/txn/commands/pessimistic_rollback.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
use std::mem;
use vstd::prelude::*; // [port, T4c-H3f]
use crate::ports::tikv::surface::views::{MvccView, view_ok, lock_at};
use crate::ports::tikv::surface::codec::is_encoded;
use crate::ports::tikv::surface::couple::is_pess_lock;
use crate::ports::tikv::storage::mvcc::reader::rwf;
use crate::ports::tikv::storage::mvcc::appended_del;
use crate::ports::tikv::storage::kv::cf_size;
use crate::ports::tikv::shims::engine_traits::CF_LOCK;
use crate::ports::tikv::storage::txn::commands::ContextFacts;

use crate::ports::tikv::shims::tikv_util::Either;
use crate::ports::tikv::txn_types::{Key, TimeStamp};

use crate::ports::tikv::storage::{
    ProcessResult, Result as StorageResult, Snapshot,
    kv::WriteData,
    lock_manager::LockManager,
    mvcc::{Error as MvccError, MvccTxn, Result as MvccResult, SnapshotReader},
    txn::{
        Result,
        commands::{
            Command, CommandExt, PessimisticRollbackReadPhase, ReaderWithStats, ReleasedLocks,
            ResponsePolicy, TypedCommand, WriteCommand, WriteContext, WriteResult,
        },
    },
};

command! {
    /// Rollback pessimistic locks identified by `start_ts` and `for_update_ts`.
    ///
    /// This can roll back an [`AcquirePessimisticLock`](Command::AcquirePessimisticLock) command.
    PessimisticRollback:
        cmd_ty => Vec<StorageResult<()>>,
        display => {
            "kv::command::pessimistic_rollback keys({:?}) @ {} {} | {:?}",
            (keys, start_ts, for_update_ts, ctx),
        }
        content => {
            /// The keys to be rolled back.
            keys: Vec<Key>,
            /// The transaction timestamp.
            start_ts: TimeStamp,
            for_update_ts: TimeStamp,
            /// The next key to scan using pessimistic rollback read phase.
            scan_key: Option<Key>,
        }
        in_heap => {
            keys,
            scan_key,
        }
}

impl CommandExt for PessimisticRollback {
    ctx!();
    tag!(pessimistic_rollback);
    request_type!(KvPessimisticRollback);
    ts!(start_ts);
    write_bytes!(keys: multiple);
    gen_lock!(keys: multiple);
}

verus! { // [port, T4c-H3f] the pessimistic rollback command, with its certificate (`surface/couple.rs`: `PessimisticRollback`)

/// [T4c-H3f] A key's pessimistic rollback: the transaction's pessimistic lock at or below the request's `for_update_ts`
/// is removed (`unlock_key`); any other lock, or none, is left.
pub open spec fn pr_rolls(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, for_update_ts: TimeStamp) -> bool {
    &&& lock_at(v, kb) is Some && is_pess_lock(lock_at(v, kb).unwrap())
    &&& lock_at(v, kb).unwrap().ts == start_ts && lock_at(v, kb).unwrap().for_update_ts.0 <= for_update_ts.0
}

pub open spec fn pr_key_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, for_update_ts: TimeStamp, old: MvccTxn, new: MvccTxn) -> bool {
    if pr_rolls(v, kb, start_ts, for_update_ts) { appended_del(old, new, CF_LOCK, kb) } else { new == old }
}

/// The `j`-th key's outcome, named for the induction.
pub open spec fn pr_outcome_at(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, for_update_ts: TimeStamp, states: Seq<MvccTxn>, j: int) -> bool {
    pr_key_outcome(v, keys[j].0@, start_ts, for_update_ts, states[j], states[j + 1])
}

/// The chain over the keys, in order, from an empty buffer of the transaction.
pub open spec fn pr_chain(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, for_update_ts: TimeStamp, states: Seq<MvccTxn>) -> bool {
    &&& states.len() == keys.len() + 1
    &&& states[0].modifies@.len() == 0 && states[0].start_ts == start_ts
    &&& forall|j: int| 0 <= j < keys.len() ==> #[trigger] pr_outcome_at(v, keys, start_ts, for_update_ts, states, j)
}

/// The bytes the unlocks charge the batch at most.
pub open spec fn pr_keys_cost(keys: Seq<Key>) -> int
    decreases keys.len(),
{
    if keys.len() == 0 { 0 } else { pr_keys_cost(keys.drop_last()) + cf_size(CF_LOCK) + keys.last().0@.len() }
}

pub proof fn lemma_pr_cost_step(keys: Seq<Key>, i: int)
    requires 0 <= i < keys.len(),
    ensures pr_keys_cost(keys.take(i + 1)) == pr_keys_cost(keys.take(i)) + cf_size(CF_LOCK) + keys[i].0@.len(),
{
    assert(keys.take(i + 1).drop_last() =~= keys.take(i));
    assert(keys.take(i + 1).last() == keys[i]);
}

pub proof fn lemma_pr_cost_prefix(keys: Seq<Key>, i: int)
    requires 0 <= i <= keys.len(),
    ensures pr_keys_cost(keys.take(i)) <= pr_keys_cost(keys),
    decreases keys.len() - i,
{
    if i < keys.len() {
        lemma_pr_cost_step(keys, i);
        lemma_pr_cost_prefix(keys, i + 1);
    } else {
        assert(keys.take(i) =~= keys);
    }
}

/// [T4c-H3f] The gate on a pessimistic rollback request: encoded, distinct keys; the snapshot's state well formed; the
/// batch's byte counter has room for every unlock; the keys form (no read phase to chain: `scan_key` none).
pub open spec fn pr_gate(keys: Seq<Key>, v: MvccView) -> bool {
    &&& view_ok(v)
    &&& forall|j: int| 0 <= j < keys.len() ==> is_encoded(#[trigger] keys[j].0@)
    &&& forall|j: int, j2: int| 0 <= j < j2 < keys.len() ==> #[trigger] keys[j].0@ != #[trigger] keys[j2].0@
    &&& pr_keys_cost(keys) <= usize::MAX
}

impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for PessimisticRollback {
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool { pr_gate(self.keys@, snapshot.mvcc_view()) && self.scan_key is None }

    /// The certificate: the batch is the chain of the keys' pessimistic rollbacks; the reply the keys' results (no
    /// chained read phase, under the gate); no status learnt, no lock acquired.
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        r is Ok ==> {
            let wr = r.unwrap();
            &&& exists|states: Seq<MvccTxn>| #[trigger] pr_chain(snapshot.mvcc_view(), self.keys@, self.start_ts, self.for_update_ts, states)
                && wr.to_be_write.modifies@ == states.last().modifies@
            &&& wr.pr is MultiRes
            &&& wr.known_txn_status@.len() == 0
            &&& wr.new_acquired_locks@.len() == 0
        }
    }

    /// Delete any pessimistic lock with small for_update_ts belongs to this
    /// transaction.
    fn process_write(mut self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>) {
        let ghost v = snapshot.mvcc_view();
        let ghost ks = self.keys@;
        let ghost start_ts = self.start_ts;
        let ghost fut = self.for_update_ts;
        let mut txn = MvccTxn::new(self.start_ts, context.concurrency_manager);
        let mut reader = ReaderWithStats::new(
            SnapshotReader::new_with_ctx(self.start_ts, snapshot, &self.ctx),
            context.statistics,
        );

        let ctx = mem::take(&mut self.ctx);
        let keys = mem::take(&mut self.keys);

        let rows = keys.len();
        let mut released_locks = ReleasedLocks::new();
        // [port, T4c-H3f, T3] `for key in keys { .. }` as an index loop over the keys (the verifier's loops carry
        // invariants; each key is cloned out of the vector); the reader reached as a field (`reader.reader`: the
        // `Deref` coercion made explicit, T9-call)
        let ghost mut states: Seq<MvccTxn> = seq![txn];
        let mut idx: usize = 0;
        while idx < keys.len()
            invariant
                idx <= keys@.len(), keys@ == ks, self.start_ts == start_ts, self.for_update_ts == fut,
                pr_gate(ks, v),
                rwf(reader.reader.reader), reader.reader.reader.snapshot.mvcc_view() == v, reader.reader.start_ts == start_ts,
                txn.start_ts == start_ts, txn.locks_for_1pc@.len() == 0, txn.new_locks@.len() == 0,
                states.len() == idx + 1, states[0].modifies@.len() == 0, states[0].start_ts == start_ts,
                states.last() == txn,
                forall|j: int| 0 <= j < idx ==> #[trigger] pr_outcome_at(v, ks, start_ts, fut, states, j),
                txn.write_size <= pr_keys_cost(ks.take(idx as int)),
            decreases keys@.len() - idx,
        {
            let key = keys[idx].clone();
            proof {
                lemma_pr_cost_step(ks, idx as int);
                lemma_pr_cost_prefix(ks, idx as int + 1);
            }
            let ghost txn_before = txn;
            fail_point!("pessimistic_rollback", |err| Err(
                crate::ports::tikv::storage::mvcc::Error::from(crate::ports::tikv::storage::mvcc::txn::make_txn_error(
                    err,
                    &key,
                    self.start_ts
                ))
                .into()
            ));
            let released_lock: MvccResult<_> = if let Some(lock) = reader.reader.load_lock(&key)? {
                match lock {
                    Either::Left(lock) => {
                        if lock.is_pessimistic_lock()
                            && lock.ts == self.start_ts
                            && lock.for_update_ts <= self.for_update_ts
                        {
                            Ok(txn.unlock_key(key, true, TimeStamp::zero()))
                        } else {
                            Ok(None)
                        }
                    }
                    Either::Right(mut shared_locks) => {
                        // First check if the lock exists and meets conditions
                        let should_rollback = shared_locks
                            .get_lock(&self.start_ts)
                            .map_err(MvccError::from)?
                            .map(|lock| {
                                lock.is_pessimistic_lock()
                                    && lock.for_update_ts <= self.for_update_ts
                            })
                            .unwrap_or(false);

                        if should_rollback {
                            // Remove the lock
                            shared_locks
                                .remove_lock(&self.start_ts)
                                .map_err(MvccError::from)?;
                            if shared_locks.is_empty() {
                                Ok(txn.unlock_key(key, true, TimeStamp::zero()))
                            } else {
                                txn.put_shared_locks(key, &shared_locks, false);
                                Ok(None)
                            }
                        } else {
                            Ok(None)
                        }
                    }
                }
            } else {
                Ok(None)
            };
            released_locks.push(released_lock?);
            proof {
                let ghost prev = states;
                states = states.push(txn);
                assert(pr_key_outcome(v, ks[idx as int].0@, start_ts, fut, txn_before, txn));
                assert(pr_outcome_at(v, ks, start_ts, fut, states, idx as int));
                assert forall|j: int| 0 <= j < idx implies #[trigger] pr_outcome_at(v, ks, start_ts, fut, states, j) by {
                    assert(pr_outcome_at(v, ks, start_ts, fut, prev, j));
                    assert(states[j] == prev[j] && states[j + 1] == prev[j + 1]);
                }
            }
            idx += 1;
        }
        proof { assert(pr_chain(v, ks, start_ts, fut, states)); }

        let pr = if self.scan_key.is_none() {
            ProcessResult::MultiRes { results: vec![] }
        } else {
            let next_cmd = PessimisticRollbackReadPhase {
                ctx: ctx.clone(),
                deadline: self.deadline,
                start_ts: self.start_ts,
                for_update_ts: self.for_update_ts,
                scan_key: self.scan_key.take(),
            };
            ProcessResult::NextCommand {
                cmd: Command::PessimisticRollbackReadPhase(next_cmd),
            }
        };

        let new_acquired_locks = txn.take_new_locks();
        let mut write_data = WriteData::from_modifies(txn.into_modifies());
        write_data.set_allowed_on_disk_almost_full();
        Ok(WriteResult {
            ctx,
            to_be_write: write_data,
            rows,
            pr,
            lock_info: vec![],
            released_locks,
            new_acquired_locks,
            lock_guards: vec![],
            response_policy: ResponsePolicy::OnApplied,
            known_txn_status: vec![],
        })
    }
}

} // verus!

#[cfg(test)]
#[cfg(test)] // [port, T9-cfg] TiKV exposes its mvcc test helpers to other crates; here they compile only as tests
pub mod tests {
    use std::sync::Arc;

    use crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager;
    use crate::ports::tikv::shims::kvproto::kvrpcpb::Context;
    use crate::ports::tikv::shims::tikv_util::deadline::Deadline;
    use crate::ports::tikv::txn_types::Key;

    use super::*;
    use crate::ports::tikv::storage::{
        TestEngineBuilder,
        kv::Engine,
        lock_manager::MockLockManager,
        mvcc::tests::*,
        txn::{
            commands::{WriteCommand, WriteContext},
            scheduler::DEFAULT_EXECUTION_DURATION_LIMIT,
            tests::*,
            txn_status_cache::TxnStatusCache,
        },
    };

    pub fn must_success<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
        for_update_ts: impl Into<TimeStamp>,
    ) {
        let ctx = Context::default();
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let for_update_ts = for_update_ts.into();
        let cm = ConcurrencyManager::new(for_update_ts);
        let start_ts = start_ts.into();
        let command = crate::ports::tikv::storage::txn::commands::PessimisticRollback {
            ctx: ctx.clone(),
            keys: vec![Key::from_raw(key)],
            start_ts,
            for_update_ts,
            deadline: Deadline::from_now(DEFAULT_EXECUTION_DURATION_LIMIT),
            scan_key: None,
        };
        let lock_mgr = MockLockManager::new();
        let write_context = WriteContext {
            lock_mgr: &lock_mgr,
            concurrency_manager: cm,
            extra_op: Default::default(),
            statistics: &mut Default::default(),
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        let result = command.process_write(snapshot, write_context).unwrap();
        write(engine, &ctx, result.to_be_write.modifies);
    }

    #[test]
    fn test_pessimistic_rollback() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        let k = b"k1";
        let v = b"v1";

        // Normal
        must_acquire_pessimistic_lock(&mut engine, k, k, 1, 1);
        must_pessimistic_locked(&mut engine, k, 1, 1);
        must_success(&mut engine, k, 1, 1);
        must_unlocked(&mut engine, k);
        must_get_commit_ts_none(&mut engine, k, 1);
        // Pessimistic rollback is idempotent
        must_success(&mut engine, k, 1, 1);
        must_unlocked(&mut engine, k);
        must_get_commit_ts_none(&mut engine, k, 1);

        // Succeed if the lock doesn't exist.
        must_success(&mut engine, k, 2, 2);

        // Do nothing if meets other transaction's pessimistic lock
        must_acquire_pessimistic_lock(&mut engine, k, k, 2, 3);
        must_success(&mut engine, k, 1, 1);
        must_success(&mut engine, k, 1, 2);
        must_success(&mut engine, k, 1, 3);
        must_success(&mut engine, k, 1, 4);
        must_success(&mut engine, k, 3, 3);
        must_success(&mut engine, k, 4, 4);

        // Succeed if for_update_ts is larger; do nothing if for_update_ts is smaller.
        must_pessimistic_locked(&mut engine, k, 2, 3);
        must_success(&mut engine, k, 2, 2);
        must_pessimistic_locked(&mut engine, k, 2, 3);
        must_success(&mut engine, k, 2, 4);
        must_unlocked(&mut engine, k);

        // Do nothing if rollbacks a non-pessimistic lock.
        must_prewrite_put(&mut engine, k, v, k, 3);
        must_locked(&mut engine, k, 3);
        must_success(&mut engine, k, 3, 3);
        must_locked(&mut engine, k, 3);

        // Do nothing if meets other transaction's optimistic lock
        must_success(&mut engine, k, 2, 2);
        must_success(&mut engine, k, 2, 3);
        must_success(&mut engine, k, 2, 4);
        must_success(&mut engine, k, 4, 4);
        must_locked(&mut engine, k, 3);

        // Do nothing if committed
        must_commit(&mut engine, k, 3, 4);
        must_unlocked(&mut engine, k);
        must_get_commit_ts(&mut engine, k, 3, 4);
        must_success(&mut engine, k, 3, 3);
        must_success(&mut engine, k, 3, 4);
        must_success(&mut engine, k, 3, 5);
    }

    #[test]
    fn test_rollback_shared_pessimistic_lock() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let key = b"shared-rollback";
        let pk1 = b"pk1";
        let pk2 = b"pk2";

        // Acquire two shared pessimistic locks on the same key.
        must_acquire_shared_pessimistic_lock(&mut engine, key, pk1, 10, 30, 3000);
        must_acquire_shared_pessimistic_lock(&mut engine, key, pk2, 20, 20, 3000);

        // Rolling back one shared pessimistic lock keeps the other entry.
        must_success(&mut engine, key, 10, 30);
        let mut shared_lock = must_load_shared_lock(&mut engine, key);
        assert_eq!(shared_lock.len(), 1);
        assert!(shared_lock.get_lock(&20.into()).unwrap().is_some());

        // Rolling back the last entry removes the lock entirely.
        must_success(&mut engine, key, 20, 20);
        must_unlocked(&mut engine, key);
    }
}

//! Port of TiKV `src/storage/txn/commands/rollback.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
use crate::ports::tikv::txn_types::{Key, TimeStamp};

use crate::ports::tikv::storage::{
    ProcessResult, Snapshot,
    kv::WriteData,
    lock_manager::LockManager,
    mvcc::{MvccTxn, SnapshotReader},
    txn::{
        Result, cleanup,
        commands::{
            Command, CommandExt, ReaderWithStats, ReleasedLocks, ResponsePolicy, TypedCommand,
            WriteCommand, WriteContext, WriteResult,
        },
    },
};
// [port, T1c] the specifications the contract names
use vstd::prelude::*;
use crate::ports::tikv::surface::codec::is_encoded;
use crate::ports::tikv::surface::views::{MvccView, view_ok};
use crate::ports::tikv::surface::couple::{untouched, lemma_untouched_pending};
use crate::ports::tikv::surface::abort::{cleanup_outcome, lock_consistent, overlap_protected, rollback_cost, rollback_fits, rollback_keys_cost,
    rollback_chain, cleanup_outcome_at, lemma_rb_cost_step, lemma_rb_cost_prefix, lemma_cleanup_keeps_untouched};
use crate::ports::tikv::storage::mvcc::ReleasedLock;
use crate::ports::tikv::storage::mvcc::reader::rwf;
use crate::ports::tikv::storage::txn::commands::ContextFacts;

command! {
    /// Rollback from the transaction that was started at `start_ts`.
    ///
    /// This should be following a [`Prewrite`](Command::Prewrite) on the given key.
    Rollback:
        cmd_ty => (),
        display => {
            "kv::command::rollback keys({:?}) @ {} | {:?}",
            (keys, start_ts, ctx),
        }
        content => {
            keys: Vec<Key>,
            /// The transaction timestamp.
            start_ts: TimeStamp,
        }
        in_heap => {
            keys,
        }
}

impl CommandExt for Rollback {
    ctx!();
    tag!(rollback);
    request_type!(KvRollback);
    ts!(start_ts);
    write_bytes!(keys: multiple);
    gen_lock!(keys: multiple);
}

verus! { // [port, T1c] the rollback command, with its certificate (`surface/abort.rs`)

/// [T1c] The gate on a rollback request (`gate.md` G10): encoded, distinct keys; a TSO start timestamp; the
/// snapshot's state well formed; the two store facts for each key (the composition's obligations, discharged by
/// the driver through the Couple); the batch's byte counter has room for every key's rollback.
pub open spec fn rollback_gate(keys: Seq<Key>, start_ts: TimeStamp, v: MvccView) -> bool {
    &&& view_ok(v) && start_ts.0 > 0
    &&& forall|j: int| 0 <= j < keys.len() ==> is_encoded(#[trigger] keys[j].0@)
    &&& forall|j: int, j2: int| 0 <= j < j2 < keys.len() ==> #[trigger] keys[j].0@ != #[trigger] keys[j2].0@
    &&& forall|j: int| 0 <= j < keys.len() ==> lock_consistent(v, #[trigger] keys[j].0@) && overlap_protected(v, keys[j].0@, start_ts, false)
    &&& rollback_keys_cost(keys) <= usize::MAX
    &&& forall|j: int| 0 <= j < keys.len() ==> crate::ports::tikv::surface::views::classic_lock(v, #[trigger] keys[j].0@) // [T3b-2] the client's own rollback: classic locks (its fallback rule, host-contract.md)
}

/// [T3b-4 step 2b-3] The resolver's rollback gate (`ResolveLockLite` without a commit timestamp): as `rollback_gate`, but
/// the locks rolled back may be the transaction's own async ones (under the fence); another transaction's lock, if any,
/// is classic (its marking is 3c-ii's).
pub open spec fn rollback_gate_resolver(keys: Seq<Key>, start_ts: TimeStamp, v: MvccView) -> bool {
    &&& view_ok(v) && start_ts.0 > 0
    &&& forall|j: int| 0 <= j < keys.len() ==> is_encoded(#[trigger] keys[j].0@)
    &&& forall|j: int, j2: int| 0 <= j < j2 < keys.len() ==> #[trigger] keys[j].0@ != #[trigger] keys[j2].0@
    &&& forall|j: int| 0 <= j < keys.len() ==> lock_consistent(v, #[trigger] keys[j].0@) && overlap_protected(v, keys[j].0@, start_ts, false)
    &&& rollback_keys_cost(keys) <= usize::MAX
    &&& forall|j: int| 0 <= j < keys.len() ==> crate::ports::tikv::storage::txn::commands::check_secondary_locks::mismatch_classic(v, #[trigger] keys[j].0@, start_ts)
}

impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for Rollback {
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool { rollback_gate(self.keys@, self.start_ts, snapshot.mvcc_view()) }

    /// The certificate (`coupling.md` §3, Rollback): the batch is the chain of the keys' cleanups (the unprotected
    /// rollback, collapsing); the reply is `Res`.
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        r is Ok ==> {
            let wr = r.unwrap();
            &&& exists|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                #[trigger] rollback_chain(snapshot.mvcc_view(), self.keys@, self.start_ts, states, outs)
                && wr.to_be_write.modifies@ == states.last().modifies@
            &&& wr.pr == ProcessResult::Res
            &&& wr.new_acquired_locks@.len() == 0 // [T2-3d] no pessimistic lock acquired (the scheduler's finish reads it)
        }
    }

    fn process_write(self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>) {
        let ghost v = snapshot.mvcc_view();
        let mut txn = MvccTxn::new(self.start_ts, context.concurrency_manager);
        let mut reader = ReaderWithStats::new(
            SnapshotReader::new_with_ctx(self.start_ts, snapshot, &self.ctx),
            context.statistics,
        );

        let rows = self.keys.len();
        let mut released_locks = ReleasedLocks::new();
        // [port, T1c, T3] `for k in self.keys { .. }` as an index loop over the keys (the verifier's loops carry
        // invariants; each key is cloned out of the vector), the call hoisted into a `let`, the reader reached as a
        // field (`&mut reader.reader`: the `DerefMut` coercion made explicit, T9-call)
        let ghost mut states: Seq<MvccTxn> = seq![txn];
        let ghost mut outs: Seq<Option<ReleasedLock>> = Seq::empty();
        let mut idx: usize = 0;
        while idx < self.keys.len()
            invariant
                idx <= self.keys@.len(),
                rollback_gate(self.keys@, self.start_ts, v),
                rwf(reader.reader.reader), reader.reader.reader.snapshot.mvcc_view() == v, reader.reader.start_ts == self.start_ts,
                txn.start_ts == self.start_ts, txn.locks_for_1pc@.len() == 0, txn.new_locks@.len() == 0,
                states.len() == idx + 1, outs.len() == idx,
                states[0].modifies@.len() == 0, states[0].start_ts == self.start_ts,
                states.last() == txn,
                forall|j: int| 0 <= j < idx ==> #[trigger] cleanup_outcome_at(v, self.keys@, self.start_ts, states, outs, j),
                forall|j: int| idx <= j < self.keys@.len() ==> untouched(txn.modifies@, #[trigger] self.keys@[j].0@),
                txn.write_size <= rollback_keys_cost(self.keys@.take(idx as int)),
            decreases self.keys@.len() - idx,
        {
            let k = self.keys[idx].clone();
            proof {
                lemma_untouched_pending(txn.modifies@, k);
                lemma_rb_cost_step(self.keys@, idx as int);
                lemma_rb_cost_prefix(self.keys@, idx as int + 1);
                assert(rollback_fits(txn, k.0@));
            }
            let ghost txn_before = txn;
            // Rollback is called only if the transaction is known to fail. Under the
            // circumstances, the rollback record needn't be protected.
            let released_lock = cleanup(&mut txn, &mut reader.reader, k, TimeStamp::zero(), false)?;
            proof {
                let states0 = states;
                let outs0 = outs;
                states = states.push(txn);
                outs = outs.push(released_lock);
                assert(cleanup_outcome(v, self.keys@[idx as int].0@, self.start_ts, false, txn_before, txn, released_lock));
                assert(cleanup_outcome_at(v, self.keys@, self.start_ts, states, outs, idx as int));
                assert forall|j: int| 0 <= j < idx + 1 implies #[trigger] cleanup_outcome_at(v, self.keys@, self.start_ts, states, outs, j) by {
                    if j < idx {
                        assert(cleanup_outcome_at(v, self.keys@, self.start_ts, states0, outs0, j));
                        assert(states[j] == states0[j] && states[j + 1] == states0[j + 1] && outs[j] == outs0[j]);
                    }
                }
                assert forall|j: int| idx + 1 <= j < self.keys@.len() implies untouched(txn.modifies@, #[trigger] self.keys@[j].0@) by {
                    lemma_cleanup_keeps_untouched(v, self.keys@[idx as int].0@, self.start_ts, false, txn_before, txn, released_lock, self.keys@[j].0@);
                }
            }
            released_locks.push(released_lock);
            idx += 1;
        }
        proof { assert(self.keys@.take(idx as int) =~= self.keys@); }
        let new_acquired_locks = txn.take_new_locks();
        let mut write_data = WriteData::from_modifies(txn.into_modifies());
        write_data.set_allowed_on_disk_almost_full();
        proof { assert(rollback_chain(v, self.keys@, self.start_ts, states, outs)); }
        // [port, T1c, T3] the result bound to `wr` before `Ok(..)`: the certificate is asserted of it
        let wr = WriteResult {
            ctx: self.ctx,
            to_be_write: write_data,
            rows,
            pr: ProcessResult::Res,
            lock_info: vec![],
            released_locks,
            new_acquired_locks,
            lock_guards: vec![],
            response_policy: ResponsePolicy::OnApplied,
            known_txn_status: vec![],
        };
        proof {
            assert(wr.to_be_write.modifies@ == states.last().modifies@);
            assert(wr.new_acquired_locks@.len() == 0);
            assert(exists|s2: Seq<MvccTxn>, o2: Seq<Option<ReleasedLock>>|
                #[trigger] rollback_chain(snapshot.mvcc_view(), self.keys@, self.start_ts, s2, o2)
                && wr.to_be_write.modifies@ == s2.last().modifies@);
            assert(<Rollback as WriteCommand<S, L>>::cert(&self, snapshot, Ok(wr)));
        }
        Ok(wr)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use crate::ports::tikv::shims::kvproto::kvrpcpb::PrewriteRequestPessimisticAction::*;

    use crate::ports::tikv::storage::{
        TestEngineBuilder,
        mvcc::tests::{must_get_rollback_protected, must_load_shared_lock, must_unlocked},
        txn::tests::*,
    };

    #[test]
    fn rollback_lock_with_existing_rollback() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let (k1, k2) = (b"k1", b"k2");
        let v = b"v";

        must_acquire_pessimistic_lock(&mut engine, k1, k1, 10, 10);
        must_rollback(&mut engine, k1, 10, false);
        must_rollback(&mut engine, k2, 10, false);

        must_pessimistic_prewrite_put(&mut engine, k2, v, k1, 10, 10, SkipPessimisticCheck);
        must_rollback(&mut engine, k2, 10, false);
    }

    #[test]
    fn rollback_shared_lock() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let key = b"shared-lock";
        let pk1 = b"pk1";
        let pk2 = b"pk2";
        let start_ts1 = 10.into();
        let start_ts2 = 20.into();

        must_acquire_shared_pessimistic_lock(&mut engine, key, pk1, start_ts1, 30, 3000);
        must_acquire_shared_pessimistic_lock(&mut engine, key, pk2, start_ts2, 40, 3000);

        let mut shared_lock = must_load_shared_lock(&mut engine, key);
        assert_eq!(shared_lock.len(), 2);

        must_rollback(&mut engine, key, start_ts1, false);
        must_get_rollback_protected(&mut engine, key, start_ts1, false);

        shared_lock = must_load_shared_lock(&mut engine, key);
        assert_eq!(shared_lock.len(), 1);
        assert!(shared_lock.get_lock(&start_ts1).unwrap().is_none());
        assert!(shared_lock.get_lock(&start_ts2).unwrap().is_some());

        must_rollback(&mut engine, key, start_ts2, false);
        must_unlocked(&mut engine, key);

        must_get_rollback_protected(&mut engine, key, start_ts2, false);
    }
}

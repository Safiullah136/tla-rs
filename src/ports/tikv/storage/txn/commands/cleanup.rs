//! Port of TiKV `src/storage/txn/commands/cleanup.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
use crate::ports::tikv::shims::concurrency_manager::MaxTsUpdateSource;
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
use crate::ports::tikv::shims::kvproto::kvrpcpb::Context;
use crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager;
use crate::ports::tikv::surface::codec::is_encoded;
use crate::ports::tikv::surface::views::{MvccView, view_ok};
use crate::ports::tikv::surface::abort::{cleanup_outcome, lock_consistent, rollback_cost, rollback_fits};
use crate::ports::tikv::storage::mvcc::{ReleasedLock, pending_lock};
use crate::ports::tikv::storage::txn::commands::ContextFacts;

command! {
    /// Rollback mutations on a single key.
    ///
    /// This should be following a [`Prewrite`](Command::Prewrite) on the given key.
    Cleanup:
        cmd_ty => (),
        display => { "kv::command::cleanup {} @ {} | {:?}", (key, start_ts, ctx), }
        content => {
            key: Key,
            /// The transaction timestamp.
            start_ts: TimeStamp,
            /// The approximate current ts when cleanup request is invoked, which is used to check the
            /// lock's TTL. 0 means do not check TTL.
            current_ts: TimeStamp,
        }
        in_heap => {
            key,
        }
}

impl CommandExt for Cleanup {
    ctx!();
    tag!(cleanup);
    request_type!(KvCleanup);
    ts!(start_ts);
    write_bytes!(key);
    gen_lock!(key);
}

verus! { // [port, T1c] the cleanup command, with its certificate (`surface/abort.rs`)

/// [T1c] The gate on a cleanup request (`gate.md`): an encoded key, a TSO start timestamp, the snapshot's state well
/// formed; the two store facts the action relies on (the composition's obligations, which the driver discharges
/// through the Couple: `lemma_lock_consistent_of`, `lemma_slot_free_of`); the batch's byte counter has room.
pub open spec fn cleanup_gate(key: Key, start_ts: TimeStamp, v: MvccView) -> bool {
    &&& view_ok(v) && is_encoded(key.0@) && start_ts.0 > 0
    &&& lock_consistent(v, key.0@) // [T3b-5 step 3c (C)] no overlap premise: the command protects its rollback (the flag over another transaction's record)
    &&& rollback_cost(key.0@) <= usize::MAX
    &&& crate::ports::tikv::surface::views::classic_lock(v, key.0@) // [T3b-2] the premise until T3b-4
}

/// [port, T1c, T9-call] `cm.update_max_ts(ts, MaxTsUpdateSource::new(|| format!("cleanup-{}", ts)).require_request_origin_check(ctx.get_request_origin()))?`:
/// the concurrency manager's `max_ts` is bumped (never read for a decision under the gate, `roadmap.md` §2); the
/// closure builds the diagnostic source label. Forwarded: the verifier has no `format!`.
#[verifier::external_body]
fn update_max_ts_cleanup(cm: &ConcurrencyManager, ts: TimeStamp, ctx: &Context) -> Result<()> {
    cm.update_max_ts(
        ts,
        MaxTsUpdateSource::new(|| format!("cleanup-{}", ts))
            .require_request_origin_check(ctx.get_request_origin()),
    )?;
    Ok(())
}

impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for Cleanup {
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool { cleanup_gate(self.key, self.start_ts, snapshot.mvcc_view()) }

    /// The certificate (`coupling.md` §3, Cleanup): the batch is the action's outcome on the key, from an empty buffer
    /// of the transaction, the rollback protected; the reply is `Res`.
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        r is Ok ==> {
            let wr = r.unwrap();
            &&& exists|old: MvccTxn, new: MvccTxn, rel: Option<ReleasedLock>|
                #[trigger] cleanup_outcome(snapshot.mvcc_view(), self.key.0@, self.start_ts, true, old, new, rel)
                && old.modifies@.len() == 0 && old.start_ts == self.start_ts && wr.to_be_write.modifies@ == new.modifies@
            &&& wr.pr == ProcessResult::Res
            &&& wr.new_acquired_locks@.len() == 0 // [T2-3d] no pessimistic lock acquired (the scheduler's finish reads it)
        }
    }

    fn process_write(self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>) {
        let ghost v = snapshot.mvcc_view();
        let ghost kb = self.key.0@;
        // It is not allowed for commit to overwrite a protected rollback. So we update
        // max_ts to prevent this case from happening.
        update_max_ts_cleanup(&context.concurrency_manager, self.start_ts, &self.ctx)?;

        let mut txn = MvccTxn::new(self.start_ts, context.concurrency_manager);
        let mut reader = ReaderWithStats::new(
            SnapshotReader::new_with_ctx(self.start_ts, snapshot, &self.ctx),
            context.statistics,
        );

        let mut released_locks = ReleasedLocks::new();
        let ghost txn0 = txn;
        // The rollback must be protected, see more on
        // [issue #7364](https://github.com/tikv/tikv/issues/7364)
        // [port, T1c, T3] the call hoisted into a `let` for the proof's bookkeeping, the reader reached as a field
        // (`&mut reader.reader`: the `DerefMut` coercion made explicit, T9-call)
        let rel = cleanup(
            &mut txn,
            &mut reader.reader,
            self.key,
            self.current_ts,
            true,
        )?;
        released_locks.push(rel);
        let ghost txn1 = txn;

        let new_acquired_locks = txn.take_new_locks();
        let ghost txn2 = txn;
        let mut write_data = WriteData::from_modifies(txn.into_modifies());
        write_data.set_allowed_on_disk_almost_full();
        // [port, T1c, T3] the result bound to `wr` before `Ok(..)`: the certificate is asserted of it
        let wr = WriteResult {
            ctx: self.ctx,
            to_be_write: write_data,
            rows: 1,
            pr: ProcessResult::Res,
            lock_info: vec![],
            released_locks,
            new_acquired_locks,
            lock_guards: vec![],
            response_policy: ResponsePolicy::OnApplied,
            known_txn_status: vec![],
        };
        proof {
            assert(wr.new_acquired_locks@.len() == 0);
            assert(cleanup_outcome(v, kb, self.start_ts, true, txn0, txn1, rel));
            assert(wr.to_be_write.modifies@ == txn1.modifies@);
            assert(exists|old: MvccTxn, new: MvccTxn, rel2: Option<ReleasedLock>|
                #[trigger] cleanup_outcome(snapshot.mvcc_view(), self.key.0@, self.start_ts, true, old, new, rel2)
                && old.modifies@.len() == 0 && old.start_ts == self.start_ts && wr.to_be_write.modifies@ == new.modifies@);
            assert(<Cleanup as WriteCommand<S, L>>::cert(&self, snapshot, Ok(wr)));
        }
        Ok(wr)
    }
}

} // verus!

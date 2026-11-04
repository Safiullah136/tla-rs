//! Port of TiKV `src/storage/txn/commands/resolve_lock_lite.rs` (pinned: third_party/tikv.lock, v8.5.8).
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
        commit,
    },
};
// [port, T1c] the specifications the contract names
use vstd::prelude::*;
use crate::ports::tikv::surface::views::MvccView;
use crate::ports::tikv::surface::couple::{untouched, lemma_untouched_pending, commit_chain, commit_outcome, commit_keys_cost, commit_fits,
    lemma_cost_step, lemma_cost_prefix, lemma_commit_keeps_untouched};
use crate::ports::tikv::surface::abort::{cleanup_outcome, cleanup_outcome_at, rollback_fits, rollback_keys_cost, rollback_chain,
    lemma_rb_cost_step, lemma_rb_cost_prefix, lemma_cleanup_keeps_untouched};
use crate::ports::tikv::storage::txn::commands::commit::commit_gate;
use crate::ports::tikv::storage::txn::commands::rollback::rollback_gate;
use crate::ports::tikv::storage::mvcc::ReleasedLock;
use crate::ports::tikv::storage::mvcc::reader::rwf;
use crate::ports::tikv::storage::txn::commands::ContextFacts;

command! {
    /// Resolve locks on `resolve_keys` according to `start_ts` and `commit_ts`.
    ResolveLockLite:
        cmd_ty => (),
        display => {
            "kv::resolve_lock_lite resolve_keys({:?}) {} {} | {:?}",
            (resolve_keys, start_ts, commit_ts, ctx),
        }
        content => {
            /// The transaction timestamp.
            start_ts: TimeStamp,
            /// The transaction commit timestamp.
            commit_ts: TimeStamp,
            /// The keys to resolve.
            resolve_keys: Vec<Key>,
        }
        in_heap => {
            resolve_keys,
        }
}

impl CommandExt for ResolveLockLite {
    ctx!();
    tag!(resolve_lock_lite);
    request_type!(KvResolveLock);
    ts!(start_ts);
    property!(is_sys_cmd);
    write_bytes!(resolve_keys: multiple);
    gen_lock!(resolve_keys: multiple);
}

verus! { // [port, T1c] the lite resolve, with its certificate: a commit chain or a rollback chain over the keys

/// [T1c] The gate on a lite resolve (`gate.md` G11): with a commit timestamp, the commit's gate over the keys and
/// `start_ts < commit_ts` (the client resolved a committed transaction: the primary's record); without one, the
/// rollback's gate.
pub open spec fn lite_gate(keys: Seq<Key>, start_ts: TimeStamp, commit_ts: TimeStamp, v: MvccView) -> bool {
    if commit_ts.0 != 0 { commit_gate(keys, v) && start_ts.0 < commit_ts.0 } else { crate::ports::tikv::storage::txn::commands::rollback::rollback_gate_resolver(keys, start_ts, v) } // [T3b-4 step 2b-3] the resolver's rollback gate
}

/// [T1c] The status cache's entry a lite resolve reports: the commit it carried, if any.
pub open spec fn lite_known(start_ts: TimeStamp, commit_ts: TimeStamp) -> Seq<(TimeStamp, TimeStamp)> {
    if commit_ts.0 != 0 { seq![(start_ts, commit_ts)] } else { Seq::empty() }
}

impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for ResolveLockLite {
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool {
        lite_gate(self.resolve_keys@, self.start_ts, self.commit_ts, snapshot.mvcc_view())
    }

    /// The certificate (`coupling.md` §3, ResolveLockLite): the batch is the commit chain of the keys (with a commit
    /// timestamp) or their rollback chain (without one); the reply is `Res`, the status cache learns the commit.
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        r is Ok ==> {
            let wr = r.unwrap();
            &&& if self.commit_ts.0 != 0 {
                exists|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                    #[trigger] commit_chain(snapshot.mvcc_view(), self.resolve_keys@, self.start_ts, self.commit_ts, states, outs)
                    && wr.to_be_write.modifies@ == states.last().modifies@
            } else {
                exists|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                    #[trigger] rollback_chain(snapshot.mvcc_view(), self.resolve_keys@, self.start_ts, states, outs)
                    && wr.to_be_write.modifies@ == states.last().modifies@
            }
            &&& wr.pr == ProcessResult::Res
            &&& wr.known_txn_status@ == lite_known(self.start_ts, self.commit_ts)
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

        let rows = self.resolve_keys.len();
        // ti-client guarantees the size of resolve_keys will not too large, so no
        // necessary to control the write_size as ResolveLock.
        let mut released_locks = ReleasedLocks::new();
        // [port, T1c, T3] `for key in self.resolve_keys { .. }` as an index loop with invariants (each key cloned out
        // of the vector), the call hoisted into a `let`, the reader reached as `&mut reader.reader` (T9-call)
        let ghost mut states: Seq<MvccTxn> = seq![txn];
        let ghost mut outs: Seq<Option<ReleasedLock>> = Seq::empty();
        let committing = !self.commit_ts.is_zero();
        let mut idx: usize = 0;
        while idx < self.resolve_keys.len()
            invariant
                idx <= self.resolve_keys@.len(),
                committing == (self.commit_ts.0 != 0),
                lite_gate(self.resolve_keys@, self.start_ts, self.commit_ts, v),
                rwf(reader.reader.reader), reader.reader.reader.snapshot.mvcc_view() == v, reader.reader.start_ts == self.start_ts,
                txn.start_ts == self.start_ts, txn.locks_for_1pc@.len() == 0, txn.new_locks@.len() == 0,
                states.len() == idx + 1, outs.len() == idx,
                states[0].modifies@.len() == 0, states[0].start_ts == self.start_ts,
                states.last() == txn,
                committing ==> forall|j: int| 0 <= j < idx ==>
                    #[trigger] commit_outcome(v, self.resolve_keys@[j].0@, self.start_ts, self.commit_ts, states[j], states[j + 1], outs[j]),
                !committing ==> forall|j: int| 0 <= j < idx ==> #[trigger] cleanup_outcome_at(v, self.resolve_keys@, self.start_ts, states, outs, j),
                forall|j: int| idx <= j < self.resolve_keys@.len() ==> untouched(txn.modifies@, #[trigger] self.resolve_keys@[j].0@),
                committing ==> txn.write_size <= commit_keys_cost(self.resolve_keys@.take(idx as int)),
                !committing ==> txn.write_size <= rollback_keys_cost(self.resolve_keys@.take(idx as int)),
            decreases self.resolve_keys@.len() - idx,
        {
            let key = self.resolve_keys[idx].clone();
            proof {
                lemma_untouched_pending(txn.modifies@, key);
                if committing {
                    lemma_cost_step(self.resolve_keys@, idx as int);
                    lemma_cost_prefix(self.resolve_keys@, idx as int + 1);
                    assert(commit_fits(txn, key.0@));
                } else {
                    lemma_rb_cost_step(self.resolve_keys@, idx as int);
                    lemma_rb_cost_prefix(self.resolve_keys@, idx as int + 1);
                    assert(rollback_fits(txn, key.0@));
                }
            }
            let ghost txn_before = txn;
            let released = if committing {
                commit(&mut txn, &mut reader.reader, key, self.commit_ts)?
            } else {
                cleanup(&mut txn, &mut reader.reader, key, TimeStamp::zero(), false)?
            };
            proof {
                let states0 = states;
                let outs0 = outs;
                states = states.push(txn);
                outs = outs.push(released);
                if committing {
                    assert(commit_outcome(v, self.resolve_keys@[idx as int].0@, self.start_ts, self.commit_ts, txn_before, txn, released));
                    assert forall|j: int| idx + 1 <= j < self.resolve_keys@.len() implies untouched(txn.modifies@, #[trigger] self.resolve_keys@[j].0@) by {
                        if released is Some {
                            if crate::ports::tikv::surface::couple::is_pess_lock(crate::ports::tikv::surface::views::lock_at(v, self.resolve_keys@[idx as int].0@).unwrap()) {
                                // [T4c] a stale pessimistic lock: the unlock alone
                                crate::ports::tikv::surface::couple::lemma_unlock_keeps_untouched(txn_before, txn, self.resolve_keys@[idx as int].0@, self.resolve_keys@[j].0@);
                            } else {
                                lemma_commit_keeps_untouched(txn_before.modifies@, txn.modifies@, self.resolve_keys@[idx as int].0@, self.commit_ts.0 as int, self.resolve_keys@[j].0@);
                            }
                        }
                    }
                } else {
                    assert(cleanup_outcome(v, self.resolve_keys@[idx as int].0@, self.start_ts, false, txn_before, txn, released));
                    assert(cleanup_outcome_at(v, self.resolve_keys@, self.start_ts, states, outs, idx as int));
                    assert forall|j: int| 0 <= j < idx + 1 implies #[trigger] cleanup_outcome_at(v, self.resolve_keys@, self.start_ts, states, outs, j) by {
                        if j < idx {
                            assert(cleanup_outcome_at(v, self.resolve_keys@, self.start_ts, states0, outs0, j));
                            assert(states[j] == states0[j] && states[j + 1] == states0[j + 1] && outs[j] == outs0[j]);
                        }
                    }
                    assert forall|j: int| idx + 1 <= j < self.resolve_keys@.len() implies untouched(txn.modifies@, #[trigger] self.resolve_keys@[j].0@) by {
                        lemma_cleanup_keeps_untouched(v, self.resolve_keys@[idx as int].0@, self.start_ts, false, txn_before, txn, released, self.resolve_keys@[j].0@);
                    }
                }
            }
            released_locks.push(released);
            idx += 1;
        }
        proof { assert(self.resolve_keys@.take(idx as int) =~= self.resolve_keys@); }

        let known_txn_status = if !self.commit_ts.is_zero() {
            vec![(self.start_ts, self.commit_ts)]
        } else {
            vec![]
        };
        let new_acquired_locks = txn.take_new_locks();
        let mut write_data = WriteData::from_modifies(txn.into_modifies());
        write_data.set_allowed_on_disk_almost_full();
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
            known_txn_status,
        };
        proof {
            assert(wr.to_be_write.modifies@ == states.last().modifies@);
            assert(wr.known_txn_status@ == lite_known(self.start_ts, self.commit_ts));
            assert(wr.new_acquired_locks@.len() == 0);
            if committing {
                assert(commit_chain(v, self.resolve_keys@, self.start_ts, self.commit_ts, states, outs));
                assert(exists|s2: Seq<MvccTxn>, o2: Seq<Option<ReleasedLock>>|
                    #[trigger] commit_chain(snapshot.mvcc_view(), self.resolve_keys@, self.start_ts, self.commit_ts, s2, o2)
                    && wr.to_be_write.modifies@ == s2.last().modifies@);
            } else {
                assert(rollback_chain(v, self.resolve_keys@, self.start_ts, states, outs));
                assert(exists|s2: Seq<MvccTxn>, o2: Seq<Option<ReleasedLock>>|
                    #[trigger] rollback_chain(snapshot.mvcc_view(), self.resolve_keys@, self.start_ts, s2, o2)
                    && wr.to_be_write.modifies@ == s2.last().modifies@);
            }
            assert(<ResolveLockLite as WriteCommand<S, L>>::cert(&self, snapshot, Ok(wr)));
        }
        Ok(wr)
    }
}

} // verus!

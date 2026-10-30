//! Port of TiKV `src/storage/txn/commands/commit.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
use vstd::prelude::*;
use crate::ports::tikv::surface::codec::is_encoded;
use crate::ports::tikv::surface::views::view_ok;
use crate::ports::tikv::surface::couple::{commit_chain, commit_outcome, commit_keys_cost, commit_fits, untouched,
    lemma_cost_step, lemma_cost_prefix, lemma_untouched_pending, lemma_commit_keeps_untouched};
use crate::ports::tikv::storage::mvcc::reader::rwf;
use crate::ports::tikv::txn_types::{Key, TimeStamp};

use crate::ports::tikv::storage::{
    ProcessResult, Snapshot, TxnStatus,
    kv::WriteData,
    lock_manager::LockManager,
    mvcc::{MvccTxn, SnapshotReader},
    txn::{
        Error, ErrorInner, Result,
        commands::{
            Command, CommandExt, ContextFacts, ReaderWithStats, ReleasedLocks, ResponsePolicy, TypedCommand,
            WriteCommand, WriteContext, WriteResult,
        },
        commit,
    },
};

command! {
    /// Commit the transaction that started at `lock_ts`.
    ///
    /// This should be following a [`Prewrite`](Command::Prewrite).
    Commit:
        cmd_ty => TxnStatus,
        display => { "kv::command::commit {:?} {} -> {} | {:?}", (keys, lock_ts, commit_ts, ctx), }
        content => {
            /// The keys affected.
            keys: Vec<Key>,
            /// The lock timestamp.
            lock_ts: crate::ports::tikv::txn_types::TimeStamp,
            /// The commit timestamp.
            commit_ts: crate::ports::tikv::txn_types::TimeStamp,
        }
        in_heap => {
            keys,
        }
}

impl CommandExt for Commit {
    ctx!();
    tag!(commit);
    request_type!(KvCommit);
    ts!(commit_ts);
    write_bytes!(keys: multiple);
    gen_lock!(keys: multiple);
}

verus! { // [port, T-slice] the commit command, with its certificate (`surface/couple.rs`)

/// [T-slice] The gate on a commit request (`gate.md`): encoded, distinct keys; the batch's byte counter has room
/// for them; the snapshot's state is well formed.
pub open spec fn commit_gate(keys: Seq<Key>, v: crate::ports::tikv::surface::views::MvccView) -> bool {
    &&& view_ok(v)
    &&& forall|j: int| 0 <= j < keys.len() ==> is_encoded(#[trigger] keys[j].0@)
    &&& forall|j: int, j2: int| 0 <= j < j2 < keys.len() ==> #[trigger] keys[j].0@ != #[trigger] keys[j2].0@
    &&& commit_keys_cost(keys) <= usize::MAX
}

impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for Commit {
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool { commit_gate(self.keys@, snapshot.mvcc_view()) }

    /// The certificate (`coupling.md` §3, Commit): `commit_ts > lock_ts`; the batch is the chain of the keys'
    /// outcomes (each key's record and unlock, or the duplicate's nothing); the reply is the committed status, and
    /// the status cache learns `(lock_ts, commit_ts)`.
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        r is Ok ==> {
            let wr = r.unwrap();
            &&& self.lock_ts.0 < self.commit_ts.0
            &&& exists|states: Seq<MvccTxn>, outs: Seq<Option<crate::ports::tikv::storage::mvcc::ReleasedLock>>|
                #[trigger] commit_chain(snapshot.mvcc_view(), self.keys@, self.lock_ts, self.commit_ts, states, outs)
                && wr.to_be_write.modifies@ == states.last().modifies@
            &&& wr.pr == (ProcessResult::TxnStatus { txn_status: TxnStatus::Committed { commit_ts: self.commit_ts } })
            &&& wr.known_txn_status@ == seq![(self.lock_ts, self.commit_ts)]
            &&& wr.new_acquired_locks@.len() == 0 // [T2-3c] a commit acquires no pessimistic lock (the scheduler's finish reads it)
        }
    }

    fn process_write(self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>) {
        let ghost v = snapshot.mvcc_view();
        if self.commit_ts <= self.lock_ts {
            return Err(Error::from(ErrorInner::InvalidTxnTso {
                start_ts: self.lock_ts,
                commit_ts: self.commit_ts,
            }));
        }
        let mut txn = MvccTxn::new(self.lock_ts, context.concurrency_manager);
        let mut reader = ReaderWithStats::new(
            SnapshotReader::new_with_ctx(self.lock_ts, snapshot, &self.ctx),
            context.statistics,
        );

        let rows = self.keys.len();
        // Pessimistic txn needs key_hashes to wake up waiters
        let mut released_locks = ReleasedLocks::new();
        // [port, T-slice, T3] `for k in self.keys { released_locks.push(commit(..)?); }` as an index loop over the
        // keys (the verifier's loops carry invariants; each key is cloned out of the vector), the call hoisted
        // into a `let` for the proof's bookkeeping, and the reader reached as a field (`&mut reader.reader`: the
        // `DerefMut` coercion made explicit, T9-call)
        let ghost mut states: Seq<MvccTxn> = seq![txn];
        let ghost mut outs: Seq<Option<crate::ports::tikv::storage::mvcc::ReleasedLock>> = Seq::empty();
        let mut idx: usize = 0;
        while idx < self.keys.len()
            invariant
                idx <= self.keys@.len(),
                commit_gate(self.keys@, v),
                rwf(reader.reader.reader), reader.reader.reader.snapshot.mvcc_view() == v, reader.reader.start_ts == self.lock_ts,
                txn.start_ts == self.lock_ts, txn.locks_for_1pc@.len() == 0, txn.new_locks@.len() == 0,
                states.len() == idx + 1, outs.len() == idx,
                states[0].modifies@.len() == 0, states[0].start_ts == self.lock_ts,
                states.last() == txn,
                forall|j: int| 0 <= j < idx ==>
                    #[trigger] commit_outcome(v, self.keys@[j].0@, self.lock_ts, self.commit_ts, states[j], states[j + 1], outs[j]),
                forall|j: int| idx <= j < self.keys@.len() ==> untouched(txn.modifies@, #[trigger] self.keys@[j].0@),
                txn.write_size <= commit_keys_cost(self.keys@.take(idx as int)),
                self.lock_ts.0 < self.commit_ts.0,
            decreases self.keys@.len() - idx,
        {
            let k = self.keys[idx].clone();
            proof {
                lemma_untouched_pending(txn.modifies@, k);
                lemma_cost_step(self.keys@, idx as int);
                lemma_cost_prefix(self.keys@, idx as int + 1);
                assert(commit_fits(txn, k.0@));
            }
            let ghost txn_before = txn;
            let released = commit(&mut txn, &mut reader.reader, k, self.commit_ts)?;
            proof {
                states = states.push(txn);
                outs = outs.push(released);
                assert(commit_outcome(v, self.keys@[idx as int].0@, self.lock_ts, self.commit_ts, txn_before, txn, released));
                assert forall|j: int| idx + 1 <= j < self.keys@.len() implies untouched(txn.modifies@, #[trigger] self.keys@[j].0@) by {
                    if released is Some {
                        if crate::ports::tikv::surface::couple::is_pess_lock(crate::ports::tikv::surface::views::lock_at(v, self.keys@[idx as int].0@).unwrap()) {
                            // [T4c] a stale pessimistic lock: the unlock alone
                            crate::ports::tikv::surface::couple::lemma_unlock_keeps_untouched(txn_before, txn, self.keys@[idx as int].0@, self.keys@[j].0@);
                        } else {
                            lemma_commit_keeps_untouched(txn_before.modifies@, txn.modifies@, self.keys@[idx as int].0@, self.commit_ts.0 as int, self.keys@[j].0@);
                        }
                    }
                }
            }
            released_locks.push(released);
            idx += 1;
        }
        proof { assert(self.keys@.take(idx as int) =~= self.keys@); }

        let pr = ProcessResult::TxnStatus {
            txn_status: TxnStatus::committed(self.commit_ts),
        };
        let new_acquired_locks = txn.take_new_locks();
        let mut write_data = WriteData::from_modifies(txn.into_modifies());
        write_data.set_allowed_on_disk_almost_full();
        proof { assert(commit_chain(v, self.keys@, self.lock_ts, self.commit_ts, states, outs)); }
        // [port, T-slice, T3] the result bound to `wr` before `Ok(..)`: the certificate is asserted of it
        let wr = WriteResult {
            ctx: self.ctx,
            to_be_write: write_data,
            rows,
            pr,
            lock_info: vec![],
            released_locks,
            new_acquired_locks,
            lock_guards: vec![],
            response_policy: ResponsePolicy::OnApplied,
            known_txn_status: vec![(self.lock_ts, self.commit_ts)],
        };
        proof {
            // the chain is the witness; the trait's postcondition is the impl's `cert`, named explicitly (the
            // conjuncts first: the solver needs them spelled out)
            assert(wr.known_txn_status@ == seq![(self.lock_ts, self.commit_ts)]);
            assert(wr.new_acquired_locks@.len() == 0);
            assert(wr.pr == (ProcessResult::TxnStatus { txn_status: TxnStatus::Committed { commit_ts: self.commit_ts } }));
            assert(wr.to_be_write.modifies@ == states.last().modifies@);
            assert(self.lock_ts.0 < self.commit_ts.0);
            assert(exists|s2: Seq<MvccTxn>, o2: Seq<Option<crate::ports::tikv::storage::mvcc::ReleasedLock>>|
                #[trigger] commit_chain(snapshot.mvcc_view(), self.keys@, self.lock_ts, self.commit_ts, s2, o2)
                && wr.to_be_write.modifies@ == s2.last().modifies@);
            assert(<Commit as WriteCommand<S, L>>::cert(&self, snapshot, Ok(wr)));
        }
        Ok(wr)
    }
}

} // verus!

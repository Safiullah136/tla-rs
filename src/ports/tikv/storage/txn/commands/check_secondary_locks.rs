//! Port of TiKV `src/storage/txn/commands/check_secondary_locks.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
use crate::ports::tikv::shims::concurrency_manager::MaxTsUpdateSource;
use crate::ports::tikv::shims::protobuf::Message;
use crate::ports::tikv::shims::resource_metering::record_network_out_bytes;
use crate::ports::tikv::shims::tikv_util::Either;
use crate::ports::tikv::txn_types::{Key, Lock, Write, WriteType, LockType, protected_write};
use vstd::prelude::*; // [port, T3b-3]
use crate::ports::tikv::surface::codec::{axiom_with_ts, axiom_write_bytes_len, write_bytes_len, WRITE_BYTES_OVERHEAD};
use crate::ports::tikv::surface::abort::{rollback_record_cost, collapse_cost};
use crate::ports::tikv::surface::codec::short_len; // [T3b-5 step 3c-i]
use crate::ports::tikv::surface::views::{MvccView, view_ok, lock_at, has_version, write_at, write_matches};
use crate::ports::tikv::surface::codec::{is_encoded, with_ts, write_of};
use crate::ports::tikv::surface::couple::{installs, rolls_back, plain_rollback, untouched, lemma_untouched_pending};
use crate::ports::tikv::surface::abort::{rb_put_ok, overlapped_ok, lemma_overlapped_below, rollback_record, no_record, fence_outcome, fence_batch, is_put_rollback, is_del_version, missing_lock_cost,
    lemma_single_rollback, lemma_no_record_not_rolled_back, lemma_fence_keeps_untouched,
    marks, mark_ok, fence_mark, fence_rec_idx, is_put_lock, mark_cost, mark_cost_opt, mark_due, lemma_mark_cost_nonneg}; // [T3b-5 step 3c-ii]
use crate::ports::tikv::storage::mvcc::reader::rwf;
use crate::ports::tikv::storage::mvcc::appended_del;
use crate::ports::tikv::storage::kv::cf_size;
use crate::ports::tikv::shims::engine_traits::{CF_WRITE, CF_LOCK};
use crate::ports::tikv::storage::txn::commands::ContextFacts;

use crate::ports::tikv::storage::{
    ProcessResult, Snapshot,
    kv::WriteData,
    lock_manager::LockManager,
    mvcc::{MvccTxn, OverlappedWrite, ReleasedLock, SnapshotReader, TimeStamp, TxnCommitRecord},
    txn::{
        Result,
        actions::check_txn_status::{collapse_prev_rollback, make_rollback},
        commands::{
            Command, CommandExt, ReaderWithStats, ReleasedLocks, ResponsePolicy, TypedCommand,
            WriteCommand, WriteContext, WriteResult,
        },
    },
    types::SecondaryLocksStatus,
};

command! {
    /// Check secondary locks of an async commit transaction.
    ///
    /// If all prewritten locks exist, the lock information is returned.
    /// Otherwise, it returns the commit timestamp of the transaction.
    ///
    /// If the lock does not exist or is a pessimistic lock, to prevent the
    /// status being changed, a rollback may be written.
    CheckSecondaryLocks:
        cmd_ty => SecondaryLocksStatus,
        display => { "kv::command::CheckSecondaryLocks {:?} keys@{} | {:?}", (keys, start_ts, ctx), }
        content => {
            /// The keys of secondary locks.
            keys: Vec<Key>,
            /// The start timestamp of the transaction.
            start_ts: crate::ports::tikv::txn_types::TimeStamp,
        }
        in_heap => {
            keys,
        }
}

impl CommandExt for CheckSecondaryLocks {
    ctx!();
    tag!(check_secondary_locks);
    request_type!(KvCheckSecondaryLocks);
    ts!(start_ts);
    write_bytes!(keys: multiple);
    gen_lock!(keys: multiple);
}

verus! { // [port, T3b-3] the check-secondary-locks command, with its certificate (`surface/abort.rs`: the fence)
broadcast use axiom_with_ts, axiom_write_bytes_len;

/// [port, T3b-3] `SecondaryLockStatus` in the verifier's view (`PartialEq`'s `==` is structural: `Lock`'s own)
#[derive(Debug, PartialEq)]
pub enum SecondaryLockStatus {
    Locked(Lock),
    Committed(TimeStamp),
    RolledBack,
}

/// [T3b-3] The per-key cost: a protected rollback record and a collapse (`missing_lock_cost`).
pub open spec fn csl_keys_cost(keys: Seq<Key>) -> int
    decreases keys.len(),
{
    if keys.len() == 0 { 0 } else { csl_keys_cost(keys.drop_last()) + missing_lock_cost(keys.last().0@) }
}

pub proof fn lemma_csl_cost_step(keys: Seq<Key>, i: int)
    requires 0 <= i < keys.len(),
    ensures csl_keys_cost(keys.take(i + 1)) == csl_keys_cost(keys.take(i)) + missing_lock_cost(keys[i].0@),
{
    assert(keys.take(i + 1).drop_last() =~= keys.take(i));
    assert(keys.take(i + 1).last() == keys[i]);
}

/// [T3b-5 step 3c-ii] The marks' cost over the keys at the snapshot: a locked key's lock rewritten with one more mark.
pub open spec fn csl_marks_cost(keys: Seq<Key>, v: MvccView) -> int
    decreases keys.len(),
{
    if keys.len() == 0 { 0 } else { csl_marks_cost(keys.drop_last(), v) + mark_cost_opt(keys.last().0@, lock_at(v, keys.last().0@)) }
}

pub proof fn lemma_csl_marks_step(keys: Seq<Key>, v: MvccView, i: int)
    requires 0 <= i < keys.len(),
    ensures csl_marks_cost(keys.take(i + 1), v) == csl_marks_cost(keys.take(i), v) + mark_cost_opt(keys[i].0@, lock_at(v, keys[i].0@)),
{
    assert(keys.take(i + 1).drop_last() =~= keys.take(i));
    assert(keys.take(i + 1).last() == keys[i]);
}

pub proof fn lemma_csl_marks_prefix(keys: Seq<Key>, v: MvccView, i: int)
    requires 0 <= i <= keys.len(),
    ensures csl_marks_cost(keys.take(i), v) <= csl_marks_cost(keys, v),
    decreases keys.len() - i,
{
    if i < keys.len() {
        lemma_csl_marks_step(keys, v, i);
        lemma_csl_marks_prefix(keys, v, i + 1);
        lemma_mark_cost_nonneg(keys[i].0@, lock_at(v, keys[i].0@));
    } else {
        assert(keys.take(i) =~= keys);
    }
}

pub proof fn lemma_csl_cost_prefix(keys: Seq<Key>, i: int)
    requires 0 <= i <= keys.len(),
    ensures csl_keys_cost(keys.take(i)) <= csl_keys_cost(keys),
    decreases keys.len() - i,
{
    if i < keys.len() {
        lemma_csl_cost_step(keys, i);
        lemma_csl_cost_prefix(keys, i + 1);
        assert(missing_lock_cost(keys[i].0@) >= 0) by { assert(cf_size(CF_WRITE) >= 0); }
    } else {
        assert(keys.take(i) =~= keys);
    }
}

/// [T3b-3] The gate on a check-secondary-locks request (`gate.md` G13): encoded, distinct keys; a TSO start timestamp;
/// the snapshot's state well formed; the batch's byte counter has room for every key's fence and [T3b-5 step 3c-ii] for
/// the marks of the keys' async locks (a mismatching async lock is marked by the fence: no classic premise).
pub open spec fn csl_gate(keys: Seq<Key>, start_ts: TimeStamp, v: MvccView) -> bool {
    &&& view_ok(v) && start_ts.0 > 0
    &&& forall|j: int| 0 <= j < keys.len() ==> is_encoded(#[trigger] keys[j].0@)
    &&& forall|j: int, j2: int| 0 <= j < j2 < keys.len() ==> #[trigger] keys[j].0@ != #[trigger] keys[j2].0@
    &&& csl_keys_cost(keys) <= usize::MAX
    &&& csl_keys_cost(keys) + csl_marks_cost(keys, v) <= usize::MAX // [T3b-5 step 3c-ii] room for the marks of the keys' async locks
    // [T4c] the store's facts through the Couple (and `store_facts`): the transaction's pessimistic lock on a key
    // carries no record of the transaction there
    &&& forall|j: int| 0 <= j < keys.len() ==> csl_pess_clean(v, #[trigger] keys[j].0@, start_ts)
}

/// [T4c] The transaction's own pessimistic lock on `kb`, if that is the lock there, comes with no record of the
/// transaction on the key (no commit record: `store_facts`; no rollback: the Couple).
pub open spec fn csl_pess_clean(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp) -> bool {
    lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts && lock_at(v, kb).unwrap().lock_type == LockType::Pessimistic
        ==> no_record(v, kb, start_ts.0 as int)
}

/// [T4c] What `check_status_from_lock` does with the transaction's own pessimistic lock: unlocks it and reports the
/// rollback due (no record of the transaction on the key), with the slot the rollback goes to.
pub open spec fn csl_pess_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn,
    r: (SecondaryLockStatus, bool, Option<OverlappedWrite>, Option<ReleasedLock>)) -> bool
{
    let t = start_ts.0 as int;
    &&& r.0 is RolledBack && r.1
    &&& r.3 is Some && crate::ports::tikv::surface::abort::pess_unlock(kb, start_ts, old, new, r.3.unwrap())
    &&& no_record(v, kb, t)
    &&& (r.2 is None ==> !has_version(v, kb, t)) && (r.2 is Some ==> overlapped_ok(v, kb, t, r.2.unwrap()))
}

/// [T3b-3] What one key reports (`coupling.md` §4.17): the transaction's own lock → `Locked` (nothing written); no lock
/// of it and its record → `Committed` / `RolledBack` (nothing written); no lock and no record → `RolledBack` with the
/// fence written (`fence_outcome`).
pub open spec fn csl_key_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, st: SecondaryLockStatus) -> bool {
    let t = start_ts.0 as int;
    let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
    match st {
        SecondaryLockStatus::Locked(lock) => own && lock_at(v, kb) == Some(lock) && new == old,
        SecondaryLockStatus::Committed(cts) => !own && installs(v, kb, t, cts.0 as int) && new == old,
        SecondaryLockStatus::RolledBack => (!own && ((rolls_back(v, kb, t) && new == old) || fence_outcome(v, kb, start_ts, old, new)))
            // [T4c] the transaction's own pessimistic lock: unlocked, then the fence
            || (own && lock_at(v, kb).unwrap().lock_type == LockType::Pessimistic
                && exists|mid: MvccTxn| #[trigger] appended_del(old, mid, CF_LOCK, kb) && fence_outcome(v, kb, start_ts, mid, new)),
    }
}

/// [T3b-3] The chain over the keys, in order, until the first determined status: `done` keys processed, the buffer
/// states between them (from an empty buffer of the transaction), each key's status; every key before the last one
/// processed reported `Locked`; the loop stopped early only on a determined status.
pub open spec fn csl_chain(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, sts: Seq<SecondaryLockStatus>, done: int) -> bool {
    &&& 0 <= done <= keys.len() && states.len() == done + 1 && sts.len() == done
    &&& states[0].modifies@.len() == 0 && states[0].start_ts == start_ts
    &&& forall|j: int| 0 <= j < done ==> csl_key_outcome(v, keys[j].0@, start_ts, states[j], states[j + 1], #[trigger] sts[j])
    &&& forall|j: int| 0 <= j < done - 1 ==> (#[trigger] sts[j]) is Locked
    &&& done < keys.len() ==> done >= 1 && !(sts[done - 1] is Locked)
}

/// [T3b-3] The reply: `Locked` when every key processed reported its lock, else the last key's determined status.
pub open spec fn csl_status_ok(st: SecondaryLocksStatus, sts: Seq<SecondaryLockStatus>, done: int) -> bool {
    if done == 0 || sts[done - 1] is Locked { st is Locked }
    else { match sts[done - 1] {
        SecondaryLockStatus::Committed(cts) => st == SecondaryLocksStatus::Committed(cts),
        SecondaryLockStatus::RolledBack => st is RolledBack,
        _ => false,
    } }
}

/// [T3b-3] The status cache's entry: the commit the reply carries, if any.
pub open spec fn csl_known(st: SecondaryLocksStatus, start_ts: TimeStamp) -> Seq<(TimeStamp, TimeStamp)> {
    match st { SecondaryLocksStatus::Committed(cts) => seq![(start_ts, cts)], _ => Seq::empty() }
}

/// [port, T3b-3, T9-call] `context.concurrency_manager.update_max_ts(self.start_ts, MaxTsUpdateSource::new(|| format!(..)).require_request_origin_check(..))?`
/// (as the cleanup's): the closure builds the diagnostic label; forwarded.
#[verifier::external_body]
fn update_max_ts_csl(cm: &crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager, ts: TimeStamp, ctx: &crate::ports::tikv::shims::kvproto::kvrpcpb::Context) -> Result<()> {
    cm.update_max_ts(
        ts,
        MaxTsUpdateSource::new(|| format!("check_secondary_locks-{}", ts))
            .require_request_origin_check(ctx.get_request_origin()),
    )?;
    Ok(())
}

/// [port, T3b-3, T9-call] `result_size += lock_info.compute_size() as u64` and `record_network_out_bytes(result_size)`:
/// the reply's byte metering (a metric; the shim's `compute_size` is 0), kept out of the verifier's arithmetic.
#[verifier::external_body]
fn meter_lock_info(result_size: &mut u64, lock_info: &crate::ports::tikv::shims::kvproto::kvrpcpb::LockInfo) {
    *result_size += lock_info.compute_size() as u64;
}
#[verifier::external_body]
fn meter_network_out(result_size: u64) { record_network_out_bytes(result_size); }

/// [T3b-3] What `check_determined_txn_status` reports of `kb` (no lock of the transaction on it): its record's
/// status, or `RolledBack` with the rollback to be written when there is none (the overlapped write is none: the
/// slot is free).
pub open spec fn determined_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, r: (SecondaryLockStatus, bool, Option<OverlappedWrite>)) -> bool {
    let t = start_ts.0 as int;
    // [T3b-5 step 3c-i] the rollback to be written goes at a free slot, or over the overlapped write (the reader's)
    &&& (r.1 ==> (r.2 is None ==> !has_version(v, kb, t)) && (r.2 is Some ==> overlapped_ok(v, kb, t, r.2.unwrap())))
    &&& (!r.1 ==> r.2 is None)
    &&& match r.0 {
        SecondaryLockStatus::Committed(cts) => !r.1 && installs(v, kb, t, cts.0 as int),
        SecondaryLockStatus::RolledBack => (!r.1 && rolls_back(v, kb, t)) || (r.1 && no_record(v, kb, t)),
        SecondaryLockStatus::Locked(_) => false,
    }
}

// The returned `bool` indicates whether the rollback record should be written,
// it should be true if and only if the txn commit record is not found, thus
// a rollback record would be written later.
// [port, T3b-3, T3] the reader reached as a field (`&mut reader.reader`: the `DerefMut` coercion made explicit, T9-call)
fn check_determined_txn_status<S: Snapshot>(
    reader: &mut ReaderWithStats<'_, S>,
    key: &Key,
) -> (r: Result<(SecondaryLockStatus, bool, Option<OverlappedWrite>)>)
    requires
        rwf(old(reader).reader.reader), view_ok(old(reader).reader.reader.snapshot.mvcc_view()), is_encoded(key.0@), // [T4c] the widened view
    ensures
        rwf(reader.reader.reader), reader.reader.reader.snapshot == old(reader).reader.reader.snapshot, reader.reader.start_ts == old(reader).reader.start_ts,
        r is Ok ==> determined_outcome(old(reader).reader.reader.snapshot.mvcc_view(), key.0@, old(reader).reader.start_ts, r.unwrap()),
{
    let ghost v = reader.reader.reader.snapshot.mvcc_view();
    let ghost kb = key.0@;
    let ghost start_ts = reader.reader.start_ts;
    let ghost t = start_ts.0 as int;
    match reader.reader.get_txn_commit_record(key)? {
        TxnCommitRecord::SingleRecord { commit_ts, write } => {
            let status = if write.write_type != WriteType::Rollback {
                proof { assert(installs(v, kb, t, commit_ts.0 as int)); }
                SecondaryLockStatus::Committed(commit_ts)
            } else {
                proof { lemma_single_rollback(v, kb, start_ts, commit_ts, write); }
                SecondaryLockStatus::RolledBack
            };
            // We needn't write a rollback once there is a write record for it:
            // If it's a committed record, it cannot be changed.
            // If it's a rollback record, it either comes from another
            // check_secondary_lock (thus protected) or the client stops commit
            // actively. So we don't need to make it protected again.
            Ok((status, false, None))
        }
        TxnCommitRecord::OverlappedRollback { .. } => {
            Ok((SecondaryLockStatus::RolledBack, false, None))
        }
        TxnCommitRecord::None { overlapped_write } => {
            proof {
                assert(no_record(v, kb, t));
                // [T3b-5 step 3c-i] the slot free, or the overlapped write as the reader reports it
                if overlapped_write is Some { assert(overlapped_ok(v, kb, t, overlapped_write.unwrap())); } else { assert(!has_version(v, kb, t)); }
            }
            Ok((SecondaryLockStatus::RolledBack, true, overlapped_write))
        }
    }
}

// [port, T3b-3, T3] the reader reached as a field (`&mut reader.reader`, T9-call); [T4c] the pessimistic branches live
// under the widened view (the transaction's own pessimistic lock: unlocked, its rollback due), a prewrite lock reported
fn check_status_from_lock<S: Snapshot>(
    txn: &mut MvccTxn,
    reader: &mut ReaderWithStats<'_, S>,
    lock: Lock,
    key: &Key,
    region_id: u64,
) -> (r: Result<(
    SecondaryLockStatus,
    bool,
    Option<OverlappedWrite>,
    Option<ReleasedLock>,
)>)
    requires
        rwf(old(reader).reader.reader), view_ok(old(reader).reader.reader.snapshot.mvcc_view()), is_encoded(key.0@),
        // [T4c] the transaction's own lock, as read; the store's facts; room for the unlock
        lock_at(old(reader).reader.reader.snapshot.mvcc_view(), key.0@) == Some(lock), lock.ts == old(reader).reader.start_ts,
        old(txn).start_ts == old(reader).reader.start_ts,
        csl_pess_clean(old(reader).reader.reader.snapshot.mvcc_view(), key.0@, old(reader).reader.start_ts),
        old(txn).write_size + cf_size(CF_LOCK) + key.0@.len() <= usize::MAX,
    ensures
        rwf(reader.reader.reader), reader.reader.reader.snapshot == old(reader).reader.reader.snapshot, reader.reader.start_ts == old(reader).reader.start_ts,
        txn.new_locks == old(txn).new_locks, txn.locks_for_1pc == old(txn).locks_for_1pc, txn.start_ts == old(txn).start_ts, // [T4c] the unlock adds no lock
        lock.lock_type != LockType::Pessimistic ==> *txn == *old(txn) && r is Ok
            && r.unwrap() == (SecondaryLockStatus::Locked(lock), false, None::<OverlappedWrite>, None::<ReleasedLock>),
        lock.lock_type == LockType::Pessimistic && r is Ok ==> csl_pess_outcome(old(reader).reader.reader.snapshot.mvcc_view(), key.0@,
            old(reader).reader.start_ts, *old(txn), *txn, r.unwrap()),
{
    let ghost v = reader.reader.reader.snapshot.mvcc_view();
    let ghost kb = key.0@;
    let ghost t = reader.reader.start_ts.0 as int;
    let mut overlapped_write = None;
    if lock.is_pessimistic_lock_with_conflict() {
        assert(lock.lock_type == LockType::Pessimistic); // [port, T3b-3, T3] `assert!(lock.is_pessimistic_lock())` in the specification's terms (the branch is dead under the gate)
        let (status, need_rollback, rollback_overlapped_write) =
            check_determined_txn_status(reader, key)?;
        // If there exists commit or rollback record, the pessimistic lock is stale, in
        // this case the returned need_rollback is false.
        if !need_rollback {
            let released_lock = txn.unlock_key(key.clone(), true, TimeStamp::zero());
            return Ok((
                status,
                need_rollback,
                rollback_overlapped_write,
                released_lock,
            ));
        }
        overlapped_write = rollback_overlapped_write;
    }

    if lock.is_pessimistic_lock() {
        let released_lock = txn.unlock_key(key.clone(), true, TimeStamp::zero());
        // If the `is_pessimistic_lock_with_conflict` is true, the `overlapped_write` is
        // already fetched in the above `check_determined_txn_status` call. So
        // we don't need to fetch it again and the `overlapped_write` could be
        // reused here.
        let overlapped_write_res = if lock.is_pessimistic_lock_with_conflict() {
            overlapped_write
        } else {
            let rec = reader.reader.get_txn_commit_record(key)?; // [port, T4c, T3] bound, for the proof
            let ghost rec0 = rec;
            proof {
                // no record of the transaction on the key (`csl_pess_clean`): the reader reports none
                match rec0 {
                    TxnCommitRecord::SingleRecord { commit_ts, write } => { assert(has_version(v, kb, commit_ts.0 as int)); },
                    TxnCommitRecord::OverlappedRollback { .. } => { assert(rolls_back(v, kb, t)); },
                    _ => {},
                }
            }
            unwrap_none_checked(rec, region_id)
        };
        Ok((
            SecondaryLockStatus::RolledBack,
            true,
            overlapped_write_res,
            released_lock,
        ))
    } else {
        Ok((SecondaryLockStatus::Locked(lock), false, None, None))
    }
}

/// [port, T3b-3, T3-panic] `TxnCommitRecord::unwrap_none(region_id)` on the pessimistic path: the variant's overlapped
/// write; [T4c] the caller shows there is no record (`unwrap_none` panics on one).
#[verifier::external_body]
fn unwrap_none_checked(r: TxnCommitRecord, region_id: u64) -> (o: Option<OverlappedWrite>)
    requires r is None,
    ensures o == r->None_overlapped_write,
{
    r.unwrap_none(region_id)
}

impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for CheckSecondaryLocks {
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool { csl_gate(self.keys@, self.start_ts, snapshot.mvcc_view()) }

    /// The certificate (`coupling.md` §4.17, CheckSecondaryLocks): the batch is the chain over the keys until the first
    /// determined status; the reply is the chain's; the status cache's entry the commit it carries.
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        r is Ok ==> {
            let wr = r.unwrap();
            &&& wr.pr is SecondaryLocksStatus
            &&& exists|states: Seq<MvccTxn>, sts: Seq<SecondaryLockStatus>, done: int|
                #[trigger] csl_chain(snapshot.mvcc_view(), self.keys@, self.start_ts, states, sts, done)
                && wr.to_be_write.modifies@ == states.last().modifies@
                && csl_status_ok(wr.pr->SecondaryLocksStatus_status, sts, done)
            &&& wr.known_txn_status@ == csl_known(wr.pr->SecondaryLocksStatus_status, self.start_ts)
            &&& wr.new_acquired_locks@.len() == 0
        }
    }

    #[verifier::rlimit(40)] // [T3b-5 step 3c-ii] the loop's proof grew (the mark's cost and shape); within the default in module mode, not in the full crate
    fn process_write(self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>) {
        let ghost v = snapshot.mvcc_view();
        // It is not allowed for commit to overwrite a protected rollback. So we update
        // max_ts to prevent this case from happening.
        let region_id = self.ctx.get_region_id();
        update_max_ts_csl(&context.concurrency_manager, self.start_ts, &self.ctx)?;

        let mut txn = MvccTxn::new(self.start_ts, context.concurrency_manager);
        let mut reader = ReaderWithStats::new(
            SnapshotReader::new_with_ctx(self.start_ts, snapshot, &self.ctx),
            context.statistics,
        );
        let mut released_locks = ReleasedLocks::new();
        let mut result = SecondaryLocksStatus::Locked(Vec::new());
        let mut result_size: u64 = 0;
        // [port, T3b-3, T3] `for key in self.keys { .. break .. }` as an index loop with a stop flag (the verifier's
        // loops carry invariants; `break` becomes the flag), each key cloned out of the vector
        let ghost mut states: Seq<MvccTxn> = seq![txn];
        let ghost mut sts: Seq<SecondaryLockStatus> = Seq::empty();
        let mut idx: usize = 0;
        let mut stopped: bool = false;
        while idx < self.keys.len() && !stopped
            invariant
                idx <= self.keys@.len(),
                csl_gate(self.keys@, self.start_ts, v),
                rwf(reader.reader.reader), reader.reader.reader.snapshot.mvcc_view() == v, reader.reader.start_ts == self.start_ts,
                txn.start_ts == self.start_ts, txn.locks_for_1pc@.len() == 0, txn.new_locks@.len() == 0,
                states.len() == idx + 1, sts.len() == idx,
                states[0].modifies@.len() == 0, states[0].start_ts == self.start_ts,
                states.last() == txn,
                forall|j: int| 0 <= j < idx ==> csl_key_outcome(v, self.keys@[j].0@, self.start_ts, states[j], states[j + 1], #[trigger] sts[j]),
                forall|j: int| 0 <= j < idx - 1 ==> (#[trigger] sts[j]) is Locked,
                stopped ==> idx >= 1 && !(sts[idx - 1] is Locked),
                !stopped ==> (idx == 0 || sts[idx - 1] is Locked),
                !stopped ==> result is Locked,
                stopped ==> csl_status_ok(result, sts, idx as int),
                forall|j: int| idx <= j < self.keys@.len() ==> untouched(txn.modifies@, #[trigger] self.keys@[j].0@),
                txn.write_size <= csl_keys_cost(self.keys@.take(idx as int)) + csl_marks_cost(self.keys@.take(idx as int), v), // [T3b-5 step 3c-ii] with the marks written so far
            decreases self.keys@.len() - idx,
        {
            let key = self.keys[idx].clone();
            let ghost kb = key.0@;
            let ghost t = self.start_ts.0 as int;
            proof {
                lemma_untouched_pending(txn.modifies@, key);
                lemma_csl_cost_step(self.keys@, idx as int);
                lemma_csl_cost_prefix(self.keys@, idx as int + 1);
                lemma_csl_marks_step(self.keys@, v, idx as int); // [T3b-5 step 3c-ii]
                lemma_csl_marks_prefix(self.keys@, v, idx as int + 1);
                lemma_mark_cost_nonneg(kb, lock_at(v, kb));
                assert(cf_size(CF_WRITE) >= 0 && cf_size(CF_LOCK) >= 0);
            }
            let ghost txn_before = txn;
            let mut released_lock = None;
            let mut mismatch_lock = None;
            // Checks whether the given secondary lock exists.
            let (status, need_rollback, rollback_overlapped_write) = match reader.reader.load_lock(&key)? {
                // The lock exists, the lock information is returned.
                Some(Either::Left(lock)) if lock.ts == self.start_ts => {
                    proof {
                        assert(v.lock.dom().contains(kb));
                        // [T4c] the store's facts at the key; room for an unlock (the key's share of the marks' budget)
                        assert(csl_pess_clean(v, self.keys@[idx as int].0@, self.start_ts));
                        crate::ports::tikv::surface::codec::lemma_sec_bytes_nonneg(lock_at(v, kb).unwrap().secondaries@);
                        assert(mark_cost_opt(kb, lock_at(v, kb)) >= cf_size(CF_LOCK) + kb.len());
                        assert(txn.write_size + cf_size(CF_LOCK) + kb.len()
                            <= csl_keys_cost(self.keys@.take(idx as int + 1)) + csl_marks_cost(self.keys@.take(idx as int + 1), v));
                    }
                    let (status, need_rollback, rollback_overlapped_write, lock_released) =
                        check_status_from_lock(&mut txn, &mut reader, lock, &key, region_id)?;
                    released_lock = lock_released;
                    (status, need_rollback, rollback_overlapped_write)
                }
                // Async commit transactions don't write shared locks, so if we get SharedLocks,
                // check the write CF for the commit record directly.
                Some(Either::Right(_)) => {
                    proof { assert(false); } // under the gate no shared lock (`view_ok`: `load_lock_result`)
                    check_determined_txn_status(&mut reader, &key)?
                },
                // Searches the write CF for the commit record of the lock and returns the commit
                // timestamp (0 if the lock is not committed).
                l => {
                    // SharedLocks is already handled by the previous match arm, so this is
                    // unreachable.
                    // [port, T3b-3, T3] `l.map(|x| x.left().expect(..))` as a match (a closure's result is opaque to the
                    // verifier; the `Right` arm precedes)
                    mismatch_lock = match l {
                        Some(Either::Left(lock)) => Some(lock),
                        _ => None,
                    };
                    proof { if mismatch_lock is Some { assert(v.lock.dom().contains(kb)); } }
                    check_determined_txn_status(&mut reader, &key)?
                }
            };
            let ghost txn_mid = txn;
            let ghost own_pess = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == self.start_ts
                && lock_at(v, kb).unwrap().lock_type == LockType::Pessimistic; // [T4c]
            proof {
                // [T4c] the buffer after the lock's handling: as before, or the unlock of the transaction's own pessimistic
                // lock with its rollback due
                assert(own_pess ==> appended_del(txn_before, txn_mid, CF_LOCK, kb) && need_rollback && status is RolledBack
                    && no_record(v, kb, t) && mismatch_lock is None
                    && (rollback_overlapped_write is None ==> !has_version(v, kb, t))
                    && (rollback_overlapped_write is Some ==> overlapped_ok(v, kb, t, rollback_overlapped_write.unwrap())));
                assert(!own_pess ==> txn_mid == txn_before);
                // [T3b-5 step 3c-ii] the mismatching lock, if any, is the key's record (another transaction's); none means
                // nothing to mark (no lock, or the transaction's own)
                assert(mismatch_lock is Some ==> lock_at(v, kb) == mismatch_lock && mismatch_lock.unwrap().ts != self.start_ts);
                assert(mismatch_lock is None ==> !marks(v, kb, t));
            }
            // If the lock does not exist or is a pessimistic lock, to prevent the
            // status being changed, a rollback may be written and this rollback
            // needs to be protected.
            if need_rollback {
                proof { assert(no_record(v, kb, t)); lemma_no_record_not_rolled_back(v, kb, t); }
                if let Some(l) = mismatch_lock {
                    proof {
                        // [T3b-5 step 3c-ii] the lock is the key's record (`view_ok`: no shared lock); the gate leaves room for its mark
                        assert(lock_at(v, kb) == Some(l) && v.lock.dom().contains(kb) && crate::ports::tikv::surface::codec::lock_of(v.lock[kb]) == Some(l));
                        assert(l.lock_type != crate::ports::tikv::txn_types::LockType::Shared);
                        assert(mark_cost_opt(kb, lock_at(v, kb)) == cf_size(CF_LOCK) + kb.len() + crate::ports::tikv::surface::codec::mark_lock_bytes(l));
                        assert(txn.write_size + cf_size(CF_LOCK) + kb.len() + crate::ports::tikv::surface::codec::mark_lock_bytes(l)
                            <= csl_keys_cost(self.keys@.take(idx as int + 1)) + csl_marks_cost(self.keys@.take(idx as int + 1), v));
                    }
                    txn.mark_rollback_on_mismatching_lock(&key, l, true);
                }
                let ghost txn_mk = txn; // [port, T3b-5, T3] the buffer after the mark, for the proof
                proof {
                    assert(txn_mk.write_size <= txn_before.write_size + mark_cost_opt(kb, lock_at(v, kb)));
                    assert(txn_mk.start_ts == self.start_ts);
                    assert(txn_mid.start_ts == self.start_ts); // [T4c]
                }
                // We must protect this rollback in case this rollback is collapsed and a stale
                // acquire_pessimistic_lock and prewrite succeed again.
                let ghost ow = rollback_overlapped_write; // [T3b-5 step 3c-i]
                proof {
                    // the overlapped write, if any: another transaction's record at `t`, below `t` (`view_ok`), unflagged
                    if ow is Some { assert(overlapped_ok(v, kb, t, ow.unwrap())); lemma_overlapped_below(v, kb, t, ow.unwrap()); }
                }
                if let Some(write) = make_rollback(self.start_ts, true, rollback_overlapped_write) {
                    let bytes = write.as_ref().to_bytes();
                    proof {
                        // the record's bytes: the overhead and the one-byte marker (`rollback_record`), or [T3b-5 step 3c-i] the
                        // flagged overlapped record's value (at most 255 bytes, `view_ok`)
                        assert(short_len(write.short_value) <= 255);
                        assert(write_bytes_len(write) <= WRITE_BYTES_OVERHEAD + 255);
                        assert(bytes@.len() <= rollback_record_cost());
                        assert(txn.write_size + cf_size(CF_WRITE) + kb.len() + 8 + bytes@.len() <= csl_keys_cost(self.keys@.take(idx as int + 1)) + csl_marks_cost(self.keys@.take(idx as int + 1), v));
                    }
                    txn.put_write(key.clone(), self.start_ts, bytes);
                    let ghost txn_put = txn;
                    proof {
                        assert(txn_put.write_size <= txn_mk.write_size + cf_size(CF_WRITE) + kb.len() + 8 + rollback_record_cost());
                        assert(txn_put.write_size + collapse_cost(kb) <= csl_keys_cost(self.keys@.take(idx as int + 1)) + csl_marks_cost(self.keys@.take(idx as int + 1), v));
                    }
                    collapse_prev_rollback(&mut txn, &mut reader.reader, &key)?;
                    proof {
                        let ms0 = txn_mid.modifies@; // [T4c] after the unlock of the transaction's own pessimistic lock, if any
                        let ms2 = txn.modifies@;
                        let n = ms0.len() as int;
                        assert(CF_WRITE@ != CF_LOCK@);
                        assert(ms2.take(n) =~= ms0);
                        // [T3b-5 step 3c-ii] the mark first, iff written (a lock put at `n`; else the record sits there)
                        let marked = txn_mk != txn_mid;
                        if marked {
                            assert(txn_mk.modifies@ == ms0.push(txn_mk.modifies@.last()));
                            assert(ms2[n] == txn_mk.modifies@.last());
                            assert(is_put_lock(ms2[n], kb));
                            assert(n + 1 < ms2.len());
                            assert(fence_mark(ms0, ms2, kb) == Some(ms2[n]->Put_2@));
                        } else {
                            assert(ms2[n] == txn_put.modifies@.last());
                            assert(!is_put_lock(ms2[n], kb));
                            assert(fence_mark(ms0, ms2, kb) is None);
                        }
                        let jr = fence_rec_idx(ms0, ms2, kb);
                        assert(ms2[jr] == txn_put.modifies@.last());
                        assert(is_put_rollback(txn_put.modifies@.last(), kb, t));
                        assert(mark_ok(v, kb, t, marks(v, kb, t), fence_mark(ms0, ms2, kb))) by {
                            if marks(v, kb, t) {
                                assert(mismatch_lock is Some);
                                assert(mark_due(mismatch_lock.unwrap(), self.start_ts, true));
                                assert(marked);
                            } else {
                                if mismatch_lock is Some { assert(!mark_due(mismatch_lock.unwrap(), self.start_ts, true)); }
                                assert(!marked);
                            }
                        }
                        // [T3b-5 step 3c-i] a rollback record is protected; the put's reading of the view: a rollback record at a
                        // free slot, or the overlapped record flagged with the reader's fence
                        assert(write_of(txn_put.modifies@.last()->Put_2@).unwrap().write_type == WriteType::Rollback ==> protected_write(write_of(txn_put.modifies@.last()->Put_2@).unwrap()));
                        assert(rb_put_ok(v, kb, t, bytes@)) by {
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
                        }
                        assert(rb_put_ok(v, kb, t, txn_put.modifies@.last()->Put_2@));
                        if txn == txn_put {
                            assert(fence_batch(ms0, ms2, kb, t, None::<int>));
                        } else {
                            let c = choose|c: int| #[trigger] appended_del(txn_put, txn, CF_WRITE, with_ts(kb, c)) && rolls_back(v, kb, c) && c <= t
                                && plain_rollback(v, kb, c);
                            assert(is_del_version(ms2[jr + 1], CF_WRITE, kb, c));
                            assert(c != t) by { if c == t { assert(has_version(v, kb, t)); assert(write_at(v, kb, t).unwrap().start_ts.0 as int != t); } }
                            assert(fence_batch(ms0, ms2, kb, t, Some(c)));
                        }
                        assert(fence_outcome(v, kb, self.start_ts, txn_mid, txn));
                    }
                }
            }
            released_locks.push(released_lock);
            proof {
                if own_pess { assert(appended_del(txn_before, txn_mid, CF_LOCK, kb) && fence_outcome(v, kb, self.start_ts, txn_mid, txn)); } // [T4c] the unlock, then the fence
                assert(csl_key_outcome(v, kb, self.start_ts, txn_before, txn, status));
            }
            match status {
                SecondaryLockStatus::Locked(lock) => {
                    let lock_info = lock.into_lock_info(key.to_raw()?);
                    meter_lock_info(&mut result_size, &lock_info);
                    result.push(lock_info);
                }
                SecondaryLockStatus::Committed(commit_ts) => {
                    result = SecondaryLocksStatus::Committed(commit_ts);
                    stopped = true;
                }
                SecondaryLockStatus::RolledBack => {
                    result = SecondaryLocksStatus::RolledBack;
                    stopped = true;
                }
            }
            proof {
                let states0 = states;
                let sts0 = sts;
                states = states.push(txn);
                sts = sts.push(status);
                assert forall|j: int| 0 <= j < idx + 1 implies csl_key_outcome(v, self.keys@[j].0@, self.start_ts, states[j], states[j + 1], #[trigger] sts[j]) by {
                    if j < idx { assert(states[j] == states0[j] && states[j + 1] == states0[j + 1] && sts[j] == sts0[j]); }
                }
                assert forall|j: int| idx + 1 <= j < self.keys@.len() implies untouched(txn.modifies@, #[trigger] self.keys@[j].0@) by {
                    assert(self.keys@[j].0@ != kb);
                    if own_pess { // [T4c] the unlock, then the fence
                        crate::ports::tikv::surface::couple::lemma_unlock_keeps_untouched(txn_before, txn_mid, kb, self.keys@[j].0@);
                        lemma_fence_keeps_untouched(v, kb, self.start_ts, txn_mid, txn, self.keys@[j].0@);
                    } else {
                        lemma_fence_keeps_untouched(v, kb, self.start_ts, txn_before, txn, self.keys@[j].0@);
                    }
                }
            }
            idx += 1;
        }
        let ghost done = idx as int;
        proof {
            if !stopped { assert(self.keys@.take(idx as int) =~= self.keys@); }
            assert(csl_chain(v, self.keys@, self.start_ts, states, sts, done));
            assert(csl_status_ok(result, sts, done));
        }

        meter_network_out(result_size);
        let write_result_known_txn_status =
            if let SecondaryLocksStatus::Committed(commit_ts) = &result {
                vec![(self.start_ts, *commit_ts)]
            } else {
                vec![]
            };
        let mut rows = 0;
        if let SecondaryLocksStatus::RolledBack = &result {
            // One row is mutated only when a secondary lock is rolled back.
            rows = 1;
        }
        let pr = ProcessResult::SecondaryLocksStatus { status: result };
        let new_acquired_locks = txn.take_new_locks();
        let mut write_data = WriteData::from_modifies(txn.into_modifies());
        write_data.set_allowed_on_disk_almost_full();
        // [port, T3b-3, T3] the result bound to `wr` before `Ok(..)`: the certificate is asserted of it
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
            known_txn_status: write_result_known_txn_status,
        };
        proof {
            assert(wr.to_be_write.modifies@ == states.last().modifies@);
            assert(wr.new_acquired_locks@.len() == 0);
            assert(wr.pr is SecondaryLocksStatus);
            assert(wr.pr->SecondaryLocksStatus_status == result);
            assert(csl_status_ok(wr.pr->SecondaryLocksStatus_status, sts, done));
            assert(exists|s2: Seq<MvccTxn>, t2: Seq<SecondaryLockStatus>, d2: int|
                #[trigger] csl_chain(snapshot.mvcc_view(), self.keys@, self.start_ts, s2, t2, d2)
                && wr.to_be_write.modifies@ == s2.last().modifies@
                && csl_status_ok(wr.pr->SecondaryLocksStatus_status, t2, d2));
            assert(wr.known_txn_status@ == csl_known(wr.pr->SecondaryLocksStatus_status, self.start_ts));
            assert(<CheckSecondaryLocks as WriteCommand<S, L>>::cert(&self, snapshot, Ok(wr)));
        }
        Ok(wr)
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

    use super::*;
    use crate::ports::tikv::storage::{
        Engine,
        kv::TestEngineBuilder,
        lock_manager::MockLockManager,
        mvcc::tests::*,
        txn::{
            commands::WriteCommand, scheduler::DEFAULT_EXECUTION_DURATION_LIMIT, tests::*,
            txn_status_cache::TxnStatusCache,
        },
    };

    pub fn must_success<E: Engine>(
        engine: &mut E,
        key: &[u8],
        lock_ts: impl Into<TimeStamp>,
        expect_status: SecondaryLocksStatus,
    ) {
        let ctx = Context::default();
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let lock_ts = lock_ts.into();
        let cm = ConcurrencyManager::new(lock_ts);
        let command = crate::ports::tikv::storage::txn::commands::CheckSecondaryLocks {
            ctx: ctx.clone(),
            keys: vec![Key::from_raw(key)],
            start_ts: lock_ts,
            deadline: Deadline::from_now(DEFAULT_EXECUTION_DURATION_LIMIT),
        };
        let result = command
            .process_write(
                snapshot,
                WriteContext {
                    lock_mgr: &MockLockManager::new(),
                    concurrency_manager: cm,
                    extra_op: Default::default(),
                    statistics: &mut Default::default(),
                    async_apply_prewrite: false,
                    raw_ext: None,
                    txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
                },
            )
            .unwrap();
        if let ProcessResult::SecondaryLocksStatus { status } = result.pr {
            assert_eq!(status, expect_status);
            write(engine, &ctx, result.to_be_write.modifies);
        } else {
            unreachable!();
        }
    }

    #[test]
    fn test_check_async_commit_secondary_locks() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let mut engine_clone = engine.clone();
        let ctx = Context::default();
        let cm = ConcurrencyManager::new(1.into());

        let mut check_secondary = |key, ts| {
            let snapshot = engine_clone.snapshot(Default::default()).unwrap();
            let key = Key::from_raw(key);
            let ts = TimeStamp::new(ts);
            let command = crate::ports::tikv::storage::txn::commands::CheckSecondaryLocks {
                ctx: Default::default(),
                keys: vec![key],
                start_ts: ts,
                deadline: Deadline::from_now(DEFAULT_EXECUTION_DURATION_LIMIT),
            };
            let result = command
                .process_write(
                    snapshot,
                    WriteContext {
                        lock_mgr: &MockLockManager::new(),
                        concurrency_manager: cm.clone(),
                        extra_op: Default::default(),
                        statistics: &mut Default::default(),
                        async_apply_prewrite: false,
                        raw_ext: None,
                        txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
                    },
                )
                .unwrap();
            if !result.to_be_write.modifies.is_empty() {
                engine_clone.write(&ctx, result.to_be_write).unwrap();
            }
            if let ProcessResult::SecondaryLocksStatus { status } = result.pr {
                status
            } else {
                unreachable!();
            }
        };

        must_prewrite_lock(&mut engine, b"k1", b"key", 1);
        must_commit(&mut engine, b"k1", 1, 3);
        must_rollback(&mut engine, b"k1", 5, false);
        must_prewrite_lock(&mut engine, b"k1", b"key", 7);
        must_commit(&mut engine, b"k1", 7, 9);

        // Lock CF has no lock
        //
        // LOCK CF       | WRITE CF
        // --------------+---------------------
        //               | 9: start_ts = 7
        //               | 5: rollback
        //               | 3: start_ts = 1

        assert_eq!(
            check_secondary(b"k1", 7),
            SecondaryLocksStatus::Committed(9.into())
        );
        must_get_commit_ts(&mut engine, b"k1", 7, 9);
        assert_eq!(check_secondary(b"k1", 5), SecondaryLocksStatus::RolledBack);
        must_get_rollback_ts(&mut engine, b"k1", 5);
        assert_eq!(
            check_secondary(b"k1", 1),
            SecondaryLocksStatus::Committed(3.into())
        );
        must_get_commit_ts(&mut engine, b"k1", 1, 3);
        assert_eq!(check_secondary(b"k1", 6), SecondaryLocksStatus::RolledBack);
        must_get_rollback_protected(&mut engine, b"k1", 6, true);

        // ----------------------------

        must_acquire_pessimistic_lock(&mut engine, b"k1", b"key", 11, 11);

        // Lock CF has a pessimistic lock
        //
        // LOCK CF       | WRITE CF
        // ------------------------------------
        // ts = 11 (pes) | 9: start_ts = 7
        //               | 5: rollback
        //               | 3: start_ts = 1

        let status = check_secondary(b"k1", 11);
        assert_eq!(status, SecondaryLocksStatus::RolledBack);
        must_get_rollback_protected(&mut engine, b"k1", 11, true);

        // ----------------------------

        must_prewrite_lock(&mut engine, b"k1", b"key", 13);

        // Lock CF has an optimistic lock
        //
        // LOCK CF       | WRITE CF
        // ------------------------------------
        // ts = 13 (opt) | 11: rollback
        //               |  9: start_ts = 7
        //               |  5: rollback
        //               |  3: start_ts = 1

        match check_secondary(b"k1", 13) {
            SecondaryLocksStatus::Locked(_) => {}
            res => panic!("unexpected lock status: {:?}", res),
        }
        must_locked(&mut engine, b"k1", 13);

        // ----------------------------

        must_commit(&mut engine, b"k1", 13, 15);

        // Lock CF has an optimistic lock
        //
        // LOCK CF       | WRITE CF
        // ------------------------------------
        //               | 15: start_ts = 13
        //               | 11: rollback
        //               |  9: start_ts = 7
        //               |  5: rollback
        //               |  3: start_ts = 1

        match check_secondary(b"k1", 14) {
            SecondaryLocksStatus::RolledBack => {}
            res => panic!("unexpected lock status: {:?}", res),
        }
        must_get_rollback_protected(&mut engine, b"k1", 14, true);

        match check_secondary(b"k1", 15) {
            SecondaryLocksStatus::RolledBack => {}
            res => panic!("unexpected lock status: {:?}", res),
        }
        must_get_overlapped_rollback(&mut engine, b"k1", 15, 13, WriteType::Lock, Some(0));

        // Lock CF has an stale pessimistic lock, the transaction is already committed
        // or rolled back.
        //
        // LOCK CF       | WRITE CF
        // ------------------------------------
        //               | 15: start_ts = 13 with overlapped rollback
        //               | 14: rollback
        //               | 11: rollback
        //               |  9: start_ts = 7
        //               |  5: rollback
        //               |  3: start_ts = 1
        must_acquire_pessimistic_lock_allow_lock_with_conflict(
            &mut engine,
            b"k1",
            b"key",
            7,
            7,
            true,
            false,
            10,
        )
        .assert_locked_with_conflict(None, 15);
        match check_secondary(b"k1", 7) {
            SecondaryLocksStatus::Committed(ts) => {
                assert!(ts.eq(&9.into()));
            }
            res => panic!("unexpected lock status: {:?}", res),
        }
        must_unlocked(&mut engine, b"k1");

        // Lock CF has an pessimistic lock, the transaction status is not found
        // in storage.
        must_acquire_pessimistic_lock_allow_lock_with_conflict(
            &mut engine,
            b"k1",
            b"key",
            8,
            8,
            true,
            false,
            10,
        )
        .assert_locked_with_conflict(None, 15);
        match check_secondary(b"k1", 8) {
            SecondaryLocksStatus::RolledBack => {}
            res => panic!("unexpected lock status: {:?}", res),
        }
        must_unlocked(&mut engine, b"k1");
    }
}

//! Port of TiKV `src/storage/txn/actions/common.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2023 TiKV Project Authors. Licensed under Apache-2.0.

use vstd::prelude::*;
use crate::ports::tikv::surface::codec::is_encoded;
use crate::ports::tikv::surface::views::view_ok; // [T4c] the widened view
use crate::ports::tikv::surface::couple::installs;
use crate::ports::tikv::storage::mvcc::reader::{rwf, commit_record_result};
use crate::ports::tikv::storage::kv::Snapshot;
use crate::ports::tikv::txn_types::{Key, LastChange, OldValue, TimeStamp, Write, WriteType};

use crate::ports::tikv::storage::mvcc::{MvccTxn, Result, SnapshotReader, TxnCommitRecord};

/// Returns the new `LastChange` according to this write record. If it is
/// unknown from the given write, try iterate to the last change and find the
/// answer.
verus! { // [port, T-slice]

/// [port, T-slice] The last-change hint for a new lock (a read optimization, `LAST_CHANGE_TS`): computed from the
/// newest write, through a second reader over the same snapshot. Trusted at the signature: the hint is never
/// written under the gate (`gate.md` H1), and the function leaves the reader's shape alone.
#[verifier::external_body]
pub fn next_last_change_info<S: Snapshot>(
    key: &Key,
    write: &Write,
    start_ts: TimeStamp,
    original_reader: &mut SnapshotReader<S>,
    commit_ts: TimeStamp,
) -> (r: Result<LastChange>)
    ensures
        rwf(old(original_reader).reader) ==> rwf(original_reader.reader),
        original_reader.reader.snapshot == old(original_reader).reader.snapshot,
        original_reader.start_ts == old(original_reader).start_ts,
        r is Err ==> crate::ports::tikv::storage::mvcc::ordinary_err(r->Err_0), // [T4c-H3f, F-WR] the reads' errors (`Kv`, `Codec`)
{
    match write.write_type {
        WriteType::Put | WriteType::Delete => Ok(LastChange::make_exist(commit_ts, 1)),
        WriteType::Lock | WriteType::Rollback => {
            match &write.last_change {
                LastChange::Exist {
                    last_change_ts,
                    estimated_versions_to_last_change,
                } => Ok(LastChange::make_exist(
                    *last_change_ts,
                    estimated_versions_to_last_change + 1,
                )),
                LastChange::NotExist => Ok(LastChange::NotExist),
                LastChange::Unknown => {
                    fail_point!("before_get_write_in_next_last_change_info");
                    // We do not know the last change info, probably
                    // because it comes from an older version TiKV. To support data
                    // from old TiKV, we iterate to the last change to find it.

                    // TODO: can we reuse the reader?
                    let snapshot = original_reader.reader.snapshot().clone();
                    let mut reader = SnapshotReader::new(start_ts, snapshot, true);
                    // Note that the scan can also utilize `last_change`. So once it finds a LOCK
                    // version with useful `last_change` pointer, it just needs one more `seek` or
                    // several `next`s to get to the final result.
                    let res = reader.get_write_with_commit_ts(key, commit_ts);
                    let stat = reader.take_statistics();
                    original_reader.reader.statistics.add(&stat);
                    match res? {
                        // last_change_ts == 0 && estimated_versions_to_last_change > 0 means the
                        // key does not exist.
                        None => Ok(LastChange::NotExist),
                        Some((w, last_change_ts)) => {
                            assert!(matches!(w.write_type, WriteType::Put));
                            Ok(LastChange::make_exist(
                                last_change_ts,
                                stat.write.next.0 as u64 + 1, // [port, T-slice, T9-call] `stat.write.next as u64`: the counter is a newtype (storage/kv/stats.rs)
                            ))
                        }
                    }
                }
            }
        }
    }
}

// Further check whether the prewritten transaction has been committed
// when encountering a WriteConflict or PessimisticLockNotFound error.
// This extra check manages to make prewrite idempotent after the transaction
// was committed.
// Note that this check cannot fully guarantee idempotence because an MVCC
// GC can remove the old committed records, then we cannot determine
// whether the transaction has been committed, so the error is still returned.
/// [port, T-slice] A prewrite that failed on a key whose transaction turns out committed already completes
/// without a write (roadmap §3.5): the buffer is cleared and the reply carries the commit timestamp.
pub fn check_committed_record_on_err(
    prewrite_result: crate::ports::tikv::storage::mvcc::Result<(TimeStamp, OldValue)>,
    txn: &mut MvccTxn,
    reader: &mut SnapshotReader<impl Snapshot>,
    key: &Key,
) -> (r: crate::ports::tikv::storage::txn::Result<(
    Vec<std::result::Result<(), crate::ports::tikv::storage::errors::Error>>,
    TimeStamp,
)>)
    requires
        rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(key.0@),
        prewrite_result is Err, // the callers' errors
    ensures
        rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        txn.start_ts == old(txn).start_ts, txn.locks_for_1pc@.len() == old(txn).locks_for_1pc@.len() || txn.locks_for_1pc@.len() == 0,
        r is Ok ==> txn.modifies@.len() == 0 && txn.locks_for_1pc@.len() == 0 && r.unwrap().0@.len() == 0
            && exists|c: int| #[trigger] installs(old(reader).reader.snapshot.mvcc_view(), key.0@, old(reader).start_ts.0 as int, c),
        r is Ok ==> r.unwrap().1.0 > 0, // [1PC-2] the commit timestamp found (a version: positive, `view_ok`)
        r is Err ==> *txn == *old(txn),
{
    match reader.get_txn_commit_record(key)? {
        TxnCommitRecord::SingleRecord { commit_ts, write }
            if write.write_type != WriteType::Rollback =>
        {
            info!("prewritten transaction has been committed";
                        "start_ts" => reader.start_ts, "commit_ts" => commit_ts,
                        "key" => ?key, "write_type" => ?write.write_type);
            txn.clear();
            proof {
                assert(installs(old(reader).reader.snapshot.mvcc_view(), key.0@, old(reader).start_ts.0 as int, commit_ts.0 as int));
                // [1PC-2] a version's timestamp is positive (`view_ok`)
                crate::ports::tikv::surface::codec::axiom_with_ts(key.0@, commit_ts.0 as int);
                assert(old(reader).reader.snapshot.mvcc_view().write.dom().contains(crate::ports::tikv::surface::codec::with_ts(key.0@, commit_ts.0 as int)));
            }
            Ok((vec![], commit_ts))
        }
        _ => Err(prewrite_result.unwrap_err().into()),
    }
}

} // verus!

//! Port of TiKV `src/storage/mvcc/reader/mod.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

mod point_getter;
mod reader;
mod scanner;  // [port, T9-subset] a hand-written subset of the module

use crate::ports::tikv::txn_types::{TimeStamp, Write, WriteType};

#[cfg(test)]
#[cfg(test)] // [port, T9-cfg]
pub use self::reader::tests as reader_tests;
pub use self::{
    scanner::{has_data_in_range}, // [port, T9-subset] the items carried of a module replaced by a subset
    point_getter::{PointGetter, PointGetterBuilder},
    reader::{MvccReader, SnapshotReader},
};

#[derive(Debug, PartialEq, Clone, Copy)]
pub enum NewerTsCheckState {
    Unknown,
    Met,
    NotMetYet,
}

/// The result of `get_txn_commit_record`, which is used to get the status of a
/// specified transaction from write cf.
#[derive(Debug)]
pub enum TxnCommitRecord {
    /// The commit record of the given transaction is not found. But it's
    /// possible that there's another transaction's commit record, whose
    /// `commit_ts` equals to the current transaction's `start_ts`. That
    /// kind of record will be returned via the `overlapped_write` field.
    /// In this case, if the current transaction is to be rolled back, the
    /// `overlapped_write` must not be overwritten.
    None {
        overlapped_write: Option<OverlappedWrite>,
    },
    /// Found the transaction's write record.
    SingleRecord { commit_ts: TimeStamp, write: Write },
    /// The transaction's status is found in another transaction's record's
    /// `overlapped_rollback` field. This may happen when the current
    /// transaction's `start_ts` is the same as the `commit_ts` of another
    /// transaction on this key.
    OverlappedRollback { commit_ts: TimeStamp },
}

#[derive(Clone, Debug)]
pub struct OverlappedWrite {
    pub write: Write,
    /// GC fence for `overlapped_write`. PTAL at `crate::ports::tikv::txn_types::Write::gc_fence`.
    pub gc_fence: TimeStamp,
}

impl TxnCommitRecord {
    pub fn exist(&self) -> bool {
        match self {
            Self::None { .. } => false,
            Self::SingleRecord { .. } | Self::OverlappedRollback { .. } => true,
        }
    }

    pub fn info(&self) -> Option<(TimeStamp, WriteType)> {
        match self {
            Self::None { .. } => None,
            Self::SingleRecord { commit_ts, write } => Some((*commit_ts, write.write_type)),
            Self::OverlappedRollback { commit_ts } => Some((*commit_ts, WriteType::Rollback)),
        }
    }

    pub fn unwrap_single_record(self) -> (TimeStamp, WriteType) {
        match self {
            Self::SingleRecord { commit_ts, write } => (commit_ts, write.write_type),
            _ => panic!("not a single record: {:?}", self),
        }
    }

    pub fn unwrap_overlapped_rollback(self) -> TimeStamp {
        match self {
            Self::OverlappedRollback { commit_ts } => commit_ts,
            _ => panic!("not an overlapped rollback record: {:?}", self),
        }
    }

    #[inline]
    pub fn unwrap_none(self, region_id: u64) -> Option<OverlappedWrite> {
        match self {
            Self::None { overlapped_write } => overlapped_write,
            _ => panic!(
                "txn record found but not expected: {:?} [region_id={}]",
                self, region_id
            ),
        }
    }
}

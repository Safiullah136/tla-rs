//! Decoded classic request/result types. Diagnostic keys and values use the
//! storage adapter's identities; wire encoding is a separate fidelity contract.
use vstd::prelude::*;
use super::storage::{Lock, Write};

verus! {

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum MutationKind { Put, Delete, Lock, Insert, CheckNotExists }
#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum Assertion { None, Exist, NotExist }
#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum AssertionLevel { Off, Fast, Strict }
#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum ConflictReason { SelfRolledBack, Optimistic }

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct Mutation {
    pub key: u64,
    pub kind: MutationKind,
    pub value: u64,
    /// Decoding carries the actual `is_short_value(value)` result (length <=255).
    pub short: bool,
    pub assertion: Assertion,
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct TransactionProperties {
    pub start_ts: u64,
    pub primary: u64,
    pub txn_size: u64,
    pub lock_ttl: u64,
    pub min_commit_ts: u64,
    pub need_old_value: bool,
    pub is_retry_request: bool,
    pub assertion_level: AssertionLevel,
    pub txn_source: u64,
    /// The command envelope must establish its empty-CF_WRITE-range premise.
    pub skip_constraint_check: bool,
    pub last_change_enabled: bool,
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum OldValue { Unspecified, None, Value { value: u64 }, ValueTimeStamp { start_ts: u64 } }

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum Error {
    KeyIsLocked { key: u64, lock: Lock },
    WriteConflict { key: u64, start_ts: u64, primary: u64,
        conflict_start_ts: u64, conflict_commit_ts: u64, reason: ConflictReason },
    AlreadyExist { key: u64, existing_start_ts: u64 },
    AssertionFailed { key: u64, start_ts: u64, assertion: Assertion,
        existing_start_ts: u64, existing_commit_ts: u64 },
    TxnLockNotFound { key: u64, start_ts: u64, commit_ts: u64 },
    CommitTsExpired { key: u64, start_ts: u64, commit_ts: u64, min_commit_ts: u64 },
    Committed { key: u64, start_ts: u64, commit_ts: u64 },
    TxnNotFound { key: u64, start_ts: u64 },
    PrimaryMismatch { key: u64, lock: Lock },
    InvalidTxnTso { start_ts: u64, commit_ts: u64 },
    DefaultNotFound { key: u64, start_ts: u64 },
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct ReleasedLock { pub key: u64, pub start_ts: u64, pub commit_ts: u64 }

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum TxnStatus {
    Committed { commit_ts: u64 },
    RolledBack,
    LockNotExist,
    TtlExpire,
    Uncommitted { lock: Lock, min_commit_ts_pushed: bool },
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct OverlappedWrite { pub write: Write, pub gc_fence: u64 }
#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum TxnCommitRecord {
    None { overlapped_write: Option<OverlappedWrite> },
    SingleRecord { commit_ts: u64, write: Write },
    OverlappedRollback { commit_ts: u64 },
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct ValueEntry { pub value: u64, pub commit_ts: Option<u64> }

} // verus!

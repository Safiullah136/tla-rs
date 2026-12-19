//! [DL1] delta-rs `crates/core/src/errors.rs`: the `DeltaTableError` variants the commit path produces, and
//! `DeltaResult`. Every other variant of the original is represented by `Generic` (T2: a slice of the enum).
use crate::ports::deltars::kernel::Version;
use crate::ports::deltars::kernel::transaction::TransactionError;
use crate::ports::deltars::shims::object_store::Error as ObjectStoreError;
use vstd::prelude::*;

verus! {

#[derive(Debug)]
pub enum DeltaTableError {
    ObjectStore { source: ObjectStoreError },
    InvalidJsonLog { line: String, version: Version },
    InvalidVersion(Version),
    VersionAlreadyExists(Version),
    SerializeLogJson { json_err: crate::ports::deltars::shims::serde_json::error::Error },
    Transaction { source: TransactionError },
    Generic(String),
}

pub type DeltaResult<T> = Result<T, DeltaTableError>;

/// [DL2] An error that tells the application its transaction was not committed: a commit conflict, or the retries
/// exhausted. Every other error leaves the outcome unknown (`model::Outcome::Unknown`).
pub open spec fn definitive(e: DeltaTableError) -> bool {
    e matches DeltaTableError::Transaction { source: TransactionError::CommitConflict(_) }
        || e matches DeltaTableError::Transaction { source: TransactionError::MaxCommitAttempts(_) }
}

/// delta-rs `kernel/transaction/mod.rs:225-238` (`SerializeLogJson` carries the message: `serde_json::Error` is
/// opaque to the port, T2).
impl From<TransactionError> for DeltaTableError {
    fn from(err: TransactionError) -> Self {
        match err {
            TransactionError::VersionAlreadyExists(version) => {
                DeltaTableError::VersionAlreadyExists(version)
            }
            TransactionError::SerializeLogJson { json_err } => {
                DeltaTableError::SerializeLogJson { json_err }
            }
            TransactionError::ObjectStore { source } => DeltaTableError::ObjectStore { source },
            other => DeltaTableError::Transaction { source: other },
        }
    }
}

impl vstd::std_specs::convert::FromSpecImpl<TransactionError> for DeltaTableError {
    open spec fn obeys_from_spec() -> bool {
        true
    }

    open spec fn from_spec(err: TransactionError) -> Self {
        match err {
            TransactionError::VersionAlreadyExists(version) => DeltaTableError::VersionAlreadyExists(version),
            TransactionError::SerializeLogJson { json_err } => DeltaTableError::SerializeLogJson { json_err },
            TransactionError::ObjectStore { source } => DeltaTableError::ObjectStore { source },
            other => DeltaTableError::Transaction { source: other },
        }
    }
}

impl vstd::std_specs::convert::FromSpecImpl<ObjectStoreError> for DeltaTableError {
    open spec fn obeys_from_spec() -> bool {
        true
    }

    open spec fn from_spec(source: ObjectStoreError) -> Self {
        DeltaTableError::ObjectStore { source }
    }
}

impl From<ObjectStoreError> for DeltaTableError {
    fn from(source: ObjectStoreError) -> Self {
        DeltaTableError::ObjectStore { source }
    }
}

} // verus!

impl std::fmt::Display for DeltaTableError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self, f)
    }
}

impl std::error::Error for DeltaTableError {}

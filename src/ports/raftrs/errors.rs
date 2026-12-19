//! Port of raft-rs `src/errors.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

/// The base error type for raft
use vstd::prelude::*;

verus! {

// [port, T9] `Io` carries the error's message instead of `std::io::Error`, and
// `StorageError::Other` a message instead of `Box<dyn Error + Send + Sync>`:
// neither type is in the Verus subset. The `From` impls below convert.
#[derive(Debug)]
pub enum Error {
    /// An IO error occurred
    Io(String),
    /// A storage error occurred.
    Store(StorageError),
    /// Raft cannot step the local message.
    StepLocalMsg,
    /// The raft peer is not found and thus cannot step.
    StepPeerNotFound,
    /// The proposal of changes was dropped.
    ProposalDropped,
    /// The configuration is invalid.
    ConfigInvalid(String),
    /// A protobuf message codec failed in some manner.
    CodecError(crate::ports::raftrs::protocompat::PbError),
    /// The node exists, but should not.
    Exists {
        /// The node id.
        id: u64,
        /// The node set.
        set: &'static str,
    },
    /// The node does not exist, but should.
    NotExists {
        /// The node id.
        id: u64,
        /// The node set.
        set: &'static str,
    },
    /// ConfChange proposal is invalid.
    ConfChangeError(String),
    /// The request snapshot is dropped.
    RequestSnapshotDropped,
    // [port, A3] The verified entry points (audit §4.0): a message the
    // network-boundary validator refused (`step_pre` does not hold), a
    // message type outside the first-submission gate, a configuration
    // outside the gate, a storage that is not empty at start, and a Ready
    // advanced out of order (the records do not match the log).
    StepInvalid,
    StepOutsideGate,
    ConfigOutsideGate,
    StoreNotEmpty,
    /// [A11] the store a restart was asked to resume from is not one the node persisted
    StoreInvalid,
    PersistContractViolated,
}


} // verus!

// thiserror replaced by hand-written impls (audit §4, T8): same messages,
// same `From` conversions, no proc-macro dependency.
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Io(e) => write!(f, "{}", e),
            Error::Store(e) => write!(f, "{}", e),
            Error::StepLocalMsg => write!(f, "raft: cannot step raft local message"),
            Error::StepPeerNotFound => write!(f, "raft: cannot step as peer not found"),
            Error::ProposalDropped => write!(f, "raft: proposal dropped"),
            Error::ConfigInvalid(s) => write!(f, "{}", s),
            Error::CodecError(e) => write!(f, "protobuf codec error {:?}", e),
            Error::Exists { id, set } => write!(f, "The node {} already exists in the {} set.", id, set),
            Error::NotExists { id, set } => write!(f, "The node {} is not in the {} set.", id, set),
            Error::ConfChangeError(s) => write!(f, "{}", s),
            Error::RequestSnapshotDropped => write!(f, "raft: request snapshot dropped"),
            Error::StepInvalid => write!(f, "raft: message rejected at the network boundary (step_pre)"),
            Error::StepOutsideGate => write!(f, "raft: message type outside the first-submission gate"),
            Error::ConfigOutsideGate => write!(f, "raft: config outside the first-submission gate"),
            Error::StoreNotEmpty => write!(f, "raft: storage not empty at start (restart is not modeled)"),
            Error::StoreInvalid => write!(f, "raft: storage is not one this node persisted (restart refused)"),
            Error::PersistContractViolated => write!(f, "raft: advance without the Ready being persisted"),
        }
    }
}

impl std::error::Error for Error {}

impl From<std::io::Error> for Error {
    fn from(e: std::io::Error) -> Error { Error::Io(e.to_string()) }
}

impl From<StorageError> for Error {
    fn from(e: StorageError) -> Error { Error::Store(e) }
}

impl From<crate::ports::raftrs::protocompat::PbError> for Error {
    fn from(e: crate::ports::raftrs::protocompat::PbError) -> Error { Error::CodecError(e) }
}

impl PartialEq for Error {
    fn eq(&self, other: &Error) -> bool {
        match (self, other) {
            (Error::StepPeerNotFound, Error::StepPeerNotFound) => true,
            (Error::ProposalDropped, Error::ProposalDropped) => true,
            (Error::Store(ref e1), Error::Store(ref e2)) => e1 == e2,
            (Error::Io(ref e1), Error::Io(ref e2)) => e1 == e2,
            (Error::StepLocalMsg, Error::StepLocalMsg) => true,
            (Error::ConfigInvalid(ref e1), Error::ConfigInvalid(ref e2)) => e1 == e2,
            (Error::RequestSnapshotDropped, Error::RequestSnapshotDropped) => true,
            (Error::ConfChangeError(e1), Error::ConfChangeError(e2)) => e1 == e2,
            (Error::StepInvalid, Error::StepInvalid) => true,
            (Error::StepOutsideGate, Error::StepOutsideGate) => true,
            (Error::ConfigOutsideGate, Error::ConfigOutsideGate) => true,
            (Error::StoreNotEmpty, Error::StoreNotEmpty) => true,
            (Error::StoreInvalid, Error::StoreInvalid) => true,
            (Error::PersistContractViolated, Error::PersistContractViolated) => true,
            _ => false,
        }
    }
}

verus! {

/// An error with the storage.
#[derive(Debug)]
pub enum StorageError {
    /// The storage was compacted and not accessible
    Compacted,
    /// The log is not available.
    Unavailable,
    /// The log is being fetched.
    LogTemporarilyUnavailable,
    /// The snapshot is out of date.
    SnapshotOutOfDate,
    /// The snapshot is being created.
    SnapshotTemporarilyUnavailable,
    /// Some other error occurred.
    Other(String),
}

} // verus!


impl std::fmt::Display for StorageError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StorageError::Compacted => write!(f, "log compacted"),
            StorageError::Unavailable => write!(f, "log unavailable"),
            StorageError::LogTemporarilyUnavailable => write!(f, "log is temporarily unavailable"),
            StorageError::SnapshotOutOfDate => write!(f, "snapshot out of date"),
            StorageError::SnapshotTemporarilyUnavailable => write!(f, "snapshot is temporarily unavailable"),
            StorageError::Other(e) => write!(f, "unknown error {}", e),
        }
    }
}

impl std::error::Error for StorageError {}

impl From<Box<dyn std::error::Error + Sync + Send>> for StorageError {
    fn from(e: Box<dyn std::error::Error + Sync + Send>) -> StorageError { StorageError::Other(e.to_string()) }
}

impl PartialEq for StorageError {
    fn eq(&self, other: &StorageError) -> bool {
        matches!(
            (self, other),
            (StorageError::Compacted, StorageError::Compacted)
                | (StorageError::Unavailable, StorageError::Unavailable)
                | (
                    StorageError::LogTemporarilyUnavailable,
                    StorageError::LogTemporarilyUnavailable
                )
                | (
                    StorageError::SnapshotOutOfDate,
                    StorageError::SnapshotOutOfDate
                )
                | (
                    StorageError::SnapshotTemporarilyUnavailable,
                    StorageError::SnapshotTemporarilyUnavailable,
                )
        )
    }
}

/// A result type that wraps up the raft errors.
pub type Result<T> = std::result::Result<T, Error>;

#[allow(clippy::eq_op)]
#[cfg(test)]
mod tests {
    use super::*;
    use std::io;

    #[test]
    fn test_error_equal() {
        assert_eq!(Error::StepPeerNotFound, Error::StepPeerNotFound);
        assert_eq!(
            Error::Store(StorageError::Compacted),
            Error::Store(StorageError::Compacted)
        );
        assert_eq!(
            Error::Io(io::Error::new(io::ErrorKind::UnexpectedEof, "oh no!")),
            Error::Io(io::Error::new(io::ErrorKind::UnexpectedEof, "oh yes!"))
        );
        assert_ne!(
            Error::Io(io::Error::new(io::ErrorKind::NotFound, "error")),
            Error::Io(io::Error::new(io::ErrorKind::BrokenPipe, "error"))
        );
        assert_eq!(Error::StepLocalMsg, Error::StepLocalMsg);
        assert_eq!(
            Error::ConfigInvalid(String::from("config error")),
            Error::ConfigInvalid(String::from("config error"))
        );
        assert_ne!(
            Error::ConfigInvalid(String::from("config error")),
            Error::ConfigInvalid(String::from("other error"))
        );
        assert_eq!(
            Error::from(io::Error::other("oh no!")),
            Error::from(io::Error::other("oh yes!"))
        );
        assert_ne!(
            Error::StepPeerNotFound,
            Error::Store(StorageError::Compacted)
        );
    }

    #[test]
    fn test_storage_error_equal() {
        assert_eq!(StorageError::Compacted, StorageError::Compacted);
        assert_eq!(StorageError::Unavailable, StorageError::Unavailable);
        assert_eq!(
            StorageError::SnapshotOutOfDate,
            StorageError::SnapshotOutOfDate
        );
        assert_eq!(
            StorageError::SnapshotTemporarilyUnavailable,
            StorageError::SnapshotTemporarilyUnavailable
        );
        assert_ne!(StorageError::Compacted, StorageError::Unavailable);
        assert_ne!(
            StorageError::Other(Box::new(StorageError::Unavailable)),
            StorageError::Unavailable
        );
    }
}

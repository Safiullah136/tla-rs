//! Port of TiKV `components/txn_types/src/lib.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

#![feature(box_patterns)]
#![feature(min_specialization)]

// [port, T9-import] #[allow(unused_extern_crates)]
// [port, T9-import] extern crate tikv_alloc;  (the port links no crates)

use std::io;
use vstd::prelude::*;

use crate::ports::tikv::shims::error_code::{self, ErrorCode, ErrorCodeExt};
use crate::ports::tikv::shims::kvproto::kvrpcpb;
pub use lock::{
    Lock, LockInfoExt, LockOrSharedLocks, LockType, PessimisticLock, SharedLocks, TxnLockRef,
    check_ts_conflict, check_ts_conflict_for_replica_read, decode_lock_start_ts, decode_lock_type,
    parse_lock,
};
// [port, T9-derive] use thiserror::Error;  (the derive is expanded at the end of this file)
pub use timestamp::{TSO_PHYSICAL_SHIFT_BITS, TimeStamp, TsSet};
// [port, T-slice, T9-vis] the specifications the readers' contracts name
pub use timestamp::ts_set_has;
pub use lock::lock_lets_through;
pub use write::write_ref_is;
pub use write::{protected_marker, protected_marker_vec, protected_ref, protected_write}; // [T1c]
pub use types::{
    Key, KvPair, KvPairEntry, LastChange, Mutation, MutationType, OldValue, OldValues,
    SHORT_VALUE_MAX_LEN, TxnExtra, TxnExtraScheduler, Value, ValueEntry, WriteBatchFlags,
    insert_old_value_if_resolved, is_short_value,
};
pub use write::{Write, WriteRef, WriteType};

mod lock;
mod timestamp;
mod types;
mod write;

verus! { // [port, T-slice] the error type the verified decision core constructs and converts through
// (`io::Error` is opaque crate-wide: `ports::kad::shims::std_specs`)
#[derive(Debug)]
pub enum ErrorInner {
    Io(io::Error),
    Codec(crate::ports::tikv::shims::tikv_util::codec::Error),
    BadFormatLock,
    BadFormatWrite,
    KeyIsLocked(crate::ports::tikv::shims::kvproto::kvrpcpb::LockInfo),
    WriteConflict {
        start_ts: TimeStamp,
        conflict_start_ts: TimeStamp,
        conflict_commit_ts: TimeStamp,
        key: Vec<u8>,
        primary: Vec<u8>,
        reason: kvrpcpb::WriteConflictReason,
    },
    InvalidOperation(String),
}
} // verus!

impl ErrorInner {
    pub fn maybe_clone(&self) -> Option<ErrorInner> {
        match self {
            ErrorInner::Codec(e) => e.maybe_clone().map(ErrorInner::Codec),
            ErrorInner::BadFormatLock => Some(ErrorInner::BadFormatLock),
            ErrorInner::BadFormatWrite => Some(ErrorInner::BadFormatWrite),
            ErrorInner::KeyIsLocked(info) => Some(ErrorInner::KeyIsLocked(info.clone())),
            ErrorInner::Io(_) => None,
            ErrorInner::WriteConflict {
                start_ts,
                conflict_start_ts,
                conflict_commit_ts,
                key,
                primary,
                reason,
            } => Some(ErrorInner::WriteConflict {
                start_ts: *start_ts,
                conflict_start_ts: *conflict_start_ts,
                conflict_commit_ts: *conflict_commit_ts,
                key: key.to_owned(),
                primary: primary.to_owned(),
                reason: reason.to_owned(),
            }),
            ErrorInner::InvalidOperation(reason) => {
                Some(ErrorInner::InvalidOperation(reason.clone()))
            }
        }
    }
}

verus! { // [port, T-slice]
#[derive(Debug)]
pub struct Error(pub Box<ErrorInner>);

/// [port, T-slice] The conversions into `Error` (the specific `From<ErrorInner>` and the blanket
/// `T: Into<ErrorInner> => From<T>`, a specialised pair the verifier's trait checker will not accept inside
/// `verus!`) are specified from outside: `error_from` is what a conversion yields, and the one fact the
/// verified code reads is that converting an `ErrorInner` boxes it.
pub uninterp spec fn error_from<T>(t: T) -> Error;

pub broadcast proof fn axiom_error_from_inner(e: ErrorInner)
    ensures *(#[trigger] error_from::<ErrorInner>(e)).0 == e,
{ admit(); }

pub assume_specification<T: Into<ErrorInner>>[ <Error as From<T>>::from ](err: T) -> (r: Error)
    ensures r == error_from::<T>(err);

pub type Result<T> = std::result::Result<T, Error>;
} // verus!


impl Error {
    pub fn maybe_clone(&self) -> Option<Error> {
        self.0.maybe_clone().map(Error::from)
    }
}

// [port, T-slice, T9-syntax] TiKV has a specific `From<ErrorInner>` and this blanket as a specialised pair
// (`default fn`); the verifier's trait checker rejects the overlap, so the blanket alone boxes the converted
// value (the reflexive `Into` covers `ErrorInner`; the same conversions, no specialisation).
impl<T: Into<ErrorInner>> From<T> for Error {
    #[inline]
    fn from(err: T) -> Self {
        Error(Box::new(err.into()))
    }
}

impl ErrorCodeExt for Error {
    fn error_code(&self) -> ErrorCode {
        match self.0.as_ref() {
            ErrorInner::Io(_) => crate::ports::tikv::shims::error_code::storage::IO,
            ErrorInner::Codec(e) => e.error_code(),
            ErrorInner::BadFormatLock => crate::ports::tikv::shims::error_code::storage::BAD_FORMAT_LOCK,
            ErrorInner::BadFormatWrite => crate::ports::tikv::shims::error_code::storage::BAD_FORMAT_WRITE,
            ErrorInner::KeyIsLocked(_) => crate::ports::tikv::shims::error_code::storage::KEY_IS_LOCKED,
            ErrorInner::WriteConflict { .. } => crate::ports::tikv::shims::error_code::storage::WRITE_CONFLICT,
            ErrorInner::InvalidOperation(_) => {
                // This error is caused by misuse of internal API and should be
                // handled internally.
                crate::ports::tikv::shims::error_code::storage::UNKNOWN
            }
        }
    }
}

// [port, T9-derive] The `crate::ports::tikv::shims::thiserror::Error` derives of this file, expanded by scripts/port_seed_tikv.py from the
// dropped `#[error(..)]`, `#[from]` and `#[source]` attributes: the same messages, sources and conversions.

#[allow(unused_variables)]
impl std::fmt::Display for ErrorInner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ErrorInner::Io(_0) => write!(f, "{_0}"),
            ErrorInner::Codec(_0) => write!(f, "{_0}"),
            ErrorInner::BadFormatLock => write!(f, "bad format lock data"),
            ErrorInner::BadFormatWrite => write!(f, "bad format write data"),
            ErrorInner::KeyIsLocked(_0) => write!(f, "key is locked (backoff or cleanup) {_0:?}"),
            ErrorInner::WriteConflict { start_ts, conflict_start_ts, conflict_commit_ts, key, primary, reason } => write!(f, "write conflict, start_ts: {}, conflict_start_ts: {}, conflict_commit_ts: {}, key: {}, primary: {}, reason: {:?}", start_ts, conflict_start_ts, conflict_commit_ts, crate::ports::tikv::shims::log_wrappers::Value::key(key), crate::ports::tikv::shims::log_wrappers::Value::key(primary), reason),
            ErrorInner::InvalidOperation(_0) => write!(f, "invalid operation: {_0}"),
        }
    }
}
impl std::error::Error for ErrorInner {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ErrorInner::Io(source) => Some(source),
            ErrorInner::Codec(source) => Some(source),
            _ => None,
        }
    }
}
impl From<io::Error> for ErrorInner {
    fn from(source: io::Error) -> Self { ErrorInner::Io(source) }
}
impl From<crate::ports::tikv::shims::tikv_util::codec::Error> for ErrorInner {
    fn from(source: crate::ports::tikv::shims::tikv_util::codec::Error) -> Self { ErrorInner::Codec(source) }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Display::fmt(&self.0, f) }
}
impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> { std::error::Error::source(&self.0) }
}
impl From<Box<ErrorInner>> for Error {
    fn from(source: Box<ErrorInner>) -> Self { Error(source) }
}

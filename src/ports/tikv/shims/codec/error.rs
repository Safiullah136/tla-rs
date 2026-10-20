//! Port of TiKV `components/codec/src/error.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2018 TiKV Project Authors. Licensed under Apache-2.0.

use std::io;

use crate::ports::tikv::shims::error_code::{self, ErrorCode, ErrorCodeExt};
use crate::ports::tikv::shims::static_assertions::const_assert;
// [port, T9-derive] use thiserror::Error;  (the derive is expanded at the end of this file)

#[derive(Debug)]
pub enum ErrorInner {
    Io(io::Error),

    BadPadding,
    KeyNotFound,
}

impl ErrorInner {
    #[inline]
    pub(crate) fn eof() -> ErrorInner {
        io::Error::new(io::ErrorKind::UnexpectedEof, "Unexpected EOF").into()
    }

    #[inline]
    pub(crate) fn bad_padding() -> ErrorInner {
        ErrorInner::BadPadding
    }
}

// Box the error so that the it can be as small as possible
#[derive(Debug)]
pub struct Error(pub Box<ErrorInner>);

impl From<ErrorInner> for Error {
    #[inline]
    fn from(e: ErrorInner) -> Self {
        Error(Box::new(e))
    }
}

impl<T: Into<ErrorInner>> From<T> for Error {
    #[inline]
    default fn from(err: T) -> Self {
        let err = err.into();
        err.into()
    }
}

pub type Result<T> = std::result::Result<T, Error>;

const_assert!(8 == std::mem::size_of::<Result<()>>());

impl ErrorCodeExt for Error {
    fn error_code(&self) -> ErrorCode {
        match self.0.as_ref() {
            ErrorInner::Io(_) => crate::ports::tikv::shims::error_code::codec::IO,
            ErrorInner::BadPadding => crate::ports::tikv::shims::error_code::codec::BAD_PADDING,
            ErrorInner::KeyNotFound => crate::ports::tikv::shims::error_code::codec::KEY_NOT_FOUND,
        }
    }
}

// [port, T9-derive] The `crate::ports::tikv::shims::thiserror::Error` derives of this file, expanded by scripts/port_seed_tikv.py from the
// dropped `#[error(..)]`, `#[from]` and `#[source]` attributes: the same messages, sources and conversions.

#[allow(unused_variables)]
impl std::fmt::Display for ErrorInner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ErrorInner::Io(_0) => write!(f, "Io error: {_0}"),
            ErrorInner::BadPadding => write!(f, "Data padding is incorrect"),
            ErrorInner::KeyNotFound => write!(f, "key not found"),
        }
    }
}
impl std::error::Error for ErrorInner {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ErrorInner::Io(source) => Some(source),
            _ => None,
        }
    }
}
impl From<io::Error> for ErrorInner {
    fn from(source: io::Error) -> Self { ErrorInner::Io(source) }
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

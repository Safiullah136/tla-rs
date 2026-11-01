//! Port of TiKV `components/tikv_util/src/codec/mod.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2016 TiKV Project Authors. Licensed under Apache-2.0.

pub mod bytes;
pub mod number;
// [port, T9-mod] pub mod stream_event;  (not ported; its items come from the shims)

use std::io::{self, ErrorKind};

use crate::ports::tikv::shims::error_code::{self, ErrorCode, ErrorCodeExt};
// [port, T9-derive] use thiserror::Error;  (the derive is expanded at the end of this file)

pub type BytesSlice<'a> = &'a [u8];

#[inline]
pub fn read_slice<'a>(data: &mut BytesSlice<'a>, size: usize) -> Result<BytesSlice<'a>> {
    if data.len() >= size {
        let buf = &data[0..size];
        *data = &data[size..];
        Ok(buf)
    } else {
        Err(Error::unexpected_eof())
    }
}

/// return the key that keeps the range [self, self.next_prefix()) contains
/// all keys with the prefix `self`.
///
/// # Examples
/// ```rust
/// # use crate::ports::tikv::shims::tikv_util::codec::next_prefix_of;
/// // ["hello", "hellp") contains "hello*"
/// assert_eq!(&next_prefix_of(b"hello".to_vec()), b"hellp");
/// // [[255], []) contains keys matches [255, *]
/// assert_eq!(&next_prefix_of(vec![0xffu8]), &[]);
/// // [[42, 255], [43]) contains keys matches [42, 255, *]
/// assert_eq!(&next_prefix_of(vec![42u8, 0xffu8]), &[43u8]);
/// ```
pub fn next_prefix_of(key: Vec<u8>) -> Vec<u8> {
    let mut next_prefix = key;
    for i in (0..next_prefix.len()).rev() {
        if next_prefix[i] == u8::MAX {
            next_prefix.pop();
        } else {
            next_prefix[i] += 1;
            break;
        }
    }
    // By definition, the empty key means infinity.
    // When we have meet keys like [0xff], return empty slice here is expected.
    next_prefix
}

#[derive(Debug)]
pub enum Error {
    Io(io::Error),
    KeyLength,
    KeyPadding,
    KeyNotFound,
    ValueLength,
    ValueMeta,
}

impl Error {
    pub fn maybe_clone(&self) -> Option<Error> {
        match *self {
            Error::KeyLength => Some(Error::KeyLength),
            Error::KeyPadding => Some(Error::KeyPadding),
            Error::KeyNotFound => Some(Error::KeyNotFound),
            Error::ValueLength => Some(Error::ValueLength),
            Error::ValueMeta => Some(Error::ValueMeta),
            Error::Io(_) => None,
        }
    }
    pub fn unexpected_eof() -> Error {
        Error::Io(io::Error::new(ErrorKind::UnexpectedEof, "eof"))
    }
}

pub type Result<T> = std::result::Result<T, Error>;

impl ErrorCodeExt for Error {
    fn error_code(&self) -> ErrorCode {
        match self {
            Error::Io(_) => crate::ports::tikv::shims::error_code::codec::IO,
            Error::KeyLength => crate::ports::tikv::shims::error_code::codec::KEY_LENGTH,
            Error::KeyPadding => crate::ports::tikv::shims::error_code::codec::BAD_PADDING,
            Error::KeyNotFound => crate::ports::tikv::shims::error_code::codec::KEY_NOT_FOUND,
            Error::ValueLength => crate::ports::tikv::shims::error_code::codec::VALUE_LENGTH,
            Error::ValueMeta => crate::ports::tikv::shims::error_code::codec::VALUE_META,
        }
    }
}

// [port, T9-derive] The `crate::ports::tikv::shims::thiserror::Error` derives of this file, expanded by scripts/port_seed_tikv.py from the
// dropped `#[error(..)]`, `#[from]` and `#[source]` attributes: the same messages, sources and conversions.

#[allow(unused_variables)]
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Io(_0) => write!(f, "{_0}"),
            Error::KeyLength => write!(f, "bad format key(length)"),
            Error::KeyPadding => write!(f, "bad format key(padding)"),
            Error::KeyNotFound => write!(f, "key not found"),
            Error::ValueLength => write!(f, "bad format value(length)"),
            Error::ValueMeta => write!(f, "bad format value(meta)"),
        }
    }
}
impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Io(source) => Some(source),
            _ => None,
        }
    }
}
impl From<io::Error> for Error {
    fn from(source: io::Error) -> Self { Error::Io(source) }
}

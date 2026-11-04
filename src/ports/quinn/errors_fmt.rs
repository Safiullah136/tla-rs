//! [port, QT2] The `Display` and `std::error::Error` impls that quinn-proto derives with `thiserror`,
//! written out from the same `#[error(...)]` messages by scripts/port_seed_quinn.py. Outside `verus!` (T8).
use std::fmt;

use crate::ports::quinn::connection::streams::{ClosedStream, FinishError, ReadError, ReadableError, WriteError};
use crate::ports::quinn::coding::UnexpectedEnd;
use crate::ports::quinn::varint::VarIntBoundsExceeded;

impl fmt::Display for ClosedStream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("closed stream")
    }
}

impl std::error::Error for ClosedStream {}

impl fmt::Display for ReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Blocked => f.write_str("blocked"),
            Self::Reset(x0) => write!(f, "reset by peer: code {}", x0),
        }
    }
}

impl std::error::Error for ReadError {}

impl fmt::Display for ReadableError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ClosedStream => f.write_str("closed stream"),
            Self::IllegalOrderedRead => f.write_str("ordered read after unordered read"),
        }
    }
}

impl std::error::Error for ReadableError {}

impl fmt::Display for WriteError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Blocked => f.write_str("unable to accept further writes"),
            Self::Stopped(x0) => write!(f, "stopped by peer: code {}", x0),
            Self::ClosedStream => f.write_str("closed stream"),
        }
    }
}

impl std::error::Error for WriteError {}

impl fmt::Display for FinishError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stopped(x0) => write!(f, "stopped by peer: code {}", x0),
            Self::ClosedStream => f.write_str("closed stream"),
        }
    }
}

impl std::error::Error for FinishError {}

impl fmt::Display for VarIntBoundsExceeded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("value too large for varint encoding")
    }
}

impl std::error::Error for VarIntBoundsExceeded {}

impl fmt::Display for UnexpectedEnd {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("unexpected end of buffer")
    }
}

impl std::error::Error for UnexpectedEnd {}

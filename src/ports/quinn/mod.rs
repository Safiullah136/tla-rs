//! [Q1] The port of quinn-proto's stream layer (pinned at third_party/quinn.lock; plan: docs/ghost-log/quinn/roadmap.md).
//! This file stands for quinn-proto's crate root: the module tree the stream core reaches, the root re-exports it
//! names (`crate::Dir`, `crate::VarInt`, ...), and the crate-private items of `src/lib.rs` it uses (`lib_items.rs`,
//! included here so that they keep their visibility).
//!
//! The core's files (`connection/streams/`, `connection/assembler.rs`, `connection/send_buffer.rs`,
//! `range_set/btree_range_set.rs`) and the support files (`varint.rs`, `coding.rs`, `transport_error.rs`, and the
//! line ranges of `lib_items.rs`, `frame.rs`, `connection/stats.rs`) are seeded from the original by
//! scripts/port_seed_quinn.py; every further edit is logged in docs/ghost-log/quinn/port-audit.md. The port's own
//! files are this one, `shims.rs`, `transport_parameters.rs`, `connection/mod.rs`, `connection/spaces.rs` and
//! `range_set/mod.rs`: they supply what the core touches outside itself as the smallest faithful surface.
//!
//! At Q1 the port is compiled by rustc only (Verus treats everything outside `verus!` as external); the next steps
//! bring modules into the verified region one by one.

#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
#![allow(unused_mut)]
#![allow(unused_macros)]
#![allow(unreachable_pub)]
#![allow(clippy::all)]

// [port, QT1] `tracing`'s macros as no-ops: quinn-proto's stream core only logs through them.
macro_rules! trace {
    ($($t:tt)*) => {{}};
}
macro_rules! debug {
    ($($t:tt)*) => {{}};
}
macro_rules! error {
    ($($t:tt)*) => {{}};
}

// The trusted support (the codec's primitives and the error type, outside `verus!`) and the shims are declared before
// the panic family below, so they keep std's macros (`VarInt::size` panics in a `const fn`).
pub mod shims;
pub mod varint;
pub mod coding;
pub mod transport_error;
pub mod frame;
pub mod transport_parameters;

// [port, Q2] The panic family, shadowed textually for every module below (the raft-rs, Timely and smoltcp pattern): the
// same runtime behaviour (abort), routed through `shims::panic::abort`, which carries `requires false`, so every
// assertion and panic of the original is a proof obligation. `debug_assert*` keep std's semantics (checked when debug
// assertions are compiled in; verification runs at opt-level 0, so the verifier sees them).
macro_rules! assert {
    ($c:expr $(,)?) => { if !($c) { crate::ports::quinn::shims::panic::abort("assertion failed") } };
    ($c:expr, $msg:expr $(, $($arg:tt)*)?) => { if !($c) { crate::ports::quinn::shims::panic::abort($msg) } };
}
macro_rules! assert_eq {
    ($a:expr, $b:expr $(, $($arg:tt)*)?) => { if !($a == $b) { crate::ports::quinn::shims::panic::abort("assertion failed: left == right") } };
}
macro_rules! debug_assert {
    ($($t:tt)*) => { if cfg!(debug_assertions) { assert!($($t)*) } };
}
macro_rules! debug_assert_eq {
    ($($t:tt)*) => { if cfg!(debug_assertions) { assert_eq!($($t)*) } };
}
macro_rules! unreachable {
    ($($t:tt)*) => { crate::ports::quinn::shims::panic::abort("internal error: entered unreachable code") };
}
macro_rules! panic {
    ($msg:expr $(, $($arg:tt)*)?) => { crate::ports::quinn::shims::panic::abort($msg) };
    () => { crate::ports::quinn::shims::panic::abort("explicit panic") };
}

pub mod support_specs;
pub mod range_set;
pub mod connection;
mod errors_fmt;

include!("lib_items.rs");

// quinn-proto `src/lib.rs`: the root re-exports the core names
pub use crate::ports::quinn::connection::{
    Chunks, ClosedStream, FinishError, ReadError, ReadableError, RecvStream, SendStream, ShouldTransmit, StreamEvent,
    Streams, WriteError, Written,
};
pub use crate::ports::quinn::transport_error::{Code as TransportErrorCode, Error as TransportError};
pub use crate::ports::quinn::varint::{VarInt, VarIntBoundsExceeded};

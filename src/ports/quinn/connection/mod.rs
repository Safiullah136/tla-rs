//! [port, own] quinn-proto `src/connection/mod.rs` as the stream core sees it: the module tree, the re-exports of
//! `streams`, and the connection `State` the application handles consult (`is_closed`). `Connection` itself (3,215
//! lines) stays host: it calls the core once per frame (roadmap §2).
pub(crate) mod assembler;
pub(crate) mod send_buffer;
pub(crate) mod spaces;
pub(crate) mod stats;
pub mod streams;

pub use streams::{
    Chunks, ClosedStream, FinishError, ReadError, ReadableError, RecvStream, SendStream, ShouldTransmit, StreamEvent,
    Streams, StreamsState, WriteError, Written,
};

/// quinn-proto `connection/mod.rs` `State`, with the handshake and close details elided: the core reads only whether
/// the connection is closed (`Streams::open`, `SendStream::write`).
use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum State {
    Handshake,
    Established,
    Closed,
    Draining,
    /// Waiting for application to call close so we can dispose of the resources
    Drained,
}

impl State {
    // quinn-proto `connection/mod.rs` `State::is_closed`, the variants' payloads elided
    pub(crate) fn is_closed(&self) -> bool {
        matches!(*self, Self::Closed | Self::Draining | Self::Drained)
    }
}

} // verus!

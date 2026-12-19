//! Port of smoltcp `src/storage/mod.rs` (pinned: third_party/smoltcp.lock).
//! Seeded by scripts/port_seed_smoltcp.py (import re-anchoring, feature resolution,
//! test module not carried); every further edit is logged in
//! docs/ghost-log/smoltcp/port-audit.md. Measure with scripts/port_diff_smoltcp.sh.

/*! Specialized containers.

The `storage` module provides containers for use in other modules.
The containers support both pre-allocated memory, without the `std`
or `alloc` crates being available, and heap-allocated memory.
*/

mod assembler;
mod ring_buffer;

pub use self::assembler::Assembler;
pub use self::ring_buffer::RingBuffer;

use vstd::prelude::*;

// [port, N2] inside `verus!`.
verus! {

/// A trait for setting a value to a known state.
///
/// In-place analog of Default.
pub trait Resettable {
    fn reset(&mut self);
}

/// Error returned when enqueuing into a full buffer.
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct Full;

/// Error returned when dequeuing from an empty buffer.
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct Empty;

} // verus!

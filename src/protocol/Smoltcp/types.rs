//! RFC 9293 TCP: decoded types for the independent model.
//!
//! Addresses and ports are decoded `u64`/`u32` identities; the wire codec is an
//! external obligation (roadmap §4). Sequence numbers use the RFC 9293 §3.2.3
//! 32-bit serial number space: comparisons are defined by the modular distance,
//! matching `wire::tcp::SeqNumber` (an `i32` with wrapping comparisons) up to
//! the decoded identity map `i32 as u32`.

use vstd::prelude::*;

verus! {

/// RFC 9293 §3.2.3: the 32-bit serial number space and its half.
pub const SEQ_SPACE: u64 = 4294967296u64;
pub const SEQ_HALF: u64 = 2147483648u64;

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum TcpState {
    Closed,
    Listen,
    SynSent,
    SynReceived,
    Established,
    FinWait1,
    FinWait2,
    CloseWait,
    LastAck,
    Closing,
    TimeWait,
}

/// Decoded TCP control flags. smoltcp's `TcpControl` quashes PSH early
/// (`tcp.rs:1930 quash_psh`), so PSH and None are interchangeable in the
/// transition table; both remain distinct here for segment identity.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Control {
    None,
    Psh,
    Syn,
    Fin,
    Rst,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Endpoint {
    pub addr: u64,
    pub port: u32,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Tuple {
    pub local: Endpoint,
    pub remote: Endpoint,
}

/// A received segment. `payload` is the decoded octet sequence; `ack` and
/// `mss` mirror the optional header fields; `window_scale` carries RFC 7323
/// window scaling (advisory for the safety core). A ghost value: no derives.
pub struct Segment {
    pub src: Endpoint,
    pub dst: Endpoint,
    pub seq: u64,
    pub ack: Option<u64>,
    pub control: Control,
    pub payload: Seq<u8>,
    pub window: u32,
    pub window_scale: Option<u8>,
    pub mss: Option<u16>,
}

/// Wire sequence-space length: `payload.len() + SYN + FIN`
/// (wire/tcp.rs `segment_len`).
pub open spec fn segment_len(seg: Segment) -> nat {
    seg.payload.len() as nat
        + (if seg.control == Control::Syn { 1nat } else { 0 })
        + (if seg.control == Control::Fin { 1nat } else { 0 })
}

/// (RFC 9293 §3.2.3) The signed ordering of serial numbers. `SeqNumber`'s
/// `PartialOrd` (`wire/tcp.rs:79-83`) compares `wrapping_sub` against zero,
/// i.e. `a < b` iff `(a - b) mod 2^32` is a negative `i32`.
pub open spec fn seq_diff(a: u64, b: u64) -> int {
    ((a as int) % (SEQ_SPACE as int) + (SEQ_SPACE as int) - (b as int) % (SEQ_SPACE as int))
        % (SEQ_SPACE as int)
}

pub open spec fn seq_lt(a: u64, b: u64) -> bool {
    SEQ_HALF as int <= seq_diff(a, b) && seq_diff(a, b) < SEQ_SPACE as int
}

pub open spec fn seq_le(a: u64, b: u64) -> bool {
    a == b || seq_lt(a, b)
}

/// (wire/tcp.rs:67-77) `SeqNumber - SeqNumber -> usize` succeeds iff the true
/// offset fits in the non-negative `i32` range; it panics otherwise. The port
/// mirrors this as a precondition on its exec subtraction.
pub open spec fn seq_offset_ok(a: u64, b: u64) -> bool {
    seq_diff(a, b) < SEQ_HALF as int
}

pub open spec fn seq_offset(a: u64, b: u64) -> nat {
    seq_diff(a, b) as nat
}

pub open spec fn seq_in_space(x: u64) -> bool {
    x % SEQ_SPACE == x
}

} // verus!

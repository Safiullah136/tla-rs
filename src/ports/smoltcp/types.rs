//! Decoded smoltcp port types: mirroring `wire::tcp::SeqNumber`, `TcpControl`
//! and `State` with decoded `u64` identities, plus the RFC 9293 §3.2.3 serial
//! order on the 32-bit space.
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

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Segment {
    pub seq: u64,
    pub ack: Option<u64>,
    pub control: Control,
    pub payload: Vec<u8>,
    pub window: u32,
    pub window_scale: Option<u8>,
    pub mss: Option<u16>,
    pub wire_len: usize,
}

use crate::protocol::Smoltcp::types as l;

/// (wire/tcp.rs:79-83) `a < b` iff `wrapping_sub` is negative: the signed
/// reading of `(a - b) mod 2^32` lies in `[-2^31, 0)`.
pub fn seq_diff(a: u64, b: u64) -> (d: u64)
    ensures d as int == l::seq_diff(a, b),
{
    (a % SEQ_SPACE + SEQ_SPACE - b % SEQ_SPACE) % SEQ_SPACE
}

pub fn seq_lt(a: u64, b: u64) -> (out: bool)
    ensures out == l::seq_lt(a, b),
{
    seq_diff(a, b) >= SEQ_HALF
}

/// (wire/tcp.rs:67-77) `SeqNumber - SeqNumber -> usize` panics on a negative
/// signed difference; the port keeps the panic as a precondition failure.
pub fn seq_sub(a: u64, b: u64) -> (d: usize)
    requires l::seq_offset_ok(a, b),
    ensures d as nat == l::seq_offset(a, b),
{
    seq_diff(a, b) as usize
}

/// (wire/tcp.rs:39-48) `SeqNumber + usize` wraps in the 32-bit space. Decoded
/// sequence numbers are always in `[0, 2^32)`.
pub fn seq_add(a: u64, n: usize) -> (d: u64)
    requires a < SEQ_SPACE,
        n < SEQ_HALF,
    ensures d as int == (a as int + n as int) % (SEQ_SPACE as int),
{
    (a + n as u64) % SEQ_SPACE
}

} // verus!

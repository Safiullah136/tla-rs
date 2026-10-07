//! Decoded, independent port of the pinned smoltcp wire/socket types.
use vstd::prelude::*;

verus! {
pub const SEQ_SPACE: u64 = 4294967296;
pub const SEQ_HALF: u64 = 2147483648;
#[derive(Copy, Clone, PartialEq, Eq, Debug, Structural)]
pub enum TcpState { Closed, Listen, SynSent, SynReceived, Established, FinWait1, FinWait2, CloseWait, LastAck, Closing, TimeWait }
#[derive(Copy, Clone, PartialEq, Eq, Debug, Structural)]
pub enum Control { None, Psh, Syn, Fin, Rst }
#[derive(Copy, Clone, PartialEq, Eq, Debug, Structural)]
pub struct Endpoint { pub addr: u64, pub port: u32 }
#[derive(Copy, Clone, PartialEq, Eq, Debug, Structural)]
pub struct Tuple { pub local: Endpoint, pub remote: Endpoint }
#[derive(Debug)]
pub struct Segment {
    pub seq: u64, pub ack: Option<u64>, pub control: Control,
    pub payload: Vec<u8>, pub window: u32, pub window_scale: Option<u8>,
    pub mss: Option<u16>, pub wire_len: usize,
    pub sack_permitted: bool,
}
pub open spec fn diff(a: u64, b: u64) -> int {
    (a as int % SEQ_SPACE as int + SEQ_SPACE as int - b as int % SEQ_SPACE as int) % SEQ_SPACE as int
}
pub open spec fn serial_add(a: u64, n: int) -> u64 {
    (((a as int) + n) % (SEQ_SPACE as int)) as u64
}
pub open spec fn before(a: u64, b: u64) -> bool { diff(a, b) >= SEQ_HALF as int }
pub open spec fn offset_ok(a: u64, b: u64) -> bool { diff(a, b) < SEQ_HALF as int }
pub fn seq_diff(a: u64, b: u64) -> (d: u64)
    ensures d as int == diff(a, b), d < SEQ_SPACE,
{ (a % SEQ_SPACE + SEQ_SPACE - b % SEQ_SPACE) % SEQ_SPACE }
pub fn seq_lt(a: u64, b: u64) -> (out: bool)
    ensures out == before(a, b),
{ seq_diff(a, b) >= SEQ_HALF }
pub fn seq_le(a: u64, b: u64) -> (out: bool)
    ensures out == (a == b || before(a, b)),
{ a == b || seq_lt(a, b) }
pub fn seq_sub(a: u64, b: u64) -> (d: usize)
    requires offset_ok(a, b),
    ensures d as int == diff(a, b), d < SEQ_HALF,
{ seq_diff(a, b) as usize }
pub fn seq_gt(a: u64, b: u64) -> (out: bool)
    ensures out == (0 < diff(a,b) < SEQ_HALF as int),
{ let d = seq_diff(a,b); d != 0 && d < SEQ_HALF }
pub fn seq_ge(a: u64, b: u64) -> (out: bool)
    ensures out == (diff(a,b) < SEQ_HALF as int),
{ seq_diff(a,b) < SEQ_HALF }
pub fn seq_add(a: u64, n: usize) -> (d: u64)
    requires a < SEQ_SPACE, n < SEQ_HALF,
    ensures d < SEQ_SPACE, d as int == (a as int + n as int) % SEQ_SPACE as int,
{ (a + n as u64) % SEQ_SPACE }
pub fn seq_prev(a: u64) -> (d: u64)
    requires a < SEQ_SPACE,
    ensures d < SEQ_SPACE, d as int == (a as int + SEQ_SPACE as int - 1) % SEQ_SPACE as int,
{ (a + SEQ_SPACE - 1) % SEQ_SPACE }
/// Unlike RFC total-order abstractions, pinned signed wrapping order includes
/// the antipodal point in BOTH directions. Callers must exclude that point.
pub proof fn honest_half_space(a: u64, b: u64)
    requires a < SEQ_SPACE, b < SEQ_SPACE, diff(a,b) != SEQ_HALF as int,
    ensures a != b ==> (before(a,b) <==> !before(b,a)),
{
    if a >= b {
        assert(diff(a,b) == a as int - b as int);
        if a != b { assert(diff(b,a) == SEQ_SPACE as int - (a as int - b as int)); }
    } else {
        assert(diff(b,a) == b as int - a as int);
        assert(diff(a,b) == SEQ_SPACE as int - (b as int - a as int));
    }
}
pub fn min_usize(a: usize, b: usize) -> (r: usize)
    ensures r == if a < b { a } else { b }, r <= a, r <= b,
{ if a < b { a } else { b } }
}

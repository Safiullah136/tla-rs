//! Port of smoltcp `src/wire/tcp.rs` (pinned: third_party/smoltcp.lock).
//! Seeded by scripts/port_seed_smoltcp.py (import re-anchoring, feature resolution,
//! test module not carried); every further edit is logged in
//! docs/ghost-log/smoltcp/port-audit.md. Measure with scripts/port_diff_smoltcp.sh.

use core::{cmp, fmt, ops};

use crate::ports::smoltcp::wire::{IpAddress, IpProtocol};
use vstd::prelude::*;

// [port, NT1] A function pointer is not a type Verus accepts: the generator is a newtype around it,
// declared outside `verus!` and specified as an opaque type with a trusted `call`.
#[derive(Clone, Copy, Debug)]
pub struct TcpTimestampGenerator(pub fn() -> u32);

// [port, N2] The module is inside `verus!` (formatting outside, the code unmoved). Every operator of
// `SeqNumber` carries a vstd `*SpecImpl`: `*_req` is exactly the condition under which the original
// does not panic, the spec is its wrapping arithmetic.
verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTcpTimestampGenerator(TcpTimestampGenerator);

impl TcpTimestampGenerator {
    /// [port, NT1] the generator's value; trusted.
    #[verifier::external_body]
    pub fn call(&self) -> u32 {
        (self.0)()
    }
}

/// [N2] `x` reduced to the `i32` range modulo 2^32: what `wrapping_add` / `wrapping_sub` compute.
pub open spec fn wrap32(x: int) -> i32 {
    (if x > i32::MAX { x - 0x1_0000_0000 } else if x < i32::MIN { x + 0x1_0000_0000 } else { x }) as i32
}

/// A TCP sequence number.
///
/// A sequence number is a monotonically advancing integer modulo 2<sup>32</sup>.
/// Sequence numbers do not have a discontiguity when compared pairwise across a signed overflow.
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`; [port, T3] `Default` written out below
pub struct SeqNumber(pub i32);

// [port, T3] `#[derive(Default)]` written out: vstd specifies no derived `Default`, so the value (0,
// what the derive produces for an `i32`) is stated.
impl Default for SeqNumber {
    fn default() -> (r: SeqNumber)
        ensures r.0 == 0,
    {
        SeqNumber(0)
    }
}

impl SeqNumber {
    pub fn max(self, rhs: Self) -> (r: Self)
        ensures r == (if wrap32(self.0 - rhs.0) > 0 { self } else { rhs }), // [N2]
    {
        if self > rhs { self } else { rhs }
    }

    pub fn min(self, rhs: Self) -> (r: Self)
        ensures r == (if wrap32(self.0 - rhs.0) < 0 { self } else { rhs }), // [N2]
    {
        if self < rhs { self } else { rhs }
    }
}

} // verus! [port, T8]

impl fmt::Display for SeqNumber {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.0 as u32)
    }
}

#[cfg(feature = "defmt")]
impl defmt::Format for SeqNumber {
    fn format(&self, fmt: defmt::Formatter) {
        defmt::write!(fmt, "{}", self.0 as u32);
    }
}

verus! { // [port, T8]

impl ops::Add<usize> for SeqNumber {
    type Output = SeqNumber;

    fn add(self, rhs: usize) -> SeqNumber {
        if rhs > i32::MAX as usize {
            panic!("attempt to add to sequence number with unsigned overflow")
        }
        SeqNumber(self.0.wrapping_add(rhs as i32))
    }
}

// [N2] panics unless `rhs <= i32::MAX`; then wraps.
impl vstd::std_specs::ops::AddSpecImpl<usize> for SeqNumber {
    open spec fn obeys_add_spec() -> bool { true }
    open spec fn add_req(self, rhs: usize) -> bool { rhs <= i32::MAX }
    open spec fn add_spec(self, rhs: usize) -> SeqNumber { SeqNumber(wrap32(self.0 + rhs)) }
}

impl ops::Sub<usize> for SeqNumber {
    type Output = SeqNumber;

    fn sub(self, rhs: usize) -> SeqNumber {
        if rhs > i32::MAX as usize {
            panic!("attempt to subtract to sequence number with unsigned overflow")
        }
        SeqNumber(self.0.wrapping_sub(rhs as i32))
    }
}

// [N2] panics unless `rhs <= i32::MAX`; then wraps.
impl vstd::std_specs::ops::SubSpecImpl<usize> for SeqNumber {
    open spec fn obeys_sub_spec() -> bool { true }
    open spec fn sub_req(self, rhs: usize) -> bool { rhs <= i32::MAX }
    open spec fn sub_spec(self, rhs: usize) -> SeqNumber { SeqNumber(wrap32(self.0 - rhs)) }
}

impl ops::AddAssign<usize> for SeqNumber {
    fn add_assign(&mut self, rhs: usize) {
        *self = *self + rhs;
    }
}

// [N2]
impl vstd::std_specs::ops::AddAssignSpecImpl<usize> for SeqNumber {
    open spec fn obeys_add_assign_spec() -> bool { true }
    open spec fn add_assign_req(&self, rhs: usize) -> bool { rhs <= i32::MAX }
    open spec fn add_assign_spec(&self, rhs: usize) -> &SeqNumber { &SeqNumber(wrap32(self.0 + rhs)) }
}

impl ops::Sub for SeqNumber {
    type Output = usize;

    fn sub(self, rhs: SeqNumber) -> usize {
        let result = self.0.wrapping_sub(rhs.0);
        if result < 0 {
            panic!("attempt to subtract sequence numbers with underflow")
        }
        result as usize
    }
}

// [N2] panics unless the wrapped difference is non-negative (the half-space ahead of `rhs`).
impl vstd::std_specs::ops::SubSpecImpl<SeqNumber> for SeqNumber {
    open spec fn obeys_sub_spec() -> bool { true }
    open spec fn sub_req(self, rhs: SeqNumber) -> bool { wrap32(self.0 - rhs.0) >= 0 }
    open spec fn sub_spec(self, rhs: SeqNumber) -> usize { wrap32(self.0 - rhs.0) as usize }
}

impl cmp::PartialOrd for SeqNumber {
    fn partial_cmp(&self, other: &SeqNumber) -> Option<cmp::Ordering> {
        self.0.wrapping_sub(other.0).partial_cmp(&0)
    }
}

// [N2] serial-number order: the sign of the wrapped difference.
impl vstd::std_specs::cmp::PartialOrdSpecImpl for SeqNumber {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &SeqNumber) -> Option<cmp::Ordering> {
        let d = wrap32(self.0 - other.0);
        if d < 0 { Some(cmp::Ordering::Less) } else if d == 0 { Some(cmp::Ordering::Equal) } else { Some(cmp::Ordering::Greater) }
    }
}


mod field {
    #![allow(non_snake_case)]

    use crate::ports::smoltcp::wire::field::*;

    pub const SRC_PORT: Field = 0..2;
    pub const DST_PORT: Field = 2..4;
    pub const SEQ_NUM: Field = 4..8;
    pub const ACK_NUM: Field = 8..12;
    pub const FLAGS: Field = 12..14;
    pub const WIN_SIZE: Field = 14..16;
    pub const CHECKSUM: Field = 16..18;
    pub const URGENT: Field = 18..20;

    pub const fn OPTIONS(length: u8) -> Field {
        URGENT.end..(length as usize)
    }

    pub const FLG_FIN: u16 = 0x001;
    pub const FLG_SYN: u16 = 0x002;
    pub const FLG_RST: u16 = 0x004;
    pub const FLG_PSH: u16 = 0x008;
    pub const FLG_ACK: u16 = 0x010;
    pub const FLG_URG: u16 = 0x020;
    pub const FLG_ECE: u16 = 0x040;
    pub const FLG_CWR: u16 = 0x080;
    pub const FLG_NS: u16 = 0x100;

    pub const OPT_END: u8 = 0x00;
    pub const OPT_NOP: u8 = 0x01;
    pub const OPT_MSS: u8 = 0x02;
    pub const OPT_WS: u8 = 0x03;
    pub const OPT_SACKPERM: u8 = 0x04;
    pub const OPT_SACKRNG: u8 = 0x05;
    pub const OPT_TSTAMP: u8 = 0x08;
}

pub const HEADER_LEN: usize = field::URGENT.end;


/// The possible control flags of a Transmission Control Protocol packet.
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum Control {
    None,
    Psh,
    Syn,
    Fin,
    Rst,
}

#[allow(clippy::len_without_is_empty)]
impl Control {
    /// Return the length of a control flag, in terms of sequence space.
    pub const fn len(self) -> (r: usize)
        ensures r == (if self == Control::Syn || self == Control::Fin { 1usize } else { 0usize }), // [N2]
    {
        match self {
            Control::Syn | Control::Fin => 1,
            _ => 0,
        }
    }

    /// Turn the PSH flag into no flag, and keep the rest as-is.
    pub const fn quash_psh(self) -> (r: Control)
        ensures r == (if self == Control::Psh { Control::None } else { self }), // [N2]
    {
        match self {
            Control::Psh => Control::None,
            _ => self,
        }
    }
}

/// A high-level representation of a Transmission Control Protocol packet.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct Repr<'a> {
    pub src_port: u16,
    pub dst_port: u16,
    pub control: Control,
    pub seq_number: SeqNumber,
    pub ack_number: Option<SeqNumber>,
    pub window_len: u16,
    pub window_scale: Option<u8>,
    pub max_seg_size: Option<u16>,
    pub sack_permitted: bool,
    pub sack_ranges: [Option<(u32, u32)>; 3],
    pub timestamp: Option<TcpTimestampRepr>,
    pub payload: &'a [u8],
}

// [port, NT1] `pub type TcpTimestampGenerator = fn() -> u32;` is the newtype declared above.

#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
pub struct TcpTimestampRepr {
    pub tsval: u32,
    pub tsecr: u32,
}

impl TcpTimestampRepr {
    pub fn new(tsval: u32, tsecr: u32) -> Self {
        Self { tsval, tsecr }
    }

    pub fn generate_reply(&self, generator: Option<TcpTimestampGenerator>) -> Option<Self> {
        Self::generate_reply_with_tsval(generator, self.tsval)
    }

    pub fn generate_reply_with_tsval(
        generator: Option<TcpTimestampGenerator>,
        tsval: u32,
    ) -> Option<Self> {
        Some(Self::new(generator?.call(), tsval)) // [port, NT1] `generator?()`
    }
}

impl<'a> Repr<'a> {

    /// Return the length of a header that will be emitted from this high-level representation.
    ///
    /// This should be used for buffer space calculations.
    /// The TCP header length is a multiple of 4.
    pub fn header_len(&self) -> (r: usize)
        ensures 20 <= r <= 68, // [N2] 20 + 4 + 3 + 2 + 10 + (3 * 8 + 2), rounded up to a multiple of 4
    {
        let mut length = field::URGENT.end;
        if self.max_seg_size.is_some() {
            length += 4
        }
        if self.window_scale.is_some() {
            length += 3
        }
        if self.sack_permitted {
            length += 2;
        }
        if self.timestamp.is_some() {
            length += 10;
        }
        // [port, T3] `self.sack_ranges.iter().map(|o| o.map(|_| 8).unwrap_or(0)).sum()` as a loop
        let mut sack_range_len: usize = 0;
        let mut i = 0;
        while i < 3
            invariant i <= 3, sack_range_len <= 8 * i,
            decreases 3 - i,
        {
            if self.sack_ranges[i].is_some() {
                sack_range_len += 8;
            }
            i += 1;
        }
        if sack_range_len > 0 {
            length += sack_range_len + 2;
        }
        if !length.is_multiple_of(4) {
            length += 4 - length % 4;
        }
        length
    }

    /// Return the length of a packet that will be emitted from this high-level representation.
    pub fn buffer_len(&self) -> usize
        requires self.payload.len() <= usize::MAX - 68, // [N2]
    {
        self.header_len() + self.payload.len()
    }


    /// Return the length of the segment, in terms of sequence space.
    pub const fn segment_len(&self) -> (r: usize)
        requires self.payload.len() < usize::MAX, // [N2]
        ensures r == self.payload.len() + (if self.control == Control::Syn || self.control == Control::Fin { 1int } else { 0int }),
    {
        self.payload.len() + self.control.len()
    }

    /// Return whether the segment has no flags set (except PSH) and no data.
    pub const fn is_empty(&self) -> (r: bool)
        ensures r == (self.payload@.len() == 0 && (self.control == Control::None || self.control == Control::Psh)), // [N3]
    {
        match self.control {
            _ if !self.payload.is_empty() => false,
            Control::Syn | Control::Fin | Control::Rst => false,
            Control::None | Control::Psh => true,
        }
    }
}

} // verus! [port, T8]

impl<'a> fmt::Display for Repr<'a> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "TCP src={} dst={}", self.src_port, self.dst_port)?;
        match self.control {
            Control::Syn => write!(f, " syn")?,
            Control::Fin => write!(f, " fin")?,
            Control::Rst => write!(f, " rst")?,
            Control::Psh => write!(f, " psh")?,
            Control::None => (),
        }
        write!(f, " seq={}", self.seq_number)?;
        if let Some(ack_number) = self.ack_number {
            write!(f, " ack={ack_number}")?;
        }
        write!(f, " win={}", self.window_len)?;
        write!(f, " len={}", self.payload.len())?;
        if let Some(max_seg_size) = self.max_seg_size {
            write!(f, " mss={max_seg_size}")?;
        }
        Ok(())
    }
}

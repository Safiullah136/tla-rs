//! [port, Q2, own] Specifications of what the verified core calls outside itself: the codec's `VarInt` (trusted
//! support, carried verbatim in `varint.rs`) and the std operations vstd does not specify (T7). Each is stated once
//! for the crate.
use std::collections::VecDeque;

use vstd::prelude::*;

use crate::ports::quinn::{VarInt, VarIntBoundsExceeded};

verus! {

// ---- `VarInt` (varint.rs): an integer below 2^62

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExVarInt(VarInt);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExVarIntBoundsExceeded(VarIntBoundsExceeded);

/// The integer a `VarInt` holds.
pub uninterp spec fn vi(v: VarInt) -> u64;

pub open spec fn varint_bound() -> u64 {
    0x4000_0000_0000_0000u64
}

/// `VarInt::from_u64`: succeeds iff `x < 2^62` (varint.rs).
pub assume_specification[ VarInt::from_u64 ](x: u64) -> (r: Result<VarInt, VarIntBoundsExceeded>)
    ensures
        x < varint_bound() ==> (r matches Ok(v) && vi(v) == x),
        x >= varint_bound() ==> r is Err;

/// `VarInt::from_u64_unchecked` (unsafe: the caller ensures `x < 2^62`).
pub assume_specification[ VarInt::from_u64_unchecked ](x: u64) -> (r: VarInt)
    requires x < varint_bound(),
    ensures vi(r) == x;

/// `VarInt::into_inner`.
pub assume_specification[ VarInt::into_inner ](v: VarInt) -> (r: u64)
    ensures r == vi(v);

/// `VarInt::size`: the length of the encoding, 1 to 8 bytes; it panics on a value of 2^62 or more, which no
/// `VarInt` holds.
pub assume_specification[ VarInt::size ](v: VarInt) -> (r: usize)
    ensures 1 <= r <= 8;

/// `u64::from(VarInt)`.
pub assume_specification[ <u64 as From<VarInt>>::from ](v: VarInt) -> (r: u64)
    ensures r == vi(v);

// ---- the frames the core reads (frame.rs)

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStreamId(crate::ports::quinn::StreamId);

#[verifier::external_type_specification]
pub struct ExStreamMeta(crate::ports::quinn::frame::StreamMeta);

/// A `VarInt` holds a value below 2^62 (the constructors' contract).
pub broadcast proof fn axiom_varint_bound(v: VarInt)
    ensures #[trigger] vi(v) < varint_bound(),
{
    admit();
}

// ---- std's `VecDeque` (T7)

#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<T, A: core::alloc::Allocator>[ VecDeque::<T, A>::front_mut ](d: &mut VecDeque<T, A>) -> (r: Option<&mut T>)
    ensures
        old(d)@.len() == 0 ==> r is None && final(d)@ == old(d)@,
        old(d)@.len() > 0 ==> (r matches Some(x) && *x == old(d)@[0] && final(d)@ == old(d)@.update(0, *final(x)));

pub assume_specification<T, A: core::alloc::Allocator>[ VecDeque::<T, A>::capacity ](d: &VecDeque<T, A>) -> (r: usize)
    ensures r >= d@.len();

#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub assume_specification<T, A: core::alloc::Allocator>[ VecDeque::<T, A>::shrink_to_fit ](d: &mut VecDeque<T, A>)
    ensures final(d)@ == old(d)@;

} // verus!

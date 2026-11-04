//! [port, Q2, own] Specifications of what the verified core calls outside itself: the codec's `VarInt` (trusted
//! support, carried verbatim in `varint.rs`) and the std operations vstd does not specify (T7). Each is stated once
//! for the crate.
use std::collections::VecDeque;

use vstd::prelude::*;

use crate::ports::quinn::{TransportError, VarInt, VarIntBoundsExceeded};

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
pub struct ExStreamMeta(crate::ports::quinn::frame::StreamMeta);

#[verifier::external_type_specification]
pub struct ExStream(crate::ports::quinn::frame::Stream);

#[verifier::external_type_specification]
pub struct ExStopSending(crate::ports::quinn::frame::StopSending);

/// `VarInt::from(u32)` (varint.rs).
pub assume_specification[ <VarInt as From<u32>>::from ](x: u32) -> (r: VarInt)
    ensures vi(r) == x as u64;

/// `StreamId` (a `u64` with derived `Eq` and `Hash`) obeys the hash-table key model, and std's default hasher builds
/// valid hashers (the shim's `FxHashMap` is std's `HashMap`).
pub broadcast proof fn axiom_stream_id_key_model()
    ensures
        #[trigger] vstd::std_specs::hash::obeys_key_model::<crate::ports::quinn::StreamId>(),
{
    admit();
}

// ---- the transport error (transport_error.rs): its constructors, by RFC 9000 error code (§20.1)

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTransportError(TransportError);

/// The error code a `TransportError` carries.
pub uninterp spec fn te_code(e: TransportError) -> u64;

pub assume_specification<T: Into<String>>[ TransportError::INTERNAL_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x1;

pub assume_specification<T: Into<String>>[ TransportError::FLOW_CONTROL_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x3;

pub assume_specification<T: Into<String>>[ TransportError::STREAM_LIMIT_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x4;

pub assume_specification<T: Into<String>>[ TransportError::STREAM_STATE_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x5;

pub assume_specification<T: Into<String>>[ TransportError::FINAL_SIZE_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x6;

pub assume_specification<T: Into<String>>[ TransportError::FRAME_ENCODING_ERROR::<T> ](reason: T) -> (r: TransportError)
    ensures te_code(r) == 0x7;

// ---- std collections and combinators (T7)

// `HashMap::get_mut` is specified crate-wide in `ports::raftrs::shims` (with `key_of`/`axiom_key_of`).

/// `Option::flatten`.
pub assume_specification<T>[ Option::<Option<T>>::flatten ](o: Option<Option<T>>) -> (r: Option<T>)
    ensures r == (match o { Some(x) => x, None => None });

/// `Result::inspect_err`: calls `f` on the error, returns the result unchanged.
pub assume_specification<T, E, F: FnOnce(&E)>[ Result::<T, E>::inspect_err ](r: Result<T, E>, f: F) -> (ret: Result<T, E>)
    requires r matches Err(e) ==> f.requires((&e,)),
    ensures ret == r;

/// Overwriting a key a map already holds leaves its domain (proved).
pub broadcast proof fn lemma_insert_existing_dom<K, V>(m: Map<K, V>, k: K, v: V)
    requires m.contains_key(k),
    ensures #[trigger] m.insert(k, v).dom() == m.dom(),
{
    assert(m.insert(k, v).dom() =~= m.dom());
}

// ---- std integers (T7)

/// `u64::pow`, within range (the core uses it for the constant `2u64.pow(62)`).
pub assume_specification[ <u64>::pow ](x: u64, exp: u32) -> (r: u64)
    requires vstd::arithmetic::power::pow(x as int, exp as nat) <= u64::MAX,
    ensures r == vstd::arithmetic::power::pow(x as int, exp as nat);

/// 2^62, the `VarInt` bound, as the core writes it.
pub proof fn lemma_pow_2_62()
    ensures vstd::arithmetic::power::pow(2, 62) == varint_bound() as int,
{
    vstd::arithmetic::power2::lemma2_to64_rest();
    vstd::arithmetic::power::lemma_pow_positive(2, 62);
}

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

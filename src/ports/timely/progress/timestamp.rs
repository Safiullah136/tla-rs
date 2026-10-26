//! Port of timely-dataflow `timely/src/progress/timestamp.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! A partially ordered measure of progress at each timely dataflow location.

use std::fmt::Debug;
use std::any::Any;
use std::default::Default;

use crate::ports::timely::shims::ExchangeData;
use crate::ports::timely::order::PartialOrder;
use crate::ports::timely::order::{TotalOrder, Empty};
use vstd::prelude::*;

// [port, D2] Inside `verus!` (ledger: docs/ghost-log/timely/port-audit.md §4.3).
verus! {

/// A composite trait for types that serve as timestamps in timely dataflow.
///
/// By implementing this trait, you promise that the type's [PartialOrder] implementation
/// is compatible with [Ord], such that if `a.less_equal(b)` then `a <= b`.
pub trait Timestamp: Clone+Eq+PartialOrder+Ord+Debug+Any+ExchangeData {
    /// A type summarizing action on a timestamp along a dataflow path.
    type Summary : PathSummary<Self> + 'static;
    /// A unique minimum value in our partial order.
    ///
    /// This value will often be used as an initial value, and should be cheap to construct.
    // [D7] its value, for contracts (`Refines::to_inner` of `Product`)
    spec fn spec_minimum() -> Self;
    fn minimum() -> (r: Self)
        ensures r == Self::spec_minimum();
}

/// A summary of how a timestamp advances along a timely dataflow path.
pub trait PathSummary<T> : Clone+Eq+PartialOrder+Debug+Default {
    /// [D3] The action of the summary on a timestamp, as a total specification (the
    /// integer instances saturate where `results_in` returns `None`: G3). `results_in`
    /// returns it whenever it returns at all, for the types that obey the spec.
    spec fn spec_results_in(&self, src: T) -> T;
    /// [D3] The composition of two summaries, as a total specification.
    spec fn spec_followed_by(&self, other: &Self) -> Self;
    /// [D3] The identity summary (`Default::default()`).
    spec fn spec_zero() -> Self;
    /// [D3] Whether `results_in` / `followed_by` are specified by the two functions above.
    spec fn obeys_summary_spec() -> bool;
    /// Advances a timestamp according to the timestamp actions on the path.
    ///
    /// The path may advance the timestamp sufficiently that it is no longer valid, for example if
    /// incrementing fields would result in integer overflow. In this case, `results_in` should
    /// return `None`.
    ///
    /// The `feedback` operator, apparently the only point where timestamps are actually incremented
    /// in computation, uses this method and will drop messages with timestamps that when advanced
    /// result in `None`. Ideally, all other timestamp manipulation should behave similarly.
    ///
    /// This function must be monotonic increasing in both inputs.
    /// If `s1.less_equal(&s2)` then for all `t` we have `s1.results_in(&t).less_equal(&s2.results_in(&t))`.
    /// If `t1.less_equal(&t2)` then for all `s` we have `s.results_in(&t1).less_equal(&s.results_in(&t2))`.
    ///
    /// Note that `Self::default()` is expected to behave as an "empty" or "noop" summary, such that
    /// `Self::default().results_in(&t) == Some(t)`. The default summary does not need to be a minimal
    /// summary, in that summaries are technically permitted to walk timestamps backwards. Care should
    /// be used when doing this to avoid potentially cyclic dataflows without strict timestamp advancement.
    ///
    /// # Examples
    /// ```
    /// use timely::progress::timestamp::PathSummary;
    ///
    /// let timestamp = 3;
    ///
    /// let summary1 = 5;
    /// let summary2 = usize::MAX - 2;
    ///
    /// assert_eq!(summary1.results_in(&timestamp), Some(8));
    /// assert_eq!(summary2.results_in(&timestamp), None);
    /// ```
    fn results_in(&self, src: &T) -> (r: Option<T>)
        ensures Self::obeys_summary_spec() && r is Some ==> r.unwrap() == self.spec_results_in(*src);
    /// Composes this path summary with another path summary.
    ///
    /// It is possible that the two composed paths result in an invalid summary, for example when
    /// integer additions overflow. If it is correct that all timestamps moved along these paths
    /// would also result in overflow and be discarded, `followed_by` can return `None`. It is very
    /// important that this not be used casually, as this does not prevent the actual movement of
    /// data.
    ///
    /// Calling `results_in` on the composed summary should behave the same as though the two
    /// summaries were applied to the argument in order.
    ///
    /// # Examples
    /// ```
    /// use timely::progress::timestamp::PathSummary;
    ///
    /// let summary1 = 5;
    /// let summary2 = usize::MAX - 3;
    ///
    /// assert_eq!(summary1.followed_by(&summary2), None);
    ///
    /// let time = 10;
    /// let summary2 = 15;
    /// assert_eq!(
    ///     // Applying the composed summary...
    ///     summary1.followed_by(&summary2).and_then(|s| s.results_in(&time)),
    ///     // ...has the same result as applying the two summaries in sequence.
    ///     summary1.results_in(&time).and_then(|t| summary2.results_in(&t)),
    /// );
    ///
    /// ```
    fn followed_by(&self, other: &Self) -> (r: Option<Self>)
        ensures Self::obeys_summary_spec() && r is Some ==> r.unwrap() == self.spec_followed_by(other);
}

// [port, D2, T15] The unit type `()` cannot implement a Verus trait with a
// `Clone` supertrait (Verus's trait checker knows no `Clone` for `()`, and
// `assume_specification` cannot name core's built-in impl), so the root
// scope's timestamp is the unit struct `Root` in the port. It is `()` in
// every other respect: one value, `Debug` prints `()`, the summary is itself.
#[derive(Copy, Hash, Eq, PartialEq, Default, Ord, PartialOrd)]
pub struct Root;

impl Clone for Root {
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        Root
    }
}

// [D3, G9] The derived `PartialEq` of the unit struct: always equal.
impl vstd::std_specs::cmp::PartialEqSpecImpl for Root {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { true }
}

// [D3, G9] The derived `PartialOrd` / `Ord` of the unit struct: always equal.
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Root {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> { Some(core::cmp::Ordering::Equal) }
}
impl vstd::std_specs::cmp::OrdSpecImpl for Root {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering { core::cmp::Ordering::Equal }
}

impl PartialOrder for Root {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { true }
    open spec fn spec_less_than(&self, other: &Self) -> bool { false }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { false }
    #[inline] fn less_equal(&self, other: &Self) -> bool { true }
}
impl TotalOrder for Root { }
impl Empty for Root { }

impl Timestamp for Root { type Summary = Root; open spec fn spec_minimum() -> Self { Root } fn minimum() -> Self { Root }}
impl PathSummary<Root> for Root {
    open spec fn spec_results_in(&self, src: Root) -> Root { Root }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { Root }
    open spec fn spec_zero() -> Self { Root }
    open spec fn obeys_summary_spec() -> bool { true }
    #[inline] fn results_in(&self, _src: &Root) -> Option<Root> { Some(Root) }
    #[inline] fn followed_by(&self, _other: &Root) -> Option<Root> { Some(Root) }
}

/// Implements [`Timestamp`] and [`PathSummary`] for types with a `checked_add` method.
// [port, D3] The integer timestamps, written out (a `macro_rules!` body cannot carry the
// trait's `spec fn` items); each is the original `implement_timestamp_add!` instance plus its
// spec. The specification of the summary action is the saturating sum (total, where
// `checked_add` returns `None`); `u32`, `u64` and `usize` obey it (the proofs are in
// `alpha.rs`), the other widths and the signed types do not claim to (a negative summary
// breaks the zero-is-least law the dataflow needs).
// [port, D7, T29] `implement_timestamp!` written out per type: a `macro_rules!` body cannot carry
// the trait's `spec fn spec_minimum`.
impl Timestamp for usize {
    type Summary = usize;
    open spec fn spec_minimum() -> Self { usize::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for u128 {
    type Summary = u128;
    open spec fn spec_minimum() -> Self { u128::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for u64 {
    type Summary = u64;
    open spec fn spec_minimum() -> Self { u64::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for u32 {
    type Summary = u32;
    open spec fn spec_minimum() -> Self { u32::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for u16 {
    type Summary = u16;
    open spec fn spec_minimum() -> Self { u16::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for u8 {
    type Summary = u8;
    open spec fn spec_minimum() -> Self { u8::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for isize {
    type Summary = isize;
    open spec fn spec_minimum() -> Self { isize::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for i128 {
    type Summary = i128;
    open spec fn spec_minimum() -> Self { i128::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for i64 {
    type Summary = i64;
    open spec fn spec_minimum() -> Self { i64::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for i32 {
    type Summary = i32;
    open spec fn spec_minimum() -> Self { i32::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for i16 {
    type Summary = i16;
    open spec fn spec_minimum() -> Self { i16::MIN }
    fn minimum() -> Self { Self::MIN }
}
impl Timestamp for i8 {
    type Summary = i8;
    open spec fn spec_minimum() -> Self { i8::MIN }
    fn minimum() -> Self { Self::MIN }
}

impl PathSummary<usize> for usize {
    open spec fn spec_results_in(&self, src: usize) -> usize { if *self + src > usize::MAX { usize::MAX } else { (*self + src) as usize } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > usize::MAX { usize::MAX } else { (*self + *other) as usize } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { true }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &usize) -> Option<usize> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &usize) -> Option<usize> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<u128> for u128 {
    open spec fn spec_results_in(&self, src: u128) -> u128 { if *self + src > u128::MAX { u128::MAX } else { (*self + src) as u128 } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > u128::MAX { u128::MAX } else { (*self + *other) as u128 } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { false }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &u128) -> Option<u128> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &u128) -> Option<u128> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<u64> for u64 {
    open spec fn spec_results_in(&self, src: u64) -> u64 { if *self + src > u64::MAX { u64::MAX } else { (*self + src) as u64 } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > u64::MAX { u64::MAX } else { (*self + *other) as u64 } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { true }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &u64) -> Option<u64> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &u64) -> Option<u64> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<u32> for u32 {
    open spec fn spec_results_in(&self, src: u32) -> u32 { if *self + src > u32::MAX { u32::MAX } else { (*self + src) as u32 } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > u32::MAX { u32::MAX } else { (*self + *other) as u32 } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { true }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &u32) -> Option<u32> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &u32) -> Option<u32> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<u16> for u16 {
    open spec fn spec_results_in(&self, src: u16) -> u16 { if *self + src > u16::MAX { u16::MAX } else { (*self + src) as u16 } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > u16::MAX { u16::MAX } else { (*self + *other) as u16 } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { false }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &u16) -> Option<u16> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &u16) -> Option<u16> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<u8> for u8 {
    open spec fn spec_results_in(&self, src: u8) -> u8 { if *self + src > u8::MAX { u8::MAX } else { (*self + src) as u8 } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > u8::MAX { u8::MAX } else { (*self + *other) as u8 } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { false }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &u8) -> Option<u8> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &u8) -> Option<u8> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<isize> for isize {
    open spec fn spec_results_in(&self, src: isize) -> isize { if *self + src > isize::MAX { isize::MAX } else if *self + src < isize::MIN { isize::MIN } else { (*self + src) as isize } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > isize::MAX { isize::MAX } else if *self + *other < isize::MIN { isize::MIN } else { (*self + *other) as isize } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { false }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &isize) -> Option<isize> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &isize) -> Option<isize> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<i128> for i128 {
    open spec fn spec_results_in(&self, src: i128) -> i128 { if *self + src > i128::MAX { i128::MAX } else if *self + src < i128::MIN { i128::MIN } else { (*self + src) as i128 } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > i128::MAX { i128::MAX } else if *self + *other < i128::MIN { i128::MIN } else { (*self + *other) as i128 } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { false }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &i128) -> Option<i128> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &i128) -> Option<i128> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<i64> for i64 {
    open spec fn spec_results_in(&self, src: i64) -> i64 { if *self + src > i64::MAX { i64::MAX } else if *self + src < i64::MIN { i64::MIN } else { (*self + src) as i64 } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > i64::MAX { i64::MAX } else if *self + *other < i64::MIN { i64::MIN } else { (*self + *other) as i64 } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { false }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &i64) -> Option<i64> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &i64) -> Option<i64> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<i32> for i32 {
    open spec fn spec_results_in(&self, src: i32) -> i32 { if *self + src > i32::MAX { i32::MAX } else if *self + src < i32::MIN { i32::MIN } else { (*self + src) as i32 } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > i32::MAX { i32::MAX } else if *self + *other < i32::MIN { i32::MIN } else { (*self + *other) as i32 } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { false }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &i32) -> Option<i32> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &i32) -> Option<i32> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<i16> for i16 {
    open spec fn spec_results_in(&self, src: i16) -> i16 { if *self + src > i16::MAX { i16::MAX } else if *self + src < i16::MIN { i16::MIN } else { (*self + src) as i16 } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > i16::MAX { i16::MAX } else if *self + *other < i16::MIN { i16::MIN } else { (*self + *other) as i16 } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { false }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &i16) -> Option<i16> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &i16) -> Option<i16> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}
impl PathSummary<i8> for i8 {
    open spec fn spec_results_in(&self, src: i8) -> i8 { if *self + src > i8::MAX { i8::MAX } else if *self + src < i8::MIN { i8::MIN } else { (*self + src) as i8 } }
    open spec fn spec_followed_by(&self, other: &Self) -> Self { if *self + *other > i8::MAX { i8::MAX } else if *self + *other < i8::MIN { i8::MIN } else { (*self + *other) as i8 } }
    open spec fn spec_zero() -> Self { 0 }
    open spec fn obeys_summary_spec() -> bool { false }
    // [port, D2, T8] `checked_add` has no vstd spec: the shim's `CheckedAdd` (the same result).
    #[inline]
    fn results_in(&self, src: &i8) -> Option<i8> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *src) }
    #[inline]
    fn followed_by(&self, other: &i8) -> Option<i8> { crate::ports::timely::shims::num::CheckedAdd::checked_add_(*self, *other) }
}


} // verus!

// [port, D2 / D3, T15] `Duration` is not a timestamp in the port: Verus knows neither its `Clone`
// nor `checked_add`, and an impl outside `verus!` cannot carry the traits' `spec fn` items. timely
// uses `Duration` timestamps in examples and logging only (the original's two impls: 10 lines).

pub use self::refines::Refines;
mod refines {

    use crate::ports::timely::progress::Timestamp;
    use vstd::prelude::*;

    verus! {

    /// Conversion between pointstamp types.
    ///
    /// This trait is central to nested scopes, for which the inner timestamp must be
    /// related to the outer timestamp. These methods define those relationships.
    ///
    /// It would be ideal to use Rust's From and Into traits, but they seem to be messed
    /// up due to coherence: we can't implement `Into` because it induces a from implementation
    /// we can't control.
    pub trait Refines<T: Timestamp> : Timestamp {
        /// [D7] `to_outer` as a function, for contracts (the scope's output report).
        spec fn spec_to_outer(self) -> T;
        /// [D7] `to_inner` and `summarize` as functions, and whether `to_inner` / `summarize` are
        /// specified by them (the identity and `Product`; the integers refining `Root` do not claim to).
        spec fn spec_to_inner(other: T) -> Self;
        spec fn spec_summarize(path: <Self as Timestamp>::Summary) -> <T as Timestamp>::Summary;
        spec fn obeys_refines_spec() -> bool;
        /// Converts the outer timestamp to an inner timestamp.
        fn to_inner(other: T) -> (r: Self)
            ensures Self::obeys_refines_spec() ==> r == Self::spec_to_inner(other);
        /// Converts the inner timestamp to an outer timestamp.
        fn to_outer(self) -> (r: T)
            ensures r == self.spec_to_outer();
        /// Summarizes an inner path summary as an outer path summary.
        ///
        /// It is crucial for correctness that the result of this summarization's `results_in`
        /// method is equivalent to `|time| path.results_in(time.to_inner()).to_outer()`, or
        /// at least produces times less or equal to that result.
        fn summarize(path: <Self as Timestamp>::Summary) -> (r: <T as Timestamp>::Summary)
            ensures Self::obeys_refines_spec() ==> r == Self::spec_summarize(path);
    }

    /// All types "refine" themselves,
    impl<T: Timestamp> Refines<T> for T {
        open spec fn spec_to_outer(self) -> T { self }
        open spec fn spec_to_inner(other: T) -> T { other }
        open spec fn spec_summarize(path: <T as Timestamp>::Summary) -> <T as Timestamp>::Summary { path }
        open spec fn obeys_refines_spec() -> bool { true }
        fn to_inner(other: T) -> T { other }
        fn to_outer(self) -> T { self }
        fn summarize(path: <T as Timestamp>::Summary) -> <T as Timestamp>::Summary { path }
    }

    /// Implements `Refines<()>` for most types.
    ///
    /// We have a macro here because a blanket implement would conflict with the "refines self"
    /// blanket implementation just above. Waiting on specialization to fix that, I guess.
    // [port, D2, T15] `()` → `Root` (above); [T3] `_` parameters named.
    // [port, D7, T25] `implement_refines_empty!` written out per type: a `macro_rules!` body cannot
    // carry the trait's `spec fn` item (`spec_to_outer`), as for the integer timestamps (D3).
    impl Refines<super::Root> for usize {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> usize { arbitrary() }
        open spec fn spec_summarize(_path: <usize as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> usize { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <usize as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for u128 {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> u128 { arbitrary() }
        open spec fn spec_summarize(_path: <u128 as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> u128 { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <u128 as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for u64 {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> u64 { arbitrary() }
        open spec fn spec_summarize(_path: <u64 as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> u64 { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <u64 as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for u32 {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> u32 { arbitrary() }
        open spec fn spec_summarize(_path: <u32 as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> u32 { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <u32 as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for u16 {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> u16 { arbitrary() }
        open spec fn spec_summarize(_path: <u16 as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> u16 { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <u16 as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for u8 {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> u8 { arbitrary() }
        open spec fn spec_summarize(_path: <u8 as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> u8 { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <u8 as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for isize {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> isize { arbitrary() }
        open spec fn spec_summarize(_path: <isize as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> isize { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <isize as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for i128 {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> i128 { arbitrary() }
        open spec fn spec_summarize(_path: <i128 as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> i128 { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <i128 as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for i64 {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> i64 { arbitrary() }
        open spec fn spec_summarize(_path: <i64 as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> i64 { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <i64 as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for i32 {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> i32 { arbitrary() }
        open spec fn spec_summarize(_path: <i32 as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> i32 { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <i32 as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for i16 {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> i16 { arbitrary() }
        open spec fn spec_summarize(_path: <i16 as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> i16 { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <i16 as Timestamp>::Summary) -> super::Root { super::Root }
    }
    impl Refines<super::Root> for i8 {
        open spec fn spec_to_outer(self) -> super::Root { super::Root }
        open spec fn spec_to_inner(_other: super::Root) -> i8 { arbitrary() }
        open spec fn spec_summarize(_path: <i8 as Timestamp>::Summary) -> super::Root { super::Root }
        open spec fn obeys_refines_spec() -> bool { false }
        fn to_inner(_other: super::Root) -> i8 { Default::default() }
        fn to_outer(self) -> super::Root { super::Root }
        fn summarize(_path: <i8 as Timestamp>::Summary) -> super::Root { super::Root }
    }


    } // verus!
}

// `Root` prints as `()`, which it stands for.
impl Debug for Root {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("()")
    }
}

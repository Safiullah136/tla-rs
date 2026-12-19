//! [D5 fork] The original's timestamp impls for `()` (the root timestamp timely runs with) and
//! `std::time::Duration` (the sequencer's, the barrier's and logging's), which the port leaves out
//! (T15: Verus sees neither type's `Clone`). Unverified (`#[verifier::external]`), bodies verbatim;
//! the spec members claim nothing (`obeys_*` false).
#![allow(missing_docs)]
use vstd::prelude::*;
use crate::ports::timely::order::{PartialOrder, TotalOrder};
use crate::ports::timely::progress::timestamp::{Timestamp, PathSummary, Refines};

verus! {

#[verifier::external]
impl Timestamp for () { type Summary = (); uninterp spec fn spec_minimum() -> Self; fn minimum() -> Self { } }

#[verifier::external]
impl PathSummary<()> for () {
    uninterp spec fn spec_results_in(&self, src: ()) -> ();
    uninterp spec fn spec_followed_by(&self, other: &Self) -> Self;
    uninterp spec fn spec_zero() -> Self;
    open spec fn obeys_summary_spec() -> bool { false }
    #[inline] fn results_in(&self, _src: &()) -> Option<()> { Some(()) }
    #[inline] fn followed_by(&self, _other: &()) -> Option<()> { Some(()) }
}

#[verifier::external]
impl PartialOrder for ::std::time::Duration {
    uninterp spec fn spec_less_equal(&self, other: &Self) -> bool;
    uninterp spec fn spec_less_than(&self, other: &Self) -> bool;
    open spec fn obeys_order_spec() -> bool { false }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}

#[verifier::external]
impl TotalOrder for ::std::time::Duration { }

#[verifier::external]
impl Timestamp for ::std::time::Duration {
    type Summary = ::std::time::Duration;
    uninterp spec fn spec_minimum() -> Self;
    fn minimum() -> Self { ::std::time::Duration::new(0, 0) }
}

#[verifier::external]
impl PathSummary<::std::time::Duration> for ::std::time::Duration {
    uninterp spec fn spec_results_in(&self, src: ::std::time::Duration) -> ::std::time::Duration;
    uninterp spec fn spec_followed_by(&self, other: &Self) -> Self;
    uninterp spec fn spec_zero() -> Self;
    open spec fn obeys_summary_spec() -> bool { false }
    #[inline]
    fn results_in(&self, src: &::std::time::Duration) -> Option<::std::time::Duration> { self.checked_add(*src) }
    #[inline]
    fn followed_by(&self, other: &::std::time::Duration) -> Option<::std::time::Duration> { self.checked_add(*other) }
}

} // verus!

/// The original's `implement_refines_empty!`: every timestamp refines the root `()`.
macro_rules! implement_refines_empty {
    ($($index_type:ty,)*) => ($(
        verus! {
        #[verifier::external]
        impl Refines<()> for $index_type {
            uninterp spec fn spec_to_outer(self) -> ();
            uninterp spec fn spec_to_inner(other: ()) -> Self;
            uninterp spec fn spec_summarize(path: <Self as Timestamp>::Summary) -> ();
            open spec fn obeys_refines_spec() -> bool { false }
            fn to_inner(_: ()) -> $index_type { Default::default() }
            fn to_outer(self) -> () { }
            fn summarize(_: <$index_type as Timestamp>::Summary) -> () { }
        }
        }
    )*)
}
implement_refines_empty!(usize, u128, u64, u32, u16, u8, isize, i128, i64, i32, i16, i8, ::std::time::Duration,);

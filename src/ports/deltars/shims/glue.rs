//! [DL1] Trusted specifications of the std functions the ported files call that vstd does not specify (T11). Each is
//! an assumption about std, listed in port-audit.md §4.
use vstd::prelude::*;

verus! {

pub assume_specification<T: Clone>[ <[T]>::to_vec ](s: &[T]) -> (r: Vec<T>)
    ensures
        r@.len() == s@.len(),
        forall|i: int| 0 <= i < s@.len() ==> vstd::pervasive::cloned::<T>(#[trigger] s@[i], r@[i]);

// `core::slice::from_ref` and `Arc::as_ref` are specified once for the crate (src/ports/timely/shims.rs,
// src/ports/openraft/shims/verus_glue.rs); these copies serve a stand-alone build of the port (`--cfg deltars_standalone`).
#[cfg(deltars_standalone)]
pub assume_specification<T>[ core::slice::from_ref ](x: &T) -> (r: &[T])
    ensures
        r@ == seq![*x];

#[cfg(deltars_standalone)]
pub assume_specification<T: ?Sized, A: std::alloc::Allocator>[ <std::sync::Arc<T, A> as AsRef<T>>::as_ref ](a: &std::sync::Arc<T, A>) -> &T;

/// What `Option::as_deref` returns: a function of its argument (the deref of the content, DL2).
pub uninterp spec fn spec_as_deref<T: core::ops::Deref>(o: &Option<T>) -> Option<&<T as core::ops::Deref>::Target>;

pub assume_specification<T: core::ops::Deref>[ Option::<T>::as_deref ](o: &Option<T>) -> (r: Option<&<T as core::ops::Deref>::Target>)
    ensures
        r.is_some() == o.is_some(),
        r == spec_as_deref(o),
;

} // verus!

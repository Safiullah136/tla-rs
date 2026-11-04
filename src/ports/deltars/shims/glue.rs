//! [DL1] Trusted specifications of the std functions the ported files call that vstd does not specify (T11). Each is
//! an assumption about std, listed in port-audit.md §4.
use vstd::prelude::*;

verus! {

pub assume_specification<T: Clone>[ <[T]>::to_vec ](s: &[T]) -> (r: Vec<T>)
    ensures
        r@.len() == s@.len(),
        forall|i: int| 0 <= i < s@.len() ==> vstd::pervasive::cloned::<T>(#[trigger] s@[i], r@[i]);

pub assume_specification<T>[ core::slice::from_ref ](x: &T) -> (r: &[T])
    ensures
        r@ == seq![*x];

} // verus!

//! [K2] Trusted specifications of std functions the port calls that vstd does not specify. Each is
//! the std function itself; the contract is the weakest the exec obligations need (K2 proves no
//! functional property of these calls).
use vstd::prelude::*;

verus! {

/// `Entry::or_insert_with`: the entry's value, inserted from `default()` when vacant.
pub assume_specification<'a, K, V, A: core::alloc::Allocator, F: FnOnce() -> V>[
    std::collections::hash_map::Entry::<'a, K, V, A>::or_insert_with
](e: std::collections::hash_map::Entry<'a, K, V, A>, default: F) -> &'a mut V;

} // verus!

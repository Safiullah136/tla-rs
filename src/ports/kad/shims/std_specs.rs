//! [K2] Trusted specifications of std functions the port calls that vstd does not specify. Each is
//! the std function itself; the contract is the weakest the exec obligations need (K2 proves no
//! functional property of these calls).
use vstd::prelude::*;

verus! {

/// `Entry::or_insert_with`: the entry's value, inserted from `default()` when vacant.
pub assume_specification<'a, K, V, A: core::alloc::Allocator, F: FnOnce() -> V>[
    std::collections::hash_map::Entry::<'a, K, V, A>::or_insert_with
](e: std::collections::hash_map::Entry<'a, K, V, A>, default: F) -> &'a mut V;

/// `Cow` reads through to the borrowed or owned value.
pub assume_specification<'a, 'b, B: ?Sized + ToOwned>[ <std::borrow::Cow<'a, B> as std::ops::Deref>::deref ](
    c: &'b std::borrow::Cow<'a, B>) -> &'b B;

/// `Cow::into_owned` yields the owned value (signature-level: the copy is not related to the
/// borrowed value here; no K2 obligation reads it).
pub assume_specification<'a, B: ?Sized + ToOwned>[ std::borrow::Cow::<'a, B>::into_owned ](
    c: std::borrow::Cow<'a, B>) -> <B as ToOwned>::Owned;

/// `Duration::from_secs`. Trusted (KG3): a duration of at most `u32::MAX` seconds (about 136 years)
/// can be added to a clock reading without overflow, which holds for std's and `web_time`'s `Instant`.
pub assume_specification[ std::time::Duration::from_secs ](secs: u64) -> (r: std::time::Duration)
    ensures secs <= u32::MAX ==> super::web_time::bounded_dur(r);

/// `Duration::as_secs` (signature-level in K2).
pub assume_specification[ std::time::Duration::as_secs ](d: &std::time::Duration) -> u64;

// `HashMap::get_mut` is specified once for the crate, in `ports::raftrs::shims` (an
// `assume_specification` is global); the kad port uses that one and its `axiom_key_of`.

/// `m.get_mut(k)` on a `BTreeMap`, which the pinned vstd does not specify (the rolling one does, so an
/// `assume_specification` here would clash there); the call sites use this forward (T9-call).
#[verifier::external_body]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn btree_get_mut<'a, Key: Ord, Value>(m: &'a mut std::collections::BTreeMap<Key, Value>, k: &Key)
    -> (result: Option<&'a mut Value>)
    ensures
        vstd::laws_cmp::obeys_cmp::<Key>() ==> match result {
            Some(v) => old(m)@.contains_key(*k) && *v == old(m)@[*k] && final(m)@ == old(m)@.insert(*k, *final(v)),
            None => !old(m)@.contains_key(*k) && final(m)@ == old(m)@,
        },
{
    m.get_mut(k)
}

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(H)]
pub struct ExBuildHasherDefault<H>(std::hash::BuildHasherDefault<H>);

/// `Vec::shrink_to_fit` releases spare capacity; the contents are unchanged.
pub assume_specification<T, A: core::alloc::Allocator>[ Vec::<T, A>::shrink_to_fit ](v: &mut Vec<T, A>)
    ensures v@ == old(v)@;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIoError(std::io::Error);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExContext<'a>(std::task::Context<'a>);

#[verifier::external_type_specification]
pub struct ExPoll<T>(std::task::Poll<T>);

/// A panic inside the verified region is a proof failure: every call site must be unreachable
/// (the raft-rs port's `abort`; `-> !` as vstd's `__call_panic`).
#[verifier::external_body]
pub fn abort(msg: &str) -> !
    requires false,
{
    std::panic!("{}", msg)
}

} // verus!

//! [O2] Glue between the ported code and Verus: the panic macros of the originals
//! (`assert!`, `debug_assert!`, `unreachable!`, `panic!`, …) are rejected inside
//! `verus!`, so the seed script routes them here. For O2 every site is a trusted
//! no-op (`external_body`) so that the exec obligations can be discharged first;
//! O3 turns `check*` into proof obligations and `abort` into `requires false`
//! (roadmap §4, O3). Each routed site is counted in the ledger.

use std::collections::VecDeque;
use std::sync::Arc;
use std::time::Duration;

use crate::ports::openraft::base::shared_id_generator::SharedIdGenerator;
use crate::ports::openraft::config::Config;
use crate::ports::openraft::core::sm;
use crate::ports::openraft::engine::SMCommandName;
use crate::ports::openraft::log_id::raft_log_id::RaftLogId;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::shims::host_runtime::HostInstant;
use crate::ports::openraft::shims::host_runtime::HostOneshotSender;
use crate::ports::openraft::shims::openraft_rt::instant::Instant;
use crate::ports::openraft::shims::openraft_rt::oneshot::OneshotSender;
use crate::ports::openraft::raft::responder::core_responder::CoreResponder;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::SmSnapshotOf;
use crate::ports::openraft::type_config::TypeConfigExt;
use crate::ports::openraft::type_config_impl::C;
use vstd::prelude::*;

verus! {

// ---- host operations the tier reaches through a function (T11) ----------------------------------
// A provided method of an external trait (`TypeConfigExt::now`, `Instant::saturating_duration_since`,
// `Rng::random_range`) and an associated constant (`Duration::ZERO`) have no Verus form.

#[verifier::external_body]
pub fn now() -> InstantOf {
    C::now()
}

#[verifier::external_body]
pub fn saturating_duration_since(later: InstantOf, earlier: InstantOf) -> Duration {
    later.saturating_duration_since(earlier)
}

#[verifier::external_body]
pub fn random_range(lo: u64, hi: u64) -> (r: u64)
    ensures lo < hi ==> lo <= r < hi,
{
    use crate::ports::openraft::shims::rand::RngExt;
    use crate::ports::openraft::shims::openraft_rt::AsyncRuntime;
    crate::ports::openraft::shims::host_runtime::HostRuntime::thread_rng().random_range(lo..hi)
}

#[verifier::external_body]
pub fn duration_zero() -> Duration {
    Duration::ZERO
}

#[verifier::external_body]
pub fn vec_swap<T>(v: &mut Vec<T>, i: usize, j: usize)
    requires i < old(v).len(), j < old(v).len(),
    ensures v@ == old(v)@.update(i as int, old(v)@[j as int]).update(j as int, old(v)@[i as int]),
{
    v.swap(i, j)
}

/// [T6] `Vec::sort_by` (quorum-set sorts the voter progress; the specification comes with O3)
#[verifier::external_body]
pub fn sort_by<T, F: Fn(&T, &T) -> core::cmp::Ordering>(v: &mut Vec<T>, cmp: F) {
    v.sort_by(|a, b| cmp(a, b))
}

/// [T11] `binary_search_by` on the index of a sorted log-id list
#[verifier::external_body]
pub fn binary_search_by_index<T: RaftLogId>(v: &Vec<T>, at: u64) -> Result<usize, usize> {
    v.binary_search_by(|log_id| log_id.index().cmp(&at))
}

// ---- display labels (T8) ------------------------------------------------------------------------

#[verifier::external_body]
pub fn text(s: &str) -> String {
    s.to_string()
}

// ---- host types the tier holds, opaque to Verus --------------------------------------------------

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHostInstant(HostInstant);

// the sender holds its `T` (a std channel): a positive use
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExHostOneshotSender<T>(HostOneshotSender<T>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSharedIdGenerator(SharedIdGenerator);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExConfig(Config);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSmCommand(sm::Command);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStorageError(crate::ports::openraft::errors::storage_error::StorageError);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCoreResponder(CoreResponder);

pub assume_specification[ Config::max_append_entries ](c: &Config) -> u64;

pub assume_specification[ SharedIdGenerator::new ]() -> SharedIdGenerator;
pub assume_specification[ SharedIdGenerator::next_id ](g: &SharedIdGenerator) -> u64;
pub assume_specification[ <SharedIdGenerator as Clone>::clone ](g: &SharedIdGenerator) -> SharedIdGenerator;

pub assume_specification<T: crate::ports::openraft::base::OptionalSend>[ <HostOneshotSender<T> as OneshotSender<T>>::send ](s: HostOneshotSender<T>, t: T) -> Result<(), T>;

pub assume_specification[ sm::Command::build_snapshot ]() -> sm::Command;
pub assume_specification[ sm::Command::install_full_snapshot ](snapshot: SmSnapshotOf, log_io_id: LogIOId) -> sm::Command;
pub assume_specification[ sm::Command::apply ](first: LogIdOf, last: LogIdOf, client_resp_channels: Vec<(u64, CoreResponder)>) -> sm::Command;
pub assume_specification[ sm::Command::name ](c: &sm::Command) -> SMCommandName;

// ---- std operations without a vstd specification -------------------------------------------------

pub assume_specification<T: Ord>[ core::cmp::max::<T> ](a: T, b: T) -> (r: T)
    ensures r == a || r == b;

pub assume_specification<T: Ord>[ core::cmp::min::<T> ](a: T, b: T) -> (r: T)
    ensures r == a || r == b;

pub assume_specification<T>[ core::mem::replace::<T> ](dest: &mut T, src: T) -> (r: T)
    ensures *dest == src, r == *old(dest);

pub assume_specification[ Duration::from_millis ](ms: u64) -> Duration;
pub assume_specification[ Duration::is_zero ](d: &Duration) -> bool;
pub assume_specification[ Duration::as_nanos ](d: &Duration) -> u128;
pub assume_specification[ <Duration as core::ops::Sub>::sub ](a: Duration, b: Duration) -> Duration;

pub assume_specification<T>[ Option::<T>::or ](a: Option<T>, b: Option<T>) -> (r: Option<T>)
    ensures r == if a is Some { a } else { b };

pub assume_specification<T, F: FnOnce() -> Option<T>>[ Option::<T>::or_else ](a: Option<T>, f: F) -> Option<T>;

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](o: Option<T>, f: F) -> bool;
pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_none_or ](o: Option<T>, f: F) -> bool;


pub assume_specification<T, A: core::alloc::Allocator>[ VecDeque::<T, A>::front ](d: &VecDeque<T, A>) -> (r: Option<&T>)
    ensures
        d@.len() == 0 ==> r is None,
        d@.len() > 0 ==> r is Some && *r.unwrap() == d@[0];

pub assume_specification<T: ?Sized, A: core::alloc::Allocator>[ <Arc<T, A> as AsRef<T>>::as_ref ](a: &Arc<T, A>) -> &T;


#[verifier::external_body]
pub fn check(_b: bool) {}

#[verifier::external_body]
pub fn check_eq<T: PartialEq>(_a: &T, _b: &T) {}

#[verifier::external_body]
pub fn check_ne<T: PartialEq>(_a: &T, _b: &T) {}

/// Diverges, so that a routed `panic!`/`unreachable!` keeps the original's type `!`
/// (a statement, or the last expression of a match arm of any type).
#[verifier::external_body]
pub fn abort() -> ! {
    panic!("abort: an unreachable site of the port (O3 obligation)")
}

// ---- external traits in the bounds of verified items ---------------------------------------------
// `AppData` (`D: AppData` of the payload types) and the runtime's `Instant` (`I: Instant` of the
// leased vote); the mirror repeats each trait's own supertrait list.
#[verifier::external_trait_specification]
pub trait ExAppData: crate::ports::openraft::base::OptionalFeatures + core::fmt::Debug + core::fmt::Display + 'static {
    type ExternalTraitSpecificationFor: crate::ports::openraft::AppData;
}

#[verifier::external_trait_specification]
pub trait ExInstant:
    core::ops::Add<Duration, Output = Self>
    + core::ops::AddAssign<Duration>
    + Clone
    + Copy
    + core::fmt::Debug
    + Eq
    + Ord
    + PartialEq
    + PartialOrd
    + crate::ports::openraft::base::OptionalSend
    + core::ops::Sub<Duration, Output = Self>
    + core::ops::Sub<Self, Output = Duration>
    + core::ops::SubAssign<Duration>
    + crate::ports::openraft::base::OptionalSync
    + 'static
{
    type ExternalTraitSpecificationFor: Instant;
}

// ---- marker traits ------------------------------------------------------------------------------
// The marker traits of `base` sit above the tier's traits (`Node`, `NodeId`, `RaftVote`, …) as
// supertraits; Verus needs them declared, with the same supertrait chain, to check those traits.
#[verifier::external_trait_specification]
pub trait ExOptionalSend: Send {
    type ExternalTraitSpecificationFor: crate::ports::openraft::base::OptionalSend;
}
#[verifier::external_trait_specification]
pub trait ExOptionalSync: Sync {
    type ExternalTraitSpecificationFor: crate::ports::openraft::base::OptionalSync;
}
#[verifier::external_trait_specification]
pub trait ExOptionalSerde {
    type ExternalTraitSpecificationFor: crate::ports::openraft::base::OptionalSerde;
}
#[verifier::external_trait_specification]
pub trait ExOptionalFeatures: crate::ports::openraft::base::OptionalSend + crate::ports::openraft::base::OptionalSync + crate::ports::openraft::base::OptionalSerde {
    type ExternalTraitSpecificationFor: crate::ports::openraft::base::OptionalFeatures;
}

} // verus!

macro_rules! debug_assert {
    ($c:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check($c) };
    ($c:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check($c) };
}
macro_rules! debug_assert_eq {
    ($a:expr, $b:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check_eq(&$a, &$b) };
    ($a:expr, $b:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check_eq(&$a, &$b) };
}
macro_rules! debug_assert_ne {
    ($a:expr, $b:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check_ne(&$a, &$b) };
    ($a:expr, $b:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check_ne(&$a, &$b) };
}
macro_rules! assert {
    ($c:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check($c) };
    ($c:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check($c) };
}
macro_rules! assert_eq {
    ($a:expr, $b:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check_eq(&$a, &$b) };
    ($a:expr, $b:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check_eq(&$a, &$b) };
}
macro_rules! assert_ne {
    ($a:expr, $b:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check_ne(&$a, &$b) };
    ($a:expr, $b:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check_ne(&$a, &$b) };
}
macro_rules! unreachable {
    ($($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::abort() };
}
macro_rules! panic {
    ($($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::abort() };
}
pub(crate) use {assert, assert_eq, assert_ne, debug_assert, debug_assert_eq, debug_assert_ne, panic, unreachable};

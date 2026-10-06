//! [O2] Glue between the ported code and Verus: the panic macros of the originals
//! (`assert!`, `debug_assert!`, `unreachable!`, `panic!`, …) are rejected inside
//! `verus!`, so the seed script routes them here. For O2 every site is a trusted
//! no-op (`external_body`) so that the exec obligations can be discharged first;
//! O3 turns `check*` into proof obligations and `abort` into `requires false`
//! (roadmap §4, O3). Each routed site is counted in the ledger.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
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
// [O2 step 5] the carrier's host fields and the operations it calls on them
use std::sync::atomic::Ordering;
use crate::ports::openraft::config::RuntimeConfig;
use crate::ports::openraft::core::ClientResponderQueue;
use crate::ports::openraft::core::NotificationName;
use crate::ports::openraft::core::PendingRead;
use crate::ports::openraft::core::PendingReadDeadlineNotifier;
use crate::ports::openraft::core::PendingReadQueue;
use crate::ports::openraft::core::raft_msg::ClientReadTx;
use crate::ports::openraft::core::stage::Stage;
use crate::ports::openraft::errors::LinearizableReadError;
use crate::ports::openraft::raft::ClientWriteResult;
use crate::ports::openraft::raft::linearizable_read::Linearizer;
use crate::ports::openraft::raft::linearizable_read::ReadLogId;
use crate::ports::openraft::raft::responder::Responder;
use crate::ports::openraft::raft::responder::impls::ProgressResponder;
use crate::ports::openraft::shims::metrics::HostMetricsRecorder;
use crate::ports::openraft::shims::metrics::RuntimeStats;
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
pub fn sort_by<T, F: Fn(&T, &T) -> core::cmp::Ordering>(v: &mut Vec<T>, cmp: F)
    ensures v@.len() == old(v)@.len(),
{
    v.sort_by(|a, b| cmp(a, b))
}

/// [T11] `binary_search_by` on the index of a sorted log-id list (the bounds of the result; the
/// order facts come with the list's invariant in O3)
#[verifier::external_body]
pub fn binary_search_by_index<T: RaftLogId>(v: &Vec<T>, at: u64) -> (r: Result<usize, usize>)
    ensures match r { Ok(i) => i < v@.len() && i < usize::MAX, Err(i) => i <= v@.len() },
{
    v.binary_search_by(|log_id| log_id.index().cmp(&at))
}

// ---- index arithmetic (T9: saturating at the type bound, which no reachable state approaches; the
// specification says exactly what the function returns) ---------------------------------------------

pub fn succ(i: u64) -> (r: u64)
    ensures r == if i < u64::MAX { i + 1 } else { u64::MAX as int },
{
    i.saturating_add(1)
}

pub fn add_sat(a: u64, b: u64) -> (r: u64)
    ensures r == if a + b <= u64::MAX { a + b } else { u64::MAX as int },
{
    a.saturating_add(b)
}

pub fn sub_sat(a: u64, b: u64) -> (r: u64)
    ensures r == if a >= b { a - b } else { 0int },
{
    a.saturating_sub(b)
}

// ---- the panic family's `unwrap`/`expect` (O3) --------------------------------------------------
// Routed like the macros: trusted here, so that the exec obligations can be discharged first; O3 turns
// each site into a proof obligation (vstd's `unwrap` requires `is_some()`).
pub trait UnwrapGlue {
    type Out;
    fn unwrap_glue(self) -> Self::Out;
    fn expect_glue(self, msg: &str) -> Self::Out;
}

impl<T> UnwrapGlue for Option<T> {
    type Out = T;
    #[verifier::external_body]
    fn unwrap_glue(self) -> T { self.unwrap() }
    #[verifier::external_body]
    fn expect_glue(self, msg: &str) -> T { self.expect(msg) }
}

impl<T, E: core::fmt::Debug> UnwrapGlue for Result<T, E> {
    type Out = T;
    #[verifier::external_body]
    fn unwrap_glue(self) -> T { self.unwrap() }
    #[verifier::external_body]
    fn expect_glue(self, msg: &str) -> T { self.expect(msg) }
}

// ---- clock arithmetic (T11; the host clock is opaque, its arithmetic trusted) ---------------------

#[verifier::external_body]
pub fn instant_add<I: Instant>(i: I, d: Duration) -> I { i + d }

#[verifier::external_body]
pub fn duration_sub(a: Duration, b: Duration) -> Duration { a - b }

#[verifier::external_body]
pub fn nanos_div(a: Duration, b: Duration) -> u128 { a.as_nanos() / b.as_nanos() }

// ---- set and map iteration (T11) ----------------------------------------------------------------
// Verus's `for` loops over a `BTreeSet`/`BTreeMap` iterator need a concrete key type (the ghost
// iterator of vstd); the region's keys are generic (`NID`), so a loop reads the elements off a
// vector snapshot. The order is the set's (ascending); the specification says what the proofs need.

#[verifier::external_body]
pub fn set_to_vec<T: Clone>(s: &BTreeSet<T>) -> (v: Vec<T>)
    ensures
        v@.len() == s@.len(),
        forall|i: int| 0 <= i < v@.len() ==> s@.contains(#[trigger] v@[i]),
        forall|x: T| s@.contains(x) ==> #[trigger] v@.contains(x),
        v@.no_duplicates(),
{
    s.iter().cloned().collect()
}

#[verifier::external_body]
pub fn map_keys_vec<K: Clone, V>(m: &BTreeMap<K, V>) -> (v: Vec<K>)
    ensures
        v@.len() == m@.dom().len(),
        forall|i: int| 0 <= i < v@.len() ==> m@.dom().contains(#[trigger] v@[i]),
        forall|k: K| m@.dom().contains(k) ==> #[trigger] v@.contains(k),
        v@.no_duplicates(),
{
    m.keys().cloned().collect()
}

#[verifier::external_body]
pub fn map_entries_vec<K: Clone, V: Clone>(m: &BTreeMap<K, V>) -> (v: Vec<(K, V)>)
    ensures
        v@.len() == m@.dom().len(),
        forall|i: int| 0 <= i < v@.len() ==> m@.dom().contains(#[trigger] v@[i].0) && m@[v@[i].0] == v@[i].1,
        forall|k: K| m@.dom().contains(k) ==> exists|i: int| 0 <= i < v@.len() && #[trigger] v@[i].0 == k,
{
    m.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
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

// ---- [O2 step 5] the carrier's host fields (opaque) and the operations it calls on them -----------
// The read queue, the responder queue, the deadline notifier, the runtime flags and the stats recorders
// are host bookkeeping (the lease-read completion is boundary row K in O4); the carrier holds them and
// calls these operations, trusted here.

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRuntimeConfig(RuntimeConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExClientResponderQueue<T>(ClientResponderQueue<T>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPendingReadQueue(PendingReadQueue);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPendingRead(PendingRead);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPendingReadDeadlineNotifier(PendingReadDeadlineNotifier);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRuntimeStats(RuntimeStats);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHostMetricsRecorder(HostMetricsRecorder);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLinearizer(Linearizer);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExProgressResponder<T: crate::ports::openraft::base::OptionalSend>(ProgressResponder<T>);

pub assume_specification[ PendingReadQueue::push ](q: &mut PendingReadQueue, min_quorum_acked_at: InstantOf, pending_read: PendingRead);
pub assume_specification<F: FnMut(InstantOf) -> LinearizableReadError>[ PendingReadQueue::drain_expired::<F> ](q: &mut PendingReadQueue, now: InstantOf, make_error: F);
pub assume_specification[ PendingReadQueue::drain_satisfied ](q: &mut PendingReadQueue, quorum_acked_at: InstantOf, applied: Option<LogIdOf>);
pub assume_specification[ PendingReadQueue::drain_all_with_error ](q: &mut PendingReadQueue, err: LinearizableReadError);
pub assume_specification[ PendingReadQueue::earliest_deadline ](q: &PendingReadQueue) -> Option<InstantOf>;
pub assume_specification[ PendingRead::new ](deadline: InstantOf, linearizer: Linearizer, response_tx: ClientReadTx) -> PendingRead;
pub assume_specification[ PendingReadDeadlineNotifier::set_deadline ](n: &PendingReadDeadlineNotifier, deadline: Option<InstantOf>);
pub assume_specification<T>[ ClientResponderQueue::<T>::push ](q: &mut ClientResponderQueue<T>, index: u64, responder: T);
pub assume_specification[ RuntimeStats::record_notification ](s: &mut RuntimeStats, name: NotificationName);
pub assume_specification[ RuntimeStats::record_log_stage_now ](s: &mut RuntimeStats, stage: Stage, index: u64);
pub assume_specification[ HostMetricsRecorder::record_write_batch ](r: &HostMetricsRecorder, entry_count: u64);
pub assume_specification[ HostMetricsRecorder::increment_append ](r: &HostMetricsRecorder);
pub assume_specification[ HostMetricsRecorder::increment_heartbeat ](r: &HostMetricsRecorder);
pub assume_specification[ Linearizer::new ](node_id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, read_log_id: ReadLogId, applied: Option<LogIdOf>) -> Linearizer;

// the host config's field, the runtime flags (atomics), more clock arithmetic, the responders (T11)
#[verifier::external_body]
pub fn heartbeat_interval(c: &Config) -> u64 { c.heartbeat_interval }

#[verifier::external_body]
pub fn enable_heartbeat(r: &RuntimeConfig) -> bool { r.enable_heartbeat.load(Ordering::Relaxed) }

#[verifier::external_body]
pub fn enable_elect(r: &RuntimeConfig) -> bool { r.enable_elect.load(Ordering::Relaxed) }

#[verifier::external_body]
pub fn enable_pre_vote(r: &RuntimeConfig) -> bool { r.enable_pre_vote.load(Ordering::Relaxed) }

#[verifier::external_body]
pub fn instant_sub<I: Instant>(i: I, d: Duration) -> I { i - d }

#[verifier::external_body]
pub fn duration_add(a: Duration, b: Duration) -> Duration { a + b }

#[verifier::external_body]
pub fn core_responder_progress(tx: ProgressResponder<ClientWriteResult>) -> CoreResponder { CoreResponder::Progress(tx) }

#[verifier::external_body]
pub fn respond(tx: CoreResponder, res: ClientWriteResult) { tx.on_complete(res) }

#[verifier::external_body]
pub fn progress_respond(tx: ProgressResponder<ClientWriteResult>, res: ClientWriteResult) { tx.on_complete(res) }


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

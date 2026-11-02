//! [T-slice] The host and shim types the verified signatures name without reading into them: opaque to the
//! verifier (`external_type_specification`). Errors, protobuf messages, the engine's option records, the
//! concurrency manager's handles, the scheduler's deadline. Listed in `trusted.txt` with the shims they belong to.
use vstd::prelude::*;

/// [T-slice] `Box<dyn Error + Send + Sync>` behind a newtype: the verifier does not model trait objects with
/// several bounds, so the error enums' `Other` variants hold this (T9-syntax; `From` keeps the `box_err!` sites).
pub struct DynError(pub Box<dyn std::error::Error + Send + Sync>);
impl From<Box<dyn std::error::Error + Send + Sync>> for DynError {
    fn from(b: Box<dyn std::error::Error + Send + Sync>) -> Self { DynError(b) }
}
impl std::fmt::Debug for DynError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Debug::fmt(&self.0, f) }
}
impl std::fmt::Display for DynError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Display::fmt(&self.0, f) }
}

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDynError(DynError);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExEngineTraitsError(crate::ports::tikv::shims::engine_traits::Error);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExProtobufError(crate::ports::tikv::shims::protobuf::error::ProtobufError);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExInvalidMaxTsUpdate(crate::ports::tikv::shims::concurrency_manager::InvalidMaxTsUpdate);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExWaitForEntry(crate::ports::tikv::shims::kvproto::deadlock::WaitForEntry);

// ---- the command layer (T-slice): the lock manager as a bound, the types the write result and context carry ----

/// The lock manager trait, declared for the verifier as a bound only (the slice's commands never call it).
#[verifier::external_trait_specification]
pub trait ExLockManager: Clone + Send + Sync + 'static {
    type ExternalTraitSpecificationFor: crate::ports::tikv::storage::lock_manager::LockManager;
}

/// The command trait the write commands extend, declared for the verifier as a supertrait only (its methods are
/// the scheduler's: tags, metrics, latches).
#[verifier::external_trait_specification]
pub trait ExCommandExt: std::fmt::Display {
    type ExternalTraitSpecificationFor: crate::ports::tikv::storage::txn::commands::CommandExt;
}

// [PL-6b] what the resumed acquire's items (`ResumedPessimisticLockItem`, declared to the verifier) carry: the request's
// parameters and the wait token transparent (the certificate reads the parameters), the waiter's shared state opaque
#[verifier::external_type_specification]
pub struct ExPessimisticLockParameters(crate::ports::tikv::storage::types::PessimisticLockParameters);

#[verifier::external_type_specification]
pub struct ExLockWaitToken(crate::ports::tikv::storage::lock_manager::LockWaitToken);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLockWaitContextSharedState(crate::ports::tikv::storage::lock_manager::lock_wait_context::LockWaitContextSharedState);

/// [PL-6b] `Option::replace`: the old value returned, the new one in its place (vstd specifies `take`, not `replace`).
pub assume_specification<T>[ Option::<T>::replace ](option: &mut Option<T>, value: T) -> (r: Option<T>)
    ensures r == *old(option), *option == Some(value);

#[verifier::external_type_specification] // [PL-5] transparent: the prewrite reads its two fields (index, expected `for_update_ts`)
pub struct ExPrewriteRequestForUpdateTsConstraint(crate::ports::tikv::shims::kvproto::kvrpcpb::PrewriteRequestForUpdateTsConstraint);

// ---- std functions vstd does not specify (used on dead paths of the slice; the specs say only what is safe) ----

// `cmp::max`: the crate-wide specification of `ports/openraft/shims/verus_glue.rs` (one of its arguments, the larger
// under a lawful order), which `main` declared before the merge; this port's own (one of its arguments) was a duplicate
// and is gone (the merge of 2026-11-01). The slice's uses are on gated-out paths; the fix of T-4 uses `ts_max`.

/// `mem::take`: returns the value; what is left behind is the type's default (unspecified here: the slice never reads it).
pub assume_specification<T: Default>[ core::mem::take ](x: &mut T) -> (r: T)
    ensures r == *old(x);

/// `mem::drop`: the value is dropped (`on_write_finished` drops the key-handle guards it was handed).
pub assume_specification<T>[ core::mem::drop ](x: T);

// ---- the host's feature switch (`sched_pool::tls_can_enable`, a host parameter: `gate.md` H1) ----

/// Whether the host's cluster features are enabled (the port's single switch; upstream the feature gate).
pub uninterp spec fn features_enabled() -> bool;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFeature(crate::ports::tikv::shims::pd_client::Feature);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTxnStatusCache(crate::ports::tikv::storage::txn::txn_status_cache::TxnStatusCache);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExWriteResultLockInfo(crate::ports::tikv::storage::txn::commands::WriteResultLockInfo);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMvccInfo(crate::ports::tikv::storage::types::MvccInfo);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPessimisticLockResults(crate::ports::tikv::storage::PessimisticLockResults);

// [T4b] the acquire's per-key reply (the client's; no decision reads it)
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPessimisticLockKeyResult(crate::ports::tikv::storage::types::PessimisticLockKeyResult);

// [T4c-H3f] the acquire command's reply list: built and pushed to (no decision reads it)
pub assume_specification[ crate::ports::tikv::storage::PessimisticLockResults::with_capacity ](capacity: usize)
    -> crate::ports::tikv::storage::PessimisticLockResults;
pub assume_specification[ crate::ports::tikv::storage::PessimisticLockResults::push ](
    r: &mut crate::ports::tikv::storage::PessimisticLockResults, key_res: crate::ports::tikv::storage::types::PessimisticLockKeyResult);
// [T4c-H3f] the derived `Default` of the write data (`make_write_data`'s empty branch): no entry
pub assume_specification[ <crate::ports::tikv::storage::kv::WriteData as core::default::Default>::default ]()
    -> (r: crate::ports::tikv::storage::kv::WriteData)
    ensures r.modifies@.len() == 0;

pub assume_specification[ crate::ports::tikv::storage::types::PessimisticLockKeyResult::new_success ](
    need_value: bool, need_check_existence: bool, locked_with_conflict_ts: Option<crate::ports::tikv::txn_types::TimeStamp>,
    value: Option<crate::ports::tikv::txn_types::Value>) -> crate::ports::tikv::storage::types::PessimisticLockKeyResult;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRegionEpoch(crate::ports::tikv::shims::kvproto::metapb::RegionEpoch);

// the region epoch's getter the readers call (a host fact: the epoch's version)
pub assume_specification[ crate::ports::tikv::shims::kvproto::metapb::RegionEpoch::get_version ](e: &crate::ports::tikv::shims::kvproto::metapb::RegionEpoch) -> u64;

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCodecError(crate::ports::tikv::shims::tikv_util::codec::Error);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExKvError(crate::ports::tikv::storage::kv::Error);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLockInfo(crate::ports::tikv::shims::kvproto::kvrpcpb::LockInfo);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSstMeta(crate::ports::tikv::shims::kvproto::import_sstpb::SstMeta);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDeadline(crate::ports::tikv::shims::tikv_util::deadline::Deadline);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTxnExt(crate::ports::tikv::shims::raftstore::store::TxnExt);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExConcurrencyManager(crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager);

// [T3b-1] the manager's raw guards (the key's and the slot's); the `verus!` guards wrapping them carry the ghost fields
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRawKeyGuard(crate::ports::tikv::shims::concurrency_manager::RawKeyGuard);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRawSlotGuard(crate::ports::tikv::shims::concurrency_manager::RawSlotGuard);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIterOptions(crate::ports::tikv::shims::engine_traits::IterOptions);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExReadOptions(crate::ports::tikv::shims::engine_traits::ReadOptions);

// [T4b] the lock-wait timeout an `AcquirePessimisticLock` carries (lock waiting is the gate's shim)
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExWaitTimeout(crate::ports::tikv::storage::lock_manager::WaitTimeout);

} // verus!

verus! {

// ---- [T2-3b] the scheduler's synchronous parts (`txn/scheduler.rs`, `txn/task.rs`, `txn/sched_pool.rs`): the host and
// shim types their signatures and fields name, opaque; the command accessors they call, specified ----

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStorageCallback(crate::ports::tikv::storage::types::StorageCallback);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPessimisticLockKeyCallback(crate::ports::tikv::storage::lock_manager::lock_wait_context::PessimisticLockKeyCallback);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTaskMetadata<'a>(crate::ports::tikv::shims::resource_control::TaskMetadata<'a>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLockWaitEntry(crate::ports::tikv::storage::lock_manager::lock_waiting_queue::LockWaitEntry);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(L)]
pub struct ExLockWaitQueues<L>(crate::ports::tikv::storage::lock_manager::lock_waiting_queue::LockWaitQueues<L>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSpawnedFutures(crate::ports::tikv::storage::txn::sched_pool::SpawnedFutures);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExOwnedAllocated(crate::ports::tikv::shims::tikv_util::memory::OwnedAllocated);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMemoryQuota(crate::ports::tikv::shims::tikv_util::memory::MemoryQuota);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExQuotaLimiter(crate::ports::tikv::shims::tikv_util::quota_limiter::QuotaLimiter);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExInstant(crate::ports::tikv::shims::tikv_util::time::Instant);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTrackerToken(crate::ports::tikv::shims::tracker::TrackerToken);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRequestType(crate::ports::tikv::shims::tracker::RequestType);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExResourceGroupManager(crate::ports::tikv::shims::resource_control::ResourceGroupManager);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFlowController(crate::ports::tikv::storage::txn::flow_controller::FlowController);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCausalTsProviderImpl(crate::ports::tikv::shims::causal_ts::CausalTsProviderImpl);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ExTokioMutex<T>(crate::ports::tikv::shims::tokio::sync::Mutex<T>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExResourceTagFactory(crate::ports::tikv::shims::resource_metering::ResourceTagFactory);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFeatureGate(crate::ports::tikv::shims::pd_client::FeatureGate);

/// Whether a command is read-only (`Command::readonly`, as the specifications read it). [T2-3b]
pub uninterp spec fn cmd_readonly(c: crate::ports::tikv::storage::txn::commands::Command) -> bool;

/// The command's latch lock (`gen_lock!`: `Lock::new` over the command's keys): well formed, nothing acquired yet. [T2-3b]
pub assume_specification[ crate::ports::tikv::storage::txn::commands::Command::gen_lock ](c: &crate::ports::tikv::storage::txn::commands::Command)
    -> (r: crate::ports::tikv::storage::txn::Lock)
    ensures
        r.wf(), r.owned_count == 0,
        // [T2-3c] a commit's lock covers its keys (`Lock::new(&self.keys)`: the keys' hashes, sorted and deduplicated)
        // [T2-3c/d] the lock covers the command's keys (each kind's `gen_lock`: `Lock::new` over them)
        crate::ports::tikv::surface::codec::keys_covered(crate::ports::tikv::surface::ready::cmd_keys(*c), r.hashes()),
        // a write command's lock has hashes (`gate.md`: a write request carries at least one key; the scheduler panics otherwise)
        !cmd_readonly(*c) ==> r.hashes().len() > 0;

pub assume_specification[ crate::ports::tikv::storage::txn::commands::Command::tag ](c: &crate::ports::tikv::storage::txn::commands::Command)
    -> crate::ports::tikv::storage::metrics::CommandKind;

pub assume_specification[ crate::ports::tikv::storage::txn::commands::Command::readonly ](c: &crate::ports::tikv::storage::txn::commands::Command) -> (r: bool)
    ensures r == cmd_readonly(*c);

pub assume_specification[ crate::ports::tikv::storage::txn::commands::Command::write_bytes ](c: &crate::ports::tikv::storage::txn::commands::Command) -> usize;

pub assume_specification[ crate::ports::tikv::storage::txn::commands::Command::priority ](c: &crate::ports::tikv::storage::txn::commands::Command)
    -> crate::ports::tikv::shims::kvproto::kvrpcpb::CommandPri;

pub assume_specification[ crate::ports::tikv::storage::txn::commands::Command::deadline ](c: &crate::ports::tikv::storage::txn::commands::Command)
    -> crate::ports::tikv::shims::tikv_util::deadline::Deadline;

pub assume_specification[ crate::ports::tikv::storage::txn::commands::Command::request_type ](c: &crate::ports::tikv::storage::txn::commands::Command)
    -> crate::ports::tikv::shims::tracker::RequestType;

pub assume_specification[ crate::ports::tikv::storage::txn::commands::Command::incr_cmd_metric ](c: &crate::ports::tikv::storage::txn::commands::Command);

pub assume_specification[ crate::ports::tikv::storage::txn::commands::Command::ctx ](c: &crate::ports::tikv::storage::txn::commands::Command)
    -> &crate::ports::tikv::shims::kvproto::kvrpcpb::Context;

pub assume_specification[ crate::ports::tikv::storage::txn::commands::Command::resource_control_ctx ](c: &crate::ports::tikv::storage::txn::commands::Command)
    -> &crate::ports::tikv::shims::kvproto::kvrpcpb::ResourceControlContext;

} // verus!

verus! {

// ---- [T2-3b] the clock, the deadline, the status cache, the task label: what the verified sync parts call ----

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDeadlineError(crate::ports::tikv::shims::tikv_util::deadline::DeadlineError);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSystemTime(std::time::SystemTime);

pub assume_specification[ crate::ports::tikv::shims::tikv_util::time::Instant::now ]() -> crate::ports::tikv::shims::tikv_util::time::Instant;
pub assume_specification[ crate::ports::tikv::shims::tikv_util::time::Instant::saturating_elapsed_nanos ](i: &crate::ports::tikv::shims::tikv_util::time::Instant) -> u64;
pub assume_specification[ crate::ports::tikv::shims::tikv_util::time::Instant::saturating_nanos_since ](i: &crate::ports::tikv::shims::tikv_util::time::Instant, earlier: crate::ports::tikv::shims::tikv_util::time::Instant) -> u64;
pub assume_specification[ crate::ports::tikv::shims::tikv_util::time::Instant::saturating_elapsed_secs ](i: &crate::ports::tikv::shims::tikv_util::time::Instant) -> f64;
pub assume_specification[ std::time::SystemTime::now ]() -> std::time::SystemTime;
/// The deadline check: a host clock decision (`Ok` or `Err`, either possible).
pub assume_specification[ crate::ports::tikv::shims::tikv_util::deadline::Deadline::check ](d: &crate::ports::tikv::shims::tikv_util::deadline::Deadline)
    -> Result<(), crate::ports::tikv::shims::tikv_util::deadline::DeadlineError>;
pub assume_specification<'a>[ crate::ports::tikv::shims::resource_control::TaskMetadata::<'a>::from_ctx ](ctx: &crate::ports::tikv::shims::kvproto::kvrpcpb::ResourceControlContext)
    -> crate::ports::tikv::shims::resource_control::TaskMetadata<'a>;
/// The status cache's insert of a committed transaction (a stable fact, `WriteResult.known_txn_status`): the cache is opaque.
pub assume_specification[ crate::ports::tikv::storage::txn::txn_status_cache::TxnStatusCache::insert_committed ](c: &crate::ports::tikv::storage::txn::txn_status_cache::TxnStatusCache,
    start_ts: crate::ports::tikv::txn_types::TimeStamp, commit_ts: crate::ports::tikv::txn_types::TimeStamp, now: std::time::SystemTime);

/// Whether an engine error is undetermined (the write may or may not have taken effect): the engine's own kind,
/// read by `TxnScheduler::is_undetermined_error`; the model's steps assume determined outcomes (roadmap §3.6 (a)).
pub uninterp spec fn undetermined(e: crate::ports::tikv::storage::kv::Error) -> bool;

} // verus!

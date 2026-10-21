//! Shim for `kvproto` (T9-import): the protobuf messages the ported code builds or reads, as plain
//! structs with the generated accessors it calls (`set_*`, `get_*`, `take_*`). The wire encoding is not
//! here: the port never serialises them.
pub mod metapb {
    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    pub struct RegionEpoch { pub conf_ver: u64, pub version: u64 }
    impl RegionEpoch {
        pub fn get_conf_ver(&self) -> u64 { self.conf_ver }
        pub fn get_version(&self) -> u64 { self.version }
        pub fn set_version(&mut self, v: u64) { self.version = v; }
        pub fn set_conf_ver(&mut self, v: u64) { self.conf_ver = v; }
    }
}

pub mod deadlock {
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct WaitForEntry { pub txn: u64, pub wait_for_txn: u64, pub key_hash: u64, pub key: Vec<u8>, pub resource_group_tag: Vec<u8>, pub wait_time: u64 }
}

pub mod import_sstpb {
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct SstMeta { pub uuid: Vec<u8> }
}

pub mod errorpb {
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct ServerIsBusy { pub reason: String, pub backoff_ms: u64 }
    impl ServerIsBusy { pub fn set_reason(&mut self, r: String) { self.reason = r; } }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct FlashbackNotPrepared { pub region_id: u64 }
    impl FlashbackNotPrepared { pub fn set_region_id(&mut self, v: u64) { self.region_id = v; } }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct StaleCommand {}
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct EpochNotMatch { pub current_regions: Vec<()> }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct FlashbackInProgress { pub region_id: u64, pub flashback_start_ts: u64 }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct NotLeader { pub region_id: u64 }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct Error {
        pub message: String,
        pub stale_command: Option<StaleCommand>,
        pub epoch_not_match: Option<EpochNotMatch>,
        pub flashback_in_progress: Option<FlashbackInProgress>,
        pub not_leader: Option<NotLeader>,
        pub server_is_busy: Option<ServerIsBusy>,
        pub flashback_not_prepared: Option<FlashbackNotPrepared>,
        pub max_timestamp_not_synced: Option<()>,
        // the other raftstore error kinds `get_error_kind_from_header` tests for; carried as flags
        pub region_not_found: Option<()>, pub key_not_in_region: Option<()>, pub store_not_match: Option<()>,
        pub raft_entry_too_large: Option<()>, pub read_index_not_ready: Option<()>, pub proposal_in_merging_mode: Option<()>,
        pub data_is_not_ready: Option<()>, pub region_not_initialized: Option<()>, pub disk_full: Option<()>,
        pub recovery_in_progress: Option<()>, pub bucket_version_not_match: Option<()>,
    }
    impl Error {
        pub fn set_message(&mut self, m: String) { self.message = m; }
        pub fn get_message(&self) -> &str { &self.message }
        pub fn set_stale_command(&mut self, v: StaleCommand) { self.stale_command = Some(v); }
        pub fn has_stale_command(&self) -> bool { self.stale_command.is_some() }
        pub fn set_epoch_not_match(&mut self, v: EpochNotMatch) { self.epoch_not_match = Some(v); }
        pub fn has_epoch_not_match(&self) -> bool { self.epoch_not_match.is_some() }
        pub fn set_flashback_in_progress(&mut self, v: FlashbackInProgress) { self.flashback_in_progress = Some(v); }
        pub fn has_flashback_in_progress(&self) -> bool { self.flashback_in_progress.is_some() }
        pub fn set_not_leader(&mut self, v: NotLeader) { self.not_leader = Some(v); }
        pub fn has_not_leader(&self) -> bool { self.not_leader.is_some() }
        pub fn set_server_is_busy(&mut self, v: ServerIsBusy) { self.server_is_busy = Some(v); }
        pub fn has_server_is_busy(&self) -> bool { self.server_is_busy.is_some() }
        pub fn set_flashback_not_prepared(&mut self, v: FlashbackNotPrepared) { self.flashback_not_prepared = Some(v); }
        pub fn has_flashback_not_prepared(&self) -> bool { self.flashback_not_prepared.is_some() }
        pub fn set_max_timestamp_not_synced(&mut self, _v: ()) { self.max_timestamp_not_synced = Some(()); }
        pub fn has_max_timestamp_not_synced(&self) -> bool { self.max_timestamp_not_synced.is_some() }
        pub fn has_region_not_found(&self) -> bool { self.region_not_found.is_some() }
        pub fn has_key_not_in_region(&self) -> bool { self.key_not_in_region.is_some() }
        pub fn has_store_not_match(&self) -> bool { self.store_not_match.is_some() }
        pub fn has_raft_entry_too_large(&self) -> bool { self.raft_entry_too_large.is_some() }
        pub fn has_read_index_not_ready(&self) -> bool { self.read_index_not_ready.is_some() }
        pub fn has_proposal_in_merging_mode(&self) -> bool { self.proposal_in_merging_mode.is_some() }
        pub fn has_data_is_not_ready(&self) -> bool { self.data_is_not_ready.is_some() }
        pub fn has_region_not_initialized(&self) -> bool { self.region_not_initialized.is_some() }
        pub fn has_disk_full(&self) -> bool { self.disk_full.is_some() }
        pub fn has_recovery_in_progress(&self) -> bool { self.recovery_in_progress.is_some() }
        pub fn has_bucket_version_not_match(&self) -> bool { self.bucket_version_not_match.is_some() }
    }

    /// `error_code`'s mapping of a raftstore error header to its code (the field that is set).
    impl crate::ports::tikv::shims::error_code::ErrorCodeExt for Error {
        fn error_code(&self) -> crate::ports::tikv::shims::error_code::ErrorCode {
            use crate::ports::tikv::shims::error_code::raftstore as c;
            if self.not_leader.is_some() { c::NOT_LEADER }
            else if self.stale_command.is_some() { c::STALE_COMMAND }
            else if self.epoch_not_match.is_some() { c::EPOCH_NOT_MATCH }
            else if self.flashback_in_progress.is_some() { c::FLASHBACK_IN_PROGRESS }
            else { c::UNKNOWN }
        }
    }
}

pub mod kvrpcpb {
    use super::metapb::RegionEpoch;
    use vstd::prelude::*;

    verus! { // [T-slice] the request enums the verified code reads: `Structural`, so `==` is the specification's
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum Assertion { #[default] None, Exist, NotExist }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum AssertionLevel { #[default] Off, Fast, Strict }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum IsolationLevel { #[default] Si, Rc, RcCheckTs }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum Op { #[default] Put, Del, Lock, Rollback, Insert, PessimisticLock, CheckNotExists, SharedLock }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum WriteConflictReason { #[default] Unknown, Optimistic, PessimisticRetry, SelfRolledBack, RcCheckTs, LazyUniquenessCheck }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum ExtraOp { #[default] Noop, ReadOldValue }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum DiskFullOpt { #[default] NotAllowedOnFull, AllowedOnAlmostFull, AllowedOnAlreadyFull }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum PrewriteRequestPessimisticAction { #[default] SkipPessimisticCheck, DoPessimisticCheck, DoConstraintCheck }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum ApiVersion { #[default] V1, V1ttl, V2 }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum CommandPri { #[default] Normal, Low, High }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Structural)]
    pub enum PessimisticLockKeyResultType { #[default] LockResultNormal, LockResultLockedWithValue, LockResultLockedWithConflict, LockResultFailed }
    } // verus!

    verus! { // [T-slice] the request context the commands read (its getters specified)
    #[derive(Clone, Debug, Default, PartialEq)]
    #[verifier::allow(autoderive_clone_without_spec)]
    pub struct ResourceControlContext { pub resource_group_name: String, pub override_priority: u64 }
    impl ResourceControlContext {
        pub fn get_resource_group_name(&self) -> (r: &str) ensures r@ == self.resource_group_name@ { &self.resource_group_name }
        pub fn get_override_priority(&self) -> (r: u64) ensures r == self.override_priority { self.override_priority }
    }
    } // verus!

    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct PrewriteRequestForUpdateTsConstraint { pub index: u32, pub expected_for_update_ts: u64 }
    impl PrewriteRequestForUpdateTsConstraint {
        pub fn get_index(&self) -> u32 { self.index }
        pub fn get_expected_for_update_ts(&self) -> u64 { self.expected_for_update_ts }
    }

    /// The prewrite request: the fields `From<PrewriteRequest> for TypedCommand` reads.
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct PrewriteRequest {
        pub context: Context,
        pub mutations: Vec<Mutation>,
        pub primary_lock: Vec<u8>,
        pub start_version: u64,
        pub lock_ttl: u64,
        pub skip_constraint_check: bool,
        pub pessimistic_actions: Vec<PrewriteRequestPessimisticAction>,
        pub for_update_ts: u64,
        pub txn_size: u64,
        pub min_commit_ts: u64,
        pub use_async_commit: bool,
        pub secondaries: Vec<Vec<u8>>,
        pub try_one_pc: bool,
        pub max_commit_ts: u64,
        pub assertion_level: AssertionLevel,
        pub for_update_ts_constraints: Vec<PrewriteRequestForUpdateTsConstraint>,
    }
    impl PrewriteRequest {
        pub fn get_for_update_ts(&self) -> u64 { self.for_update_ts }
        pub fn get_use_async_commit(&self) -> bool { self.use_async_commit }
        pub fn get_secondaries(&self) -> &[Vec<u8>] { &self.secondaries }
        pub fn take_mutations(&mut self) -> Vec<Mutation> { std::mem::take(&mut self.mutations) }
        pub fn take_primary_lock(&mut self) -> Vec<u8> { std::mem::take(&mut self.primary_lock) }
        pub fn get_start_version(&self) -> u64 { self.start_version }
        pub fn get_lock_ttl(&self) -> u64 { self.lock_ttl }
        pub fn get_skip_constraint_check(&self) -> bool { self.skip_constraint_check }
        pub fn get_txn_size(&self) -> u64 { self.txn_size }
        pub fn get_min_commit_ts(&self) -> u64 { self.min_commit_ts }
        pub fn get_max_commit_ts(&self) -> u64 { self.max_commit_ts }
        pub fn get_try_one_pc(&self) -> bool { self.try_one_pc }
        pub fn get_assertion_level(&self) -> AssertionLevel { self.assertion_level }
        pub fn take_context(&mut self) -> Context { std::mem::take(&mut self.context) }
        pub fn take_pessimistic_actions(&mut self) -> Vec<PrewriteRequestPessimisticAction> { std::mem::take(&mut self.pessimistic_actions) }
        pub fn take_for_update_ts_constraints(&mut self) -> Vec<PrewriteRequestForUpdateTsConstraint> { std::mem::take(&mut self.for_update_ts_constraints) }
    }

    /// The commit request: the fields `From<CommitRequest> for TypedCommand` reads.
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct CommitRequest {
        pub context: Context,
        pub start_version: u64,
        pub keys: Vec<Vec<u8>>,
        pub commit_version: u64,
    }
    impl CommitRequest {
        pub fn get_keys(&self) -> &[Vec<u8>] { &self.keys }
        pub fn get_start_version(&self) -> u64 { self.start_version }
        pub fn get_commit_version(&self) -> u64 { self.commit_version }
        pub fn take_context(&mut self) -> Context { std::mem::take(&mut self.context) }
    }

    // ---- the error details a KeyError carries ----
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct WriteConflict { pub start_ts: u64, pub conflict_ts: u64, pub key: Vec<u8>, pub primary: Vec<u8>, pub conflict_commit_ts: u64, pub reason: WriteConflictReason }
    impl WriteConflict {
        pub fn set_start_ts(&mut self, v: u64) { self.start_ts = v; }
        pub fn set_conflict_ts(&mut self, v: u64) { self.conflict_ts = v; }
        pub fn set_conflict_commit_ts(&mut self, v: u64) { self.conflict_commit_ts = v; }
        pub fn set_key(&mut self, v: Vec<u8>) { self.key = v; }
        pub fn set_primary(&mut self, v: Vec<u8>) { self.primary = v; }
        pub fn set_reason(&mut self, v: WriteConflictReason) { self.reason = v; }
    }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct AlreadyExist { pub key: Vec<u8> }
    impl AlreadyExist { pub fn set_key(&mut self, v: Vec<u8>) { self.key = v; } }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct Deadlock { pub lock_ts: u64, pub lock_key: Vec<u8>, pub deadlock_key_hash: u64, pub wait_chain: Vec<super::deadlock::WaitForEntry> }
    impl Deadlock {
        pub fn set_lock_ts(&mut self, v: u64) { self.lock_ts = v; }
        pub fn set_lock_key(&mut self, v: Vec<u8>) { self.lock_key = v; }
        pub fn set_deadlock_key_hash(&mut self, v: u64) { self.deadlock_key_hash = v; }
        pub fn set_wait_chain(&mut self, v: Vec<super::deadlock::WaitForEntry>) { self.wait_chain = v; }
    }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct CommitTsExpired { pub start_ts: u64, pub attempted_commit_ts: u64, pub key: Vec<u8>, pub min_commit_ts: u64 }
    impl CommitTsExpired {
        pub fn set_start_ts(&mut self, v: u64) { self.start_ts = v; }
        pub fn set_attempted_commit_ts(&mut self, v: u64) { self.attempted_commit_ts = v; }
        pub fn set_key(&mut self, v: Vec<u8>) { self.key = v; }
        pub fn set_min_commit_ts(&mut self, v: u64) { self.min_commit_ts = v; }
    }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct TxnNotFound { pub start_ts: u64, pub primary_key: Vec<u8> }
    impl TxnNotFound {
        pub fn set_start_ts(&mut self, v: u64) { self.start_ts = v; }
        pub fn set_primary_key(&mut self, v: Vec<u8>) { self.primary_key = v; }
    }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct CommitTsTooLarge { pub commit_ts: u64 }
    impl CommitTsTooLarge { pub fn set_commit_ts(&mut self, v: u64) { self.commit_ts = v; } }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct AssertionFailed { pub start_ts: u64, pub key: Vec<u8>, pub assertion: Assertion, pub existing_start_ts: u64, pub existing_commit_ts: u64 }
    impl AssertionFailed {
        pub fn set_start_ts(&mut self, v: u64) { self.start_ts = v; }
        pub fn set_key(&mut self, v: Vec<u8>) { self.key = v; }
        pub fn set_assertion(&mut self, v: Assertion) { self.assertion = v; }
        pub fn set_existing_start_ts(&mut self, v: u64) { self.existing_start_ts = v; }
        pub fn set_existing_commit_ts(&mut self, v: u64) { self.existing_commit_ts = v; }
    }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct PrimaryMismatch { pub lock_info: Option<LockInfo> }
    impl PrimaryMismatch { pub fn set_lock_info(&mut self, v: LockInfo) { self.lock_info = Some(v); } }

    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct KvPair { pub error: Option<KeyError>, pub key: Vec<u8>, pub value: Vec<u8>, pub commit_ts: u64 }
    impl KvPair {
        pub fn set_commit_ts(&mut self, v: u64) { self.commit_ts = v; }
        pub fn set_error(&mut self, v: KeyError) { self.error = Some(v); }
        pub fn set_key(&mut self, v: Vec<u8>) { self.key = v; }
        pub fn set_value(&mut self, v: Vec<u8>) { self.value = v; }
    }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct MvccWrite { pub type_: Op, pub start_ts: u64, pub commit_ts: u64, pub short_value: Vec<u8>, pub has_overlapped_rollback: bool, pub has_gc_fence: bool, pub gc_fence: u64, pub last_change_ts: u64, pub versions_to_last_change: u64 }
    impl MvccWrite {
        pub fn set_type(&mut self, v: Op) { self.type_ = v; }
        pub fn set_start_ts(&mut self, v: u64) { self.start_ts = v; }
        pub fn set_commit_ts(&mut self, v: u64) { self.commit_ts = v; }
        pub fn set_short_value(&mut self, v: Vec<u8>) { self.short_value = v; }
        pub fn set_has_overlapped_rollback(&mut self, v: bool) { self.has_overlapped_rollback = v; }
        pub fn set_has_gc_fence(&mut self, v: bool) { self.has_gc_fence = v; }
        pub fn set_gc_fence(&mut self, v: u64) { self.gc_fence = v; }
        pub fn set_last_change_ts(&mut self, v: u64) { self.last_change_ts = v; }
        pub fn set_versions_to_last_change(&mut self, v: u64) { self.versions_to_last_change = v; }
    }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct MvccValue { pub start_ts: u64, pub value: Vec<u8> }
    impl MvccValue {
        pub fn set_start_ts(&mut self, v: u64) { self.start_ts = v; }
        pub fn set_value(&mut self, v: Vec<u8>) { self.value = v; }
    }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct MvccLock { pub type_: Op, pub start_ts: u64, pub primary: Vec<u8>, pub short_value: Vec<u8>, pub ttl: u64, pub for_update_ts: u64, pub txn_size: u64, pub use_async_commit: bool, pub secondaries: Vec<Vec<u8>>, pub rollback_ts: Vec<u64>, pub last_change_ts: u64, pub versions_to_last_change: u64, pub txn_source: u64 }
    impl MvccLock {
        pub fn set_type(&mut self, v: Op) { self.type_ = v; }
        pub fn set_start_ts(&mut self, v: u64) { self.start_ts = v; }
        pub fn set_primary(&mut self, v: Vec<u8>) { self.primary = v; }
        pub fn set_short_value(&mut self, v: Vec<u8>) { self.short_value = v; }
        pub fn set_ttl(&mut self, v: u64) { self.ttl = v; }
        pub fn set_for_update_ts(&mut self, v: u64) { self.for_update_ts = v; }
        pub fn set_txn_size(&mut self, v: u64) { self.txn_size = v; }
        pub fn set_use_async_commit(&mut self, v: bool) { self.use_async_commit = v; }
        pub fn set_secondaries(&mut self, v: Vec<Vec<u8>>) { self.secondaries = v; }
        pub fn set_rollback_ts(&mut self, v: Vec<u64>) { self.rollback_ts = v; }
        pub fn set_last_change_ts(&mut self, v: u64) { self.last_change_ts = v; }
        pub fn set_versions_to_last_change(&mut self, v: u64) { self.versions_to_last_change = v; }
        pub fn set_txn_source(&mut self, v: u64) { self.txn_source = v; }
    }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct MvccInfo { pub lock: Option<MvccLock>, pub writes: Vec<MvccWrite>, pub values: Vec<MvccValue> }
    impl MvccInfo {
        pub fn set_lock(&mut self, v: MvccLock) { self.lock = Some(v); }
        pub fn set_writes(&mut self, v: Vec<MvccWrite>) { self.writes = v; }
        pub fn set_values(&mut self, v: Vec<MvccValue>) { self.values = v; }
    }
    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct PessimisticLockKeyResult { pub type_: PessimisticLockKeyResultType, pub value: Vec<u8>, pub existence: bool, pub locked_with_conflict_ts: u64, pub skip_resolving_lock: bool }
    impl PessimisticLockKeyResult {
        pub fn set_type(&mut self, v: PessimisticLockKeyResultType) { self.type_ = v; }
        pub fn set_value(&mut self, v: Vec<u8>) { self.value = v; }
        pub fn set_existence(&mut self, v: bool) { self.existence = v; }
        pub fn set_locked_with_conflict_ts(&mut self, v: u64) { self.locked_with_conflict_ts = v; }
        pub fn set_skip_resolving_lock(&mut self, v: bool) { self.skip_resolving_lock = v; }
    }

    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct LockInfo {
        pub primary_lock: Vec<u8>,
        pub lock_version: u64,
        pub key: Vec<u8>,
        pub lock_ttl: u64,
        pub txn_size: u64,
        pub lock_type: Op,
        pub lock_for_update_ts: u64,
        pub use_async_commit: bool,
        pub min_commit_ts: u64,
        pub secondaries: Vec<Vec<u8>>,
        pub duration_to_last_update_ms: u64,
        pub shared_lock_infos: Vec<LockInfo>,
    }
    impl LockInfo {
        pub fn set_primary_lock(&mut self, v: Vec<u8>) { self.primary_lock = v; }
        pub fn get_primary_lock(&self) -> &[u8] { &self.primary_lock }
        pub fn set_lock_version(&mut self, v: u64) { self.lock_version = v; }
        pub fn get_lock_version(&self) -> u64 { self.lock_version }
        pub fn set_key(&mut self, v: Vec<u8>) { self.key = v; }
        pub fn get_key(&self) -> &[u8] { &self.key }
        pub fn set_lock_ttl(&mut self, v: u64) { self.lock_ttl = v; }
        pub fn get_lock_ttl(&self) -> u64 { self.lock_ttl }
        pub fn set_txn_size(&mut self, v: u64) { self.txn_size = v; }
        pub fn get_txn_size(&self) -> u64 { self.txn_size }
        pub fn set_lock_type(&mut self, v: Op) { self.lock_type = v; }
        pub fn get_lock_type(&self) -> Op { self.lock_type }
        pub fn set_lock_for_update_ts(&mut self, v: u64) { self.lock_for_update_ts = v; }
        pub fn get_lock_for_update_ts(&self) -> u64 { self.lock_for_update_ts }
        pub fn set_use_async_commit(&mut self, v: bool) { self.use_async_commit = v; }
        pub fn get_use_async_commit(&self) -> bool { self.use_async_commit }
        pub fn set_min_commit_ts(&mut self, v: u64) { self.min_commit_ts = v; }
        pub fn get_min_commit_ts(&self) -> u64 { self.min_commit_ts }
        pub fn set_secondaries(&mut self, v: Vec<Vec<u8>>) { self.secondaries = v; }
        pub fn get_secondaries(&self) -> &[Vec<u8>] { &self.secondaries }
        pub fn set_duration_to_last_update_ms(&mut self, v: u64) { self.duration_to_last_update_ms = v; }
        pub fn set_shared_lock_infos(&mut self, v: Vec<LockInfo>) { self.shared_lock_infos = v; }
        pub fn get_shared_lock_infos(&self) -> &[LockInfo] { &self.shared_lock_infos }
    }

    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct Mutation {
        pub op: Op,
        pub key: Vec<u8>,
        pub value: Vec<u8>,
        pub assertion: Assertion,
    }
    impl Mutation {
        pub fn get_op(&self) -> Op { self.op }
        pub fn set_op(&mut self, v: Op) { self.op = v; }
        pub fn get_key(&self) -> &[u8] { &self.key }
        pub fn set_key(&mut self, v: Vec<u8>) { self.key = v; }
        pub fn get_value(&self) -> &[u8] { &self.value }
        pub fn set_value(&mut self, v: Vec<u8>) { self.value = v; }
        pub fn take_value(&mut self) -> Vec<u8> { std::mem::take(&mut self.value) }
        pub fn get_assertion(&self) -> Assertion { self.assertion }
        pub fn set_assertion(&mut self, v: Assertion) { self.assertion = v; }
    }

    verus! { // [T-slice] the request context the commands read (its getters specified; `Default` is the derive's)
    #[derive(Clone, Debug, Default, PartialEq)]
    #[verifier::allow(autoderive_clone_without_spec)]
    pub struct Context {
        pub region_id: u64,
        pub region_epoch: RegionEpoch,
        pub term: u64,
        pub not_fill_cache: bool,
        pub isolation_level: IsolationLevel,
        pub replica_read: bool,
        pub stale_read: bool,
        pub txn_source: u64,
        pub resource_group_tag: Vec<u8>,
        pub priority: CommandPri,
        pub max_execution_duration_ms: u64,
        pub request_origin: String,
        pub disk_full_opt: DiskFullOpt,
        pub resource_control_context: ResourceControlContext,
        /// [T2-3] the request's source label (the scheduler passes it to the pool's `spawn`; a label only)
        pub request_source: String,
        pub api_version: ApiVersion,
        pub is_retry_request: bool,
    }
    impl Context {
        pub fn get_region_id(&self) -> (r: u64) ensures r == self.region_id { self.region_id }
        pub fn set_region_id(&mut self, v: u64) ensures *self == (Context { region_id: v, ..*old(self) }) { self.region_id = v; }
        pub fn get_region_epoch(&self) -> (r: &RegionEpoch) ensures *r == self.region_epoch { &self.region_epoch }
        pub fn set_region_epoch(&mut self, v: RegionEpoch) ensures *self == (Context { region_epoch: v, ..*old(self) }) { self.region_epoch = v; }
        pub fn get_term(&self) -> (r: u64) ensures r == self.term { self.term }
        pub fn set_term(&mut self, v: u64) ensures *self == (Context { term: v, ..*old(self) }) { self.term = v; }
        pub fn get_not_fill_cache(&self) -> (r: bool) ensures r == self.not_fill_cache { self.not_fill_cache }
        pub fn set_not_fill_cache(&mut self, v: bool) ensures *self == (Context { not_fill_cache: v, ..*old(self) }) { self.not_fill_cache = v; }
        pub fn get_isolation_level(&self) -> (r: IsolationLevel) ensures r == self.isolation_level { self.isolation_level }
        pub fn set_isolation_level(&mut self, v: IsolationLevel) ensures *self == (Context { isolation_level: v, ..*old(self) }) { self.isolation_level = v; }
        pub fn get_replica_read(&self) -> (r: bool) ensures r == self.replica_read { self.replica_read }
        pub fn get_stale_read(&self) -> (r: bool) ensures r == self.stale_read { self.stale_read }
        pub fn get_txn_source(&self) -> (r: u64) ensures r == self.txn_source { self.txn_source }
        pub fn set_txn_source(&mut self, v: u64) ensures *self == (Context { txn_source: v, ..*old(self) }) { self.txn_source = v; }
        pub fn get_resource_group_tag(&self) -> (r: &[u8]) ensures r@ == self.resource_group_tag@ { &self.resource_group_tag }
        pub fn get_priority(&self) -> (r: CommandPri) ensures r == self.priority { self.priority }
        pub fn get_max_execution_duration_ms(&self) -> (r: u64) ensures r == self.max_execution_duration_ms { self.max_execution_duration_ms }
        pub fn get_request_origin(&self) -> (r: &str) ensures r@ == self.request_origin@ { &self.request_origin }
        pub fn get_disk_full_opt(&self) -> (r: DiskFullOpt) ensures r == self.disk_full_opt { self.disk_full_opt }
        pub fn get_resource_control_context(&self) -> (r: &ResourceControlContext) ensures *r == self.resource_control_context { &self.resource_control_context }
        pub fn get_api_version(&self) -> (r: ApiVersion) ensures r == self.api_version { self.api_version }
    }
    } // verus!

    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct KeyError {
        pub locked: Option<LockInfo>,
        pub retryable: String,
        pub abort: String,
        pub conflict: Option<WriteConflict>,
        pub already_exist: Option<AlreadyExist>,
        pub deadlock: Option<Deadlock>,
        pub commit_ts_expired: Option<CommitTsExpired>,
        pub txn_not_found: Option<TxnNotFound>,
        pub commit_ts_too_large: Option<CommitTsTooLarge>,
        pub assertion_failed: Option<AssertionFailed>,
        pub primary_mismatch: Option<PrimaryMismatch>,
    }
    impl KeyError {
        pub fn set_locked(&mut self, v: LockInfo) { self.locked = Some(v); }
        pub fn has_locked(&self) -> bool { self.locked.is_some() }
        pub fn get_locked(&self) -> &LockInfo { self.locked.as_ref().unwrap() }
        pub fn set_retryable(&mut self, v: String) { self.retryable = v; }
        pub fn set_abort(&mut self, v: String) { self.abort = v; }
        pub fn set_conflict(&mut self, v: WriteConflict) { self.conflict = Some(v); }
        pub fn set_already_exist(&mut self, v: AlreadyExist) { self.already_exist = Some(v); }
        pub fn set_deadlock(&mut self, v: Deadlock) { self.deadlock = Some(v); }
        pub fn set_commit_ts_expired(&mut self, v: CommitTsExpired) { self.commit_ts_expired = Some(v); }
        pub fn set_txn_not_found(&mut self, v: TxnNotFound) { self.txn_not_found = Some(v); }
        pub fn set_commit_ts_too_large(&mut self, v: CommitTsTooLarge) { self.commit_ts_too_large = Some(v); }
        pub fn set_assertion_failed(&mut self, v: AssertionFailed) { self.assertion_failed = Some(v); }
        pub fn set_primary_mismatch(&mut self, v: PrimaryMismatch) { self.primary_mismatch = Some(v); }
    }
}

/// [T2-3] `pdpb::QueryKind`: the query statistics' kind (named by the scheduler's imports; the statistics are the
/// host's steps).
pub mod pdpb {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum QueryKind { Others, Gc, Get, Scan, Coprocessor, Delete, DeleteRange, Put, Prewrite, AcquirePessimisticLock, Commit, Rollback }
}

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

    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub enum Assertion { #[default] None, Exist, NotExist }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub enum AssertionLevel { #[default] Off, Fast, Strict }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub enum IsolationLevel { #[default] Si, Rc, RcCheckTs }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub enum Op { #[default] Put, Del, Lock, Rollback, Insert, PessimisticLock, CheckNotExists, SharedLock }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub enum WriteConflictReason { #[default] Unknown, Optimistic, PessimisticRetry, SelfRolledBack, RcCheckTs, LazyUniquenessCheck }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub enum ExtraOp { #[default] Noop, ReadOldValue }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub enum DiskFullOpt { #[default] NotAllowedOnFull, AllowedOnAlmostFull, AllowedOnAlreadyFull }
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
    pub enum PrewriteRequestPessimisticAction { #[default] SkipPessimisticCheck, DoPessimisticCheck, DoConstraintCheck }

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

    #[derive(Clone, Debug, Default, PartialEq)]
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
        pub priority: i32,
    }
    impl Context {
        pub fn get_region_id(&self) -> u64 { self.region_id }
        pub fn set_region_id(&mut self, v: u64) { self.region_id = v; }
        pub fn get_region_epoch(&self) -> &RegionEpoch { &self.region_epoch }
        pub fn set_region_epoch(&mut self, v: RegionEpoch) { self.region_epoch = v; }
        pub fn get_term(&self) -> u64 { self.term }
        pub fn set_term(&mut self, v: u64) { self.term = v; }
        pub fn get_not_fill_cache(&self) -> bool { self.not_fill_cache }
        pub fn set_not_fill_cache(&mut self, v: bool) { self.not_fill_cache = v; }
        pub fn get_isolation_level(&self) -> IsolationLevel { self.isolation_level }
        pub fn set_isolation_level(&mut self, v: IsolationLevel) { self.isolation_level = v; }
        pub fn get_replica_read(&self) -> bool { self.replica_read }
        pub fn get_stale_read(&self) -> bool { self.stale_read }
        pub fn get_txn_source(&self) -> u64 { self.txn_source }
        pub fn set_txn_source(&mut self, v: u64) { self.txn_source = v; }
        pub fn get_resource_group_tag(&self) -> &[u8] { &self.resource_group_tag }
    }

    #[derive(Clone, Debug, Default, PartialEq)]
    pub struct KeyError {
        pub locked: Option<LockInfo>,
        pub retryable: String,
        pub abort: String,
    }
}

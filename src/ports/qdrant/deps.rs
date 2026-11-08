//! [QD1-4] The types the CSM reads from Qdrant's other crates (collection, segment, shard, storage) and from external
//! crates (tonic, serde_json, semver, uuid, chrono, ecow, ahash), as the port sees them (docs/ghost-log/qdrant/
//! port-audit.md §2, §4). The types whose fields the core reads are copied from their sources at the pin, with their
//! fields; the rest are opaque (`support_specs.rs` gives them `Clone` and equality). Port-owned: the fork uses the real
//! crates (as quinn's did, Q6).
#![allow(unused_imports)]
use std::collections::{BTreeMap, HashMap, HashSet};
use std::num::NonZeroU32;
use vstd::prelude::*;

// ---------------------------------------------------------------------------------------------
// Opaque types: values the core stores, copies and compares, never looks into (QS2)
// ---------------------------------------------------------------------------------------------

macro_rules! opaque {
    ($($(#[$doc:meta])* $name:ident),* $(,)?) => { $(
        $(#[$doc])*
        #[derive(Debug, Clone, PartialEq, Eq, Hash, Default, vstd::prelude::Structural)]
        pub struct $name(pub(crate) u64);
    )* };
}

opaque! {
    /// tonic's `Uri` (a peer's address).
    Uri,
    /// serde_json's `Value` (cluster metadata). `is_null` is specified in `support_specs.rs`.
    JsonValue,
    /// semver's `Version` (a peer's version).
    Version,
    /// uuid's `Uuid`.
    Uuid,
    /// chrono's `DateTime<Utc>`.
    DateTimeUtc,
    /// segment's `JsonPath` (`PayloadKeyType`, a payload field).
    JsonPath,
    /// segment's `PayloadFieldSchema`.
    PayloadFieldSchema,
    /// segment's `ShardKey` (a keyword or a number).
    ShardKey,
    /// shard's `QuotaConfig`.
    QuotaConfig,
    /// collection's `Filter` (a transfer's point filter).
    Filter,
    /// shard's `VectorNameConfig` (a named vector's configuration).
    VectorNameConfig,
    /// collection's `VectorsConfig`.
    VectorsConfig,
    /// collection's `ShardingMethod`.
    ShardingMethod,
    /// collection's `PayloadStorageParams`.
    PayloadStorageParams,
    /// collection's `IdTrackerParams`.
    IdTrackerParams,
    /// collection's `SparseVectorParams`.
    SparseVectorParams,
    /// segment's `HnswConfig`.
    HnswConfig,
    /// collection's `OptimizersConfig`.
    OptimizersConfig,
    /// collection's `WalConfig`.
    WalConfig,
    /// segment's `QuantizationConfig`.
    QuantizationConfig,
    /// segment's `StrictModeConfig`.
    StrictModeConfig,
    /// segment's `Payload` (collection metadata).
    Payload,
    /// collection's `OptimizersConfigDiff`.
    OptimizersConfigDiff,
    /// collection's `CollectionParamsDiff`.
    CollectionParamsDiff,
    /// collection's `HnswConfigDiff`.
    HnswConfigDiff,
    /// collection's `VectorsConfigDiff`.
    VectorsConfigDiff,
    /// collection's `QuantizationConfigDiff`.
    QuantizationConfigDiff,
    /// collection's `SparseVectorsConfig`.
    SparseVectorsConfig,
}

// [QS1] ahash's `AHashMap`: std's `HashMap` (the same map with another hasher).
pub type AHashMap<K, V> = HashMap<K, V>;

verus! {

// ---------------------------------------------------------------------------------------------
// Identifiers (lib/collection/src/shards/{shard.rs, mod.rs}; lib/segment/src/types.rs)
// ---------------------------------------------------------------------------------------------

pub type PeerId = u64;

pub type ShardId = u32;

pub type CollectionId = String;

pub type PayloadKeyType = JsonPath;

pub type VectorNameBuf = String;

// ---------------------------------------------------------------------------------------------
// lib/collection/src/shards/replica_set/replica_set_state.rs
// ---------------------------------------------------------------------------------------------

/// State of the single shard within a replica set.
#[derive(Debug, Default, PartialEq, Eq, Hash, Clone, Copy, Structural)] // [QT1] serde, schemars, Anonymize dropped; [QT2] `Structural`
pub enum ReplicaState {
    // Active and sound
    #[default]
    Active,
    // Failed for some reason
    Dead,
    // The shard is partially loaded and is currently receiving data from other shards
    Partial,
    // Collection is being created
    Initializing,
    // A shard which receives data, but is not used for search
    // Useful for backup shards
    Listener,
    // Deprecated since Qdrant 1.9.0, used in Qdrant 1.7.0 and 1.8.0
    //
    // Snapshot shard transfer is in progress, updates aren't sent to the shard
    // Normally rejects updates. Since 1.8 it allows updates if force is true.
    PartialSnapshot,
    // Shard is undergoing recovery by an external node
    // Normally rejects updates, accepts updates if force is true
    Recovery,
    // Points are being migrated to this shard as part of resharding up
    Resharding,
    // Points are being migrated to this shard as part of resharding down
    ReshardingScaleDown,
    // Active for readers, Partial for writers
    ActiveRead,
    // State for manually creation/recovery of a shard.
    // Usually when snapshot is uploaded.
    // This state is equivalent to `Partial`, except:
    // - it can't receive updates
    // - it is not treated as broken on startup
    ManualRecovery,
}

impl ReplicaState {
    /// Check if replica state is active
    /// Used to define if this replica can be used as a source of truth.
    pub fn is_active(self) -> bool {
        match self {
            ReplicaState::Active => true,
            ReplicaState::ReshardingScaleDown => true,

            ReplicaState::Dead
            | ReplicaState::Partial
            | ReplicaState::ManualRecovery
            | ReplicaState::Initializing
            | ReplicaState::Listener
            | ReplicaState::PartialSnapshot
            | ReplicaState::Recovery
            | ReplicaState::Resharding
            | ReplicaState::ActiveRead => false,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// lib/collection/src/shards/transfer/mod.rs
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Hash, Structural)] // [QT1], [QT2]
pub struct ShardTransfer {
    pub shard_id: ShardId,
    /// Target shard ID if different than source shard ID
    ///
    /// Used exclusively with `ReshardingStreamRecords` transfer method.
    pub to_shard_id: Option<ShardId>,
    pub from: PeerId,
    pub to: PeerId,
    /// If this flag is true, this is a replication related transfer of shard from 1 peer to another
    /// Shard on original peer will not be deleted in this case
    pub sync: bool,
    /// Method to transfer shard with. `None` to choose automatically.
    pub method: Option<ShardTransferMethod>,
    // Optional filter to apply when transferring points
    pub filter: Option<Filter>,
}

impl ShardTransfer {
    pub fn key(&self) -> ShardTransferKey {
        let ShardTransfer {
            shard_id,
            to_shard_id,
            from,
            to,
            sync: _,
            method: _,
            filter: _,
        } = self;

        ShardTransferKey {
            shard_id: *shard_id,
            to_shard_id: *to_shard_id,
            from: *from,
            to: *to,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Structural)] // [QT1], [QT2]
pub struct ShardTransferKey {
    pub shard_id: ShardId,
    pub to_shard_id: Option<ShardId>,
    pub from: PeerId,
    pub to: PeerId,
}

impl ShardTransferKey {
    pub fn check(self, transfer: &ShardTransfer) -> bool {
        self == transfer.key()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Structural)] // [QT1], [QT2]
pub enum ShardTransferMethod {
    // Stream all shard records in batches until the whole shard is transferred.
    StreamRecords,
    // Snapshot the shard, transfer and restore it on the receiver.
    Snapshot,
    // Attempt to transfer shard difference by WAL delta.
    WalDelta,
    // Shard transfer for resharding: stream all records in batches until all points are
    // transferred.
    ReshardingStreamRecords,
}

// ---------------------------------------------------------------------------------------------
// lib/collection/src/shards/resharding.rs, lib/collection/src/operations/cluster_ops.rs
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Hash)] // [QT1]
pub struct ReshardState {
    pub uuid: Uuid,
    pub peer_id: PeerId,
    pub shard_id: ShardId,
    pub shard_key: Option<ShardKey>,
    pub direction: ReshardingDirection,
    pub stage: ReshardingStage,
}

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash, Structural)] // [QT1], [QT2]
pub enum ReshardingStage {
    #[default]
    MigratingPoints,
    ReadHashRingCommitted,
    WriteHashRingCommitted,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)] // [QT1]
pub struct ReshardKey {
    pub uuid: Uuid,
    pub direction: ReshardingDirection,
    pub peer_id: PeerId,
    pub shard_id: ShardId,
    pub shard_key: Option<ShardKey>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Structural)] // [QT1], [QT2]
pub enum ReshardingDirection {
    // Scale up, add a new shard
    Up,
    // Scale down, remove a shard
    Down,
}

// ---------------------------------------------------------------------------------------------
// lib/collection/src/collection_state.rs, shard_holder/shard_mapping.rs, lib/shard/src/payload_index_schema.rs
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)] // [QT1]
pub struct ShardInfo {
    pub replicas: HashMap<PeerId, ReplicaState>,
}

#[derive(Debug, Clone, PartialEq)] // [QT1]
pub struct State {
    pub config: CollectionConfigInternal,
    pub shards: AHashMap<ShardId, ShardInfo>,
    pub resharding: Option<ReshardState>,
    pub transfers: HashSet<ShardTransfer>,
    pub shards_key_mapping: ShardKeyMapping,
    pub payload_index_schema: PayloadIndexSchema,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)] // [QT1]
pub struct ShardKeyMapping {
    pub shard_key_to_shard_ids: HashMap<ShardKey, HashSet<ShardId>>, // [QT3] the field is reached directly (Deref)
}

#[derive(Debug, Clone, PartialEq, Default)] // [QT1]
pub struct PayloadIndexSchema {
    pub schema: HashMap<PayloadKeyType, PayloadFieldSchema>,
}

// ---------------------------------------------------------------------------------------------
// lib/collection/src/config.rs (the fields the core reads are typed; their contents are opaque)
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)] // [QT1]
pub struct CollectionParams {
    pub vectors: VectorsConfig,
    pub shard_number: NonZeroU32,
    pub sharding_method: Option<ShardingMethod>,
    pub replication_factor: NonZeroU32,
    pub write_consistency_factor: NonZeroU32,
    pub read_fan_out_factor: Option<u32>,
    pub read_fan_out_delay_ms: Option<u64>,
    pub on_disk_payload: Option<bool>,
    pub payload: Option<PayloadStorageParams>,
    pub id_tracker: Option<IdTrackerParams>,
    pub sparse_vectors: Option<BTreeMap<VectorNameBuf, SparseVectorParams>>,
}

#[derive(Debug, Clone, PartialEq)] // [QT1]
pub struct CollectionConfigInternal {
    pub params: CollectionParams,
    pub hnsw_config: HnswConfig,
    pub optimizer_config: OptimizersConfig,
    pub wal_config: WalConfig,
    pub quantization_config: Option<QuantizationConfig>,
    pub strict_mode_config: Option<StrictModeConfig>,
    pub uuid: Option<Uuid>,
    pub metadata: Option<Payload>,
    pub created_at: Option<DateTimeUtc>,
}

// ---------------------------------------------------------------------------------------------
// lib/collection/src/operations/types.rs, lib/storage/src/{types.rs, content_manager/alias_mapping.rs}
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)] // [QT1]
pub struct PeerMetadata {
    /// Peer Qdrant version
    pub version: Version,
}

pub type PeerAddressById = HashMap<PeerId, Uri>;

pub type PeerMetadataById = HashMap<PeerId, PeerMetadata>;

pub type Alias = String;

#[derive(Debug, Clone, PartialEq, Eq, Default)] // [QT1]
pub struct AliasMapping(pub HashMap<Alias, CollectionId>);

impl AliasMapping {
    /// Point `alias` at `collection_name`, replacing collection it pointed at before.
    pub fn insert(&mut self, alias: Alias, collection_name: CollectionId) {
        self.0.insert(alias, collection_name);
    }

    /// Drop `alias`, if it exists.
    pub fn remove(&mut self, alias: &Alias) { // [QT4] `&str` -> `&Alias`
        self.0.remove(alias);
    }
}

// ---------------------------------------------------------------------------------------------
// lib/storage/src/content_manager/errors.rs (the variants; `Duration` as milliseconds)
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone)] // [QT1] thiserror's derive dropped
pub enum StorageError {
    BadInput { description: String },
    AlreadyExists { description: String },
    NotFound { description: String },
    ServiceError {
        description: String,
        backtrace: Option<String>,
    },
    BadRequest { description: String },
    // operation requires distributed mode, but node runs standalone
    StandaloneMode { description: String },
    Locked { description: String },
    Timeout { description: String },
    ChecksumMismatch { expected: String, actual: String },
    Forbidden { description: String },
    PreconditionFailed { description: String }, // system is not in the state to perform the operation
    InferenceError { description: String },
    RateLimitExceeded {
        description: String,
        retry_after: Option<u64>, // [QS3] `Duration`
    },
    ShardUnavailable { description: String },
    EmptyPartialSnapshot { shard_id: ShardId },
    InsufficientStorage { description: String },
}

} // verus!

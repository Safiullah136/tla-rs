//! [QD2-a] The operations the CSM plans: lib/storage/src/content_manager/collection_meta_ops.rs and
//! `ConsensusOperations` (content_manager/mod.rs) at the pin, with the types they carry (shard_distribution.rs,
//! collection's `replica_set::Change`, `ShardTransferRestart`, `ShardsPlacement`). Constructors that validate API input
//! (`CreateCollectionOperation::new`, `UpdateCollectionOperation::new`) stay with the host (port-audit.md §4, QT11).
#![allow(unused_imports)]
use std::collections::BTreeMap;
use vstd::prelude::*;

use crate::ports::qdrant::deps::*;

verus! {

// ---- lib/storage/src/content_manager/collection_meta_ops.rs

pub struct CreateAlias {
    pub collection_name: String,
    pub alias_name: String,
}

pub struct CreateAliasOperation {
    pub create_alias: CreateAlias,
}

pub struct DeleteAlias {
    pub alias_name: String,
}

pub struct DeleteAliasOperation {
    pub delete_alias: DeleteAlias,
}

pub struct RenameAlias {
    pub old_alias_name: String,
    pub new_alias_name: String,
}

pub struct RenameAliasOperation {
    pub rename_alias: RenameAlias,
}

pub enum AliasOperations {
    CreateAlias(CreateAliasOperation),
    DeleteAlias(DeleteAliasOperation),
    RenameAlias(RenameAliasOperation),
}

pub struct CreateCollection {
    pub vectors: VectorsConfig,
    pub shard_number: Option<u32>,
    pub sharding_method: Option<ShardingMethod>,
    pub replication_factor: Option<u32>,
    pub write_consistency_factor: Option<u32>,
    pub on_disk_payload: Option<bool>,
    pub payload: Option<PayloadStorageParams>,
    pub id_tracker: Option<IdTrackerParams>,
    pub hnsw_config: Option<HnswConfigDiff>,
    pub wal_config: Option<WalConfigDiff>,
    pub optimizers_config: Option<OptimizersConfigDiff>,
    pub quantization_config: Option<QuantizationConfig>,
    pub sparse_vectors: Option<BTreeMap<VectorNameBuf, SparseVectorParams>>,
    pub strict_mode_config: Option<StrictModeConfig>,
    pub uuid: Option<Uuid>,
    pub metadata: Option<Payload>,
    pub created_at: Option<DateTimeUtc>,
}

pub struct CreateCollectionOperation {
    pub collection_name: String,
    pub create_collection: CreateCollection,
    pub distribution: Option<ShardDistributionProposal>, // [port, QT12] private in Qdrant; read through `distribution()`
}

impl CreateCollectionOperation {
    pub fn is_distribution_set(&self) -> bool {
        self.distribution.is_some()
    }

    pub fn distribution(&self) -> Option<&ShardDistributionProposal> {
        self.distribution.as_ref()
    }
}

pub struct UpdateCollection {
    pub vectors: Option<VectorsConfigDiff>,
    pub optimizers_config: Option<OptimizersConfigDiff>, // TODO: Allow updates for other configuration params as well
    pub params: Option<CollectionParamsDiff>,
    pub hnsw_config: Option<HnswConfigDiff>,
    pub quantization_config: Option<QuantizationConfigDiff>,
    pub sparse_vectors: Option<SparseVectorsConfig>,
    pub strict_mode_config: Option<StrictModeConfig>,
    pub metadata: Option<Payload>,
}

pub struct UpdateCollectionOperation {
    pub collection_name: String,
    pub update_collection: UpdateCollection,
    pub shard_replica_changes: Option<Vec<Change>>,
}

pub struct ChangeAliasesOperation {
    pub actions: Vec<AliasOperations>,
}

pub struct DeleteCollectionOperation(pub String);

pub enum ReshardingOperation {
    Start(ReshardKey),
    CommitRead(ReshardKey),
    CommitWrite(ReshardKey),
    Finish(ReshardKey),
    Abort(ReshardKey),
}

pub enum ShardTransferOperations {
    Start(ShardTransfer),
    /// Restart an existing transfer with a new configuration
    ///
    /// If the given transfer is ongoing, it is aborted and restarted with the new configuration.
    Restart(ShardTransferRestart),
    Finish(ShardTransfer),
    /// Deprecated since Qdrant 1.9.0, used in Qdrant 1.7.0 and 1.8.0
    ///
    /// Used in `ShardTransferMethod::Snapshot`
    ///
    /// Called when the snapshot has successfully been recovered on the remote, brings the transfer
    /// to the next stage.
    SnapshotRecovered(ShardTransferKey),
    /// Used in `ShardTransferMethod::Snapshot` and `ShardTransferMethod::WalDelta`
    ///
    /// Called when the first stage of our shard transfer method has successfully finished on the
    /// remote, brings the transfer to the next stage.
    RecoveryToPartial(ShardTransferKey),
    Abort {
        transfer: ShardTransferKey,
        reason: String,
    },
}

pub struct SetShardReplicaState {
    pub collection_name: String,
    pub shard_id: ShardId,
    pub peer_id: PeerId,
    /// If `Active` then the replica is up to date and can receive updates and answer requests
    pub state: ReplicaState,
    /// If `Some` then check that the replica is in this state before changing it
    /// If `None` then the replica can be in any state
    /// This is useful for example when we want to make sure
    /// we only make transition from `Initializing` to `Active`, and not from `Dead` to `Active`.
    /// If `from_state` does not match the current state of the replica, then the operation will be dismissed.
    pub from_state: Option<ReplicaState>,
}

pub struct CreateShardKey {
    pub collection_name: String,
    pub shard_key: ShardKey,
    pub placement: ShardsPlacement,
    pub initial_state: Option<ReplicaState>,
}

pub struct DropShardKey {
    pub collection_name: String,
    pub shard_key: ShardKey,
}

pub struct CreatePayloadIndex {
    pub collection_name: String,
    pub field_name: PayloadKeyType,
    pub field_schema: PayloadFieldSchema,
}

pub struct DropPayloadIndex {
    pub collection_name: String,
    pub field_name: PayloadKeyType,
}

pub struct CreateNamedVector {
    pub collection_name: String,
    pub vector_name: VectorNameBuf,
    pub config: VectorNameConfig,
}

pub struct DeleteNamedVector {
    pub collection_name: String,
    pub vector_name: VectorNameBuf,
}

pub enum CollectionMetaOperations {
    CreateCollection(CreateCollectionOperation),
    UpdateCollection(UpdateCollectionOperation),
    DeleteCollection(DeleteCollectionOperation),
    ChangeAliases(ChangeAliasesOperation),
    Resharding(CollectionId, ReshardingOperation),
    TransferShard(CollectionId, ShardTransferOperations),
    SetShardReplicaState(SetShardReplicaState),
    CreateShardKey(CreateShardKey),
    DropShardKey(DropShardKey),
    CreatePayloadIndex(CreatePayloadIndex),
    DropPayloadIndex(DropPayloadIndex),
    CreateNamedVector(CreateNamedVector),
    DeleteNamedVector(DeleteNamedVector),
    Nop {
        token: usize,
    }, // Empty operation
    // [port, QT5] `TestSlowDown`, `TestTransientError`: `staging` only
}

// ---- lib/storage/src/content_manager/mod.rs

pub enum ConsensusOperations {
    CollectionMeta(Box<CollectionMetaOperations>),
    AddPeer {
        peer_id: PeerId,
        uri: String,
    },
    RemovePeer(PeerId),
    UpdatePeerMetadata {
        peer_id: PeerId,
        metadata: PeerMetadata,
    },
    UpdateClusterMetadata {
        key: String,
        value: JsonValue,
    },
    SetQuotaConfig(QuotaConfig),
    RequestSnapshot,
    ReportSnapshot {
        peer_id: PeerId,
        status: SnapshotStatus,
    },
}

// ---- the types the operations carry

/// lib/storage/src/content_manager/shard_distribution.rs
pub struct ShardDistributionProposal {
    /// A shard can be located on several peers if it has replicas
    pub distribution: Vec<(ShardId, Vec<PeerId>)>,
}

/// lib/collection/src/shards/replica_set/mod.rs
#[derive(Clone, Copy, Debug, PartialEq, Eq, Structural)] // [port, QT1], [QT2]
pub enum Change {
    Remove(ShardId, PeerId),
}

/// lib/collection/src/shards/transfer/mod.rs
#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)] // [port, QT1], [QT2]
pub struct ShardTransferRestart {
    pub shard_id: ShardId,
    pub to_shard_id: Option<ShardId>,
    pub from: PeerId,
    pub to: PeerId,
    pub method: ShardTransferMethod,
}

impl ShardTransferRestart {
    pub fn key(&self) -> ShardTransferKey {
        let ShardTransferRestart {
            shard_id,
            to_shard_id,
            from,
            to,
            method: _,
        } = self;

        ShardTransferKey {
            shard_id: *shard_id,
            to_shard_id: *to_shard_id,
            from: *from,
            to: *to,
        }
    }
}

/// lib/collection/src/shards/shard.rs
pub type ShardReplicasPlacement = Vec<PeerId>;

pub type ShardsPlacement = Vec<ShardReplicasPlacement>;

} // verus!

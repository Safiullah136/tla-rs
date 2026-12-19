//! [QD1-4] lib/storage/src/content_manager/consensus_state_machine/action.rs at the pin. Port changes are marked
//! `[port, QTn]` (port-audit.md §4).
#![allow(unused_imports)]
use std::collections::{BTreeMap, BTreeSet};
use vstd::prelude::*;

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::UpdateCollection;

verus! {

#[derive(Debug, PartialEq)] // [port, QT18] `Clone` below
pub enum Action {
    AddPeer {
        peer_id: PeerId,
        uri: Uri,
    },

    RemovePeer {
        peer_id: PeerId,
    },

    CreateCollection {
        collection: CollectionId,
        state: Box<State>,
    },

    DropCollection {
        collection: CollectionId,
    },

    UpdateCollectionConfig {
        collection: CollectionId,
        diff: Box<CollectionConfigDiff>,
    },

    AddNamedVector {
        collection: CollectionId,
        vector_name: VectorNameBuf,
        config: Box<VectorNameConfig>,
    },

    DropNamedVector {
        collection: CollectionId,
        vector_name: VectorNameBuf,
    },

    SetPayloadIndex {
        collection: CollectionId,
        field_name: PayloadKeyType,
        field_schema: PayloadFieldSchema,
    },

    DropPayloadIndex {
        collection: CollectionId,
        field_name: PayloadKeyType,
    },

    CreateAndRegisterShards {
        collection: CollectionId,
        shard_key: Option<ShardKey>,
        shards: Vec<(ShardId, Vec<PeerId>, ReplicaState)>,
    },

    InvalidateCleanLocalShards {
        collection: CollectionId,
        shard_ids: Vec<ShardId>,
    },

    RemoveShardKey {
        collection: CollectionId,
        shard_key: ShardKey,
    },

    DropShard {
        collection: CollectionId,
        shard_id: ShardId,
    },

    SetShardNumber {
        collection: CollectionId,
        shard_number: std::num::NonZeroU32,
    },

    RemoveShardFromKeyMapping {
        collection: CollectionId,
        shard_id: ShardId,
        shard_key: ShardKey,
    },

    SetReplicaState {
        collection: CollectionId,
        shard_id: ShardId,
        peer_id: PeerId,
        state: ReplicaState,
    },

    RemoveReplica {
        collection: CollectionId,
        shard_id: ShardId,
        peer_id: PeerId,
    },

    InitLocalShard {
        collection: CollectionId,
        shard_id: ShardId,
        mode: LocalShardInitMode,
    },

    RegisterTransfer {
        collection: CollectionId,
        transfer: ShardTransfer,
    },

    SetTransferMethod {
        collection: CollectionId,
        key: ShardTransferKey,
        method: ShardTransferMethod,
    },

    DeleteMigratedPoints {
        collection: CollectionId,
        key: ReshardKey,
    },

    RevertHashRing {
        collection: CollectionId,
        key: ReshardKey,
    },

    SetReshardingState {
        collection: CollectionId,
        state: Option<ReshardState>,
    },

    SetReshardingStage {
        collection: CollectionId,
        stage: ReshardingStage,
    },

    StopTransferDriver {
        collection: CollectionId,
        key: ShardTransferKey,
    },

    RevertProxyShard {
        collection: CollectionId,
        shard_id: ShardId,
    },

    UnproxifyShard {
        collection: CollectionId,
        shard_id: ShardId,
    },

    SpawnTransferDriver {
        collection: CollectionId,
        transfer: ShardTransfer,
    },

    UnregisterTransfer {
        collection: CollectionId,
        key: ShardTransferKey,
        outcome: TransferOutcome,
    },

    UpdateAliases {
        set: BTreeMap<String, CollectionId>,
        remove: BTreeSet<String>,
    },

    SetPeerMetadata {
        peer_id: PeerId,
        metadata: PeerMetadata,
    },

    SetClusterMetadataKey {
        key: String,
        value: JsonValue,
    },

    SetQuotaConfig {
        config: QuotaConfig,
    },
    // [port, QT5] the five `staging` test actions (`#[cfg(feature = "staging")]`) are not in the default build
}

// [port, QT18] the derived `Clone`, written out: the same variant-wise clone, trusted to return an equal value
impl Clone for Action {
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        match self {
            Action::AddPeer { peer_id, uri } => Action::AddPeer { peer_id: peer_id.clone(), uri: uri.clone() },
            Action::RemovePeer { peer_id } => Action::RemovePeer { peer_id: peer_id.clone() },
            Action::CreateCollection { collection, state } => Action::CreateCollection { collection: collection.clone(), state: state.clone() },
            Action::DropCollection { collection } => Action::DropCollection { collection: collection.clone() },
            Action::UpdateCollectionConfig { collection, diff } => Action::UpdateCollectionConfig { collection: collection.clone(), diff: diff.clone() },
            Action::AddNamedVector { collection, vector_name, config } => Action::AddNamedVector { collection: collection.clone(), vector_name: vector_name.clone(), config: config.clone() },
            Action::DropNamedVector { collection, vector_name } => Action::DropNamedVector { collection: collection.clone(), vector_name: vector_name.clone() },
            Action::SetPayloadIndex { collection, field_name, field_schema } => Action::SetPayloadIndex { collection: collection.clone(), field_name: field_name.clone(), field_schema: field_schema.clone() },
            Action::DropPayloadIndex { collection, field_name } => Action::DropPayloadIndex { collection: collection.clone(), field_name: field_name.clone() },
            Action::CreateAndRegisterShards { collection, shard_key, shards } => Action::CreateAndRegisterShards { collection: collection.clone(), shard_key: shard_key.clone(), shards: shards.clone() },
            Action::InvalidateCleanLocalShards { collection, shard_ids } => Action::InvalidateCleanLocalShards { collection: collection.clone(), shard_ids: shard_ids.clone() },
            Action::RemoveShardKey { collection, shard_key } => Action::RemoveShardKey { collection: collection.clone(), shard_key: shard_key.clone() },
            Action::DropShard { collection, shard_id } => Action::DropShard { collection: collection.clone(), shard_id: shard_id.clone() },
            Action::SetShardNumber { collection, shard_number } => Action::SetShardNumber { collection: collection.clone(), shard_number: shard_number.clone() },
            Action::RemoveShardFromKeyMapping { collection, shard_id, shard_key } => Action::RemoveShardFromKeyMapping { collection: collection.clone(), shard_id: shard_id.clone(), shard_key: shard_key.clone() },
            Action::SetReplicaState { collection, shard_id, peer_id, state } => Action::SetReplicaState { collection: collection.clone(), shard_id: shard_id.clone(), peer_id: peer_id.clone(), state: state.clone() },
            Action::RemoveReplica { collection, shard_id, peer_id } => Action::RemoveReplica { collection: collection.clone(), shard_id: shard_id.clone(), peer_id: peer_id.clone() },
            Action::InitLocalShard { collection, shard_id, mode } => Action::InitLocalShard { collection: collection.clone(), shard_id: shard_id.clone(), mode: mode.clone() },
            Action::RegisterTransfer { collection, transfer } => Action::RegisterTransfer { collection: collection.clone(), transfer: transfer.clone() },
            Action::SetTransferMethod { collection, key, method } => Action::SetTransferMethod { collection: collection.clone(), key: key.clone(), method: method.clone() },
            Action::DeleteMigratedPoints { collection, key } => Action::DeleteMigratedPoints { collection: collection.clone(), key: key.clone() },
            Action::RevertHashRing { collection, key } => Action::RevertHashRing { collection: collection.clone(), key: key.clone() },
            Action::SetReshardingState { collection, state } => Action::SetReshardingState { collection: collection.clone(), state: state.clone() },
            Action::SetReshardingStage { collection, stage } => Action::SetReshardingStage { collection: collection.clone(), stage: stage.clone() },
            Action::StopTransferDriver { collection, key } => Action::StopTransferDriver { collection: collection.clone(), key: key.clone() },
            Action::RevertProxyShard { collection, shard_id } => Action::RevertProxyShard { collection: collection.clone(), shard_id: shard_id.clone() },
            Action::UnproxifyShard { collection, shard_id } => Action::UnproxifyShard { collection: collection.clone(), shard_id: shard_id.clone() },
            Action::SpawnTransferDriver { collection, transfer } => Action::SpawnTransferDriver { collection: collection.clone(), transfer: transfer.clone() },
            Action::UnregisterTransfer { collection, key, outcome } => Action::UnregisterTransfer { collection: collection.clone(), key: key.clone(), outcome: outcome.clone() },
            Action::UpdateAliases { set, remove } => Action::UpdateAliases { set: set.clone(), remove: remove.clone() },
            Action::SetPeerMetadata { peer_id, metadata } => Action::SetPeerMetadata { peer_id: peer_id.clone(), metadata: metadata.clone() },
            Action::SetClusterMetadataKey { key, value } => Action::SetClusterMetadataKey { key: key.clone(), value: value.clone() },
            Action::SetQuotaConfig { config } => Action::SetQuotaConfig { config: config.clone() },
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Structural)] // [port, QT2]
pub enum TransferOutcome {
    Finish,
    Abort,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Structural)] // [port, QT2]
pub enum LocalShardInitMode {
    EnsureExists,
    ResetToEmpty,
}

/// One of the config updates `UpdateCollection` makes, each a separate save today
#[derive(Clone, Debug, PartialEq)]
pub enum CollectionConfigDiff {
    Optimizers(OptimizersConfigDiff),
    Params(CollectionParamsDiff),
    Hnsw(HnswConfigDiff),
    Vectors(VectorsConfigDiff),
    Quantization(QuantizationConfigDiff),
    SparseVectors(SparseVectorsConfig),
    StrictMode(StrictModeConfig),
    Metadata(Payload),
}

impl CollectionConfigDiff {
    /// Update `config` the way the matching `Collection::update_*` method does.
    ///
    /// Planning validates against a copy of the config, so the interpreter runs the same code on
    /// the state itself.
    // [port, QT6] the configuration's contents are opaque (deps.rs): the body, which merges configuration diffs field
    // by field, is trusted; the model reads no configuration in the first slice
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply(&self, config: &mut CollectionConfigInternal) -> Result<(), StorageError>
        ensures final(config).params.sharding_method == old(config).params.sharding_method, // [QD12-4] no diff names it
    {
        crate::ports::qdrant::support_specs::config_diff_apply(self, config)
    }
}

/// Diffs `update` carries, in the order `TableOfContent::update_collection` applies them, each
/// applied to `config`.
///
/// Only `Vectors` and `SparseVectors` can be rejected, both for naming a vector the collection
/// does not have. `config` holds a partial result when that happens, so the caller has to work
/// on a copy.
/// [QD4-2] An update that names no configuration field.
pub open spec fn update_is_empty(u: UpdateCollection) -> bool {
    &&& u.vectors is None && u.optimizers_config is None && u.params is None && u.hnsw_config is None
    &&& u.quantization_config is None && u.sparse_vectors is None && u.strict_mode_config is None && u.metadata is None
}

#[verifier::external_body] // [QD2-c] not yet verified
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn apply_collection_config_diffs(
    config: &mut CollectionConfigInternal,
    update: &UpdateCollection,
) -> (r: Result<Vec<CollectionConfigDiff>, StorageError>)
    ensures // [QD4-2] with nothing to change: no diff, and the configuration as it was
        update_is_empty(*update) ==> r is Ok && r.unwrap()@.len() == 0 && *final(config) == *old(config),
{
    let UpdateCollection {
        vectors,
        optimizers_config,
        params,
        hnsw_config,
        quantization_config,
        sparse_vectors,
        strict_mode_config,
        metadata,
    } = update;

    let diffs = [
        optimizers_config
            .clone()
            .map(CollectionConfigDiff::Optimizers),
        params.clone().map(CollectionConfigDiff::Params),
        (*hnsw_config).map(CollectionConfigDiff::Hnsw),
        vectors.clone().map(CollectionConfigDiff::Vectors),
        quantization_config
            .clone()
            .map(CollectionConfigDiff::Quantization),
        sparse_vectors
            .clone()
            .map(CollectionConfigDiff::SparseVectors),
        strict_mode_config
            .clone()
            .map(CollectionConfigDiff::StrictMode),
        metadata.clone().map(CollectionConfigDiff::Metadata),
    ];

    let mut applied = Vec::new();

    for diff in diffs.into_iter().flatten() {
        diff.apply(config)?;
        applied.push(diff);
    }

    Ok(applied)
}

} // verus!

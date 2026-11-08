//! [QD1-4, QD2-b] lib/storage/src/content_manager/consensus_state_machine/mod.rs at the pin (port-audit.md §1, §4).
//! `NodeContext::from_storage_config` stays with the host (it reads the node's `StorageConfig`): QT11.
#![allow(unused_imports, unused_variables)]
use std::num::NonZeroU32;
use vstd::prelude::*;

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;
use crate::ports::qdrant::support_specs::*;

pub mod action;
pub mod aliases;
pub mod state;

pub use self::action::{Action, CollectionConfigDiff, LocalShardInitMode, TransferOutcome, apply_collection_config_diffs};
pub use self::state::ClusterState;

verus! {

#[derive(Clone, Debug)]
pub struct ConsensusStateMachine {
    state: ClusterState,
    context: NodeContext,
}

impl ConsensusStateMachine {
    pub fn new(state: ClusterState, context: NodeContext) -> Self {
        Self { state, context }
    }

    pub fn state(&self) -> &ClusterState {
        &self.state
    }

    pub fn context(&self) -> &NodeContext {
        &self.context
    }

    /// Replace collection state after an external change
    #[verifier::external_body] // [QD2-b] not yet verified
    pub fn resync_collection(
        &mut self,
        collection: &CollectionId,
        state: Option<State>,
    ) {
        match state {
            Some(state) => self.state.collections.insert(collection.clone(), state),
            None => self.state.collections.remove(collection),
        };
    }

    /// Advance the state through actions whose storage execution completed successfully
    #[verifier::external_body] // [QD2-b] not yet verified
    pub fn apply_actions(&mut self, actions: &[Action]) {
        for action in actions {
            self.state.apply_action(action);
        }
    }

    /// Plan an operation without changing state, preserving its response even for cleanup actions
    #[verifier::external_body] // [QD2-b] not yet verified
    pub fn plan(&self, operation: &ConsensusOperations) -> Result<Plan, StorageError> {
        // [port, QT10] a let chain with an `else`, as a match
        let result = match operation {
            ConsensusOperations::CollectionMeta(operation) => match operation.as_ref() {
                // Deleting an absent collection still emits cleanup, but returns false to the caller.
                CollectionMetaOperations::DeleteCollection(operation) => self.state.has_collection(&operation.0),
                _ => true,
            },
            _ => true,
        };

        let actions = match operation {
            ConsensusOperations::CollectionMeta(operation) => {
                self.plan_collection_meta(operation)?
            }

            ConsensusOperations::UpdatePeerMetadata { peer_id, metadata } => {
                self.state.plan_update_peer_metadata(*peer_id, metadata)
            }

            ConsensusOperations::UpdateClusterMetadata { key, value } => {
                self.state.plan_update_cluster_metadata(key, value)
            }

            ConsensusOperations::SetQuotaConfig(config) => self.state.plan_set_quota_config(config),

            ConsensusOperations::AddPeer { peer_id, uri } => {
                self.state.plan_add_peer(*peer_id, uri)?
            }

            ConsensusOperations::RemovePeer(peer_id) => {
                self.state.plan_remove_peer(&self.context, *peer_id)?
            }

            // Internal signals belong to the consensus thread, never to the committed-entry path.
            ConsensusOperations::RequestSnapshot | ConsensusOperations::ReportSnapshot { .. } => {
                return Err(err_internal_signal());
            }
        };

        Ok(Plan { actions, result })
    }

    #[verifier::external_body] // [QD2-b] not yet verified
    fn plan_collection_meta(
        &self,
        operation: &CollectionMetaOperations,
    ) -> Result<Vec<Action>, StorageError> {
        match operation {
            CollectionMetaOperations::Nop { .. } => Ok(Vec::new()),

            CollectionMetaOperations::CreateCollection(operation) => {
                self.state.plan_create_collection(&self.context, operation)
            }

            CollectionMetaOperations::UpdateCollection(operation) => {
                self.state.plan_update_collection(&self.context, operation)
            }

            CollectionMetaOperations::DeleteCollection(operation) => {
                Ok(self.state.plan_delete_collection(operation))
            }

            CollectionMetaOperations::ChangeAliases(operation) => {
                self.state.plan_change_aliases(operation)
            }

            CollectionMetaOperations::Resharding(collection, operation) => self
                .state
                .plan_resharding(&self.context, collection, operation),

            CollectionMetaOperations::TransferShard(collection, operation) => self
                .state
                .plan_transfer(&self.context, collection, operation),

            CollectionMetaOperations::SetShardReplicaState(operation) => self
                .state
                .plan_set_shard_replica_state(&self.context, operation),

            CollectionMetaOperations::CreateShardKey(operation) => {
                self.state.plan_create_shard_key(&self.context, operation)
            }
            CollectionMetaOperations::DropShardKey(operation) => {
                self.state.plan_drop_shard_key(&self.context, operation)
            }

            CollectionMetaOperations::CreateNamedVector(operation) => {
                self.state.plan_create_named_vector(operation)
            }
            CollectionMetaOperations::DeleteNamedVector(operation) => {
                self.state.plan_delete_named_vector(operation)
            }

            CollectionMetaOperations::CreatePayloadIndex(operation) => {
                self.state.plan_create_payload_index(operation)
            }
            CollectionMetaOperations::DropPayloadIndex(operation) => {
                self.state.plan_drop_payload_index(operation)
            }
        }
    }
}

/// Node-local values operations read.
///
/// These come from this node's config, not from consensus, so two peers can read different values
/// for the same operation. Values scraped from `StorageConfig` keep the names they have there.
#[derive(Clone, Debug, PartialEq)]
pub struct NodeContext {
    pub peer_id: PeerId,
    pub is_distributed: bool,
    /// Collection defaults from this node's storage config
    pub collection_defaults: Option<CollectionConfigDefaults>,
    /// Transfer method this node picks when an operation does not name one
    pub default_shard_transfer_method: Option<ShardTransferMethod>,
    pub max_collections: Option<usize>,
    pub wal: WalConfig,
    pub optimizers: OptimizersConfig,
    pub optimizers_overwrite: Option<OptimizersConfigDiff>,
    pub hnsw_index: HnswConfig,
    pub payload: Option<PayloadStorageParams>,
    /// Mirrors the deprecated storage config flag of the same name, which `payload` overrides
    pub on_disk_payload: bool,
}

impl NodeContext {
    /// Shards a new collection starts with.
    ///
    /// The proposer picks them and the operation carries them. An operation proposed without a
    /// distribution comes from a single node, which puts every shard on itself.
    #[verifier::external_body] // [QD2-b] not yet verified
    pub fn shard_distribution(
        &self,
        op: &CreateCollectionOperation,
    ) -> Vec<(ShardId, Vec<PeerId>)> {
        if let Some(distribution) = op.distribution() {
            return distribution.distribution.clone();
        }

        match op.create_collection.sharding_method.unwrap_or_default() {
            ShardingMethod::Auto => {
                let shard_number = op.create_collection.shard_number.or_else(|| {
                    let defaults = self.collection_defaults.as_ref()?;
                    Some(defaults_shard_number(defaults)) // [port, QT6] `defaults.get_shard_number(1, 1)`
                });

                (0..shard_number.unwrap_or(1))
                    .map(|shard_id| (shard_id, vec![self.peer_id]))
                    .collect()
            }

            // Custom sharding creates shards with the shard key, not with the collection
            ShardingMethod::Custom => Vec::new(),
        }
    }

    /// Resolve the config of a new collection from the operation and this node's defaults.
    ///
    /// `shards` is how many shards the collection starts with, which auto sharding stores as the
    /// shard number when the operation names none.
    // [port, QT6] configuration resolution (defaults merging over opaque configuration types): trusted
    #[verifier::external_body]
    pub fn collection_config(
        &self,
        op: &CreateCollection,
        shards: usize,
    ) -> Result<CollectionConfigInternal, StorageError> {
        node_collection_config(self, op, shards)
    }
}

/// Ordered storage actions and the response returned after they complete
#[derive(Clone, Debug, PartialEq)]
pub struct Plan {
    pub actions: Vec<Action>,
    pub result: bool,
}

} // verus!

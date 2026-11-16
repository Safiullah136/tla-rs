//! [QD1-4] lib/storage/src/content_manager/consensus_state_machine/state/apply.rs at the pin. Port changes are marked
//! `[port, QTn]` (port-audit.md §4).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::support_specs::*;
use crate::ports::qdrant::couple::*;
use crate::protocol::Qdrant::actions as qa;

verus! {

impl ClusterState {
    /// Apply one action. Cannot fail.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_action(&mut self, action: &Action)
        ensures
            // [QD2-c] the frame plans rely on: only creating and dropping a collection change which collections exist
            final(self).collections@.dom() == match *action {
                Action::CreateCollection { collection, .. } => old(self).collections@.dom().insert(collection),
                Action::DropCollection { collection } => old(self).collections@.dom().remove(collection),
                _ => old(self).collections@.dom(),
            },
            // [QD3-2] the refinement of the model's storage actions, for every action of the first slice
            gate(*old(self)) && act_view(*action) is Some ==>
                view(*final(self)) == qa::apply(view(*old(self)), act_view(*action).unwrap()),
            // [QD3-2] and stays inside the slice
            gate(*old(self)) && act_view(*action) is Some ==> gate(*final(self)),
            // [QD4-2] the frame replays rely on: only the alias action changes the aliases, only peer actions the peers
            !(*action is UpdateAliases) ==> final(self).aliases == old(self).aliases,
            !(*action is AddPeer || *action is RemovePeer || *action is SetPeerMetadata) ==>
                final(self).peer_address_by_id == old(self).peer_address_by_id
                && final(self).peer_metadata_by_id == old(self).peer_metadata_by_id,
            // [QD5a] and what the two change: the cache and storage, given the same action, agree after it
            final(self).aliases.0@ == alias_step(old(self).aliases.0@, *action),
            *action is SetPeerMetadata ==> final(self).peer_address_by_id == old(self).peer_address_by_id
                && final(self).peer_metadata_by_id@ == metadata_step(old(self).peer_metadata_by_id@, *action),
    {
        broadcast use crate::ports::qdrant::support_specs::group_string_keys,
            crate::ports::qdrant::support_specs::axiom_qdrant_keys, vstd::std_specs::hash::group_hash_axioms,
            crate::ports::raftrs::shims::axiom_key_of;
        match action {
            Action::AddPeer { peer_id, uri } => {
                self.peer_address_by_id.insert(*peer_id, uri.clone());
            }

            Action::RemovePeer { peer_id } => {
                self.peer_address_by_id.remove(peer_id);
                self.peer_metadata_by_id.remove(peer_id);
            }

            Action::CreateCollection { collection, state } => {
                self.collections
                    .insert(collection.clone(), (**state).clone());
                proof { lemma_collections_view_insert(old(self).collections@, *collection, **state); } // [QD3-2]
            }

            // Missing collection is legal here: the applier also deletes the directory
            // a collection that failed to load leaves behind
            Action::DropCollection { collection } => {
                self.collections.remove(collection);
                proof { lemma_collections_view_remove(old(self).collections@, *collection); } // [QD3-2]
            }

            Action::UpdateCollectionConfig { collection, diff } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                // Planning validates using the same function, so it should never fail here
                if let Err(err) = diff.apply(&mut state.config) {
                    debug_unreachable("rejected config diff reached the state"); // [port, QT7] `debug_assert!(false, ..)`
                    log_error("Failed to update config"); // [port, QT7] `log::error!`
                }
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::AddNamedVector {
                collection,
                vector_name,
                config,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                // Planning validates using the same function, so it should never fail here
                let res = add_vector_to_config( // [port, QT6] `vector_name_schema::add_vector_to_config`, trusted
                    &mut state.config.params,
                    vector_name,
                    config,
                );
                if let Err(err) = res {
                    debug_unreachable("rejected named vector reached the state"); // [port, QT7]
                    log_error("Failed to add named vector"); // [port, QT7]
                }
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::DropNamedVector {
                collection,
                vector_name,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                remove_vector_from_config( // [port, QT6] `vector_name_schema::remove_vector_from_config`, trusted
                    &mut state.config.params,
                    vector_name,
                );
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::SetPayloadIndex {
                collection,
                field_name,
                field_schema,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                state
                    .payload_index_schema
                    .schema
                    .insert(field_name.clone(), field_schema.clone());
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::DropPayloadIndex {
                collection,
                field_name,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                state.payload_index_schema.schema.remove(field_name);
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::CreateAndRegisterShards {
                collection,
                shard_key,
                shards,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                // [port, QT8] `for &(shard_id, ref peers, init_state) in shards`: by index
                let mut i: usize = 0;
                while i < shards.len()
                    decreases shards.len() - i,
                {
                    let shard_id = shards[i].0;
                    let peers = &shards[i].1;
                    let init_state = shards[i].2;
                    // [port, QT8] `peers.iter().map(|&peer_id| (peer_id, init_state)).collect()`: a loop
                    let replicas = replicas_with_state(peers, init_state);
                    state.shards.insert(shard_id, ShardInfo { replicas });
                    i += 1;
                }

                if let Some(shard_key) = shard_key {
                    // [port, QT8] `.entry(shard_key.clone()).or_default().extend(shards.iter().map(..))`: a loop
                    extend_key_mapping(&mut state.shards_key_mapping, shard_key, shards);
                }
            }

            // Stops node-local tasks and does not change consensus state
            Action::InvalidateCleanLocalShards { .. } => {}

            Action::RemoveShardKey {
                collection,
                shard_key,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                let Some(shard_ids) = state.shards_key_mapping.shard_key_to_shard_ids.remove(shard_key) else { // [port, QT3]
                    return;
                };

                // The mapping is removed before the shard directories are deleted. If the node
                // crashes between those steps, Qdrant ignores the leftover directories during
                // startup because their shards are no longer in the mapping.
                //
                // Remove the shards from modeled state here to match the state after restart.
                // Replaying the operation then has nothing left to do.
                remove_shards(&mut state.shards, &shard_ids); // [port, QT8] `for shard_id in shard_ids { .. }`
            }

            Action::DropShard {
                collection,
                shard_id,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                state.shards.remove(shard_id);
            }

            Action::SetShardNumber {
                collection,
                shard_number,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                state.config.params.shard_number = *shard_number;
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::RemoveShardFromKeyMapping {
                collection,
                shard_id,
                shard_key,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                let Some(shard_ids) = state.shards_key_mapping.shard_key_to_shard_ids.get_mut(shard_key) else { // [port, QT3]
                    return;
                };

                shard_ids.remove(shard_id);
            }

            Action::SetReplicaState {
                collection,
                shard_id,
                peer_id,
                state: replica_state,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                let Some(shard) = state.shards.get_mut(shard_id) else {
                    proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2]
                    return;
                };

                shard.replicas.insert(*peer_id, *replica_state);
                proof { // [QD3-2] the view: one replica set, in one shard, in one collection
                    let k = str_key(collection@);
                    let st0 = old(self).collections@[k];
                    lemma_replicas_view_insert(st0.shards@[*shard_id].replicas@, *peer_id, *replica_state);
                    lemma_shards_view_insert(st0.shards@, *shard_id, state.shards@[*shard_id]);
                    lemma_collections_view_insert(old(self).collections@, k, *state);
                    lemma_collections_view(old(self).collections@, k);
                }
            }

            Action::RemoveReplica {
                collection,
                shard_id,
                peer_id,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                let Some(shard) = state.shards.get_mut(shard_id) else {
                    proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2]
                    return;
                };

                shard.replicas.remove(peer_id);
                proof { // [QD3-2] the view: one replica removed, in one shard, in one collection
                    let k = str_key(collection@);
                    let st0 = old(self).collections@[k];
                    lemma_replicas_view_remove(st0.shards@[*shard_id].replicas@, *peer_id);
                    lemma_shards_view_insert(st0.shards@, *shard_id, state.shards@[*shard_id]);
                    lemma_collections_view_insert(old(self).collections@, k, *state);
                    lemma_collections_view(old(self).collections@, k);
                }
            }

            // Builds or resets a node-local shard without changing consensus state
            Action::InitLocalShard { .. } => {}

            Action::RegisterTransfer {
                collection,
                transfer,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                state.transfers.insert(transfer.clone());
                proof { // [QD3-2] the view: one transfer registered, in one collection
                    let k = str_key(collection@);
                    lemma_transfers_view_insert(old(self).collections@[k].transfers@, *transfer);
                    lemma_collections_view_insert(old(self).collections@, k, *state);
                    lemma_collections_view(old(self).collections@, k);
                }
            }

            Action::SetTransferMethod {
                collection,
                key,
                method,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                // [port, QT8] `.iter().find(|transfer| key.check(transfer)).cloned()`: a loop
                let transfer = find_transfer(&state.transfers, *key);

                let Some(mut transfer) = transfer else {
                    return;
                };

                state.transfers.remove(&transfer);

                // Transfer restart should only be used for *ordinary* transfers.
                // Ordinary transfers must never specify `to_shard_id` and `filter`.
                transfer.method = Some(*method);
                transfer.to_shard_id = None;
                transfer.filter = None;

                state.transfers.insert(transfer);
            }

            // These actions only affect data or node-local runtime state
            Action::DeleteMigratedPoints { .. }
            | Action::RevertHashRing { .. }
            | Action::StopTransferDriver { .. }
            | Action::RevertProxyShard { .. }
            | Action::UnproxifyShard { .. }
            | Action::SpawnTransferDriver { .. } => {}

            Action::SetReshardingState {
                collection,
                state: resharding,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                state.resharding = resharding.clone();
            }

            Action::SetReshardingStage { collection, stage } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                let Some(resharding) = &mut state.resharding else {
                    return;
                };

                resharding.stage = *stage;
            }

            Action::UnregisterTransfer {
                collection,
                key,
                outcome: _,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                retain_other_transfers(&mut state.transfers, *key); // [port, QT8] `.retain(|transfer| !key.check(transfer))`
                proof { // [QD3-2] the view: the transfers named `key` unregistered, in one collection
                    let k = str_key(collection@);
                    if gate(*old(self)) && act_view(*action) is Some {
                        assert(old(self).collections@.contains_key(k));
                        lemma_transfers_view_filter(old(self).collections@[k].transfers@, *key);
                    }
                    lemma_collections_view_insert(old(self).collections@, k, *state);
                    lemma_collections_view(old(self).collections@, k);
                }
            }

            Action::UpdateAliases { set, remove } => {
                // [port, QT8] `for alias in remove { .. }` and `for (alias, collection) in set { .. }`: loops
                update_aliases(&mut self.aliases, remove, set);
            }

            Action::SetPeerMetadata { peer_id, metadata } => {
                self.peer_metadata_by_id.insert(*peer_id, metadata.clone());
            }

            Action::SetClusterMetadataKey { key, value } => {
                if json_is_null(value) { // [port, QT6] `value.is_null()`
                    self.cluster_metadata.remove(key);
                } else {
                    self.cluster_metadata.insert(key.clone(), value.clone());
                }
            }

            Action::SetQuotaConfig { config } => {
                self.quota_config = *config;
            }
        }
    }

    /// State of the collection an action changes.
    ///
    /// An action that changes a collection is never planned against a state without it,
    /// so debug builds assert.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn collection_mut(&mut self, collection: &str) -> (r: Option<&mut State>)
        ensures
            match r {
                Some(st) => old(self).collections@.contains_key(str_key(collection@))
                    && *st == old(self).collections@[str_key(collection@)]
                    && final(self).collections@ == old(self).collections@.insert(str_key(collection@), *final(st)),
                None => !old(self).collections@.contains_key(str_key(collection@))
                    && final(self).collections@ == old(self).collections@,
            },
            final(self).aliases == old(self).aliases,
            final(self).peer_address_by_id == old(self).peer_address_by_id,
            final(self).peer_metadata_by_id == old(self).peer_metadata_by_id,
            final(self).cluster_metadata == old(self).cluster_metadata,
            final(self).quota_config == old(self).quota_config,
    {
        broadcast use crate::ports::qdrant::support_specs::group_string_keys,
            crate::ports::qdrant::support_specs::axiom_qdrant_keys, vstd::std_specs::hash::group_hash_axioms;
        let state = self.collections.get_mut(collection);

        debug_check(state.is_some(), "action targets a collection which is not in the state"); // [port, QT7] `debug_assert!`

        state
    }
}

} // verus!

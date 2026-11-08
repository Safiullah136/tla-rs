//! [QD2-c] lib/storage/src/content_manager/consensus_state_machine/state/plan.rs at the pin. Every function starts as
//! `external_body` (compiled, trusted) and is verified one at a time (port-audit.md §4).
#![allow(unused_imports, unused_variables, unused_mut)]
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::num::NonZeroU32;
use vstd::prelude::*;

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;
use crate::ports::qdrant::support_specs::*;
use crate::ports::qdrant::csm::action::*;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::csm::{NodeContext, Plan};
use crate::ports::qdrant::csm::aliases::apply_alias_actions;
use crate::ports::qdrant::log;

verus! {

broadcast use vstd::std_specs::hash::group_hash_axioms, crate::ports::qdrant::support_specs::axiom_qdrant_keys,
    crate::ports::qdrant::support_specs::group_string_keys;

type Actions = Vec<Action>;

/// [QD2-c] An action that creates or drops a collection.
pub open spec fn creates_or_drops(a: Action) -> bool {
    a is CreateCollection || a is DropCollection
}

/// [QD2-c] No action of `acts` creates or drops a collection: applying them keeps which collections exist.
pub open spec fn keeps_collections(acts: Seq<Action>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> !creates_or_drops(#[trigger] acts[i])
}

#[derive(Copy, Clone, Debug, Default)]
struct AbortReshardingScope {
    skip_replica: Option<(ShardId, PeerId)>,
    skip_transfer: Option<ShardTransferKey>,
}

#[derive(Clone, Copy, Debug, Default)]
struct AbortTransferScope {
    skip_replica: Option<(ShardId, PeerId)>,
}

impl ClusterState {
    /// One action: `Collection::new` saves the config as its last step, and a collection whose
    /// config is missing does not load, so creation is atomic already.
    ///
    /// The config is resolved here, from the operation and node-local defaults, because
    /// `TableOfContent::create_collection` resolves it before it writes anything.
    pub fn plan_create_collection(
        &self,
        context: &NodeContext,
        op: &CreateCollectionOperation,
    ) -> StorageResult<Actions> {
        let collection = &op.collection_name;

        if self.has_collection(collection) {
            return Err(err_collection_exists(collection)); // [port, QT17]
        }

        if let Some(max_collections) = context.max_collections { // [port, QT10] a let chain, nested
            if self.collections.len() >= max_collections {
                return Err(err_max_collections(collection, max_collections)); // [port, QT17]
            }
        }

        if self.aliases.get(collection).is_some() {
            return Err(err_alias_exists(collection)); // [port, QT17]
        }

        let distribution = context.shard_distribution(op);
        let config = context.collection_config(&op.create_collection, distribution.len())?;

        // Every replica of a new collection starts `Initializing`, and the peer that has a local
        // one proposes `SetShardReplicaState` once the shard is built
        let shards = initializing_shards(distribution); // [port, QT8] `.into_iter().map(..).collect()`

        let state = State {
            config,
            shards,
            resharding: None,
            transfers: Default::default(),
            // Shard keys are set up after the collection is created
            shards_key_mapping: Default::default(),
            payload_index_schema: Default::default(),
        };

        Ok(vec![Action::CreateCollection {
            collection: collection.clone(),
            state: Box::new(state),
        }])
    }

    pub fn plan_delete_collection(&self, op: &DeleteCollectionOperation) -> Actions {
        let DeleteCollectionOperation(collection) = op;

        // Collection name is *not* resolved through aliases, `DeleteCollection` must name existing
        // collection directly
        let remove: BTreeSet<_> = aliases_of(&self.aliases, collection); // [port, QT8] `.collection_aliases(collection).collect()`

        // Remove aliases first, then collection itself.
        // Either order is fine, this one simply follows the order `ToC::delete_collection` uses.
        let mut actions = Actions::new();

        // Collection without aliases does not produce an empty `UpdateAliases` action
        // (similar to `plan_change_aliases`)
        if !remove.is_empty() {
            actions.push(Action::UpdateAliases {
                set: Default::default(),
                remove,
            });
        }

        // Produce `DropCollection` action, even if collection does not exist:
        // it removes leftover aliases and storage directory
        actions.push(Action::DropCollection {
            collection: collection.clone(),
        });

        actions
    }

    pub fn plan_update_collection(
        &self,
        context: &NodeContext,
        op: &UpdateCollectionOperation,
    ) -> StorageResult<Actions> {
        let UpdateCollectionOperation {
            collection_name,
            update_collection,
            shard_replica_changes,
        } = op;

        let collection = self.resolve_collection(collection_name)?;

        // Validate operation by updating a copy of the config,
        // so that `plan` and `apply_action` are always in sync.
        //
        // `ToC::update_collection` checks the operation with the same call, against a copy of
        // the config it applies nothing to on rejection.
        let mut config = self
            .collection(&collection)
            .expect("collection exists")
            .config
            .clone();

        // One action per diff `apply_collection_config_diffs` applies.
        //
        // Every diff kind is idempotent, except `Metadata` on a collection that has none.
        //
        // The first apply saves the whole payload as-is, `null`s included, because there is
        // nothing to merge it into. A replay then merges the payload into what the first apply
        // saved, and a merge *drops* every key set to `null`.
        //
        // E.g., take `{"a": 1, "b": null}` on a collection without metadata.
        //
        // The first apply saves it whole, leaving `{"a": 1, "b": null}`.
        // A replay merges it into itself, leaving `{"a": 1}`.
        //
        // `replay_may_diverge` in `tests/replay.rs` exempts it.

        let diffs = apply_collection_config_diffs(&mut config, update_collection)?;
        // [port, QT16] `diffs.iter().position(|diff| matches!(..)).unwrap_or(diffs.len())`: a loop
        let mut split: usize = 0;
        while split < diffs.len()
            invariant 0 <= split <= diffs.len(),
            decreases diffs.len() - split,
        {
            if matches!(
                diffs[split],
                CollectionConfigDiff::StrictMode(_) | CollectionConfigDiff::Metadata(_)
            ) {
                break;
            }
            split += 1;
        }
        // [port, QT16] the closure `config_action` and `diffs[..split].iter().map(&config_action).collect()`: a loop
        let mut planned: Actions = Vec::new();
        let mut i: usize = 0;
        while i < split
            invariant 0 <= i <= split <= diffs.len(),
            decreases split - i,
        {
            planned.push(Action::UpdateCollectionConfig {
                collection: collection.clone(),
                diff: Box::new(diffs[i].clone()),
            });
            i += 1;
        }

        if let Some(changes) = shard_replica_changes {
            extend_vec(&mut planned, self.plan_replica_changes(context, &collection, changes)?); // [port, QT16]
        }

        // [port, QT16] `planned.extend(diffs[split..].iter().map(config_action))`: a loop
        let mut i: usize = split;
        while i < diffs.len()
            invariant split <= i <= diffs.len(),
            decreases diffs.len() - i,
        {
            planned.push(Action::UpdateCollectionConfig {
                collection: collection.clone(),
                diff: Box::new(diffs[i].clone()),
            });
            i += 1;
        }

        Ok(planned)
    }

    fn plan_replica_changes(
        &self,
        context: &NodeContext,
        collection: &str,
        changes: &[Change],
    ) -> StorageResult<Actions>
        requires self.collections@.contains_key(str_key(collection@)), // [QD2-c] the `expect`s below
    {
        let state = self.collection(collection).expect("collection exists");
        let fixed_cancellation =
            self.all_peers_at_version(&abort_transfers_on_shard_drop_fix_from_version()); // [port, QT13]
        let mut validated = Vec::with_capacity(changes.len());

        // TODO: Validate each removal against earlier removals in the same batch.
        //
        // Checking each removal against the initial replica set lets a batch remove
        // the last source of truth even though every removal passes validation.
        // [port, QT16] `for change in changes`: by index
        let mut c: usize = 0;
        while c < changes.len()
            invariant 0 <= c <= changes.len(),
            decreases changes.len() - c,
        {
            let Change::Remove(shard_id, peer_id) = changes[c]; // [port, QT14] `let &Change::Remove(..) = change`
            let Some(shard) = state.shards.get(&shard_id) else {
                return Err(err_shard_of_collection_missing(shard_id, collection)); // [port, QT17]
            };

            if !shard.replicas.contains_key(&peer_id) {
                return Err(err_no_replica(peer_id, shard_id)); // [port, QT17]
            }

            if shard.replicas.len() == 1 || is_last_source_of_truth(&shard.replicas, peer_id) {
                return Err(err_must_keep_active(shard_id, peer_id)); // [port, QT17]
            }

            // [port, QT8] `.transfers.iter().filter(..).map(ShardTransfer::key).collect()`
            let mut transfers: Vec<_> = transfers_of_removed_replica(&state.transfers, peer_id, shard_id, fixed_cancellation);
            sort_transfer_keys(&mut transfers); // [port, QT8] `transfers.sort_by_key(|&key| transfer_sort_key(key))`
            validated.push((shard_id, peer_id, transfers));
            c += 1;
        }

        let mut planned = self.clone();
        let mut actions = Actions::new();

        // [port, QT16] `for (shard_id, peer_id, transfers) in validated` and `for key in transfers`: by index
        let mut v: usize = 0;
        while v < validated.len()
            invariant
                0 <= v <= validated.len(),
                planned.collections@.contains_key(str_key(collection@)),
            decreases validated.len() - v,
        {
            let shard_id = validated[v].0;
            let peer_id = validated[v].1;
            let mut t: usize = 0;
            while t < validated[v].2.len()
                invariant
                    0 <= v < validated.len(),
                    0 <= t <= validated@[v as int].2.len(),
                    planned.collections@.contains_key(str_key(collection@)),
                decreases validated@[v as int].2.len() - t,
            {
                let key = validated[v].2[t];
                let transfer = transfer_by_key(
                    planned.collection(collection).expect("collection exists"),
                    key,
                );

                if transfer.is_none() {
                    t += 1;
                    continue;
                }

                let abort = planned.plan_abort_transfer_scoped(
                    context,
                    collection.to_owned(), // [port, QT14] `collection.into()`
                    key,
                    AbortTransferScope {
                        skip_replica: Some((shard_id, peer_id)),
                    },
                )?;
                apply_actions(&mut planned, &abort);
                extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`
                t += 1;
            }

            let remove = Action::RemoveReplica {
                collection: collection.to_owned(), // [port, QT14] `collection.into()`
                shard_id,
                peer_id,
            };
            planned.apply_action(&remove);
            actions.push(remove);
            v += 1;
        }

        Ok(actions)
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_create_named_vector(&self, op: &CreateNamedVector) -> StorageResult<Actions> {
        let CreateNamedVector {
            collection_name,
            vector_name,
            config,
        } = op;

        let collection = self.resolve_collection(collection_name)?;

        // Reject vector that already exists with different config.
        //
        // Validate by adding vector to the config, so that `plan` and `apply_action`
        // are always in sync.

        let mut params = self
            .collection(&collection)
            .expect("collection exists")
            .config
            .params
            .clone();

        add_vector_to_config(&mut params, vector_name, config)?;

        Ok(vec![Action::AddNamedVector {
            collection,
            vector_name: vector_name.clone(),
            config: Box::new(config.clone()),
        }])
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_delete_named_vector(&self, op: &DeleteNamedVector) -> StorageResult<Actions> {
        let DeleteNamedVector {
            collection_name,
            vector_name,
        } = op;

        let collection = self.resolve_collection(collection_name)?;

        // Deleting vector that does not exist is a no-op, not an error

        Ok(vec![Action::DropNamedVector {
            collection,
            vector_name: vector_name.clone(),
        }])
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_change_aliases(&self, op: &ChangeAliasesOperation) -> StorageResult<Actions> {
        let ChangeAliasesOperation { actions } = op;

        // Validate all `actions` before emitting anything, and emit a single `UpdateAliases`,
        // which the applier writes in one go. So either all `actions` apply, or none of them do.
        //
        // `ToC::update_aliases` runs the same actions against a copy of the mapping it saves
        // once, and owns the function both call.

        let mut aliases = self.aliases.clone();

        apply_alias_actions(&mut aliases, actions, |collection| {
            self.has_collection(collection)
        })?;

        let set: BTreeMap<_, _> = aliases
            .iter()
            .filter(|(alias, collection)| self.aliases.get(alias) != Some(collection))
            .map(|(alias, collection)| (alias.clone(), collection.clone()))
            .collect();

        let remove: BTreeSet<_> = self
            .aliases
            .iter()
            .map(|(alias, _)| alias)
            .filter(|alias| aliases.get(alias).is_none())
            .cloned()
            .collect();

        if set.is_empty() && remove.is_empty() {
            return Ok(Actions::new());
        }

        Ok(vec![Action::UpdateAliases { set, remove }])
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_create_payload_index(&self, op: &CreatePayloadIndex) -> StorageResult<Actions> {
        let CreatePayloadIndex {
            collection_name,
            field_name,
            field_schema,
        } = op;

        let collection = self.resolve_collection(collection_name)?;

        Ok(vec![Action::SetPayloadIndex {
            collection,
            field_name: field_name.clone(),
            field_schema: field_schema.clone(),
        }])
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_drop_payload_index(&self, op: &DropPayloadIndex) -> StorageResult<Actions> {
        let DropPayloadIndex {
            collection_name,
            field_name,
        } = op;

        let collection = self.resolve_collection(collection_name)?;

        Ok(vec![Action::DropPayloadIndex {
            collection,
            field_name: field_name.clone(),
        }])
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_create_shard_key(
        &self,
        context: &NodeContext,
        op: &CreateShardKey,
    ) -> StorageResult<Actions> {
        let CreateShardKey {
            collection_name,
            shard_key,
            placement,
            initial_state,
        } = op;

        let collection = self.resolve_collection(collection_name)?;
        let collection_state = self.collection(&collection).expect("collection exists");

        let sharding_method = collection_state
            .config
            .params
            .sharding_method
            .unwrap_or_default();

        if sharding_method != ShardingMethod::Custom {
            return Err(StorageError::bad_request(format!(
                "Shard Key {shard_key} cannot be created with Auto sharding method"
            )));
        }

        if collection_state.shards_key_mapping.contains_key(shard_key) {
            return Err(StorageError::bad_request(format!(
                "Shard key {shard_key} already exists"
            )));
        }

        // TODO: Check that nested *replica* placement lists are not empty (e.g., `[[], [], []]`)

        if placement.is_empty() {
            return Err(StorageError::bad_request(format!(
                "Shard key {shard_key} placement cannot be empty"
            )));
        }

        let unknown_peers: Vec<_> = placement
            .iter()
            .flatten()
            .filter(|peer_id| !self.peer_address_by_id.contains_key(peer_id))
            .collect();

        if !unknown_peers.is_empty() {
            return Err(StorageError::bad_request(format!(
                "Shard Key {shard_key} placement contains unknown peers: {unknown_peers:?}"
            )));
        }

        let max_id = collection_state
            .shards_key_mapping
            .iter_shard_ids()
            .max()
            .unwrap_or(0);

        let base_id = max_id + 1;

        let init_state = initial_state.unwrap_or_else(|| {
            let use_initializing = context.is_distributed
                && self.all_peers_at_version(&create_custom_shards_in_initializing_state() /* [port, QT13] */);

            if use_initializing {
                ReplicaState::Initializing
            } else {
                ReplicaState::Active
            }
        });

        let shards: Vec<_> = placement
            .iter()
            .enumerate()
            .map(|(idx, replicas)| (base_id + idx as ShardId, replicas.clone(), init_state))
            .collect();

        Ok(vec![Action::CreateAndRegisterShards {
            collection,
            shard_key: Some(shard_key.clone()),
            shards,
        }])
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_drop_shard_key(
        &self,
        context: &NodeContext,
        op: &DropShardKey,
    ) -> StorageResult<Actions> {
        let DropShardKey {
            collection_name,
            shard_key,
        } = op;

        let collection = self.resolve_collection(collection_name)?;
        let collection_state = self.collection(&collection).expect("collection exists");

        let sharding_method = collection_state
            .config
            .params
            .sharding_method
            .unwrap_or_default();

        if sharding_method != ShardingMethod::Custom {
            return Err(StorageError::bad_request(format!(
                "shard key {shard_key} cannot be removed with Auto sharding method"
            )));
        }

        let mut planned = self.clone();
        let mut actions = Actions::new();

        if let Some(resharding) = &collection_state.resharding { // [port, QT10] a let chain, nested
            if let Some(resharding_shard_key) = &resharding.shard_key {
                if resharding_shard_key == shard_key {
                    let abort = self.plan_abort_resharding(
                        context,
                        collection.clone(),
                        &resharding.key(),
                        true,
                        AbortReshardingScope::default(),
                    )?;

                    apply_actions(&mut planned, &abort);
                    actions.extend(abort);
                }
            }
        }

        let collection_state = planned.collection(&collection).expect("collection exists");

        let Some(shard_ids) = collection_state.shards_key_mapping.get(shard_key) else {
            return Ok(actions);
        };

        let mut shard_ids: Vec<_> = shard_ids.iter().copied().collect();
        shard_ids.sort_unstable();

        actions.extend([
            Action::InvalidateCleanLocalShards {
                collection: collection.clone(),
                shard_ids: shard_ids.clone(),
            },
            Action::RemoveShardKey {
                collection: collection.clone(),
                shard_key: shard_key.clone(),
            },
        ]);

        actions.extend(shard_ids.into_iter().map(|shard_id| Action::DropShard {
            collection: collection.clone(),
            shard_id,
        }));

        Ok(actions)
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_resharding(
        &self,
        context: &NodeContext,
        collection_name: &str,
        op: &ReshardingOperation,
    ) -> StorageResult<Actions> {
        let collection = self.resolve_collection(collection_name)?;

        if !context.is_distributed {
            return Err(StorageError::service_error(
                "Can't handle resharding, this is a single node deployment",
            ));
        }

        match op {
            ReshardingOperation::Start(key) => self.plan_start_resharding(collection, key),

            ReshardingOperation::CommitRead(key) => {
                self.plan_commit_read_resharding(collection, key)
            }

            ReshardingOperation::CommitWrite(key) => {
                self.plan_commit_write_resharding(collection, key)
            }

            ReshardingOperation::Finish(key) => self.plan_finish_resharding(collection, key),

            ReshardingOperation::Abort(key) => self.plan_abort_resharding(
                context,
                collection,
                key,
                false,
                AbortReshardingScope::default(),
            ),
        }
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_start_resharding(
        &self,
        collection: String,
        key: &ReshardKey,
    ) -> StorageResult<Actions> {
        let state = self.collection(&collection).expect("collection exists");

        let sharding_method = state.config.params.sharding_method.unwrap_or_default();

        match (sharding_method, &key.shard_key) {
            (ShardingMethod::Auto, None) => (),
            (ShardingMethod::Custom, Some(_)) => (),

            (ShardingMethod::Auto, Some(shard_key)) => {
                return Err(StorageError::bad_request(format!(
                    "cannot specify shard key {shard_key} on collection with auto sharding",
                )));
            }

            (ShardingMethod::Custom, None) => {
                return Err(StorageError::bad_request(
                    "must specify shard key on collection with custom sharding",
                ));
            }
        }

        // The shard key may have been dropped after Start was proposed
        if let Some(shard_key) = &key.shard_key { // [port, QT10] a let chain, nested
            if !state.shards_key_mapping.contains_key(shard_key) {
                return Err(StorageError::bad_request(format!(
                    "{shard_key} hashring does not exist"
                )));
            }
        }

        if let Some(current) = &state.resharding { // [port, QT10] a let chain, nested
            if !current.matches(key) {
                return Err(StorageError::bad_request(format!(
                    "another resharding is in progress:\n{current:#?}"
                )));
            }
        }

        let is_new_resharding = state.resharding.is_none();

        if is_new_resharding && key.direction == ReshardingDirection::Down {
            let shard_ids = shard_ids_for_key(state, key.shard_key.as_ref());

            if shard_ids.len() <= 1 {
                return Err(StorageError::bad_request(format!(
                    "cannot remove shard {} by resharding down, it is the last shard",
                    key.shard_id,
                )));
            }

            if !state.shards.contains_key(&key.shard_id) {
                return Err(StorageError::bad_request(format!(
                    "shard holder does not contain shard {} replica set",
                    key.shard_id,
                )));
            }
        }

        let mut actions = Actions::new();

        if key.direction == ReshardingDirection::Up && !state.shards.contains_key(&key.shard_id) {
            actions.push(Action::CreateAndRegisterShards {
                collection: collection.clone(),
                shard_key: key.shard_key.clone(),
                shards: vec![(key.shard_id, vec![key.peer_id], ReplicaState::Resharding)],
            });
        }

        if is_new_resharding {
            let resharding = ReshardState::new(
                key.uuid,
                key.direction,
                key.peer_id,
                key.shard_id,
                key.shard_key.clone(),
            );

            actions.push(Action::SetReshardingState {
                collection: collection.clone(),
                state: Some(resharding),
            });
        }

        if key.direction == ReshardingDirection::Up && sharding_method == ShardingMethod::Auto {
            let shard_number = key
                .shard_id
                .checked_add(1)
                .and_then(NonZeroU32::new)
                .expect("cannot have more than u32::MAX shards after resharding");

            if state.config.params.shard_number != shard_number {
                actions.push(Action::SetShardNumber {
                    collection,
                    shard_number,
                });
            }
        }

        Ok(actions)
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_commit_read_resharding(
        &self,
        collection: String,
        key: &ReshardKey,
    ) -> StorageResult<Actions> {
        let state = self.collection(&collection).expect("collection exists");

        let Some(resharding) = &state.resharding else {
            return Ok(Actions::new());
        };

        if resharding.matches(key) && resharding.stage >= ReshardingStage::ReadHashRingCommitted {
            return Ok(Actions::new());
        }

        check_resharding_state(resharding, key, ReshardingStage::MigratingPoints)?;

        let shard_ids = match key.direction {
            ReshardingDirection::Up => shard_ids_for_key(state, key.shard_key.as_ref())
                .into_iter()
                .filter(|&shard_id| shard_id != key.shard_id)
                .collect(),

            ReshardingDirection::Down => vec![key.shard_id],
        };

        Ok(vec![
            Action::SetReshardingStage {
                collection: collection.clone(),
                stage: ReshardingStage::ReadHashRingCommitted,
            },
            Action::InvalidateCleanLocalShards {
                collection,
                shard_ids,
            },
        ])
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_commit_write_resharding(
        &self,
        collection: String,
        key: &ReshardKey,
    ) -> StorageResult<Actions> {
        let state = self.collection(&collection).expect("collection exists");

        let Some(resharding) = &state.resharding else {
            return Ok(Actions::new());
        };

        if resharding.matches(key) && resharding.stage >= ReshardingStage::WriteHashRingCommitted {
            return Ok(Actions::new());
        }

        check_resharding_state(resharding, key, ReshardingStage::ReadHashRingCommitted)?;

        Ok(vec![Action::SetReshardingStage {
            collection,
            stage: ReshardingStage::WriteHashRingCommitted,
        }])
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_finish_resharding(
        &self,
        collection: String,
        key: &ReshardKey,
    ) -> StorageResult<Actions> {
        let state = self.collection(&collection).expect("collection exists");

        let Some(resharding) = &state.resharding else {
            return Ok(Actions::new());
        };

        check_resharding_state(resharding, key, ReshardingStage::WriteHashRingCommitted)?;

        let mut actions = Actions::new();

        if key.direction == ReshardingDirection::Down {
            if let Some(shard_key) = &key.shard_key { // [port, QT10] a let chain, nested
                if let Some(shard_ids) = state.shards_key_mapping.get(shard_key) {
                    if shard_ids.contains(&key.shard_id) {
                        actions.push(Action::RemoveShardFromKeyMapping {
                            collection: collection.clone(),
                            shard_id: key.shard_id,
                            shard_key: shard_key.clone(),
                        });
                    }
                }
            }

            let is_auto_sharding =
                state.config.params.sharding_method.unwrap_or_default() == ShardingMethod::Auto;

            if is_auto_sharding {
                // TODO: When starting resharding, validate that auto-sharding scale-down targets
                // the last nonzero shard, so a malformed entry cannot panic here
                let shard_number = NonZeroU32::new(key.shard_id)
                    .expect("cannot have zero shards after finishing resharding down");

                if state.config.params.shard_number != shard_number {
                    actions.push(Action::SetShardNumber {
                        collection: collection.clone(),
                        shard_number,
                    });
                }
            }

            if state.shards.contains_key(&key.shard_id) {
                actions.push(Action::DropShard {
                    collection: collection.clone(),
                    shard_id: key.shard_id,
                });
            }
        }

        actions.push(Action::SetReshardingState {
            collection,
            state: None,
        });

        Ok(actions)
    }

    #[verifier::external_body] // [QD2-c] not yet verified; its `ensures` is trusted until it is (QT19)
    fn plan_abort_resharding(
        &self,
        context: &NodeContext,
        collection: String,
        key: &ReshardKey,
        force: bool,
        scope: AbortReshardingScope,
    ) -> (r: StorageResult<Actions>)
        ensures r is Ok ==> keeps_collections(r.unwrap()@),
    {
        let state = self.collection(&collection).expect("collection exists");

        if !force {
            let Some(resharding) = &state.resharding else {
                return Ok(Actions::new());
            };

            if !resharding.matches(key) {
                return Ok(Actions::new());
            }

            if resharding.stage >= ReshardingStage::ReadHashRingCommitted {
                return Err(StorageError::bad_request(format!(
                    "can't abort resharding {key}, because read hash ring has been committed \
                     already, resharding must be completed",
                )));
            }
        }

        let shard_ids = match key.direction {
            ReshardingDirection::Up => vec![key.shard_id],
            ReshardingDirection::Down => shard_ids_for_key(state, key.shard_key.as_ref()),
        };

        let mut actions = vec![Action::InvalidateCleanLocalShards {
            collection: collection.clone(),
            shard_ids,
        }];

        if key.direction == ReshardingDirection::Down {
            actions.extend(self.plan_restore_resharding_replicas(&collection, key, scope));

            actions.push(Action::DeleteMigratedPoints {
                collection: collection.clone(),
                key: key.clone(),
            });
        }

        actions.push(Action::RevertHashRing {
            collection: collection.clone(),
            key: key.clone(),
        });

        if key.direction == ReshardingDirection::Up {
            actions.extend(self.plan_abort_resharding_up(&collection, key));
        }

        let mut transfers: Vec<_> = state
            .transfers
            .iter()
            .filter(|transfer| {
                let is_related = transfer.is_related_to_resharding(key);
                let should_skip = scope.skip_transfer == Some(transfer.key());
                is_related && !should_skip
            })
            .collect();

        transfers.sort_by_key(|transfer| transfer_sort_key(transfer.key()));

        for transfer in transfers {
            let transfer_key = transfer.key();

            actions.push(Action::StopTransferDriver {
                collection: collection.clone(),
                key: transfer_key,
            });

            if context.peer_id == transfer.from {
                actions.push(Action::RevertProxyShard {
                    collection: collection.clone(),
                    shard_id: transfer.shard_id,
                });
            }

            actions.push(Action::UnregisterTransfer {
                collection: collection.clone(),
                key: transfer_key,
                outcome: TransferOutcome::Abort,
            });
        }

        actions.push(Action::SetReshardingState {
            collection,
            state: None,
        });

        #[cfg(feature = "staging")]
        if let Some(resharding) = &state.resharding { // [port, QT10] a let chain, nested
            if resharding.stage < ReshardingStage::ReadHashRingCommitted {
                if resharding.direction == ReshardingDirection::Down {
                    actions.push(Action::TestCrashAfterScaleDownStateClear);
                }

                actions.push(Action::TestPauseReshardingAbort);
            }
        }

        Ok(actions)
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_restore_resharding_replicas(
        &self,
        collection: &str,
        key: &ReshardKey,
        scope: AbortReshardingScope,
    ) -> Actions {
        let state = self.collection(collection).expect("collection exists");

        let mut actions = Actions::new();
        for (&shard_id, shard) in &state.shards {
            if !shard_belongs_to_key(state, shard_id, key.shard_key.as_ref()) {
                continue;
            }

            if shard_id == key.shard_id {
                continue;
            }

            for (&peer_id, &replica_state) in &shard.replicas {
                if !replica_state.is_resharding() {
                    continue;
                }

                if scope.skip_replica == Some((shard_id, peer_id)) {
                    continue;
                }

                actions.push(Action::SetReplicaState {
                    collection: collection.into(),
                    shard_id,
                    peer_id,
                    state: ReplicaState::Active,
                });
            }
        }

        actions
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_abort_resharding_up(&self, collection: &str, key: &ReshardKey) -> Actions {
        let state = self.collection(collection).expect("collection exists");

        let mut actions = Actions::new();

        let is_auto_sharding =
            state.config.params.sharding_method.unwrap_or_default() == ShardingMethod::Auto;

        if is_auto_sharding {
            // TODO: When starting resharding, validate that auto-sharding scale-up targets
            //       the next shard ID, so a malformed entry targeting shard 0 cannot panic here
            let shard_number = NonZeroU32::new(key.shard_id)
                .expect("cannot have zero shards after aborting resharding up");

            if state.config.params.shard_number != shard_number {
                actions.push(Action::SetShardNumber {
                    collection: collection.into(),
                    shard_number,
                });
            }
        } else if let Some(shard_key) = &key.shard_key { // [port, QT10] a let chain, nested
            if let Some(shard_ids) = state.shards_key_mapping.get(shard_key) {
                if shard_ids.contains(&key.shard_id) {
                    actions.push(Action::RemoveShardFromKeyMapping {
                        collection: collection.into(),
                        shard_id: key.shard_id,
                        shard_key: shard_key.clone(),
                    });
                }
            }
        }

        if state.shards.contains_key(&key.shard_id) {
            actions.push(Action::DropShard {
                collection: collection.into(),
                shard_id: key.shard_id,
            });
        }

        actions
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_transfer(
        &self,
        context: &NodeContext,
        collection_name: &str,
        op: &ShardTransferOperations,
    ) -> StorageResult<Actions> {
        // TODO: Validate transfer keys and operations.
        //
        // `StreamRecords` may specify `to_shard_id`, with or without `filter`;
        // `filter` always requires `to_shard_id`.
        // `Snapshot` and `WalDelta` must specify neither `to_shard_id` nor `filter`.
        // `ReshardingStreamRecords` must specify `to_shard_id` and must not specify `filter`.
        //
        // `Restart` can only restart a non-resharding transfer with neither
        // `to_shard_id` nor `filter`.
        //
        // Current validation accepts some invalid combinations and rejects some valid ones.

        let collection = self.resolve_collection(collection_name)?;

        if !context.is_distributed {
            return Err(StorageError::service_error(
                "Can't handle transfer, this is a single node deployment",
            ));
        }

        match op {
            ShardTransferOperations::Start(transfer) => {
                self.plan_start_transfer(context, collection, transfer)
            }

            ShardTransferOperations::Restart(restart) => {
                self.plan_restart_transfer(context, collection, restart)
            }

            ShardTransferOperations::Finish(transfer) => {
                self.plan_finish_transfer(context, collection, transfer)
            }

            &ShardTransferOperations::SnapshotRecovered(key)
            | &ShardTransferOperations::RecoveryToPartial(key) => {
                self.plan_recovery_to_partial(collection, key)
            }

            &ShardTransferOperations::Abort {
                transfer,
                reason: _,
            } => self.plan_abort_transfer(context, collection, transfer),
        }
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_start_transfer(
        &self,
        context: &NodeContext,
        collection: String,
        transfer: &ShardTransfer,
    ) -> StorageResult<Actions> {
        let state = self.collection(&collection).expect("collection exists");
        validate_transfer(transfer, &self.peer_address_by_id, state)?;

        let method = self.resolve_transfer_method(context, state, transfer)?;

        let mut transfer = transfer.clone();
        transfer.method = Some(method);

        let mut actions = Actions::new();

        #[cfg(feature = "staging")]
        if context.peer_id == transfer.from {
            actions.push(Action::TestPauseShardTransferStart);
        }

        actions.push(Action::RegisterTransfer {
            collection: collection.clone(),
            transfer: transfer.clone(),
        });

        let destination_shard = transfer.to_shard_id.unwrap_or(transfer.shard_id);

        if context.peer_id == transfer.to {
            actions.push(Action::InitLocalShard {
                collection: collection.clone(),
                shard_id: destination_shard,
                mode: LocalShardInitMode::EnsureExists,
            });
        }

        let initial_state = initial_replica_state_for_transfer(state, method)?;

        actions.push(Action::SetReplicaState {
            collection: collection.clone(),
            shard_id: destination_shard,
            peer_id: transfer.to,
            state: initial_state,
        });

        if context.peer_id == transfer.from {
            actions.push(Action::SpawnTransferDriver {
                collection,
                transfer,
            });
        }

        Ok(actions)
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn resolve_transfer_method(
        &self,
        context: &NodeContext,
        state: &State,
        transfer: &ShardTransfer,
    ) -> StorageResult<ShardTransferMethod> {
        if let Some(method) = transfer.method {
            return Ok(method);
        }

        if self.all_peers_at_version(&Version::new(1, 18, 0)) {
            return Err(StorageError::service_error(format!(
                "Shard transfer {}:{} -> {} has no method set; the coordinating peer must pick a \
                 transfer method before submitting to consensus",
                transfer.shard_id, transfer.from, transfer.to,
            )));
        }

        let optimizers = match &context.optimizers_overwrite {
            Some(overwrite) => state.config.optimizer_config.update(overwrite),
            None => state.config.optimizer_config.clone(),
        };

        let prevent_unoptimized = optimizers.prevent_unoptimized.unwrap_or(false);

        let method = if prevent_unoptimized {
            ShardTransferMethod::Snapshot
        } else {
            context
                .default_shard_transfer_method
                .unwrap_or(ShardTransferMethod::StreamRecords)
        };

        Ok(method)
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_restart_transfer(
        &self,
        context: &NodeContext,
        collection: String,
        restart: &ShardTransferRestart,
    ) -> StorageResult<Actions> {
        let state = self.collection(&collection).expect("collection exists");

        let key = restart.key();
        let method = restart.method;

        let Some(mut transfer) = transfer_by_key(state, key).cloned() else {
            return Err(missing_transfer(key));
        };

        if transfer.method == Some(method) {
            return Ok(Actions::new());
        }

        let initial_state = initial_replica_state_for_transfer(state, method)?;

        if !state.shards.contains_key(&transfer.shard_id) {
            return Err(StorageError::bad_request(format!(
                "Shard {} doesn't exist",
                transfer.shard_id,
            )));
        }

        // Transfer restart should only be used for *ordinary* transfers.
        // Ordinary transfers must never specify `to_shard_id` and `filter`.

        let is_ordinary_transfer =
            // inhibit rustfmt
            transfer.method != Some(ShardTransferMethod::ReshardingStreamRecords)
            && transfer.to_shard_id.is_none()
            && transfer.filter.is_none();

        if !is_ordinary_transfer {
            log::error!(
                "Unsupported restart of transfer {key:?} (method: {:?}); \
                 only non-resharding transfers without `to_shard_id` or `filter` can be restarted",
                transfer.method,
            );

            debug_assert_ne!(
                transfer.method,
                Some(ShardTransferMethod::ReshardingStreamRecords),
            );

            debug_assert_eq!(transfer.to_shard_id, None);
            debug_assert_eq!(transfer.filter, None);
        }

        if method == ShardTransferMethod::ReshardingStreamRecords {
            log::error!(
                "Unsupported restart method `ReshardingStreamRecords` requested \
                 for transfer {key:?}",
            );

            debug_assert_ne!(method, ShardTransferMethod::ReshardingStreamRecords);
        }

        transfer.method = Some(method);
        transfer.to_shard_id = None;
        transfer.filter = None;

        let mut actions = vec![Action::StopTransferDriver {
            collection: collection.clone(),
            key,
        }];

        if context.peer_id == transfer.from {
            actions.push(Action::RevertProxyShard {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
            });
        }

        if context.peer_id == restart.to {
            actions.push(Action::InitLocalShard {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
                mode: LocalShardInitMode::ResetToEmpty,
            });
        }

        actions.extend([
            Action::SetReplicaState {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
                peer_id: transfer.to,
                state: initial_state,
            },
            Action::SetTransferMethod {
                collection: collection.clone(),
                key,
                method,
            },
        ]);

        if context.peer_id == restart.from {
            actions.push(Action::SpawnTransferDriver {
                collection,
                transfer,
            });
        }

        Ok(actions)
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_finish_transfer(
        &self,
        context: &NodeContext,
        collection: String,
        transfer: &ShardTransfer,
    ) -> StorageResult<Actions> {
        let state = self.collection(&collection).expect("collection exists");

        let key = transfer.key();

        if transfer_by_key(state, key).is_none() {
            return Err(missing_transfer(key));
        }

        let mut actions = vec![Action::StopTransferDriver {
            collection: collection.clone(),
            key,
        }];

        let is_resharding = transfer.is_resharding();
        let destination_shard = transfer.to_shard_id.unwrap_or(transfer.shard_id);

        let mut is_destination_active = false;

        if let Some(shard) = state.shards.get(&destination_shard) { // [port, QT10] a let chain, nested
            if shard.replicas.contains_key(&transfer.to) {
                let replica_state = if is_resharding {
                    match state.resharding.as_ref().map(|state| state.direction) {
                        Some(ReshardingDirection::Up) => ReplicaState::Resharding,
                        Some(ReshardingDirection::Down) => ReplicaState::ReshardingScaleDown,
                        None => ReplicaState::Dead,
                    }
                } else {
                    ReplicaState::Active
                };

                actions.push(Action::SetReplicaState {
                    collection: collection.clone(),
                    shard_id: destination_shard,
                    peer_id: transfer.to,
                    state: replica_state,
                });

                is_destination_active = replica_state == ReplicaState::Active;
            }
        }

        let source_exists = state.shards.contains_key(&transfer.shard_id);
        let keep_source = transfer.sync || is_resharding;

        if source_exists && keep_source && context.peer_id == transfer.from {
            actions.push(Action::UnproxifyShard {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
            });
        }

        if source_exists && !keep_source && is_destination_active {
            if context.peer_id == transfer.from {
                actions.push(Action::InvalidateCleanLocalShards {
                    collection: collection.clone(),
                    shard_ids: vec![transfer.shard_id],
                });
            }

            actions.push(Action::RemoveReplica {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
                peer_id: transfer.from,
            });
        }

        actions.push(Action::UnregisterTransfer {
            collection,
            key,
            outcome: TransferOutcome::Finish,
        });

        Ok(actions)
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_recovery_to_partial(
        &self,
        collection: String,
        key: ShardTransferKey,
    ) -> StorageResult<Actions> {
        let state = self.collection(&collection).expect("collection exists");

        let Some(transfer) = transfer_by_key(state, key) else {
            return Err(missing_transfer(key));
        };

        // `RecoveryToPartial` should only be used for `Snapshot` and `WalDelta` transfers.
        // These transfer methods must never specify `to_shard_id` or `filter`.

        let is_snapshot_or_wal_delta = matches!(
            transfer.method,
            Some(ShardTransferMethod::Snapshot | ShardTransferMethod::WalDelta),
        );

        let has_optional_fields = transfer.to_shard_id.is_some() || transfer.filter.is_some();

        if !is_snapshot_or_wal_delta || has_optional_fields {
            log::error!(
                "Unsupported `RecoveryToPartial` for transfer {key:?} (method: {:?}); \
                 expected a `Snapshot` or `WalDelta` transfer without `to_shard_id` or `filter`",
                transfer.method,
            );

            debug_assert!(is_snapshot_or_wal_delta);
            debug_assert_eq!(transfer.to_shard_id, None);
            debug_assert_eq!(transfer.filter, None);
        }

        let current = state
            .shards
            .get(&key.shard_id)
            .and_then(|shard| shard.replicas.get(&key.to))
            .copied()
            .ok_or_else(|| {
                StorageError::bad_input(format!(
                    "Replica {} of {collection}:{} does not exist",
                    key.to, key.shard_id,
                ))
            })?;

        let is_partial_snapshot_or_recovery = matches!(
            current,
            ReplicaState::PartialSnapshot | ReplicaState::Recovery
        );

        if !is_partial_snapshot_or_recovery {
            return Err(StorageError::bad_input(format!(
                "Replica {} of {collection}:{} has unexpected {current:?} (expected {:?} or {:?})",
                key.to,
                key.shard_id,
                ReplicaState::PartialSnapshot,
                ReplicaState::Recovery,
            )));
        }

        Ok(vec![Action::SetReplicaState {
            collection,
            shard_id: key.shard_id,
            peer_id: key.to,
            state: ReplicaState::Partial,
        }])
    }

    fn plan_abort_transfer(
        &self,
        context: &NodeContext,
        collection: String,
        key: ShardTransferKey,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // [QD2-c] the `expect` below
        ensures r is Ok ==> keeps_collections(r.unwrap()@),
    {
        // [port, QT16] `AbortTransferScope::default()`: its one field written out
        self.plan_abort_transfer_scoped(context, collection, key, AbortTransferScope { skip_replica: None })
    }

    fn plan_abort_transfer_scoped(
        &self,
        context: &NodeContext,
        collection: String,
        key: ShardTransferKey,
        scope: AbortTransferScope,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // [QD2-c] the `expect` below
        ensures r is Ok ==> keeps_collections(r.unwrap()@),
    {
        let state = self.collection(&collection).expect("collection exists");

        let Some(transfer) = transfer_by_key(state, key).cloned() else {
            return Err(missing_transfer(key));
        };

        let mut actions = Actions::new();

        if transfer.is_resharding() { // [port, QT10] a let chain, nested
            if let Some(resharding) = &state.resharding {
                let abort = self.plan_abort_resharding(
                    context,
                    collection.clone(),
                    &resharding.key(),
                    false,
                    // [port, QT16] `..Default::default()`: the other field written out
                    AbortReshardingScope {
                        skip_replica: None,
                        skip_transfer: Some(key),
                    },
                )?;

                extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`
            }
        }

        extend_vec(&mut actions, self.plan_abort_transfer_record(context, collection, &transfer, scope)); // [port, QT16]
        Ok(actions)
    }

    fn plan_abort_transfer_record(
        &self,
        context: &NodeContext,
        collection: String,
        transfer: &ShardTransfer,
        scope: AbortTransferScope,
    ) -> (r: Actions)
        requires self.collections@.contains_key(collection), // [QD2-c] the `expect` below
        ensures keeps_collections(r@),
    {
        let state = self.collection(&collection).expect("collection exists");

        let key = transfer.key();

        let mut actions = vec![Action::StopTransferDriver {
            collection: collection.clone(),
            key,
        }];

        let destination_shard = key.to_shard_id.unwrap_or(key.shard_id);

        // Mark an existing destination replica `Dead` for a sync transfer,
        // or remove it for a move, unless the caller removes it.
        //
        // Resharding transfers skip this step because `plan_abort_resharding`
        // restores replica states or drops the new shard.
        if !transfer.is_resharding() { // [port, QT10] a let chain, nested
            if scope.skip_replica != Some((destination_shard, transfer.to)) {
                if let Some(shard) = state.shards.get(&destination_shard) {
                    if shard.replicas.contains_key(&transfer.to) {
                        if transfer.sync {
                            actions.push(Action::SetReplicaState {
                                collection: collection.clone(),
                                shard_id: destination_shard,
                                peer_id: transfer.to,
                                state: ReplicaState::Dead,
                            });
                        } else {
                            // [port, QT16] `actions.extend([a, b])`: two pushes
                            actions.push(Action::InvalidateCleanLocalShards {
                                collection: collection.clone(),
                                shard_ids: vec![destination_shard],
                            });
                            actions.push(Action::RemoveReplica {
                                collection: collection.clone(),
                                shard_id: destination_shard,
                                peer_id: transfer.to,
                            });
                        }
                    }
                }
            }
        }

        if context.peer_id == transfer.from {
            actions.push(Action::RevertProxyShard {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
            });
        }

        actions.push(Action::UnregisterTransfer {
            collection,
            key,
            outcome: TransferOutcome::Abort,
        });

        actions
    }

    pub fn plan_set_shard_replica_state(
        &self,
        context: &NodeContext,
        op: &SetShardReplicaState,
    ) -> StorageResult<Actions> {
        let &SetShardReplicaState {
            ref collection_name,
            shard_id,
            peer_id,
            state: new_state,
            from_state,
        } = op;

        let collection = self.resolve_collection(collection_name)?;
        let state = self.collection(&collection).expect("collection exists");

        let Some(shard) = state.shards.get(&shard_id) else {
            if new_state == ReplicaState::Dead { // [port, QT10] a let chain, nested
                if let Some(resharding) = &state.resharding {
                    if resharding.shard_id == shard_id {
                        let abort = self.plan_abort_resharding(
                            context,
                            collection,
                            &resharding.key(),
                            false,
                            // [port, QT16] `AbortReshardingScope::default()`: its fields written out
                            AbortReshardingScope { skip_replica: None, skip_transfer: None },
                        )?;

                        return Ok(abort);
                    }
                }
            }

            return Err(err_shard_missing(shard_id)); // [port, QT17]
        };

        let peer_exists = self.peer_address_by_id.contains_key(&peer_id);
        let current_state = shard.replicas.get(&peer_id).copied();

        if !peer_exists && current_state.is_none() {
            return Err(err_replica_unknown(peer_id, shard_id, new_state)); // [port, QT17]
        }

        if from_state.is_some() && current_state != from_state {
            return Err(err_replica_from_state(peer_id, shard_id, current_state, from_state)); // [port, QT17]
        }

        if is_last_source_of_truth(&shard.replicas, peer_id) && !new_state.is_active() {
            return Err(err_last_active(peer_id, shard_id)); // [port, QT17]
        }

        let mut planned = self.clone();
        let mut actions = Actions::new();

        if new_state == ReplicaState::Dead { // [port, QT10] a let chain, nested
            if let Some(current_state) = current_state {
                if current_state.is_resharding() {
                    if let Some(resharding) = &state.resharding {
                        let abort = self.plan_abort_resharding(
                            context,
                            collection.clone(),
                            &resharding.key(),
                            false,
                            // [port, QT16] `..Default::default()`: the other field written out
                            AbortReshardingScope {
                                skip_replica: Some((shard_id, peer_id)),
                                skip_transfer: None,
                            },
                        )?;

                        apply_actions(&mut planned, &abort);
                        extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`

                        let shard_exists = planned
                            .collection(&collection)
                            .expect("collection exists")
                            .shards
                            .contains_key(&shard_id);

                        if !shard_exists {
                            return Ok(actions);
                        }
                    }
                }
            }
        }

        if new_state == ReplicaState::Dead {
            let planned_collection = planned.collection(&collection).expect("collection exists");

            let fixed_cancellation =
                planned.all_peers_at_version(&abort_transfers_on_shard_drop_fix_from_version()); // [port, QT13]

            // [port, QT8] `.transfers.iter().filter(..).map(ShardTransfer::key).collect()`
            let mut transfers: Vec<_> = transfers_of_replica(&planned_collection.transfers, peer_id, shard_id, fixed_cancellation);

            sort_transfer_keys(&mut transfers); // [port, QT8] `transfers.sort_by_key(|&key| transfer_sort_key(key))`

            // [port, QT16] `for key in transfers`: by index
            let mut i: usize = 0;
            while i < transfers.len()
                invariant
                    planned.collections@.contains_key(collection),
                decreases transfers.len() - i,
            {
                let key = transfers[i];
                let abort = planned.plan_abort_transfer(context, collection.clone(), key)?;
                apply_actions(&mut planned, &abort);
                extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`
                i += 1;
            }
        }

        actions.push(Action::SetReplicaState {
            collection,
            shard_id,
            peer_id,
            state: new_state,
        });

        Ok(actions)
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_update_peer_metadata(&self, peer_id: PeerId, metadata: &PeerMetadata) -> Actions {
        // Check if operation is already applied
        if self.peer_metadata_by_id.get(&peer_id) == Some(metadata) {
            return Actions::new();
        }

        vec![Action::SetPeerMetadata {
            peer_id,
            metadata: metadata.clone(),
        }]
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_update_cluster_metadata(&self, key: &str, value: &JsonValue) -> Actions {
        let current = self.cluster_metadata.get(key);

        // Check if operation is already applied
        let applied = match value.is_null() {
            true => current.is_none(),
            false => current == Some(value),
        };

        if applied {
            return Actions::new();
        }

        vec![Action::SetClusterMetadataKey {
            key: key.into(),
            value: value.clone(),
        }]
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_set_quota_config(&self, config: &QuotaConfig) -> Actions { // [port, QT14] `&config: &QuotaConfig` (a pattern parameter)
        let config = *config; // [port, QT14]
        // `QuotaManager::set_config` additionally clears exceeded-quota flags,
        // so we always emit the action, even if the config is the same
        vec![Action::SetQuotaConfig { config }]
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_add_peer(&self, peer_id: PeerId, uri: &str) -> StorageResult<Actions> {
        let uri = uri.parse().map_err(|err| {
            StorageError::service_error(format!("failed to parse peer URI: {err}"))
        })?;

        if self.peer_address_by_id.get(&peer_id) == Some(&uri) {
            return Ok(Actions::new());
        }

        Ok(vec![Action::AddPeer { peer_id, uri }])
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_remove_peer(
        &self,
        context: &NodeContext,
        peer_id: PeerId,
    ) -> StorageResult<Actions> {
        let mut planned = self.clone();
        let mut actions = Actions::new();
        let mut collections: Vec<_> = self.collections.keys().cloned().collect();
        collections.sort();

        for collection in collections {
            let collection_actions =
                planned.plan_remove_peer_from_collection(context, &collection, peer_id)?;
            apply_actions(&mut planned, &collection_actions);
            actions.extend(collection_actions);
        }

        // Channel-service cleanup is applier-internal, so the action is still needed when
        // modeled peer state is already absent.
        actions.push(Action::RemovePeer { peer_id });

        Ok(actions)
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    fn plan_remove_peer_from_collection(
        &self,
        context: &NodeContext,
        collection: &str,
        peer_id: PeerId,
    ) -> StorageResult<Actions> {
        let state = self.collection(collection).expect("collection exists");
        let mut planned = self.clone();
        let mut actions = Actions::new();

        if let Some(resharding) = state
            .resharding
            .as_ref()
            .filter(|resharding| resharding.peer_id == peer_id)
        {
            let abort = self.plan_abort_resharding(
                context,
                collection.into(),
                &resharding.key(),
                true,
                AbortReshardingScope::default(),
            )?;
            apply_actions(&mut planned, &abort);
            actions.extend(abort);
        }

        let mut transfers: Vec<_> = planned
            .collection(collection)
            .expect("collection exists")
            .transfers
            .iter()
            .filter(|transfer| transfer.from == peer_id || transfer.to == peer_id)
            .map(ShardTransfer::key)
            .collect();
        transfers.sort_by_key(|&key| transfer_sort_key(key));

        for key in transfers {
            // An earlier resharding abort can unregister other related transfers
            let transfer = transfer_by_key(
                planned.collection(collection).expect("collection exists"),
                key,
            );

            if transfer.is_none() {
                continue;
            }

            let abort = planned.plan_abort_transfer(context, collection.into(), key)?;
            apply_actions(&mut planned, &abort);
            actions.extend(abort);
        }

        let mut shards: Vec<_> = planned
            .collection(collection)
            .expect("collection exists")
            .shards
            .iter()
            .filter_map(|(&shard_id, shard)| {
                shard.replicas.contains_key(&peer_id).then_some(shard_id)
            })
            .collect();
        shards.sort_unstable();

        actions.extend(shards.into_iter().map(|shard_id| Action::RemoveReplica {
            collection: collection.into(),
            shard_id,
            peer_id,
        }));

        Ok(actions)
    }
}

#[verifier::external_body] // [QD2-c] not yet verified
fn check_resharding_state(
    state: &ReshardState,
    key: &ReshardKey,
    expected_stage: ReshardingStage,
) -> StorageResult<()> {
    if !state.matches(key) {
        return Err(StorageError::bad_request(format!(
            "another resharding is in progress:\n{state:#?}"
        )));
    }

    if state.stage != expected_stage {
        return Err(StorageError::bad_request(format!(
            "expected resharding stage {expected_stage:?}, got {:?}",
            state.stage,
        )));
    }

    Ok(())
}

#[verifier::external_body] // [QD2-c] not yet verified
fn shard_ids_for_key(
    state: &State,
    shard_key: Option<&ShardKey>,
) -> Vec<ShardId> {
    let mut shard_ids: Vec<_> = match shard_key {
        Some(shard_key) => state
            .shards_key_mapping
            .get(shard_key)
            .into_iter()
            .flatten()
            .copied()
            .collect(),

        None => state
            .shards
            .keys()
            .copied()
            .filter(|&shard_id| shard_belongs_to_key(state, shard_id, None))
            .collect(),
    };

    shard_ids.sort_unstable();
    shard_ids
}

#[verifier::external_body] // [QD2-c] not yet verified
fn shard_belongs_to_key(
    state: &State,
    shard_id: ShardId,
    shard_key: Option<&ShardKey>,
) -> bool {
    match shard_key {
        Some(shard_key) => state
            .shards_key_mapping
            .get(shard_key)
            .is_some_and(|shard_ids| shard_ids.contains(&shard_id)),

        None => state
            .shards_key_mapping
            .values()
            .all(|shard_ids| !shard_ids.contains(&shard_id)),
    }
}

fn transfer_by_key(
    state: &State,
    key: ShardTransferKey,
) -> Option<&ShardTransfer> {
    transfer_set_find(&state.transfers, key) // [port, QT8] `.iter().find(|transfer| transfer.key() == key)`
}

fn transfer_sort_key(key: ShardTransferKey) -> (ShardId, Option<ShardId>, PeerId, PeerId) {
    (key.shard_id, key.to_shard_id, key.from, key.to)
}

#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn apply_actions(state: &mut ClusterState, actions: &[Action])
    ensures keeps_collections(actions@) ==> final(state).collections@.dom() == old(state).collections@.dom(),
{
    // [port, QT16] `for action in actions`: by index
    let mut i: usize = 0;
    while i < actions.len()
        invariant
            0 <= i <= actions.len(),
            keeps_collections(actions@) ==> state.collections@.dom() == old(state).collections@.dom(),
        decreases actions.len() - i,
    {
        state.apply_action(&actions[i]);
        i += 1;
    }
}

fn is_last_source_of_truth(
    replicas: &std::collections::HashMap<PeerId, ReplicaState>,
    peer_id: PeerId,
) -> bool {
    let active_peers: Vec<_> = active_replica_peers(replicas); // [port, QT8] `.iter().filter_map(..).collect()`

    if active_peers.is_empty() { // [port, QT10] a let chain, nested
        if let Some(state) = replicas.get(&peer_id) {
            if matches!(state, ReplicaState::Initializing | ReplicaState::Listener) {
                return true;
            }
        }
    }

    active_peers.len() == 1 && active_peers.contains(&peer_id)
}

#[verifier::external_body] // [port, QT17] builds its message with `format!`; the variant is the contract
fn missing_transfer(key: ShardTransferKey) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "There is no transfer for shard {} from {} to {}",
        key.shard_id, key.from, key.to,
    ))
}

fn initial_replica_state_for_transfer(
    state: &State,
    method: ShardTransferMethod,
) -> StorageResult<ReplicaState> {
    match method {
        ShardTransferMethod::StreamRecords => Ok(ReplicaState::Partial),
        ShardTransferMethod::Snapshot | ShardTransferMethod::WalDelta => Ok(ReplicaState::Recovery),
        ShardTransferMethod::ReshardingStreamRecords => {
            // [port, QT16] `.as_ref().map(|resharding| resharding.direction).ok_or_else(|| ..)?`: a match
            let direction = match &state.resharding {
                Some(resharding) => resharding.direction,
                None => {
                    return Err(StorageError::bad_input(
                        "can't start resharding transfer, because resharding is not in progress",
                    ));
                }
            };

            match direction {
                ReshardingDirection::Up => Ok(ReplicaState::Resharding),
                ReshardingDirection::Down => Ok(ReplicaState::ReshardingScaleDown),
            }
        }
    }
}

#[verifier::external_body] // [QD2-c] not yet verified
fn validate_transfer(
    transfer: &ShardTransfer,
    peer_addresses: &PeerAddressById,
    state: &State,
) -> StorageResult<()> {
    let source_replicas = state
        .shards
        .get(&transfer.shard_id)
        .map(|shard| &shard.replicas);

    let Some(source_replicas) = source_replicas else {
        return Err(StorageError::bad_request(format!(
            "Shard {} does not exist",
            transfer.shard_id,
        )));
    };

    if !peer_addresses.contains_key(&transfer.from) {
        return Err(StorageError::bad_request(format!(
            "Peer {} does not exist",
            transfer.from,
        )));
    }
    if !peer_addresses.contains_key(&transfer.to) {
        return Err(StorageError::bad_request(format!(
            "Peer {} does not exist",
            transfer.to,
        )));
    }

    let is_active_or_resharding_scale_down = matches!(
        source_replicas.get(&transfer.from),
        Some(ReplicaState::Active | ReplicaState::ReshardingScaleDown),
    );

    if !is_active_or_resharding_scale_down {
        return Err(StorageError::bad_request(format!(
            "Shard {} is not active on peer {}",
            transfer.shard_id, transfer.from,
        )));
    }

    let destination_replicas = transfer
        .to_shard_id
        .and_then(|shard_id| state.shards.get(&shard_id))
        .map(|shard| &shard.replicas);

    if transfer_by_key(state, transfer.key()).is_some() {
        let destination_replicas = destination_replicas.unwrap_or(source_replicas);

        if let Some(replica_state) = destination_replicas.get(&transfer.to) { // [port, QT10] a let chain, nested
            if replica_state.is_partial_or_recovery() {
                return Err(StorageError::bad_request(format!(
                    "Shard {} is already involved in transfer {} -> {}",
                    transfer.shard_id, transfer.from, transfer.to,
                )));
            }
        }
    }

    let conflicting_transfer = state
        .transfers
        .iter()
        .filter(|existing| {
            existing.key() != transfer.key() && existing.shard_id == transfer.shard_id
        })
        .find(|existing| {
            existing.from == transfer.from
                || existing.to == transfer.from
                || existing.from == transfer.to
                || existing.to == transfer.to
        });

    if let Some(existing) = conflicting_transfer {
        return Err(StorageError::bad_request(format!(
            "Shard {} is already involved in transfer {} -> {}",
            transfer.shard_id, existing.from, existing.to,
        )));
    }

    let is_resharding = transfer.method == Some(ShardTransferMethod::ReshardingStreamRecords);

    let (transfer_kind, transfer_name) = if is_resharding {
        ("resharding", "Resharding")
    } else if transfer.filter.is_some() {
        ("filtered points", "Filtered")
    } else {
        if let Some(to_shard_id) = transfer.to_shard_id {
            return Err(StorageError::bad_request(format!(
                "Target shard {to_shard_id} can only be set for {:?} \
                 or filtered streaming records transfers",
                ShardTransferMethod::ReshardingStreamRecords,
            )));
        }

        return Ok(());
    };

    let Some(to_shard_id) = transfer.to_shard_id else {
        return Err(StorageError::bad_request(format!(
            "Target shard is not set for {transfer_kind} transfer",
        )));
    };

    let Some(destination_replicas) = destination_replicas else {
        return Err(StorageError::bad_request(format!(
            "Destination shard {to_shard_id} does not exist",
        )));
    };

    if transfer.shard_id == to_shard_id {
        return Err(StorageError::bad_request(format!(
            "Source and target shard must be different for {transfer_kind} transfer, both are \
             {to_shard_id}",
        )));
    }

    if destination_replicas.get(&transfer.to) == Some(&ReplicaState::Dead) {
        return Err(StorageError::bad_request(format!(
            "{transfer_name} shard transfer can't be started, because destination shard {}/{to_shard_id} is dead",
            transfer.to,
        )));
    }

    if !is_resharding {
        return Ok(());
    }

    let source_key = state
        .shards_key_mapping
        .iter()
        .find(|(_, shard_ids)| shard_ids.contains(&transfer.shard_id))
        .map(|(key, _)| key);

    let target_key = state
        .shards_key_mapping
        .iter()
        .find(|(_, shard_ids)| shard_ids.contains(&to_shard_id))
        .map(|(key, _)| key);

    if source_key != target_key {
        return Err(StorageError::bad_request(format!(
            "Source and target shard must have the same shard key, but they have \
             {source_key:?} and {target_key:?}",
        )));
    }

    Ok(())
}

} // verus!

//! [QD1-4] lib/storage/src/content_manager/consensus_state_machine/state/mod.rs at the pin. Not in the first cut:
//! `resolve_collection` (it builds an error message with `format!`) and `all_peers_at_version` (semver order), both
//! with `plan` in QD2.
#![allow(unused_imports)]
use std::collections::HashMap;
use vstd::prelude::*;

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::csm::action::Action;

pub mod apply;

verus! {

/// Cluster state modeled by consensus state machine. Mirrors [`SnapshotData`].
///
/// [`SnapshotData`]: crate::content_manager::consensus_manager::SnapshotData
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ClusterState {
    pub collections: HashMap<CollectionId, State>,
    pub aliases: AliasMapping,
    pub peer_address_by_id: PeerAddressById,
    pub peer_metadata_by_id: PeerMetadataById,
    pub cluster_metadata: HashMap<String, JsonValue>,
    pub quota_config: QuotaConfig,
}

impl ClusterState {
    pub fn collection(&self, collection: &CollectionId) -> Option<&State> { // [port, QT4] `&str` -> `&CollectionId`
        self.collections.get(collection)
    }

    pub fn has_collection(&self, collection: &CollectionId) -> bool { // [port, QT4]
        self.collections.contains_key(collection)
    }
}

} // verus!

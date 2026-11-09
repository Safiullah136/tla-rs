//! [QD1-3] The abstract cluster-metadata state (docs/ghost-log/qdrant/roadmap.md §3, spec.md §1). Ours: Qdrant has no
//! upstream spec. First slice: collections, their shards and replicas, and ordinary shard transfers. Collection names
//! are abstract identifiers (aliases are resolved before an operation reaches the model); configuration, shard keys,
//! resharding, payload schemas, aliases and peer metadata come with later slices.
use vstd::prelude::*;

verus! {

/// [QD3-1, S2] Peer and shard identifiers keep the implementation's widths: the model only compares them.
pub type PeerId = u64;

pub type ShardId = u32;

/// [QD3-1, S2] A collection name (its characters), already resolved.
pub type CId = Seq<char>;

/// A replica's state (Qdrant's `ReplicaState`, all eleven).
pub enum RState {
    Active,
    Dead,
    Partial,
    Initializing,
    Listener,
    PartialSnapshot,
    Recovery,
    Resharding,
    ReshardingScaleDown,
    ActiveRead,
    ManualRecovery,
}

impl RState {
    /// Serves reads and writes as an up-to-date copy (Qdrant's `is_active`).
    pub open spec fn active(self) -> bool {
        self is Active || self is ReshardingScaleDown
    }

    /// A copy that has not served yet but holds the shard's only data when nothing is active: Qdrant's
    /// `is_last_source_of_truth` protects it.
    pub open spec fn founding(self) -> bool {
        self is Initializing || self is Listener
    }
}

/// How a transfer moves the data. The method decides the destination's state while the transfer runs.
pub enum Method {
    StreamRecords,
    Snapshot,
    WalDelta,
}

/// An ordinary shard transfer: the shard's data goes from `from` to `to`; `sync` keeps the source (replication),
/// otherwise the source replica is removed when the transfer finishes (a move).
pub struct Transfer {
    pub shard: ShardId,
    pub from: PeerId,
    pub to: PeerId,
    pub sync: bool,
    pub method: Method,
}

/// What names a transfer (Qdrant's `ShardTransferKey`, without the resharding target).
pub struct TKey {
    pub shard: ShardId,
    pub from: PeerId,
    pub to: PeerId,
}

impl Transfer {
    pub open spec fn key(self) -> TKey {
        TKey { shard: self.shard, from: self.from, to: self.to }
    }

    /// `(peer, shard)` is this transfer's source or its destination (Qdrant's `is_source_or_target`).
    pub open spec fn involves(self, shard: ShardId, peer: PeerId) -> bool {
        self.shard == shard && (self.from == peer || self.to == peer)
    }

    /// The destination's state while the transfer runs (Qdrant's `initial_replica_state_for_transfer`).
    pub open spec fn running_state(self) -> RState {
        match self.method {
            Method::StreamRecords => RState::Partial,
            Method::Snapshot | Method::WalDelta => RState::Recovery,
        }
    }
}

/// A shard's replicas.
pub type Replicas = Map<PeerId, RState>;

/// One collection (the slice of Qdrant's `collection_state::State` this model keeps).
pub struct Coll {
    pub shards: Map<ShardId, Replicas>,
    pub transfers: Set<Transfer>,
}

/// The cluster (the slice of Qdrant's `ClusterState` this model keeps).
pub struct CState {
    pub collections: Map<CId, Coll>,
    pub peers: Set<PeerId>,
}

/// The shard still has a source of truth: an active replica, or, when none is active, a founding one.
pub open spec fn has_source(r: Replicas) -> bool {
    (exists|p: PeerId| #![trigger r[p]] r.contains_key(p) && r[p].active())
        || (exists|p: PeerId| #![trigger r[p]] r.contains_key(p) && r[p].founding())
}

/// The registered transfer named `k`, if any.
pub open spec fn has_key(coll: Coll, k: TKey) -> bool {
    exists|t: Transfer| #![trigger coll.transfers.contains(t)] coll.transfers.contains(t) && t.key() == k
}

} // verus!

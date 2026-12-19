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

    /// [QD12] A copy a resharding is filling or draining (Qdrant's `is_resharding`).
    pub open spec fn resharding(self) -> bool {
        self is Resharding || self is ReshardingScaleDown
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

/// [QD12] A shard key and a resharding's identifier (Qdrant's `ShardKey` and the `Uuid` of a `ReshardKey`): the
/// model only compares them.
pub type SKey = int;

pub type RId = int;

/// [QD12] A resharding adds a shard to a shard key's hash ring (`Up`) or takes one away (`Down`).
pub enum Dir {
    Up,
    Down,
}

/// [QD12] How far a resharding is (Qdrant's `ReshardingStage`, in order).
pub enum Stage {
    Migrating,
    ReadCommitted,
    WriteCommitted,
}

impl Stage {
    pub open spec fn rank(self) -> int {
        match self {
            Stage::Migrating => 0,
            Stage::ReadCommitted => 1,
            Stage::WriteCommitted => 2,
        }
    }
}

/// [QD12] What names a resharding (Qdrant's `ReshardKey`): the shard it adds or removes, the peer that drives it,
/// and the shard key whose ring changes (`None`: the collection's one ring, auto sharding).
pub struct RKey {
    pub id: RId,
    pub dir: Dir,
    pub peer: PeerId,
    pub shard: ShardId,
    pub key: Option<SKey>,
}

/// [QD12] The resharding in progress (Qdrant's `ReshardState`): at most one per collection.
pub struct Reshard {
    pub k: RKey,
    pub stage: Stage,
}

/// [QD12-5] A resharding transfer, a "move": points go from shard `shard` on peer `from` to shard `to_shard` on peer
/// `to` (Qdrant's transfers with the method `ReshardingStreamRecords`). It is its own name.
pub struct Move {
    pub shard: ShardId,
    pub to_shard: ShardId,
    pub from: PeerId,
    pub to: PeerId,
}

/// [QD12-5] The move belongs to resharding `k`: a scale-up's moves fill its new shard, a scale-down's drain its
/// shard (Qdrant's `is_related_to_resharding`).
pub open spec fn related(mv: Move, k: RKey) -> bool {
    match k.dir {
        Dir::Up => mv.to_shard == k.shard,
        Dir::Down => mv.shard == k.shard,
    }
}

/// One collection (the slice of Qdrant's `collection_state::State` this model keeps).
pub struct Coll {
    pub shards: Map<ShardId, Replicas>,
    pub transfers: Set<Transfer>,
    /// [QD12] the shards of each shard key (custom sharding); a shard under no key is on the collection's one ring
    pub keys: Map<SKey, Set<ShardId>>,
    /// [QD12]
    pub resharding: Option<Reshard>,
    /// [QD12] the collection shards automatically: one ring, no shard keys (Qdrant's sharding method `Auto`; the
    /// other is `Custom`). Set at creation, never changed.
    pub auto: bool,
    /// [QD12-5] the registered resharding transfers
    pub moves: Set<Move>,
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

/// [QD12] The shard is on `key`'s ring: listed under the key, or, for no key, listed under none (Qdrant's
/// `shard_belongs_to_key`).
pub open spec fn belongs(coll: Coll, sh: ShardId, key: Option<SKey>) -> bool {
    match key {
        Some(k) => coll.keys.contains_key(k) && coll.keys[k].contains(sh),
        None => forall|k: SKey| #![trigger coll.keys[k]] coll.keys.contains_key(k) ==> !coll.keys[k].contains(sh),
    }
}

/// [QD12] The shard a running scale-up is filling: it serves nothing yet, so it needs no source of truth.
pub open spec fn filling(coll: Coll, sh: ShardId) -> bool {
    coll.resharding is Some && coll.resharding.unwrap().k.dir is Up && coll.resharding.unwrap().k.shard == sh
}

/// The registered transfer named `k`, if any.
pub open spec fn has_key(coll: Coll, k: TKey) -> bool {
    exists|t: Transfer| #![trigger coll.transfers.contains(t)] coll.transfers.contains(t) && t.key() == k
}

} // verus!

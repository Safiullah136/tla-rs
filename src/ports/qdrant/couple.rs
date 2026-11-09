//! [QD3-1] The coupling of the CSM port to the cluster-metadata model (docs/ghost-log/qdrant/roadmap.md §4,
//! spec.md §1): the view from `ClusterState` to the model's `CState`, the first slice's scope (`gate`), and the lemmas
//! the refinement proofs share. Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::actions as qa;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::support_specs::str_key;

verus! {

// ---------------------------------------------------------------------------------------------
// The view
// ---------------------------------------------------------------------------------------------

pub open spec fn rstate_view(r: ReplicaState) -> m::RState {
    match r {
        ReplicaState::Active => m::RState::Active,
        ReplicaState::Dead => m::RState::Dead,
        ReplicaState::Partial => m::RState::Partial,
        ReplicaState::Initializing => m::RState::Initializing,
        ReplicaState::Listener => m::RState::Listener,
        ReplicaState::PartialSnapshot => m::RState::PartialSnapshot,
        ReplicaState::Recovery => m::RState::Recovery,
        ReplicaState::Resharding => m::RState::Resharding,
        ReplicaState::ReshardingScaleDown => m::RState::ReshardingScaleDown,
        ReplicaState::ActiveRead => m::RState::ActiveRead,
        ReplicaState::ManualRecovery => m::RState::ManualRecovery,
    }
}

/// The ordinary methods; `ReshardingStreamRecords` is outside the first slice (`gate`).
pub open spec fn method_view(x: ShardTransferMethod) -> m::Method {
    match x {
        ShardTransferMethod::StreamRecords => m::Method::StreamRecords,
        ShardTransferMethod::Snapshot => m::Method::Snapshot,
        ShardTransferMethod::WalDelta => m::Method::WalDelta,
        ShardTransferMethod::ReshardingStreamRecords => m::Method::StreamRecords,
    }
}

/// An ordinary transfer (the first slice): no target shard, no filter, a method that is not resharding.
pub open spec fn ordinary(t: ShardTransfer) -> bool {
    &&& t.to_shard_id is None
    &&& t.filter is None
    &&& t.method is Some
    &&& !(t.method.unwrap() is ReshardingStreamRecords)
}

pub open spec fn transfer_view(t: ShardTransfer) -> m::Transfer {
    m::Transfer { shard: t.shard_id, from: t.from, to: t.to, sync: t.sync, method: method_view(t.method.unwrap()) }
}

pub open spec fn key_view(k: ShardTransferKey) -> m::TKey {
    m::TKey { shard: k.shard_id, from: k.from, to: k.to }
}

pub open spec fn replicas_view(r: Map<PeerId, ReplicaState>) -> m::Replicas {
    r.map_values(|st: ReplicaState| rstate_view(st))
}

pub open spec fn shards_view(sh: Map<ShardId, ShardInfo>) -> Map<ShardId, m::Replicas> {
    sh.map_values(|si: ShardInfo| replicas_view(si.replicas@))
}

pub open spec fn transfers_view(ts: Set<ShardTransfer>) -> Set<m::Transfer> {
    ts.map(|t: ShardTransfer| transfer_view(t))
}

pub open spec fn coll_view(st: State) -> m::Coll {
    m::Coll { shards: shards_view(st.shards@), transfers: transfers_view(st.transfers@) }
}

/// Collections by name: the key is the name's characters.
pub open spec fn collections_view(c: Map<String, State>) -> Map<m::CId, m::Coll> {
    Map::new(c.dom().map(|s: String| s@), |k: Seq<char>| coll_view(c[str_key(k)]))
}

pub open spec fn view(s: ClusterState) -> m::CState {
    m::CState { collections: collections_view(s.collections@), peers: s.peer_address_by_id@.dom() }
}

/// A storage action as the model's (`None`: outside the first slice). Actions that touch nothing the view keeps
/// (configuration, payload schemas, aliases, metadata, the node-local drivers, proxies and shards) are `Local`.
pub open spec fn act_view(a: Action) -> Option<qa::Act> {
    match a {
        Action::CreateCollection { collection, state } =>
            if coll_gate(*state) { Some(qa::Act::CreateCollection { c: collection@, coll: coll_view(*state) }) } else { None },
        Action::DropCollection { collection } => Some(qa::Act::DropCollection { c: collection@ }),
        Action::SetReplicaState { collection, shard_id, peer_id, state } =>
            Some(qa::Act::SetReplicaState { c: collection@, shard: shard_id, peer: peer_id, st: rstate_view(state) }),
        Action::RemoveReplica { collection, shard_id, peer_id } =>
            Some(qa::Act::RemoveReplica { c: collection@, shard: shard_id, peer: peer_id }),
        Action::RegisterTransfer { collection, transfer } =>
            if ordinary(transfer) { Some(qa::Act::RegisterTransfer { c: collection@, t: transfer_view(transfer) }) } else { None },
        Action::UnregisterTransfer { collection, key, outcome: _ } =>
            if key.to_shard_id is None { Some(qa::Act::UnregisterTransfer { c: collection@, k: key_view(key) }) } else { None },
        Action::UpdateCollectionConfig { .. } | Action::AddNamedVector { .. } | Action::DropNamedVector { .. }
        | Action::SetPayloadIndex { .. } | Action::DropPayloadIndex { .. } | Action::SetShardNumber { .. }
        | Action::InvalidateCleanLocalShards { .. } | Action::InitLocalShard { .. } | Action::DeleteMigratedPoints { .. }
        | Action::RevertHashRing { .. } | Action::StopTransferDriver { .. } | Action::RevertProxyShard { .. }
        | Action::UnproxifyShard { .. } | Action::SpawnTransferDriver { .. } | Action::UpdateAliases { .. }
        | Action::SetPeerMetadata { .. } | Action::SetClusterMetadataKey { .. } | Action::SetQuotaConfig { .. } =>
            Some(qa::Act::Local),
        // peers, shard keys, shard numbers' shards, transfer restarts, resharding: later slices
        Action::AddPeer { .. } | Action::RemovePeer { .. } | Action::CreateAndRegisterShards { .. }
        | Action::RemoveShardKey { .. } | Action::DropShard { .. } | Action::RemoveShardFromKeyMapping { .. }
        | Action::SetTransferMethod { .. } | Action::SetReshardingState { .. } | Action::SetReshardingStage { .. } => None,
    }
}

// ---------------------------------------------------------------------------------------------
// The first slice's scope
// ---------------------------------------------------------------------------------------------

/// A collection inside the slice: its transfers are ordinary, and no resharding is in progress.
pub open spec fn coll_gate(st: State) -> bool {
    &&& forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) ==> ordinary(t)
    &&& st.resharding is None
}

pub open spec fn gate(s: ClusterState) -> bool {
    forall|k: String| #[trigger] s.collections@.contains_key(k) ==> coll_gate(s.collections@[k])
}

// ---------------------------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------------------------

/// Looking a collection up in the view by its name's characters finds the collection stored under the name.
pub proof fn lemma_collections_view(c: Map<String, State>, name: String)
    ensures
        collections_view(c).contains_key(name@) == c.contains_key(name),
        c.contains_key(name) ==> collections_view(c)[name@] == coll_view(c[name]),
{
    broadcast use crate::ports::qdrant::support_specs::group_string_keys;
    if c.contains_key(name) {
        assert(c.dom().map(|s: String| s@).contains(name@));
    }
    if collections_view(c).contains_key(name@) {
        let s = choose|s: String| c.dom().contains(s) && #[trigger] s@ == name@;
        assert(str_key(s@) == s && str_key(name@) == name);
    }
}

/// Two transfers in the slice with the same view are the same transfer.
pub proof fn lemma_transfer_view_injective(a: ShardTransfer, b: ShardTransfer)
    requires ordinary(a), ordinary(b), transfer_view(a) == transfer_view(b),
    ensures a == b,
{
    assert(a.method.unwrap() == b.method.unwrap()) by {
        assert(method_view(a.method.unwrap()) == method_view(b.method.unwrap()));
    }
}

/// The view commutes with updating one replica.
pub proof fn lemma_replicas_view_insert(r: Map<PeerId, ReplicaState>, p: PeerId, rs: ReplicaState)
    ensures replicas_view(r.insert(p, rs)) == replicas_view(r).insert(p, rstate_view(rs)),
{
    assert(replicas_view(r.insert(p, rs)) =~= replicas_view(r).insert(p, rstate_view(rs)));
}

/// The view commutes with removing one replica.
pub proof fn lemma_replicas_view_remove(r: Map<PeerId, ReplicaState>, p: PeerId)
    ensures replicas_view(r.remove(p)) == replicas_view(r).remove(p),
{
    assert(replicas_view(r.remove(p)) =~= replicas_view(r).remove(p));
}

/// The view commutes with updating one shard.
pub proof fn lemma_shards_view_insert(sh: Map<ShardId, ShardInfo>, k: ShardId, si: ShardInfo)
    ensures shards_view(sh.insert(k, si)) == shards_view(sh).insert(k, replicas_view(si.replicas@)),
{
    assert(shards_view(sh.insert(k, si)) =~= shards_view(sh).insert(k, replicas_view(si.replicas@)));
}

/// The view commutes with updating one collection (by name).
pub proof fn lemma_collections_view_insert(c: Map<String, State>, name: String, st: State)
    ensures collections_view(c.insert(name, st)) == collections_view(c).insert(name@, coll_view(st)),
{
    broadcast use crate::ports::qdrant::support_specs::group_string_keys;
    let l = collections_view(c.insert(name, st));
    let r = collections_view(c).insert(name@, coll_view(st));
    assert forall|k: Seq<char>| #[trigger] l.contains_key(k) == r.contains_key(k) by {
        lemma_collections_view(c.insert(name, st), str_key(k));
        lemma_collections_view(c, str_key(k));
    }
    assert forall|k: Seq<char>| #[trigger] l.contains_key(k) implies l[k] == r[k] by {
        lemma_collections_view(c.insert(name, st), str_key(k));
        lemma_collections_view(c, str_key(k));
    }
    assert(l =~= r);
}

/// Storing back, under its name, a collection state with the same view changes nothing in the view.
pub proof fn lemma_collections_view_same(c: Map<String, State>, name: String, st: State)
    requires c.contains_key(name), coll_view(st) == coll_view(c[name]),
    ensures collections_view(c.insert(name, st)) == collections_view(c),
{
    lemma_collections_view_insert(c, name, st);
    lemma_collections_view(c, name);
    assert(collections_view(c).insert(name@, coll_view(st)) =~= collections_view(c));
}

/// The view commutes with dropping one collection (by name).
pub proof fn lemma_collections_view_remove(c: Map<String, State>, name: String)
    ensures collections_view(c.remove(name)) == collections_view(c).remove(name@),
{
    broadcast use crate::ports::qdrant::support_specs::group_string_keys;
    let l = collections_view(c.remove(name));
    let r = collections_view(c).remove(name@);
    assert forall|k: Seq<char>| #[trigger] l.contains_key(k) == r.contains_key(k) by {
        lemma_collections_view(c.remove(name), str_key(k));
        lemma_collections_view(c, str_key(k));
    }
    assert forall|k: Seq<char>| #[trigger] l.contains_key(k) implies l[k] == r[k] by {
        lemma_collections_view(c.remove(name), str_key(k));
        lemma_collections_view(c, str_key(k));
    }
    assert(l =~= r);
}

/// The view commutes with registering one transfer.
pub proof fn lemma_transfers_view_insert(ts: Set<ShardTransfer>, t: ShardTransfer)
    ensures transfers_view(ts.insert(t)) == transfers_view(ts).insert(transfer_view(t)),
{
    assert(transfers_view(ts.insert(t)) =~= transfers_view(ts).insert(transfer_view(t))) by {
        assert forall|x: m::Transfer| #[trigger] transfers_view(ts.insert(t)).contains(x)
            implies transfers_view(ts).insert(transfer_view(t)).contains(x) by {
            let y = choose|y: ShardTransfer| #[trigger] ts.insert(t).contains(y) && transfer_view(y) == x;
            if y != t { assert(ts.contains(y)); }
        }
        assert forall|x: m::Transfer| #[trigger] transfers_view(ts).insert(transfer_view(t)).contains(x)
            implies transfers_view(ts.insert(t)).contains(x) by {
            if x != transfer_view(t) {
                let y = choose|y: ShardTransfer| #[trigger] ts.contains(y) && transfer_view(y) == x;
                assert(ts.insert(t).contains(y));
            } else {
                assert(ts.insert(t).contains(t));
            }
        }
    }
}

/// The view commutes with unregistering the transfers named `key` (in the slice: no target shard).
pub proof fn lemma_transfers_view_filter(ts: Set<ShardTransfer>, key: ShardTransferKey)
    requires
        key.to_shard_id is None,
        forall|t: ShardTransfer| #[trigger] ts.contains(t) ==> ordinary(t),
    ensures
        transfers_view(ts.filter(|t: ShardTransfer| spec_key(t) != key))
            == transfers_view(ts).filter(|x: m::Transfer| x.key() != key_view(key)),
{
    let l = transfers_view(ts.filter(|t: ShardTransfer| spec_key(t) != key));
    let r = transfers_view(ts).filter(|x: m::Transfer| x.key() != key_view(key));
    assert forall|x: m::Transfer| #[trigger] l.contains(x) implies r.contains(x) by {
        let y = choose|y: ShardTransfer| ts.filter(|t: ShardTransfer| spec_key(t) != key).contains(y) && transfer_view(y) == x;
        assert(ts.contains(y));
    }
    assert forall|x: m::Transfer| #[trigger] r.contains(x) implies l.contains(x) by {
        let y = choose|y: ShardTransfer| #[trigger] ts.contains(y) && transfer_view(y) == x;
        assert(ts.filter(|t: ShardTransfer| spec_key(t) != key).contains(y));
    }
    assert(l =~= r);
}

} // verus!


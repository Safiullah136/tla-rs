//! [QD1-3] P2, the metadata invariant (roadmap.md §3), stated on the model. The proof that every operation keeps
//! it is QD4; the initial state is proved here.
use vstd::prelude::*;
use super::types::*;
use super::model::*;

verus! {

/// Every shard of every collection has a source of truth (Qdrant: "Shard must have at least one active replica").
/// [QD12] The one exception is the shard a running scale-up is filling.
pub open spec fn sources_ok(s: CState) -> bool {
    forall|c: CId, sh: ShardId| #![trigger s.collections[c].shards[sh]]
        s.collections.contains_key(c) && s.collections[c].shards.contains_key(sh)
            ==> has_source(s.collections[c].shards[sh]) || filling(s.collections[c], sh)
}

/// [QD12] The shard keys of a collection: every listed shard exists, and a shard is listed under one key at most.
pub open spec fn coll_keys_ok(coll: Coll) -> bool {
    &&& forall|k: SKey, sh: ShardId| #![trigger coll.keys[k].contains(sh)]
        coll.keys.contains_key(k) && coll.keys[k].contains(sh) ==> coll.shards.contains_key(sh)
    &&& forall|k: SKey, j: SKey, sh: ShardId| #![trigger coll.keys[k].contains(sh), coll.keys[j].contains(sh)]
        coll.keys.contains_key(k) && coll.keys.contains_key(j) && coll.keys[k].contains(sh) && coll.keys[j].contains(sh)
            ==> k == j
}

/// [QD12] The resharding in progress names an existing shard on its key's ring, and has a key exactly under custom
/// sharding.
pub open spec fn coll_resharding_ok(coll: Coll) -> bool {
    coll.resharding is Some ==> {
        let k = coll.resharding.unwrap().k;
        coll.shards.contains_key(k.shard) && belongs(coll, k.shard, k.key) && coll.auto == (k.key is None)
    }
}

/// [QD12-5] Every registered move names two existing shards.
pub open spec fn coll_moves_ok(coll: Coll) -> bool {
    forall|mv: Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv)
        ==> coll.shards.contains_key(mv.shard) && coll.shards.contains_key(mv.to_shard)
}

pub open spec fn resharding_ok(s: CState) -> bool {
    forall|c: CId| #![trigger s.collections[c]] s.collections.contains_key(c)
        ==> coll_keys_ok(s.collections[c]) && coll_resharding_ok(s.collections[c]) && coll_moves_ok(s.collections[c])
}

/// The transfers of a collection: each names an existing shard and two different peers; one transfer per name;
/// two transfers of one shard share no peer (Qdrant's start check, `validate_transfer`).
pub open spec fn coll_transfers_ok(coll: Coll) -> bool {
    &&& forall|t: Transfer| #![trigger coll.transfers.contains(t)]
        coll.transfers.contains(t) ==> coll.shards.contains_key(t.shard) && t.from != t.to
    &&& forall|t: Transfer, u: Transfer| #![trigger coll.transfers.contains(t), coll.transfers.contains(u)]
        coll.transfers.contains(t) && coll.transfers.contains(u) && t != u && t.shard == u.shard
            ==> t.from != u.from && t.from != u.to && t.to != u.from && t.to != u.to
}

pub open spec fn transfers_ok(s: CState) -> bool {
    forall|c: CId| #![trigger s.collections[c]] s.collections.contains_key(c) ==> coll_transfers_ok(s.collections[c])
}

/// P2.
pub open spec fn inv(s: CState) -> bool {
    sources_ok(s) && transfers_ok(s) && resharding_ok(s)
}

/// P2 holds for every operation (QD4 proves it).
pub open spec fn p2() -> bool {
    forall|s: CState, op: Op| #![trigger after(s, op)] inv(s) ==> inv(after(s, op))
}

pub proof fn theorem_p2_init(s: CState)
    requires init(s),
    ensures inv(s),
{
}

} // verus!

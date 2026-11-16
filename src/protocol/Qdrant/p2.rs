//! [QD4-1] P2 for every operation of the first slice (roadmap.md §3, spec.md §3): from a state where every shard has
//! a source of truth and the transfers are well formed, every operation, accepted or rejected, leaves such a state.
//! The guarded operations (abort, deactivate, remove) keep the sources by their guard (decision S1); a start keeps
//! the source active and registers a transfer that shares no peer with another of its shard; a finish activates the
//! destination before a move drops the source.
use vstd::prelude::*;
use super::types::*;
use super::model::*;
use super::safety::*;

verus! {

/// Every shard of the collection has a source of truth.
pub open spec fn coll_sources_ok(coll: Coll) -> bool {
    forall|sh: ShardId| #[trigger] coll.shards.contains_key(sh) ==> has_source(coll.shards[sh])
}

/// P2 of one collection.
pub open spec fn coll_inv(coll: Coll) -> bool {
    coll_sources_ok(coll) && coll_transfers_ok(coll)
}

/// P2 of the cluster is P2 of each collection.
pub proof fn lemma_inv_colls(s: CState)
    ensures inv(s) <==> forall|c: CId| #[trigger] s.collections.contains_key(c) ==> coll_inv(s.collections[c]),
{
    if inv(s) {
        assert forall|c: CId| #[trigger] s.collections.contains_key(c) implies coll_inv(s.collections[c]) by {
            assert(coll_transfers_ok(s.collections[c]));
            assert forall|sh: ShardId| #[trigger] s.collections[c].shards.contains_key(sh)
                implies has_source(s.collections[c].shards[sh]) by {
                assert(has_source(s.collections[c].shards[sh]));
            }
        }
    }
    if forall|c: CId| #[trigger] s.collections.contains_key(c) ==> coll_inv(s.collections[c]) {
        assert forall|c: CId, sh: ShardId| #![trigger s.collections[c].shards[sh]]
            s.collections.contains_key(c) && s.collections[c].shards.contains_key(sh)
            implies has_source(s.collections[c].shards[sh]) by {
            assert(coll_inv(s.collections[c]));
        }
        assert forall|c: CId| #![trigger s.collections[c]] s.collections.contains_key(c)
            implies coll_transfers_ok(s.collections[c]) by {
            assert(coll_inv(s.collections[c]));
        }
    }
}

/// Replacing one collection by one that satisfies P2 keeps P2.
pub proof fn lemma_inv_on_coll(s: CState, c: CId, coll: Coll)
    requires inv(s), coll_inv(coll),
    ensures inv(CState { collections: s.collections.insert(c, coll), ..s }),
{
    let s2 = CState { collections: s.collections.insert(c, coll), ..s };
    lemma_inv_colls(s);
    assert forall|c2: CId| #[trigger] s2.collections.contains_key(c2) implies coll_inv(s2.collections[c2]) by {
        if c2 != c {
            assert(s.collections.contains_key(c2));
        }
    }
    lemma_inv_colls(s2);
}

/// Fewer transfers over the same shards stay well formed.
pub proof fn lemma_transfers_ok_sub(coll: Coll, coll2: Coll)
    requires
        coll_transfers_ok(coll),
        coll2.shards.dom() == coll.shards.dom(),
        coll2.transfers.subset_of(coll.transfers),
    ensures coll_transfers_ok(coll2),
{
    assert forall|t: Transfer| #[trigger] coll2.transfers.contains(t)
        implies coll2.shards.contains_key(t.shard) && t.from != t.to by {
        assert(coll.transfers.contains(t));
    }
    assert forall|t: Transfer, u: Transfer| #[trigger] coll2.transfers.contains(t) && #[trigger] coll2.transfers.contains(u)
        && t != u && t.shard == u.shard implies t.from != u.from && t.from != u.to && t.to != u.from && t.to != u.to by {
        assert(coll.transfers.contains(t) && coll.transfers.contains(u));
    }
}

/// Discarding a destination's copy keeps the shards and the transfers.
pub proof fn lemma_discard_dest_frame(coll: Coll, t: Transfer, skip: Option<(ShardId, PeerId)>)
    ensures
        discard_dest(coll, t, skip).shards.dom() == coll.shards.dom(),
        discard_dest(coll, t, skip).transfers == coll.transfers,
        forall|sh: ShardId| sh != t.shard ==> #[trigger] discard_dest(coll, t, skip).shards.contains_key(sh)
            ==> discard_dest(coll, t, skip).shards[sh] == coll.shards[sh],
{
    let d = discard_dest(coll, t, skip);
    if coll.shards.contains_key(t.shard) && coll.shards[t.shard].contains_key(t.to) && skip != Some((t.shard, t.to)) {
        assert(d.shards.dom() =~= coll.shards.dom());
    }
}

/// An abort keeps the shards and only removes transfers.
pub proof fn lemma_abort_frame(coll: Coll, k: TKey, skip: Option<(ShardId, PeerId)>)
    ensures
        abort(coll, k, skip).shards.dom() == coll.shards.dom(),
        abort(coll, k, skip).transfers.subset_of(coll.transfers),
{
    lemma_discard_dest_frame(coll, transfer_of(coll, k), skip);
}

/// Aborting what a replica takes part in keeps the shards and only removes transfers.
pub proof fn lemma_abort_involving_frame(coll: Coll, shard: ShardId, peer: PeerId, skip: Option<(ShardId, PeerId)>)
    ensures
        abort_involving(coll, shard, peer, skip).shards.dom() == coll.shards.dom(),
        abort_involving(coll, shard, peer, skip).transfers.subset_of(coll.transfers),
{
    if involved(coll, shard, peer) {
        lemma_abort_frame(coll, involving(coll, shard, peer).key(), skip);
    }
}

/// A guarded operation's result keeps P2 when its guard holds: the sources by the guard, the transfers because only
/// some are removed.
pub proof fn lemma_guarded(coll: Coll, after: Coll)
    requires
        coll_inv(coll),
        keeps_sources(coll, after),
        after.shards.dom() == coll.shards.dom(),
        after.transfers.subset_of(coll.transfers),
    ensures coll_inv(after),
{
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh) implies has_source(after.shards[sh]) by {
        assert(coll.shards.contains_key(sh));
    }
    lemma_transfers_ok_sub(coll, after);
}

/// A replica set to a state: the shards stay, the transfers stay.
pub proof fn lemma_set_replica_frame(coll: Coll, shard: ShardId, peer: PeerId, st: RState)
    requires coll.shards.contains_key(shard),
    ensures
        set_replica(coll, shard, peer, st).shards.dom() == coll.shards.dom(),
        set_replica(coll, shard, peer, st).transfers == coll.transfers,
{
    assert(set_replica(coll, shard, peer, st).shards.dom() =~= coll.shards.dom());
}

pub proof fn lemma_drop_replica_frame(coll: Coll, shard: ShardId, peer: PeerId)
    requires coll.shards.contains_key(shard),
    ensures
        drop_replica(coll, shard, peer).shards.dom() == coll.shards.dom(),
        drop_replica(coll, shard, peer).transfers == coll.transfers,
{
    assert(drop_replica(coll, shard, peer).shards.dom() =~= coll.shards.dom());
}

/// A start keeps P2: the source stays active, and the new transfer shares no peer with another of its shard.
pub proof fn lemma_start(s: CState, coll: Coll, c: CId, t: Transfer)
    requires coll_inv(coll), coll_step(s, coll, Op::StartTransfer { c, t }) is Some,
    ensures coll_inv(coll_step(s, coll, Op::StartTransfer { c, t }).unwrap()),
{
    let c1 = set_replica(coll, t.shard, t.to, t.running_state());
    let after = Coll { transfers: c1.transfers.insert(t), ..c1 };
    assert(coll_step(s, coll, Op::StartTransfer { c, t }).unwrap() == after);
    lemma_set_replica_frame(coll, t.shard, t.to, t.running_state());
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh) implies has_source(after.shards[sh]) by {
        assert(coll.shards.contains_key(sh));
        if sh == t.shard {
            let r = after.shards[sh];
            assert(r.contains_key(t.from) && r[t.from].active());
        }
    }
    assert forall|x: Transfer| #[trigger] after.transfers.contains(x)
        implies after.shards.contains_key(x.shard) && x.from != x.to by {
        if x != t { assert(coll.transfers.contains(x)); }
    }
    assert forall|x: Transfer, u: Transfer| #[trigger] after.transfers.contains(x) && #[trigger] after.transfers.contains(u)
        && x != u && x.shard == u.shard implies x.from != u.from && x.from != u.to && x.to != u.from && x.to != u.to by {
        if x == t {
            assert(coll.transfers.contains(u));
            assert(!u.involves(t.shard, t.from) && !u.involves(t.shard, t.to));
        } else if u == t {
            assert(coll.transfers.contains(x));
            assert(!x.involves(t.shard, t.from) && !x.involves(t.shard, t.to));
        } else {
            assert(coll.transfers.contains(x) && coll.transfers.contains(u));
        }
    }
}

/// A finish keeps P2: the destination is active before a move drops the source.
pub proof fn lemma_finish(s: CState, coll: Coll, c: CId, t: Transfer)
    requires coll_inv(coll), coll_step(s, coll, Op::FinishTransfer { c, t }) is Some,
    ensures coll_inv(coll_step(s, coll, Op::FinishTransfer { c, t }).unwrap()),
{
    let x = choose|x: Transfer| #[trigger] coll.transfers.contains(x) && x.key() == t.key();
    assert(x.from != x.to);
    let dest = coll.shards.contains_key(t.shard) && coll.shards[t.shard].contains_key(t.to);
    let c1 = if dest { set_replica(coll, t.shard, t.to, RState::Active) } else { coll };
    let c2 = if !t.sync && dest { drop_replica(c1, t.shard, t.from) } else { c1 };
    let after = Coll { transfers: c2.transfers.filter(|y: Transfer| y.key() != t.key()), ..c2 };
    assert(coll_step(s, coll, Op::FinishTransfer { c, t }).unwrap() == after);
    if dest {
        lemma_set_replica_frame(coll, t.shard, t.to, RState::Active);
        if !t.sync { lemma_drop_replica_frame(c1, t.shard, t.from); }
    }
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh) implies has_source(after.shards[sh]) by {
        assert(coll.shards.contains_key(sh));
        if dest && sh == t.shard {
            let r = after.shards[sh];
            assert(r.contains_key(t.to) && r[t.to].active());
        }
    }
    assert(after.transfers.subset_of(coll.transfers));
    lemma_transfers_ok_sub(coll, after);
}

/// Every operation on a collection keeps the collection's P2.
pub proof fn lemma_coll_step(s: CState, coll: Coll, op: Op)
    requires coll_inv(coll), coll_step(s, coll, op) is Some,
    ensures coll_inv(coll_step(s, coll, op).unwrap()),
{
    match op {
        Op::StartTransfer { c, t } => lemma_start(s, coll, c, t),
        Op::FinishTransfer { c, t } => lemma_finish(s, coll, c, t),
        Op::AbortTransfer { c: _, k } => {
            lemma_abort_frame(coll, k, None);
            lemma_guarded(coll, abort_after(coll, k));
        },
        Op::SetReplicaState { c: _, shard, peer, state, from: _ } => {
            let c1 = if state is Dead { abort_involving(coll, shard, peer, None) } else { coll };
            if state is Dead { lemma_abort_involving_frame(coll, shard, peer, None); }
            lemma_set_replica_frame(c1, shard, peer, state);
            lemma_guarded(coll, set_after(coll, shard, peer, state));
        },
        Op::RemoveReplica { c: _, shard, peer } => {
            let c1 = abort_involving(coll, shard, peer, Some((shard, peer)));
            lemma_abort_involving_frame(coll, shard, peer, Some((shard, peer)));
            lemma_drop_replica_frame(c1, shard, peer);
            lemma_guarded(coll, remove_after(coll, shard, peer));
        },
        _ => {},
    }
}

/// A new collection keeps P2: every listed replica is a founding one, and every shard lists one.
pub proof fn lemma_new_coll(shards: Map<ShardId, Set<PeerId>>)
    requires forall|sh: ShardId| #[trigger] shards.contains_key(sh) ==> shards[sh] != Set::<PeerId>::empty(),
    ensures coll_inv(new_coll(shards)),
{
    let coll = new_coll(shards);
    assert forall|sh: ShardId| #[trigger] coll.shards.contains_key(sh) implies has_source(coll.shards[sh]) by {
        assert(shards[sh] != Set::<PeerId>::empty());
        let p = shards[sh].choose();
        if !shards[sh].contains(p) {
            assert(shards[sh] =~= Set::<PeerId>::empty());
        }
        assert(coll.shards[sh].contains_key(p) && coll.shards[sh][p].founding());
    }
}

/// P2 holds for every operation.
pub proof fn theorem_p2_step(s: CState, op: Op)
    requires inv(s),
    ensures inv(after(s, op)),
{
    lemma_inv_colls(s);
    match step(s, op) {
        None => {},
        Some(s2) => match op {
            Op::CreateCollection { c, shards } => {
                lemma_new_coll(shards);
                lemma_inv_on_coll(s, c, new_coll(shards));
            },
            Op::DeleteCollection { c } => {
                lemma_inv_colls(s2);
            },
            _ => {
                let c = op_coll(op);
                assert(s.collections.contains_key(c));
                lemma_coll_step(s, s.collections[c], op);
                lemma_inv_on_coll(s, c, coll_step(s, s.collections[c], op).unwrap());
            },
        },
    }
}

/// P2 (`safety.rs`), proved.
pub proof fn theorem_p2()
    ensures p2(),
{
    assert forall|s: CState, op: Op| #![trigger after(s, op)] inv(s) implies inv(after(s, op)) by {
        theorem_p2_step(s, op);
    }
}

} // verus!

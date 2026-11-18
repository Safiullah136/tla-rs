//! [QD12-3] Resharding in the coupling (docs/ghost-log/qdrant/roadmap.md §13): what a resharding plan must do, the
//! premises its refinement takes, and the lemmas the five plans share. Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::safety as qs;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::support_specs::{skey_id, skey_of, uuid_id, uuid_of};
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::ops::ReshardingOperation;

verus! {

// ---------------------------------------------------------------------------------------------
// Operations, premises, the refinement statement
// ---------------------------------------------------------------------------------------------

/// The plan refines the model's resharding step on collection `c`: its actions are in the scope, the model accepts
/// the operation, and the actions lead where the model's step does.
pub open spec fn rs_refines(s: ClusterState, c: String, op: qm::Op, acts: Seq<Action>) -> bool {
    let coll = coll_view(s.collections@[c]);
    &&& in_slice(acts)
    &&& qm::resharding_step(coll, op) is Some
    &&& qa::apply_all(view(s), acts_view(acts)) == qa::on_coll(view(s), c@, qm::resharding_step(coll, op).unwrap())
}

/// The abort of resharding `k` in collection `c`, as the plans call it (`skip`: a replica the caller deactivates
/// anyway): if `k` is in progress, the model's abort; otherwise nothing.
pub open spec fn abort_refines(s: ClusterState, c: String, k: m::RKey, skip: Option<(ShardId, PeerId)>, acts: Seq<Action>) -> bool {
    let coll = coll_view(s.collections@[c]);
    let want = if coll.resharding is Some && coll.resharding.unwrap().k == k { qm::abort_resharding(coll, skip) } else { Some(coll) };
    &&& in_slice(acts)
    &&& want is Some
    &&& qa::apply_all(view(s), acts_view(acts)) == qa::on_coll(view(s), c@, want.unwrap())
}

/// A resharding operation on an existing collection: the collection's step is the model's step.
pub proof fn lemma_rs_refines(s: ClusterState, c: String, op: ReshardingOperation, acts: Seq<Action>)
    requires
        s.collections@.contains_key(c),
        rs_refines(s, c, rs_op_view(c@, op), acts),
    ensures refines(s, rs_op_view(c@, op), acts),
{
    lemma_view_coll(s, c);
}

// ---------------------------------------------------------------------------------------------
// [QD12-6] When the plans accept
// ---------------------------------------------------------------------------------------------

/// The shards on `key`'s ring.
pub open spec fn ring(coll: m::Coll, key: Option<m::SKey>) -> Set<ShardId> {
    match key {
        Some(k) => if coll.keys.contains_key(k) { coll.keys[k] } else { Set::empty() },
        None => coll.shards.dom().filter(|sh: ShardId| m::belongs(coll, sh, None)),
    }
}

/// `shard_ids_for_key`'s result as a set: the shards listed under the key, or, for no key, those listed under none.
pub open spec fn code_ring(st: State, key: Option<ShardKey>) -> Set<ShardId> {
    match key {
        Some(k) => crate::ports::qdrant::support_specs::listed_under(st.shards_key_mapping.shard_key_to_shard_ids@, k),
        None => st.shards@.dom().filter(|sh: ShardId| code_belongs(st, sh, None)),
    }
}

pub proof fn lemma_ring(st: State, key: Option<ShardKey>)
    ensures code_ring(st, key) == ring(coll_view(st), opt_key_view(key)),
{
    let coll = coll_view(st);
    match key {
        Some(k) => { lemma_keys_view(st.shards_key_mapping.shard_key_to_shard_ids@, k); },
        None => {
            assert forall|sh: ShardId| code_ring(st, key).contains(sh) == ring(coll, None).contains(sh) by {
                lemma_belongs(st, sh, None);
            }
            assert(code_ring(st, key) =~= ring(coll, None));
        },
    }
}

/// When Qdrant accepts a resharding operation on a collection (the plans' checks, on the view).
pub open spec fn rs_coll_accepts(coll: m::Coll, op: qm::Op) -> bool {
    match op {
        qm::Op::StartResharding { c: _, k } => {
            &&& coll.auto == (k.key is None)
            &&& k.key is Some ==> coll.keys.contains_key(k.key.unwrap())
            &&& coll.resharding is Some ==> coll.resharding.unwrap().k == k
            &&& coll.resharding is None && k.dir is Down ==> ring(coll, k.key).len() > 1 && coll.shards.contains_key(k.shard)
        },
        qm::Op::CommitRead { c: _, k } => coll.resharding is Some ==> coll.resharding.unwrap().k == k,
        qm::Op::CommitWrite { c: _, k } =>
            coll.resharding is Some ==> coll.resharding.unwrap().k == k && coll.resharding.unwrap().stage.rank() >= 1,
        qm::Op::FinishResharding { c: _, k } =>
            coll.resharding is Some ==> coll.resharding.unwrap().k == k && coll.resharding.unwrap().stage is WriteCommitted,
        qm::Op::AbortResharding { c: _, k } =>
            coll.resharding is Some && coll.resharding.unwrap().k == k ==> coll.resharding.unwrap().stage.rank() < 1,
        _ => false,
    }
}

/// When the machine accepts a resharding operation: a distributed deployment, the collection exists, and the plan's
/// checks pass.
pub open spec fn rs_accepts(v: m::CState, distributed: bool, op: qm::Op) -> bool {
    distributed && v.collections.contains_key(qm::op_coll(op)) && rs_coll_accepts(v.collections[qm::op_coll(op)], op)
}

// ---------------------------------------------------------------------------------------------
// Identifiers
// ---------------------------------------------------------------------------------------------

/// Two resharding keys with the same view are the same key.
pub proof fn lemma_rkey_view(a: ReshardKey, b: ReshardKey)
    ensures (rkey_view(a) == rkey_view(b)) == (a == b),
{
    broadcast use crate::ports::qdrant::support_specs::axiom_skey, crate::ports::qdrant::support_specs::axiom_uuid;
    if rkey_view(a) == rkey_view(b) {
        assert(uuid_of(uuid_id(a.uuid)) == a.uuid && uuid_of(uuid_id(b.uuid)) == b.uuid);
        assert(a.direction == b.direction);
        match (a.shard_key, b.shard_key) {
            (Some(x), Some(y)) => { assert(skey_of(skey_id(x)) == x && skey_of(skey_id(y)) == y); },
            _ => {},
        }
    }
}

/// `shard_belongs_to_key`: the shard is listed under the key, or, for no key, under none.
pub open spec fn code_belongs(st: State, sh: ShardId, key: Option<ShardKey>) -> bool {
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    match key {
        Some(k) => km.contains_key(k) && km[k]@.contains(sh),
        None => forall|k: ShardKey| #![trigger km[k]] km.contains_key(k) ==> !km[k]@.contains(sh),
    }
}

pub proof fn lemma_belongs(st: State, sh: ShardId, key: Option<ShardKey>)
    ensures code_belongs(st, sh, key) == m::belongs(coll_view(st), sh, opt_key_view(key)),
{
    broadcast use crate::ports::qdrant::support_specs::axiom_skey;
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    let coll = coll_view(st);
    match key {
        Some(k) => { lemma_keys_view(km, k); },
        None => {
            if code_belongs(st, sh, key) {
                assert forall|i: m::SKey| #![trigger coll.keys[i]] coll.keys.contains_key(i)
                    implies !coll.keys[i].contains(sh) by {
                    let x = choose|x: ShardKey| km.dom().contains(x) && #[trigger] skey_id(x) == i;
                    lemma_keys_view(km, x);
                    assert(!km[x]@.contains(sh));
                }
            }
            if m::belongs(coll, sh, None) {
                assert forall|k: ShardKey| #![trigger km[k]] km.contains_key(k) implies !km[k]@.contains(sh) by {
                    lemma_keys_view(km, k);
                    assert(coll.keys.contains_key(skey_id(k)));
                    assert(!coll.keys[skey_id(k)].contains(sh));
                }
            }
        },
    }
}

// ---------------------------------------------------------------------------------------------
// One action at a time, on one collection
// ---------------------------------------------------------------------------------------------

/// What one model action does to the collection it names.
pub open spec fn coll_apply(coll: m::Coll, a: qa::Act) -> m::Coll {
    match a {
        qa::Act::SetReplicaState { c: _, shard, peer, st } =>
            if coll.shards.contains_key(shard) { qm::set_replica(coll, shard, peer, st) } else { coll },
        qa::Act::RemoveReplica { c: _, shard, peer } =>
            if coll.shards.contains_key(shard) { qm::drop_replica(coll, shard, peer) } else { coll },
        qa::Act::RegisterTransfer { c: _, t } => m::Coll { transfers: coll.transfers.insert(t), ..coll },
        qa::Act::UnregisterTransfer { c: _, k } =>
            m::Coll { transfers: coll.transfers.filter(|x: m::Transfer| x.key() != k), ..coll },
        qa::Act::PutShard { c: _, shard, r, key } => qm::put_shard(coll, shard, r, key),
        qa::Act::Unlist { c: _, shard, key } => qm::unlist(coll, shard, key),
        qa::Act::DropShard { c: _, shard } => m::Coll { shards: coll.shards.remove(shard), ..coll },
        qa::Act::SetResharding { c: _, r } => m::Coll { resharding: r, ..coll },
        qa::Act::SetStage { c: _, stage } =>
            if coll.resharding is Some {
                m::Coll { resharding: Some(m::Reshard { stage, ..coll.resharding.unwrap() }), ..coll }
            } else { coll },
        qa::Act::RegisterMove { c: _, mv } => m::Coll { moves: coll.moves.insert(mv), ..coll },
        qa::Act::UnregisterMove { c: _, mv } => m::Coll { moves: coll.moves.remove(mv), ..coll },
        _ => coll,
    }
}

/// The action changes collection `c` only (or nothing).
pub open spec fn act_on(a: qa::Act, c: m::CId) -> bool {
    match a {
        qa::Act::CreateCollection { .. } | qa::Act::DropCollection { .. } => false,
        qa::Act::SetReplicaState { c: x, .. } | qa::Act::RemoveReplica { c: x, .. } | qa::Act::RegisterTransfer { c: x, .. }
        | qa::Act::UnregisterTransfer { c: x, .. } | qa::Act::PutShard { c: x, .. } | qa::Act::Unlist { c: x, .. }
        | qa::Act::DropShard { c: x, .. } | qa::Act::SetResharding { c: x, .. } | qa::Act::SetStage { c: x, .. }
        | qa::Act::RegisterMove { c: x, .. } | qa::Act::UnregisterMove { c: x, .. } => x == c,
        qa::Act::Local => true,
    }
}

pub proof fn lemma_coll_apply(g0: m::CState, c: m::CId, cur: m::Coll, a: qa::Act)
    requires act_on(a, c),
    ensures qa::apply(qa::on_coll(g0, c, cur), a) == qa::on_coll(g0, c, coll_apply(cur, a)),
{
    let g = qa::on_coll(g0, c, cur);
    assert(g.collections.contains_key(c) && g.collections[c] == cur);
    lemma_on_coll_twice(g0, c, cur, coll_apply(cur, a));
}

/// No actions yet: the collection is as it was.
pub proof fn lemma_start2(g0: m::CState, c: m::CId, acts: Seq<Action>)
    requires acts.len() == 0, g0.collections.contains_key(c),
    ensures in_slice(acts), qa::apply_all(g0, acts_view(acts)) == qa::on_coll(g0, c, g0.collections[c]),
{
    assert(acts_view(acts).len() == 0);
    lemma_on_coll_same(g0, c);
}

/// One pushed action (`Vec::push`'s postcondition) on collection `c`, in the model.
pub proof fn lemma_step2(g0: m::CState, c: m::CId, cur: m::Coll, before: Seq<Action>, after: Seq<Action>, a: Action)
    requires
        after == before.push(a),
        act_view(a) is Some,
        act_on(act_view(a).unwrap(), c),
        in_slice(before),
        qa::apply_all(g0, acts_view(before)) == qa::on_coll(g0, c, cur),
    ensures
        in_slice(after),
        qa::apply_all(g0, acts_view(after)) == qa::on_coll(g0, c, coll_apply(cur, act_view(a).unwrap())),
{
    assert(acts_view(after) =~= acts_view(before).push(act_view(a).unwrap()));
    lemma_apply_all_push(g0, acts_view(before), act_view(a).unwrap());
    lemma_coll_apply(g0, c, cur, act_view(a).unwrap());
    assert forall|i: int| 0 <= i < after.len() implies #[trigger] act_view(after[i]) is Some by {
        if i < before.len() { assert(after[i] == before[i]); }
    }
}

// ---------------------------------------------------------------------------------------------
// The abort of a scale-down: the replicas given back
// ---------------------------------------------------------------------------------------------

/// A replica the abort of scale-down `key` gives back: in a resharding state, in another shard of the key's ring.
pub open spec fn restorable(st: State, key: ReshardKey, skip: Option<(ShardId, PeerId)>, sh: ShardId, p: PeerId) -> bool {
    &&& st.shards@.contains_key(sh)
    &&& code_belongs(st, sh, key.shard_key)
    &&& sh != key.shard_id
    &&& st.shards@[sh].replicas@.contains_key(p)
    &&& (st.shards@[sh].replicas@[p] is Resharding || st.shards@[sh].replicas@[p] is ReshardingScaleDown)
    &&& skip != Some((sh, p))
}

/// The action sets replica `(sh, p)` of collection `c` active.
pub open spec fn activates(a: Action, c: Seq<char>, sh: ShardId, p: PeerId) -> bool {
    match a {
        Action::SetReplicaState { collection, shard_id, peer_id, state } =>
            collection@ == c && shard_id == sh && peer_id == p && state is Active,
        _ => false,
    }
}

/// The action activates a replica to give back.
pub open spec fn gives_back(st: State, c: Seq<char>, key: ReshardKey, skip: Option<(ShardId, PeerId)>, a: Action) -> bool {
    exists|sh: ShardId, p: PeerId| #[trigger] activates(a, c, sh, p) && restorable(st, key, skip, sh, p)
}

/// What `plan_restore_resharding_replicas` returns (its loops over the hash maps are trusted to list exactly
/// these, in some order): one activation for every replica to give back, and nothing else.
pub open spec fn restore_listing(st: State, c: Seq<char>, key: ReshardKey, skip: Option<(ShardId, PeerId)>, list: Seq<Action>) -> bool {
    &&& forall|i: int| 0 <= i < list.len() ==> gives_back(st, c, key, skip, #[trigger] list[i])
    &&& forall|sh: ShardId, p: PeerId| #[trigger] restorable(st, key, skip, sh, p)
            ==> exists|i: int| 0 <= i < list.len() && #[trigger] activates(list[i], c, sh, p)
}

/// The collection with the replicas in `set` active.
pub open spec fn activated(coll: m::Coll, set: Set<(ShardId, PeerId)>) -> m::Coll {
    m::Coll {
        shards: Map::new(
            coll.shards.dom(),
            |sh: ShardId| Map::new(
                coll.shards[sh].dom(),
                |p: PeerId| if set.contains((sh, p)) { m::RState::Active } else { coll.shards[sh][p] },
            ),
        ),
        ..coll
    }
}

/// The replica an action names (meaningful for `SetReplicaState`).
pub open spec fn pair_of(a: Action) -> (ShardId, PeerId) {
    match a {
        Action::SetReplicaState { collection: _, shard_id, peer_id, state: _ } => (shard_id, peer_id),
        _ => (0, 0),
    }
}

pub open spec fn pairs(list: Seq<Action>) -> Seq<(ShardId, PeerId)> {
    list.map_values(|a: Action| pair_of(a))
}

/// The replicas the first `n` actions of the list activate.
pub open spec fn listed(list: Seq<Action>, n: int) -> Set<(ShardId, PeerId)> {
    pairs(list).take(n).to_set()
}

/// The first `n` elements as a set: the first `n - 1`, and the `n`-th.
pub proof fn lemma_take_set<A>(s: Seq<A>, n: int)
    requires 0 < n <= s.len(),
    ensures s.take(n).to_set() == s.take(n - 1).to_set().insert(s[n - 1]),
{
    let tn = s.take(n);
    let tm = s.take(n - 1);
    let last = s[n - 1];
    let l = tn.to_set();
    let r = tm.to_set().insert(last);
    assert forall|x: A| l.contains(x) == r.contains(x) by {
        if l.contains(x) {
            let i = choose|i: int| 0 <= i < tn.len() && #[trigger] tn[i] == x;
            if i < n - 1 {
                assert(tm[i] == x);
                assert(tm.contains(x));
            }
        }
        if tm.to_set().contains(x) {
            let i = choose|i: int| 0 <= i < tm.len() && #[trigger] tm[i] == x;
            assert(tn[i] == x);
            assert(tn.contains(x));
        }
        if x == last {
            assert(tn[n - 1] == x);
            assert(tn.contains(x));
        }
    }
    assert(l =~= r);
}

/// The first `n` actions of the list, applied: their replicas are active, nothing else changed.
pub proof fn lemma_restore_prefix(g0: m::CState, c: m::CId, st: State, key: ReshardKey, skip: Option<(ShardId, PeerId)>,
    list: Seq<Action>, n: int)
    requires
        restore_listing(st, c, key, skip, list),
        0 <= n <= list.len(),
    ensures
        in_slice(list.take(n)),
        qa::apply_all(qa::on_coll(g0, c, coll_view(st)), acts_view(list.take(n)))
            == qa::on_coll(g0, c, activated(coll_view(st), listed(list, n))),
    decreases n,
{
    let coll = coll_view(st);
    let g1 = qa::on_coll(g0, c, coll);
    if n == 0 {
        assert(acts_view(list.take(0)).len() == 0);
        assert(listed(list, 0) =~= Set::<(ShardId, PeerId)>::empty()) by {
            assert(pairs(list).take(0).len() == 0);
            assert forall|x: (ShardId, PeerId)| !listed(list, 0).contains(x) by {
                if listed(list, 0).contains(x) {
                    let t0 = pairs(list).take(0);
                    let i = choose|i: int| 0 <= i < t0.len() && #[trigger] t0[i] == x;
                }
            }
        }
        assert forall|sh: ShardId| #[trigger] coll.shards.contains_key(sh)
            implies activated(coll, listed(list, 0)).shards[sh] == coll.shards[sh] by {
            assert(activated(coll, listed(list, 0)).shards[sh] =~= coll.shards[sh]);
        }
        assert(activated(coll, listed(list, 0)).shards =~= coll.shards);
    } else {
        lemma_restore_prefix(g0, c, st, key, skip, list, n - 1);
        let a = list[n - 1];
        assert(gives_back(st, c, key, skip, list[n - 1]));
        let (sh, p) = choose|sh: ShardId, p: PeerId| #[trigger] activates(a, c, sh, p) && restorable(st, key, skip, sh, p);
        let before = list.take(n - 1);
        let after = list.take(n);
        assert(after =~= before.push(a));
        let s0 = listed(list, n - 1);
        let s1 = listed(list, n);
        let cur = activated(coll, s0);
        let act = act_view(a).unwrap();
        assert(act == qa::Act::SetReplicaState { c, shard: sh, peer: p, st: m::RState::Active });
        // the list so far, applied from `g1`
        assert(acts_view(after) =~= acts_view(before).push(act));
        lemma_apply_all_push(g1, acts_view(before), act);
        lemma_coll_apply(g0, c, cur, act);
        assert forall|i: int| 0 <= i < after.len() implies #[trigger] act_view(after[i]) is Some by {
            if i < before.len() { assert(after[i] == before[i]); }
        }
        // one more replica active
        assert(cur.shards.contains_key(sh) && cur.shards[sh].contains_key(p));
        lemma_take_set(pairs(list), n);
        assert(pairs(list)[n - 1] == (sh, p));
        assert(s1 == s0.insert((sh, p)));
        let l = qm::set_replica(cur, sh, p, m::RState::Active);
        let r = activated(coll, s1);
        assert forall|x: ShardId| #[trigger] l.shards.contains_key(x) implies l.shards[x] == r.shards[x] by {
            assert forall|q: PeerId| #[trigger] l.shards[x].contains_key(q) implies l.shards[x][q] == r.shards[x][q] by {
                assert(s1.contains((x, q)) == (s0.contains((x, q)) || (x, q) == (sh, p)));
            }
            assert(l.shards[x] =~= r.shards[x]);
        }
        assert(l.shards =~= r.shards);
        assert(l == r);
    }
}

/// The model's replica state is a resharding one exactly when the code's is.
pub proof fn lemma_resharding_state(r: ReplicaState)
    ensures rstate_view(r).resharding() == (r is Resharding || r is ReshardingScaleDown),
{
}

/// The whole list, applied: the model's restore.
pub proof fn lemma_restore_all(g0: m::CState, c: m::CId, st: State, key: ReshardKey, skip: Option<(ShardId, PeerId)>,
    list: Seq<Action>)
    requires restore_listing(st, c, key, skip, list),
    ensures
        in_slice(list),
        qa::apply_all(qa::on_coll(g0, c, coll_view(st)), acts_view(list))
            == qa::on_coll(g0, c, qm::restore(coll_view(st), rkey_view(key), skip)),
{
    let coll = coll_view(st);
    let n = list.len() as int;
    lemma_restore_prefix(g0, c, st, key, skip, list, n);
    assert(list.take(n) =~= list);
    assert(pairs(list).take(n) =~= pairs(list));
    let set = listed(list, n);
    let l = activated(coll, set);
    let r = qm::restore(coll, rkey_view(key), skip);
    assert forall|sh: ShardId| #[trigger] l.shards.contains_key(sh) implies l.shards[sh] == r.shards[sh] by {
        lemma_belongs(st, sh, key.shard_key);
        assert forall|p: PeerId| #[trigger] l.shards[sh].contains_key(p) implies l.shards[sh][p] == r.shards[sh][p] by {
            let rs = st.shards@[sh].replicas@[p];
            lemma_resharding_state(rs);
            if set.contains((sh, p)) {
                let ps = pairs(list);
                let i = choose|i: int| 0 <= i < ps.len() && #[trigger] ps[i] == (sh, p);
                assert(gives_back(st, c, key, skip, list[i]));
                let (sh2, p2) = choose|sh2: ShardId, p2: PeerId| #[trigger] activates(list[i], c, sh2, p2)
                    && restorable(st, key, skip, sh2, p2);
                assert(sh2 == sh && p2 == p);
            } else if restorable(st, key, skip, sh, p) {
                let i = choose|i: int| 0 <= i < list.len() && #[trigger] activates(list[i], c, sh, p);
                assert(pairs(list)[i] == (sh, p));
                assert(pairs(list).contains((sh, p)));
            }
        }
        assert(l.shards[sh] =~= r.shards[sh]);
    }
    assert(l.shards =~= r.shards);
    assert(l == r);
}

/// One listed peer: the model's one-replica map.
pub proof fn lemma_uniform_one(p: PeerId, st: ReplicaState)
    ensures uniform(seq![p], st) == Map::<PeerId, m::RState>::empty().insert(p, rstate_view(st)),
{
    let sq = seq![p];
    assert(sq.to_set().contains(p)) by { assert(sq[0] == p); assert(sq.contains(sq[0])); }
    assert forall|x: PeerId| sq.to_set().contains(x) implies x == p by {
        let j = choose|j: int| 0 <= j < sq.len() && #[trigger] sq[j] == x;
    }
    assert(uniform(sq, st) =~= Map::<PeerId, m::RState>::empty().insert(p, rstate_view(st)));
}

/// The stages' order is the model's.
pub proof fn lemma_stage_rank(s: ReshardingStage)
    ensures stage_view(s).rank() == crate::ports::qdrant::support_specs::stage_rank(s),
{
}

/// A shard dropped as the code does it (off its key's list if it is listed; dropped if it exists) is the model's
/// dropped shard.
pub proof fn lemma_drop_shard_code(st: State, sh: ShardId, key: Option<ShardKey>, cur: m::Coll, unlisted: bool, dropped: bool)
    requires
        unlisted == (key is Some && st.shards_key_mapping.shard_key_to_shard_ids@.contains_key(key.unwrap())
            && st.shards_key_mapping.shard_key_to_shard_ids@[key.unwrap()]@.contains(sh)),
        dropped == st.shards@.contains_key(sh),
        cur == ({
            let coll = coll_view(st);
            let c1 = if unlisted { qm::unlist(coll, sh, skey_id(key.unwrap())) } else { coll };
            if dropped { m::Coll { shards: c1.shards.remove(sh), ..c1 } } else { c1 }
        }),
    ensures cur == qm::drop_shard(coll_view(st), sh, opt_key_view(key)),
{
    let coll = coll_view(st);
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    let want = qm::drop_shard(coll, sh, opt_key_view(key));
    match key {
        Some(k) => {
            lemma_keys_view(km, k);
            if !unlisted && km.contains_key(k) {
                assert(coll.keys[skey_id(k)].remove(sh) =~= coll.keys[skey_id(k)]);
                assert(coll.keys.insert(skey_id(k), coll.keys[skey_id(k)]) =~= coll.keys);
            }
        },
        None => {},
    }
    assert(cur.keys == want.keys);
    assert(cur.shards =~= want.shards);
}

/// Appended actions: the model applies them after the others (as `lemma_extended`, in the wider scope).
pub proof fn lemma_extended2(s: m::CState, before: Seq<Action>, more: Seq<Action>)
    ensures
        in_slice(before) && in_slice(more) ==> in_slice(before + more),
        qa::apply_all(s, acts_view(before + more)) == qa::apply_all(qa::apply_all(s, acts_view(before)), acts_view(more)),
{
    assert(acts_view(before + more) =~= acts_view(before) + acts_view(more));
    lemma_apply_all_append(s, acts_view(before), acts_view(more));
    if in_slice(before) && in_slice(more) {
        assert forall|i: int| 0 <= i < (before + more).len() implies #[trigger] act_view((before + more)[i]) is Some by {
            if i < before.len() { assert((before + more)[i] == before[i]); } else { assert((before + more)[i] == more[i - before.len()]); }
        }
    }
}

} // verus!

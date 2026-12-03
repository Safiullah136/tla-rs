//! [QD17-5] P1 with moves registered and a resharding in progress, in one form for the host. Four kinds of
//! operation carry the trajectory of their plan (`reshard.rs`): the five resharding operations, the three operations
//! on a move, a replica-state change, one replica removal. For each: a premise on the collection (`w_pre`), what an
//! accepted plan does to it (`w_eff`), when the plan is accepted (`w_accepts`), and the predicate every crash point
//! of the plan satisfies (`w_good`): the premise holds there, and a replay from there is rejected only at the goal
//! and otherwise leads to the goal. `lemma_w_retry`: a replay from such a point is in the scope again, and its own
//! crash points are crash points of the first plan. Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::reshard::*;
use crate::ports::qdrant::replay as rp;
use crate::ports::qdrant::csm::action::update_is_empty;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::csm::NodeContext;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;

verus! {

/// An operation of the wide scope, on the view.
pub enum WOp {
    Rs(qm::Op),
    Mv(qm::Op),
    Set { shard: ShardId, peer: PeerId, st: m::RState, from: Option<m::RState> },
    Rm { shard: ShardId, peer: PeerId },
}

/// The collection a committed operation names and its reading, if it is one of the four kinds.
pub open spec fn w_view(s: ClusterState, o: ConsensusOperations) -> Option<(m::CId, WOp)> {
    match o {
        ConsensusOperations::CollectionMeta(mo) => match *mo {
            CollectionMetaOperations::Resharding(name, op) =>
                Some((resolve(s, name@)@, WOp::Rs(rs_op_view(resolve(s, name@)@, op)))),
            CollectionMetaOperations::TransferShard(name, op) => match move_op_view(s, name@, op) {
                Some(x) => if mv_p1_op(x) { Some((resolve(s, name@)@, WOp::Mv(x))) } else { None },
                None => None,
            },
            CollectionMetaOperations::SetShardReplicaState(op) => Some((resolve(s, op.collection_name@)@,
                WOp::Set { shard: op.shard_id, peer: op.peer_id, st: rstate_view(op.state), from: opt_rstate_view(op.from_state) })),
            CollectionMetaOperations::UpdateCollection(op) =>
                if update_is_empty(op.update_collection) && update_op_view(s, op) is Some {
                    Some((resolve(s, op.collection_name@)@, WOp::Rm {
                        shard: change_shard(op.shard_replica_changes.unwrap()@[0]),
                        peer: change_peer(op.shard_replica_changes.unwrap()@[0]) }))
                } else {
                    None
                },
            _ => None,
        },
        _ => None,
    }
}

/// The premise, on the collection (`fixed`: every peer runs the cancellation fix).
pub open spec fn w_pre(x: m::Coll, w: WOp, fixed: bool) -> bool {
    match w {
        WOp::Rs(op) => rs_p1_op(op) && rs_pre(x, op),
        WOp::Mv(op) => mv_p1_op(op) && mv_pre(x, op),
        WOp::Set { shard, peer, st, from } => set_pre(x, shard, peer, st) && (set_needs_fix(x, shard, peer, st) ==> fixed),
        WOp::Rm { shard, peer } => fixed && rm_pre(x, shard, peer),
    }
}

/// What an accepted plan does to the collection.
pub open spec fn w_eff(x: m::Coll, w: WOp) -> m::Coll {
    match w {
        WOp::Rs(op) => rs_eff(x, op),
        WOp::Mv(op) => mv_eff(x, op),
        WOp::Set { shard, peer, st, from } => set_eff(x, shard, peer, st),
        WOp::Rm { shard, peer } => rm_eff(x, shard, peer),
    }
}

/// When the plan is accepted (`d`: a distributed deployment).
pub open spec fn w_accepts(g: m::CState, c: m::CId, d: bool, w: WOp) -> bool {
    match w {
        WOp::Rs(op) => d && g.collections.contains_key(c) && rs_coll_accepts(g.collections[c], op),
        WOp::Mv(op) => d && g.collections.contains_key(c) && mv_coll_accepts(g.collections[c], g.peers, op),
        WOp::Set { shard, peer, st, from } => set_sure(g, c, shard, peer, st, from),
        WOp::Rm { shard, peer } => rp::remove_accepts_w(g, c, shard, peer),
    }
}

/// A crash point from which the replay is fine: the premise holds; an accepted replay leads to the goal; a
/// rejected one is at the goal.
pub open spec fn w_good(g0: m::CState, c: m::CId, d: bool, fixed: bool, w: WOp, goal: m::Coll) -> spec_fn(m::Coll) -> bool {
    |x: m::Coll| w_pre(x, w, fixed)
        && if w_accepts(qa::on_coll(g0, c, x), c, d, w) { w_eff(x, w) == goal } else { x == goal }
}

/// The scope: one of the four kinds, on an existing collection, under the premise. (A single node rejects the
/// operations on a resharding and on a move: `w_accepts` says so, and nothing is asked of the deployment.)
pub open spec fn w_scope(s: ClusterState, ctx: NodeContext, o: ConsensusOperations) -> bool {
    &&& w_view(s, o) is Some
    &&& view(s).collections.contains_key(w_view(s, o).unwrap().0)
    &&& w_pre(view(s).collections[w_view(s, o).unwrap().0], w_view(s, o).unwrap().1, cancellation_fixed(s))
    &&& match w_view(s, o).unwrap().1 {
        WOp::Rs(op) => qm::op_coll(op) == w_view(s, o).unwrap().0,
        WOp::Mv(op) => qm::op_coll(op) == w_view(s, o).unwrap().0,
        _ => true,
    }
}

/// The collection an accepted plan leaves.
pub open spec fn w_goal(s: ClusterState, o: ConsensusOperations) -> m::Coll {
    w_eff(view(s).collections[w_view(s, o).unwrap().0], w_view(s, o).unwrap().1)
}

/// The plan is accepted at `s`.
pub open spec fn w_ok(s: ClusterState, ctx: NodeContext, o: ConsensusOperations) -> bool {
    w_accepts(view(s), w_view(s, o).unwrap().0, ctx.is_distributed, w_view(s, o).unwrap().1)
}

/// The crash points of the plan from `s`.
pub open spec fn w_pts(s: ClusterState, ctx: NodeContext, o: ConsensusOperations) -> spec_fn(m::Coll) -> bool {
    w_good(view(s), w_view(s, o).unwrap().0, ctx.is_distributed, cancellation_fixed(s), w_view(s, o).unwrap().1, w_goal(s, o))
}

/// The aliases and the peers are as they were (no plan of the four kinds touches them).
pub open spec fn w_kept(s0: ClusterState, s: ClusterState) -> bool {
    s.aliases.0@ == s0.aliases.0@ && s.peer_address_by_id@ == s0.peer_address_by_id@
        && s.peer_metadata_by_id@ == s0.peer_metadata_by_id@
}

/// `g` is a crash point of the plan from `s`: the plan's collection satisfies the plan's predicate, the rest of the
/// view is as it was.
pub open spec fn w_at(s: ClusterState, ctx: NodeContext, o: ConsensusOperations, g: m::CState) -> bool {
    let c = w_view(s, o).unwrap().0;
    g == qa::on_coll(view(s), c, g.collections[c]) && w_pts(s, ctx, o)(g.collections[c])
}

/// Where one successful attempt from `s` leads, on the view (a rejected operation changes nothing).
pub open spec fn w_end(s: ClusterState, ctx: NodeContext, o: ConsensusOperations) -> m::CState {
    if w_ok(s, ctx, o) { qa::on_coll(view(s), w_view(s, o).unwrap().0, w_goal(s, o)) } else { view(s) }
}

/// A storage state the first `k` actions of a plan of the wide scope lead to: a crash point of the plan, with the
/// aliases and the peers kept.
pub proof fn lemma_w_crash(s0: ClusterState, s1: ClusterState, ctx: NodeContext, o: ConsensusOperations,
    acts: Seq<crate::ports::qdrant::csm::action::Action>, k: int)
    requires
        in_slice_w(acts), 0 <= k <= acts.len(), hview(s1) == hsteps(hview(s0), acts.take(k)),
        rp::keeps_aliases_and_peers(acts),
        traj_by(view(s0), w_view(s0, o).unwrap().0, acts, w_pts(s0, ctx, o)),
    ensures
        w_at(s0, ctx, o, view(s1)), w_kept(s0, s1),
        k == acts.len() ==> view(s1) == qa::apply_all(view(s0), acts_view_w(acts)),
{
    let t = acts.take(k);
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] act_view_w(t[i]) is Some by {
        assert(t[i] == acts[i]);
    }
    lemma_hsteps_view(hview(s0), t);
    assert(pt(view(s0), w_view(s0, o).unwrap().0, acts, k, w_pts(s0, ctx, o)));
    assert forall|i: int| 0 <= i < t.len() implies !(#[trigger] t[i] is UpdateAliases || t[i] is AddPeer
        || t[i] is RemovePeer || t[i] is SetPeerMetadata) by {
        assert(t[i] == acts[i]);
    }
    rp::lemma_hsteps_keeps(hview(s0), t);
    if k == acts.len() {
        assert(t =~= acts);
    }
}

/// A resharding operation's crash points, in this form.
pub proof fn lemma_w_rs(g0: m::CState, c: m::CId, fixed: bool, op: qm::Op, goal: m::Coll, acts: Seq<crate::ports::qdrant::csm::action::Action>)
    requires g0.collections.contains_key(c), rs_p1_op(op), traj_by(g0, c, acts, rs_good(op, goal)),
    ensures traj_by(g0, c, acts, w_good(g0, c, true, fixed, WOp::Rs(op), goal)),
{
    let p = rs_good(op, goal);
    let q = w_good(g0, c, true, fixed, WOp::Rs(op), goal);
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {
        assert(qa::on_coll(g0, c, x).collections.contains_key(c) && qa::on_coll(g0, c, x).collections[c] == x);
    }
    lemma_by_weaken(g0, c, acts, p, q);
}

/// The crash points of an operation on a move, in this form.
pub proof fn lemma_w_mv(g0: m::CState, c: m::CId, fixed: bool, op: qm::Op, goal: m::Coll, acts: Seq<crate::ports::qdrant::csm::action::Action>)
    requires g0.collections.contains_key(c), mv_p1_op(op), traj_by(g0, c, acts, mv_good(g0.peers, op, goal)),
    ensures traj_by(g0, c, acts, w_good(g0, c, true, fixed, WOp::Mv(op), goal)),
{
    let p = mv_good(g0.peers, op, goal);
    let q = w_good(g0, c, true, fixed, WOp::Mv(op), goal);
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {
        let sx = qa::on_coll(g0, c, x);
        assert(sx.collections.contains_key(c) && sx.collections[c] == x && sx.peers == g0.peers);
    }
    lemma_by_weaken(g0, c, acts, p, q);
}

/// A replica-state change's crash points, in this form.
pub proof fn lemma_w_set(g0: m::CState, c: m::CId, d: bool, fixed: bool, shard: ShardId, peer: PeerId, st: m::RState, from: Option<m::RState>,
    goal: m::Coll, acts: Seq<crate::ports::qdrant::csm::action::Action>)
    requires traj_by(g0, c, acts, set_good(g0, c, shard, peer, st, from, fixed, goal)),
    ensures traj_by(g0, c, acts, w_good(g0, c, d, fixed, WOp::Set { shard, peer, st, from }, goal)),
{
    let p = set_good(g0, c, shard, peer, st, from, fixed, goal);
    let q = w_good(g0, c, d, fixed, WOp::Set { shard, peer, st, from }, goal);
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {}
    lemma_by_weaken(g0, c, acts, p, q);
}

/// A removal's crash points, in this form: at the goal the replica is gone, so the replay is rejected there.
pub proof fn lemma_w_rm(g0: m::CState, c: m::CId, d: bool, shard: ShardId, peer: PeerId, coll: m::Coll,
    acts: Seq<crate::ports::qdrant::csm::action::Action>)
    requires traj_by(g0, c, acts, rm_good(g0, c, shard, peer, rm_eff(coll, shard, peer))),
    ensures traj_by(g0, c, acts, w_good(g0, c, d, true, WOp::Rm { shard, peer }, rm_eff(coll, shard, peer))),
{
    let goal = rm_eff(coll, shard, peer);
    let p = rm_good(g0, c, shard, peer, goal);
    let q = w_good(g0, c, d, true, WOp::Rm { shard, peer }, goal);
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {
        if x == goal {
            assert(qa::on_coll(g0, c, goal).collections[c] == goal);
            assert(!rp::remove_accepts_w(qa::on_coll(g0, c, x), c, shard, peer));
        }
    }
    lemma_by_weaken(g0, c, acts, p, q);
}

/// The cache and storage agree on the compared part: the scope and its terms are the same on both.
pub proof fn lemma_w_same_hview(a: ClusterState, b: ClusterState, ctx: NodeContext, o: ConsensusOperations)
    requires hview(a) == hview(b),
    ensures
        w_view(a, o) == w_view(b, o), w_scope(a, ctx, o) == w_scope(b, ctx, o),
        cancellation_fixed(a) == cancellation_fixed(b),
{
    assert(forall|name: Seq<char>| resolve(a, name) == resolve(b, name));
    assert(cancellation_fixed(a) == cancellation_fixed(b));
    rp::lemma_view_names(a, b);
}

/// The retry. `s1` is a crash point of the plan from `s0`: its collection `x` satisfies the first plan's predicate,
/// the rest of the view, the aliases and the peers are as they were. Then the operation is in the scope at `s1`
/// under the same reading; if its plan is rejected there, `s1` is the goal; if it is accepted, it leads to the goal
/// and its crash points are crash points of the first plan.
pub proof fn lemma_w_retry(s0: ClusterState, s1: ClusterState, ctx: NodeContext, o: ConsensusOperations, x: m::Coll)
    requires
        w_scope(s0, ctx, o), w_kept(s0, s1),
        view(s1) == qa::on_coll(view(s0), w_view(s0, o).unwrap().0, x),
        w_pts(s0, ctx, o)(x),
    ensures
        w_scope(s1, ctx, o), w_view(s1, o) == w_view(s0, o),
        w_ok(s1, ctx, o) ==> w_goal(s1, o) == w_goal(s0, o)
            && (forall|y: m::Coll| #[trigger] w_pts(s1, ctx, o)(y) ==> w_pts(s0, ctx, o)(y)),
        !w_ok(s1, ctx, o) ==> x == w_goal(s0, o),
{
    let c = w_view(s0, o).unwrap().0;
    let w = w_view(s0, o).unwrap().1;
    let g0 = view(s0);
    assert(view(s1).collections.dom() =~= g0.collections.dom());
    assert(forall|name: Seq<char>| resolve(s1, name) == resolve(s0, name));
    assert(cancellation_fixed(s1) == cancellation_fixed(s0));
    assert(w_view(s1, o) == w_view(s0, o));
    assert(view(s1).collections[c] == x);
    assert forall|y: m::Coll| #[trigger] qa::on_coll(view(s1), c, y) == qa::on_coll(g0, c, y) by {
        lemma_on_coll_twice(g0, c, x, y);
    }
    lemma_on_coll_twice(g0, c, x, x);
    assert(qa::on_coll(g0, c, x) == view(s1));
    if w_ok(s1, ctx, o) {
        assert forall|y: m::Coll| #[trigger] w_pts(s1, ctx, o)(y) implies w_pts(s0, ctx, o)(y) by {
            lemma_on_coll_twice(g0, c, x, y);
        }
    }
}

} // verus!

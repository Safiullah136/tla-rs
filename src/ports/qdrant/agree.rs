//! [QD5c-3] P3, agreement (roadmap.md §3, host.md §3): two peers that apply the same committed operations, from the
//! same state, with the same context, agree on what the theorem compares (`couple.rs`, `hview`). This file holds the
//! plans' determinism at that level: the compared part after a completed application of an operation is a function
//! of the compared part, the context and the operation (`p3_next`). Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::safety as qs;
use crate::ports::qdrant::reshard::{mv_accepts, rs_accepts};
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::csm::NodeContext;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;
use crate::ports::qdrant::replay as rp;
use crate::ports::qdrant::support_specs::spec_aliases_of;

verus! {

/// [QD12-6] A resharding operation, from a state that satisfies P2, under the refinement's premises: its effect
/// is the model's step (QD12-3), so it is a function of the view.
pub open spec fn rs_scope(s: ClusterState, o: ConsensusOperations) -> bool {
    &&& o is CollectionMeta && *(o->CollectionMeta_0) is Resharding
    &&& qs::inv(view(s))
    &&& premises_w(s, op_view_w(s, o).unwrap())
}

/// [QD12-6] The view after a completed application of a resharding operation: the model's step if the plan
/// accepts it, the same view if it rejects it. Opaque: the host's proofs carry it whole.
#[verifier::opaque]
pub open spec fn rs_next(v: m::CState, distributed: bool, op: qm::Op) -> m::CState {
    if rs_accepts(v, distributed, op) {
        match qm::step(v, op) { Some(x) => x, None => v }
    } else {
        v
    }
}

/// [QD13-1] An operation on a move (its start, finish or abort), from a state that satisfies P2, under the
/// refinement's premises: its effect is the model's step (QD12-5), so it is a function of the view.
pub open spec fn mv_scope(s: ClusterState, o: ConsensusOperations) -> bool {
    &&& o is CollectionMeta && *(o->CollectionMeta_0) is TransferShard
    &&& move_op_view(s, (*(o->CollectionMeta_0))->TransferShard_0@, (*(o->CollectionMeta_0))->TransferShard_1) is Some
    &&& qs::inv(view(s))
    &&& premises_w(s, op_view_w(s, o).unwrap())
}

/// [QD13-1] The view after a completed application of an operation on a move: the model's step if the plan accepts
/// it, the same view if it rejects it. Opaque, as `rs_next`.
#[verifier::opaque]
pub open spec fn mv_next(v: m::CState, distributed: bool, op: qm::Op) -> m::CState {
    if mv_accepts(v, distributed, op) {
        match qm::step(v, op) { Some(x) => x, None => v }
    } else {
        v
    }
}

/// [QD13-3] One of the first slice's operations of `meta_w_scope`, at any state that satisfies P2 (moves may be
/// registered, a resharding in progress), under the refinement's premises: its effect is the model's step.
pub open spec fn w_scope(s: ClusterState, o: ConsensusOperations) -> bool {
    &&& o is CollectionMeta && rp::meta_w_scope(s, *(o->CollectionMeta_0))
    &&& op_view_w(s, o) is Some
    &&& qs::inv(view(s))
    &&& premises_w(s, op_view_w(s, o).unwrap())
}

/// [QD13-3] The view after a completed application of such an operation: the model's step if the plan accepts it,
/// the same view if it rejects it. Opaque, as `rs_next`.
#[verifier::opaque]
pub open spec fn w_next(v: m::CState, accepted: bool, op: qm::Op) -> m::CState {
    if accepted {
        match qm::step(v, op) { Some(x) => x, None => v }
    } else {
        v
    }
}

/// The operations P3 covers: the seven P1 covers (in its scope at the state), those the model does not see,
/// [QD12-6] the five of resharding, [QD13-1] the three on a move, and [QD13-3] the first slice's with moves registered.
pub open spec fn p3_scope(s: ClusterState, ctx: NodeContext, o: ConsensusOperations) -> bool {
    rp::p1_scope(s, ctx, o) || local_op(o) || rs_scope(s, o) || mv_scope(s, o) || w_scope(s, o)
}

/// The collection a deletion names.
pub open spec fn deleted(o: ConsensusOperations) -> Seq<char> {
    (*(o->CollectionMeta_0))->DeleteCollection_0.0@
}

/// The compared part after a completed application (a success, or a rejection by the plan) of an operation P3 covers.
pub open spec fn p3_next(s: ClusterState, ctx: NodeContext, o: ConsensusOperations) -> HView {
    let h = hview(s);
    if rp::p1_scope(s, ctx, o) {
        if rp::p1_accepts(s, ctx, o) {
            (qa::apply_all(h.0, rp::p1_acts(s, o)),
             if rp::p1_deletes(o) { h.1.remove_keys(spec_aliases_of(h.1, deleted(o))) } else { h.1 },
             h.2,
             h.3)
        } else {
            h
        }
    } else if rs_scope(s, o) {
        // [QD12-6] the model's step on the view, if accepted; the aliases, the peers and the metadata stay
        (rs_next(h.0, ctx.is_distributed, op_view_w(s, o).unwrap()), h.1, h.2, h.3)
    } else if mv_scope(s, o) {
        // [QD13-1] the same for an operation on a move
        (mv_next(h.0, ctx.is_distributed, op_view_w(s, o).unwrap()), h.1, h.2, h.3)
    } else if w_scope(s, o) {
        // [QD13-3] the same for the first slice's operations; a deletion (always accepted) takes its aliases
        (w_next(h.0, rp::meta_w_accepts(s, ctx, *(o->CollectionMeta_0)), op_view_w(s, o).unwrap()),
         if rp::p1_deletes(o) { h.1.remove_keys(spec_aliases_of(h.1, deleted(o))) } else { h.1 },
         h.2,
         h.3)
    } else {
        match o {
            ConsensusOperations::UpdatePeerMetadata { peer_id, metadata } => (h.0, h.1, h.2, h.3.insert(peer_id, metadata)),
            ConsensusOperations::CollectionMeta(mo) => match *mo {
                CollectionMetaOperations::ChangeAliases(op) => match spec_plan_change_aliases(h.1, s.collections@.dom(), op) {
                    Ok(acts) => (h.0, aliases_after(h.1, acts@), h.2, h.3),
                    Err(_) => h,
                },
                _ => h,
            },
            _ => h,
        }
    }
}

/// Two states that agree on the compared part agree on P3's scope and on the compared part after the operation.
pub proof fn lemma_p3_same_hview(c: ClusterState, s: ClusterState, ctx: NodeContext, o: ConsensusOperations)
    requires hview(c) == hview(s),
    ensures p3_scope(c, ctx, o) == p3_scope(s, ctx, o), p3_next(c, ctx, o) == p3_next(s, ctx, o),
{
    rp::lemma_p1_same_hview(c, s, ctx, o);
    rp::lemma_view_names(c, s);
    if o is CollectionMeta { // [QD12-6], [QD13-1], [QD13-3]
        lemma_same_hview(c, s, o, op_view_w(s, o).unwrap(), Seq::empty());
        rp::lemma_w_same_hview(c, s, ctx, *(o->CollectionMeta_0));
    }
}

/// Actions that set no peer's metadata leave it where it was.
pub proof fn lemma_metadata_keeps(md: Map<PeerId, PeerMetadata>, acts: Seq<Action>)
    requires forall|i: int| 0 <= i < acts.len() ==> !(#[trigger] acts[i] is SetPeerMetadata),
    ensures metadata_after(md, acts) == md,
    decreases acts.len(),
{
    if acts.len() > 0 {
        let d = acts.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is SetPeerMetadata) by {
            assert(d[i] == acts[i]);
        }
        lemma_metadata_keeps(md, d);
        assert(!(acts[acts.len() - 1] is SetPeerMetadata));
    }
}

/// A plan the model does not see, which touches neither the aliases nor the peers, leaves the compared part.
pub proof fn lemma_inert(h: HView, acts: Seq<Action>)
    requires all_local(acts), rp::keeps_aliases_and_peers(acts),
    ensures hsteps(h, acts) == h,
{
    lemma_all_local(h.0, acts, acts.len() as int);
    assert(acts.take(acts.len() as int) =~= acts);
    lemma_slice_w(acts); // [QD12-5]
    lemma_hsteps_view(h, acts);
    lemma_hsteps_parts(h, acts);
    assert forall|i: int| 0 <= i < acts.len() implies !(#[trigger] acts[i] is UpdateAliases || acts[i] is SetPeerMetadata) by {
        assert(!(acts[i] is UpdateAliases || acts[i] is AddPeer || acts[i] is RemovePeer || acts[i] is SetPeerMetadata));
    }
    lemma_after_keeps(h.1, h.3, acts);
}

/// A plan of P1's: its effect on the compared part, from its state-changing actions and its alias and metadata effects.
pub proof fn lemma_p1_effect(h: HView, acts: Seq<Action>, a: Seq<qa::Act>, al: Map<String, CollectionId>,
    md: Map<PeerId, PeerMetadata>)
    requires in_slice_w(acts), rp::strip(acts_view_w(acts)) == a, aliases_after(h.1, acts) == al,
        metadata_after(h.3, acts) == md,
    ensures hsteps(h, acts) == (qa::apply_all(h.0, a), al, h.2, md),
{
    lemma_hsteps_view(h, acts);
    rp::lemma_strip_apply(h.0, acts_view_w(acts));
    lemma_hsteps_parts(h, acts);
}

/// L5: two contexts that differ only in `peer_id` give the same scope and the same compared part.
pub proof fn lemma_p3_ctx(s: ClusterState, a: NodeContext, b: NodeContext, o: ConsensusOperations)
    requires crate::ports::qdrant::csm::ctx_shared(a) == crate::ports::qdrant::csm::ctx_shared(b),
    ensures p3_scope(s, a, o) == p3_scope(s, b, o), p3_next(s, a, o) == p3_next(s, b, o),
{
    assert(a.is_distributed == b.is_distributed && a.max_collections == b.max_collections);
}

} // verus!

//! [O9] One step of a raft-rs behavior lifts to one or two steps of RaftOR (an optional flush, then the lifted
//! action), and the relation `sim` is kept.
//!
//! The hypothesis on the raft-rs behavior is `clean_step` (T1): no step addresses a message to its own node. From
//! it `clean` (no append, reply or snapshot in flight from a node to itself) follows at every state.
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::refinement_proof::state_machine as RS;
use crate::protocol::Raft::refinement_proof::invariants as RI;
use crate::protocol::RaftOR::types as O;
use crate::protocol::RaftOR::raft as OA;
use crate::protocol::RaftOR::refinement_proof::state_machine as OS;
use crate::protocol::RaftOR::ghost_log_compose::hist_step;
use crate::protocol::RaftOR::subsumption::map::*;
use crate::protocol::RaftOR::subsumption::actions::flush_post;
use crate::protocol::RaftOR::subsumption::sim::*;
use crate::protocol::RaftOR::subsumption::node::*;

verus! {

/// [T1] No step of the behavior addresses a message to its own node.
pub open spec fn clean_step(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState) -> bool {
    forall|i: int, sp: Seq<R::LRaftMessage>, rf: Option<int>|
        #![trigger RS::RaftActionProducesT(ds, i, ds.server_states[i], ds_.server_states[i], ds.server_constants[i], sp, rf, Some(i))]
        0 <= i < ds.num_servers ==> !RS::RaftActionProducesT(ds, i, ds.server_states[i], ds_.server_states[i], ds.server_constants[i], sp, rf, Some(i))
}

/// The RaftOR state after node `i`'s step to `S_` sending `sp`: the records by `hist_step`, the network as given.
pub open spec fn step_ds(DS: OS::RaftDistributedState, i: int, S_: O::LState, sp: Seq<O::LRaftMessage>, net: Set<O::LRaftPacket>) -> OS::RaftDistributedState {
    OS::RaftDistributedState {
        server_states: DS.server_states.update(i, S_),
        network: net,
        ..hist_step(DS, i, DS.server_states[i], S_, DS.server_constants[i], sp)
    }
}

pub proof fn lemma_wf_update(DS: OS::RaftDistributedState, DS_: OS::RaftDistributedState)
    requires
        OS::WellFormedRaftDistributed(DS), DS_.num_servers == DS.num_servers, DS_.server_constants == DS.server_constants,
        DS_.server_states.len() == DS.server_states.len(),
    ensures OS::WellFormedRaftDistributed(DS_),
{
}

/// A RaftOR step at node `i`: the action, the network's change, the records.
pub proof fn lemma_or_step(DS: OS::RaftDistributedState, i: int, S_: O::LState, sp: Seq<O::LRaftMessage>, rf: Option<int>, tg: Option<int>, net: Set<O::LRaftPacket>)
    requires
        OS::WellFormedRaftDistributed(DS), 0 <= i < DS.num_servers,
        OS::RaftActionProducesT(DS, i, DS.server_states[i], S_, DS.server_constants[i], sp, rf, tg),
        forall|p: O::LRaftPacket| #[trigger] DS.network.contains(p) ==> net.contains(p),
        forall|p: O::LRaftPacket| #![trigger net.contains(p)] #![trigger DS.network.contains(p)] net.contains(p) && !DS.network.contains(p) ==>
            p.src == i && 0 <= p.dst < DS.num_servers && (exists|j: int| 0 <= j < sp.len() && p.msg == sp[j]) && OS::routed_msg(rf, tg, p),
    ensures OS::RaftDistributedNext(DS, step_ds(DS, i, S_, sp, net)),
{
    let DS_ = step_ds(DS, i, S_, sp, net);
    let (S, C) = (DS.server_states[i], DS.server_constants[i]);
    lemma_wf_update(DS, DS_);
    assert(OS::ghost_step(DS, DS_, i, S, S_, C, sp));
    assert(OS::RaftActionProducesT(DS, i, S, DS_.server_states[i], C, sp, rf, tg));
    assert(OS::RaftServerStepWithNetwork(DS, DS_, i));
    assert forall|j: int| #![trigger DS_.server_states[j]] 0 <= j < DS.num_servers && j != i implies DS_.server_states[j] == DS.server_states[j] by {}
    assert(exists|sid: int| #![trigger DS.server_states[sid]] {
        &&& 0 <= sid < DS.num_servers
        &&& (forall|j: int| #![trigger DS_.server_states[j]] 0 <= j < DS.num_servers && j != sid ==> DS_.server_states[j] == DS.server_states[j])
        &&& OS::RaftServerStepWithNetwork(DS, DS_, sid)
    }) by {
        assert(DS.server_states[i] == S);
    }
}

/// The relation is kept by a change of the lifts that keeps every claim.
pub proof fn lemma_sim_claims(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, DS1: OS::RaftDistributedState)
    requires
        sim(ds, DS),
        DS1.num_servers == DS.num_servers, DS1.server_constants == DS.server_constants, DS1.network == DS.network,
        DS1.server_states.len() == DS.server_states.len(),
        forall|j: int| #![trigger DS1.server_states[j]] 0 <= j < ds.num_servers ==>
            lifted(DS1.server_states[j], ds.server_states[j]) && node_inv(ds.server_states[j], DS1.server_states[j])
            && claim(DS1.server_states[j]) == claim(DS.server_states[j]),
    ensures sim(ds, DS1),
{
    assert forall|i: int| #![trigger ds.server_states[i]] #![trigger DS1.server_states[i]] 0 <= i < ds.num_servers implies
        lifted(DS1.server_states[i], ds.server_states[i]) && node_inv(ds.server_states[i], DS1.server_states[i]) by {}
    assert forall|i: int| #![trigger ds.server_constants[i]] #![trigger DS1.server_constants[i]] 0 <= i < ds.num_servers implies
        DS1.server_constants[i] == lift_c(ds.server_constants[i]) by {}
    assert(match_inv(ds, DS1)) by {
        assert forall|l: int, f: int| #![trigger ds.server_states[l].match_index[f as u64], ds.server_states[f]]
            0 <= l < ds.num_servers && 0 <= f < ds.num_servers && ds.server_states[l].role is Leader
            && ds.server_states[l].match_index.contains_key(f as u64) && ds.server_states[l].match_index[f as u64] > 0 implies {
                let t = ds.server_states[l].current_term;
                &&& ds.server_states[f].current_term >= t
                &&& ds.server_states[f].current_term == t ==> ds.server_states[f].role is Follower
                        && ds.server_states[l].match_index[f as u64] as int <= claim(DS1.server_states[f])
            } by {
            assert(claim(DS1.server_states[f]) == claim(DS.server_states[f]));
        }
    }
    assert(ack_inv(ds, DS1)) by {
        assert forall|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && 0 <= p.src < ds.num_servers implies match p.msg {
            R::LRaftMessage::AppendResponse { term, success, match_index, .. } => success && match_index > 0 ==> {
                &&& ds.server_states[p.src].current_term >= term
                &&& ds.server_states[p.src].current_term == term ==> ds.server_states[p.src].role is Follower
                        && match_index <= claim(DS1.server_states[p.src])
            },
            _ => true,
        } by {
            assert(claim(DS1.server_states[p.src]) == claim(DS.server_states[p.src]));
        }
    }
    assert(hb_inv(ds, DS1)) by {
        assert forall|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && 0 <= p.dst < ds.num_servers implies match p.msg {
            R::LRaftMessage::AppendEntries { term, prev_index, has_entry, leader_commit, .. } => !has_entry && prev_index == 0 && leader_commit > 0 ==> {
                &&& ds.server_states[p.dst].current_term >= term
                &&& ds.server_states[p.dst].current_term == term ==> ds.server_states[p.dst].role is Follower
                        && leader_commit <= claim(DS1.server_states[p.dst])
            },
            _ => true,
        } by {
            assert(claim(DS1.server_states[p.dst]) == claim(DS.server_states[p.dst]));
        }
    }
}

/// The flush of node `i`'s whole log: a RaftOR step that keeps the relation.
pub proof fn lemma_flush_step(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, S1: O::LState)
    requires
        sim(ds, DS), OS::WellFormedRaftDistributed(DS), 0 <= i < ds.num_servers,
        S1 == flush_post(DS.server_states[i]),
        OA::LFlush(DS.server_states[i], S1, DS.server_constants[i], DS.server_states[i].log.len() as int, Seq::<O::LRaftMessage>::empty()),
        lifted(S1, ds.server_states[i]), node_inv(ds.server_states[i], S1),
    ensures
        OS::RaftDistributedNext(DS, step_ds(DS, i, S1, Seq::<O::LRaftMessage>::empty(), DS.network)),
        sim(ds, step_ds(DS, i, S1, Seq::<O::LRaftMessage>::empty(), DS.network)),
{
    let (S, C) = (DS.server_states[i], DS.server_constants[i]);
    let empty = Seq::<O::LRaftMessage>::empty();
    let DS1 = step_ds(DS, i, S1, empty, DS.network);
    assert(OS::RaftActionProducesT(DS, i, S, S1, C, empty, None, None)) by {
        assert(OA::LFlush(S, S1, C, S.log.len() as int, empty));
    }
    lemma_or_step(DS, i, S1, empty, None, None, DS.network);
    assert forall|j: int| #![trigger DS1.server_states[j]] 0 <= j < ds.num_servers implies
        lifted(DS1.server_states[j], ds.server_states[j]) && node_inv(ds.server_states[j], DS1.server_states[j])
        && claim(DS1.server_states[j]) == claim(DS.server_states[j]) by {
        if j == i { assert(DS1.server_states[i] == S1); } else { assert(DS1.server_states[j] == DS.server_states[j]); }
    }
    lemma_sim_claims(ds, DS, DS1);
}

/// The action holds with any state of the same network.
pub proof fn lemma_rapt_net(DS: OS::RaftDistributedState, DS1: OS::RaftDistributedState, i: int, S: O::LState, S_: O::LState, C: O::LConstants, sp: Seq<O::LRaftMessage>, rf: Option<int>, tg: Option<int>)
    requires DS1.network == DS.network, OS::RaftActionProducesT(DS, i, S, S_, C, sp, rf, tg),
    ensures OS::RaftActionProducesT(DS1, i, S, S_, C, sp, rf, tg),
{
    if rf is Some {
        let pkt = choose|pkt: O::LRaftPacket| #![trigger DS.network.contains(pkt)] {
            &&& rf == Some(pkt.src)
            &&& DS.network.contains(pkt)
            &&& pkt.dst == i
            &&& OS::RaftMessageAction(S, S_, C, pkt.msg, sp)
        };
        assert(DS1.network.contains(pkt));
    }
}

/// The raft-rs step's network change, as the step lemmas read it.
pub open spec fn net_step(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, i: int, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>) -> bool {
    &&& forall|p: R::LRaftPacket| #[trigger] ds.network.contains(p) ==> ds_.network.contains(p)
    &&& forall|p: R::LRaftPacket| #![trigger ds_.network.contains(p)] #![trigger ds.network.contains(p)] ds_.network.contains(p) && !ds.network.contains(p) ==> {
            &&& p.src == i
            &&& 0 <= p.dst < ds.num_servers
            &&& exists|j: int| 0 <= j < sp.len() && p.msg == sp[j]
            &&& RS::routed_msg(rf, tg, p)
        }
}

/// The lifted network changes as the raft-rs one did.
pub proof fn lemma_net_step(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, i: int, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>)
    requires net_step(ds, ds_, i, sp, rf, tg),
    ensures
        forall|P: O::LRaftPacket| #[trigger] lift_net(ds.network).contains(P) ==> lift_net(ds_.network).contains(P),
        forall|P: O::LRaftPacket| #![trigger lift_net(ds_.network).contains(P)] #![trigger lift_net(ds.network).contains(P)]
            lift_net(ds_.network).contains(P) && !lift_net(ds.network).contains(P) ==>
                P.src == i && 0 <= P.dst < ds.num_servers && (exists|j: int| 0 <= j < lift_msgs(sp).len() && P.msg == lift_msgs(sp)[j]) && OS::routed_msg(rf, tg, P),
{
    assert forall|P: O::LRaftPacket| #[trigger] lift_net(ds.network).contains(P) implies lift_net(ds_.network).contains(P) by {
        lemma_lift_net_member(ds.network, P);
        let p = choose|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && lift_pkt(p) == P;
        lemma_lift_net_contains(ds_.network, p);
    }
    assert forall|P: O::LRaftPacket| #![trigger lift_net(ds_.network).contains(P)] #![trigger lift_net(ds.network).contains(P)]
        lift_net(ds_.network).contains(P) && !lift_net(ds.network).contains(P) implies
            P.src == i && 0 <= P.dst < ds.num_servers && (exists|j: int| 0 <= j < lift_msgs(sp).len() && P.msg == lift_msgs(sp)[j]) && OS::routed_msg(rf, tg, P) by {
        lemma_lift_net_member(ds_.network, P);
        let p = choose|p: R::LRaftPacket| #[trigger] ds_.network.contains(p) && lift_pkt(p) == P;
        lemma_lift_net_contains(ds.network, p);
        assert(!ds.network.contains(p));
        let j = choose|j: int| 0 <= j < sp.len() && p.msg == sp[j];
        assert(lift_msgs(sp)[j] == lift_msg(sp[j]));
        assert(P.msg == lift_msgs(sp)[j]);
        assert((P.msg is ReadIndexResp) == (p.msg is ReadIndexResp));
    }
}

// ---------------------------------------------------------------
// The relation after the step
// ---------------------------------------------------------------

/// What the step lemmas read: the relation and `clean` before, the raft-rs step's frame and network change, the
/// RaftOR post-state's frame, and what the node lemma said of the step.
pub open spec fn step_pre(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS1: OS::RaftDistributedState, DS_: OS::RaftDistributedState,
                          i: int, S: O::LState, s_: R::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>) -> bool {
    &&& sim(ds, DS1)
    &&& clean(ds)
    &&& 0 <= i < ds.num_servers
    &&& ds.num_servers <= u64::MAX as int
    // the raft-rs step
    &&& ds_.num_servers == ds.num_servers
    &&& ds_.server_constants == ds.server_constants
    &&& ds_.server_states.len() == ds.server_states.len()
    &&& forall|j: int| #![trigger ds_.server_states[j]] 0 <= j < ds.num_servers && j != i ==> ds_.server_states[j] == ds.server_states[j]
    &&& ds_.server_states[i] == s_
    &&& net_step(ds, ds_, i, sp, rf, tg)
    &&& rf is Some ==> tg is None
    &&& tg matches Some(f) ==> f != i   // [T1]
    // the RaftOR post-state
    &&& DS_.num_servers == DS1.num_servers
    &&& DS_.server_constants == DS1.server_constants
    &&& DS_.server_states == DS1.server_states.update(i, S_)
    &&& DS_.network == lift_net(ds_.network)
    // the node step; `S` is the lift of `ds.server_states[i]` before the flush, with the claim of the one after
    &&& claim(S) == claim(DS1.server_states[i])
    &&& node_step_ok(i, ds, ds.server_states[i], s_, S, S_, sp, tg)
    &&& rf matches Some(src) ==> exists|pkt: R::LRaftPacket| #[trigger] ds.network.contains(pkt) && pkt.dst == i && pkt.src == src
            && (!(pkt.msg is AppendEntries || pkt.msg is Snapshot) ==> sends_plain(sp))
    &&& rf is None ==> forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse)
}

/// A node at the leader's term before the step keeps the leader's bound after it.
pub proof fn lemma_node_bound_kept(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS1: OS::RaftDistributedState, DS_: OS::RaftDistributedState,
                                   i: int, S: O::LState, s_: R::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>, t: int, m: int)
    requires
        step_pre(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg),
        ds.server_states[i].current_term >= t,
        ds.server_states[i].current_term == t ==> ds.server_states[i].role is Follower && m <= claim(DS1.server_states[i]),
    ensures
        ds_.server_states[i].current_term >= t,
        ds_.server_states[i].current_term == t ==> ds_.server_states[i].role is Follower && m <= claim(DS_.server_states[i]),
{
    assert(DS_.server_states[i] == S_);
}

pub proof fn lemma_match_step(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS1: OS::RaftDistributedState, DS_: OS::RaftDistributedState,
                              i: int, S: O::LState, s_: R::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>)
    requires step_pre(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg),
    ensures match_inv(ds_, DS_),
{
    let s = ds.server_states[i];
    assert forall|l: int, f: int| #![trigger ds_.server_states[l].match_index[f as u64], ds_.server_states[f]]
        0 <= l < ds_.num_servers && 0 <= f < ds_.num_servers && ds_.server_states[l].role is Leader
        && ds_.server_states[l].match_index.contains_key(f as u64) && ds_.server_states[l].match_index[f as u64] > 0 implies {
            let t = ds_.server_states[l].current_term;
            &&& ds_.server_states[f].current_term >= t
            &&& ds_.server_states[f].current_term == t ==> ds_.server_states[f].role is Follower
                    && ds_.server_states[l].match_index[f as u64] as int <= claim(DS_.server_states[f])
        } by {
        let t = ds_.server_states[l].current_term;
        let fu = f as u64;
        let m = ds_.server_states[l].match_index[fu] as int;
        if l == i {
            assert(s_.match_index.contains_key(fu));
            if s.role is Leader && s_.current_term == s.current_term && s.match_index.contains_key(fu) && s_.match_index[fu] == s.match_index[fu] {
                assert(ds.server_states[i].match_index[fu] == s.match_index[fu]);
                assert(ds.server_states[f].current_term >= t);
                assert(f != i);
                assert(ds_.server_states[f] == ds.server_states[f] && DS_.server_states[f] == DS1.server_states[f]);
            } else {
                assert(exists|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && p.dst == i && p.src == fu as int
                    && p.msg is AppendResponse && p.msg->AppendResponse_term == s_.current_term && p.msg->AppendResponse_success
                    && p.msg->AppendResponse_match_index == s_.match_index[fu] as int);
                let p = choose|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && p.dst == i && p.src == fu as int
                    && p.msg is AppendResponse && p.msg->AppendResponse_term == s_.current_term && p.msg->AppendResponse_success
                    && p.msg->AppendResponse_match_index == s_.match_index[fu] as int;
                assert(p.src != p.dst);
                assert(f != i);
                assert(ds_.server_states[f] == ds.server_states[f] && DS_.server_states[f] == DS1.server_states[f]);
            }
        } else {
            assert(ds_.server_states[l] == ds.server_states[l]);
            assert(ds.server_states[l].match_index[fu] == ds_.server_states[l].match_index[fu]);
            if f == i {
                lemma_node_bound_kept(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg, t, m);
            } else {
                assert(ds_.server_states[f] == ds.server_states[f] && DS_.server_states[f] == DS1.server_states[f]);
            }
        }
    }
}

pub proof fn lemma_ack_step(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS1: OS::RaftDistributedState, DS_: OS::RaftDistributedState,
                            i: int, S: O::LState, s_: R::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>)
    requires step_pre(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg),
    ensures ack_inv(ds_, DS_),
{
    assert forall|p: R::LRaftPacket| #[trigger] ds_.network.contains(p) && 0 <= p.src < ds_.num_servers implies match p.msg {
        R::LRaftMessage::AppendResponse { term, success, match_index, .. } => success && match_index > 0 ==> {
            &&& ds_.server_states[p.src].current_term >= term
            &&& ds_.server_states[p.src].current_term == term ==> ds_.server_states[p.src].role is Follower
                    && match_index <= claim(DS_.server_states[p.src])
        },
        _ => true,
    } by {
        if p.msg is AppendResponse && p.msg->AppendResponse_success && p.msg->AppendResponse_match_index > 0 {
            let term = p.msg->AppendResponse_term;
            let m = p.msg->AppendResponse_match_index;
            if ds.network.contains(p) {
                if p.src == i {
                    lemma_node_bound_kept(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg, term, m);
                } else {
                    assert(ds_.server_states[p.src] == ds.server_states[p.src] && DS_.server_states[p.src] == DS1.server_states[p.src]);
                }
            } else {
                let j = choose|j: int| 0 <= j < sp.len() && p.msg == sp[j];
                assert(sp[j] is AppendResponse);
                assert(DS_.server_states[i] == S_);
            }
        }
    }
}

pub proof fn lemma_hb_step(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS1: OS::RaftDistributedState, DS_: OS::RaftDistributedState,
                           i: int, S: O::LState, s_: R::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>)
    requires step_pre(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg),
    ensures hb_inv(ds_, DS_),
{
    let s = ds.server_states[i];
    assert forall|p: R::LRaftPacket| #[trigger] ds_.network.contains(p) && 0 <= p.dst < ds_.num_servers implies match p.msg {
        R::LRaftMessage::AppendEntries { term, prev_index, has_entry, leader_commit, .. } => !has_entry && prev_index == 0 && leader_commit > 0 ==> {
            &&& ds_.server_states[p.dst].current_term >= term
            &&& ds_.server_states[p.dst].current_term == term ==> ds_.server_states[p.dst].role is Follower
                    && leader_commit <= claim(DS_.server_states[p.dst])
        },
        _ => true,
    } by {
        if p.msg is AppendEntries && !p.msg->AppendEntries_has_entry && p.msg->AppendEntries_prev_index == 0 && p.msg->AppendEntries_leader_commit > 0 {
            let term = p.msg->AppendEntries_term;
            let lc = p.msg->AppendEntries_leader_commit;
            if ds.network.contains(p) {
                if p.dst == i {
                    lemma_node_bound_kept(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg, term, lc);
                } else {
                    assert(ds_.server_states[p.dst] == ds.server_states[p.dst] && DS_.server_states[p.dst] == DS1.server_states[p.dst]);
                }
            } else {
                let j = choose|j: int| 0 <= j < sp.len() && p.msg == sp[j];
                assert(sp[j] is AppendEntries);
                let f = tg->0;
                assert(rf is None);
                assert(p.dst == f);
                assert(s.role is Leader && s.match_index.contains_key(f as u64) && lc <= s.match_index[f as u64] as int && term == s.current_term);
                assert(f != i);
                // match_inv at (i, f)
                assert(ds.server_states[i].match_index[f as u64] as int >= lc);
                assert(ds.server_states[f].current_term >= s.current_term);
                assert(ds_.server_states[f] == ds.server_states[f] && DS_.server_states[f] == DS1.server_states[f]);
            }
        }
    }
}

pub proof fn lemma_resp_term_step(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS1: OS::RaftDistributedState, DS_: OS::RaftDistributedState,
                                  i: int, S: O::LState, s_: R::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>)
    requires step_pre(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg),
    ensures resp_term_inv(ds_),
{
    assert forall|p: R::LRaftPacket| #[trigger] ds_.network.contains(p) && 0 <= p.src < ds_.num_servers implies match p.msg {
        R::LRaftMessage::AppendResponse { term, .. } => term <= ds_.server_states[p.src].current_term,
        _ => true,
    } by {
        if p.msg is AppendResponse {
            if ds.network.contains(p) {
                if p.src != i { assert(ds_.server_states[p.src] == ds.server_states[p.src]); }
            } else {
                let j = choose|j: int| 0 <= j < sp.len() && p.msg == sp[j];
                assert(sp[j] is AppendResponse);
            }
        }
    }
}

pub proof fn lemma_clean_post(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS1: OS::RaftDistributedState, DS_: OS::RaftDistributedState,
                              i: int, S: O::LState, s_: R::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>)
    requires step_pre(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg),
    ensures clean(ds_),
{
    assert forall|p: R::LRaftPacket| #[trigger] ds_.network.contains(p) && (p.msg is AppendEntries || p.msg is AppendResponse || p.msg is Snapshot) implies p.src != p.dst by {
        if !ds.network.contains(p) {
            let j = choose|j: int| 0 <= j < sp.len() && p.msg == sp[j];
            if p.msg is AppendEntries || p.msg is Snapshot {
                assert(tg is Some);
                assert(rf is None);
                assert(p.dst == tg->0);
            } else {
                assert(sp[j] is AppendResponse);
                assert(rf is Some);
                let src = rf->0;
                assert(p.dst == src);
                if src == i {
                    let pkt = choose|pkt: R::LRaftPacket| #[trigger] ds.network.contains(pkt) && pkt.dst == i && pkt.src == src
                        && (!(pkt.msg is AppendEntries || pkt.msg is Snapshot) ==> sends_plain(sp));
                    assert(!(pkt.msg is AppendEntries || pkt.msg is Snapshot));
                    assert(sends_plain(sp));
                    assert(false);
                }
            }
        }
    }
}

pub proof fn lemma_sim_step(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS1: OS::RaftDistributedState, DS_: OS::RaftDistributedState,
                            i: int, S: O::LState, s_: R::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>)
    requires step_pre(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg),
    ensures sim(ds_, DS_), clean(ds_),
{
    assert forall|j: int| #![trigger ds_.server_states[j]] #![trigger DS_.server_states[j]] 0 <= j < ds_.num_servers implies
        lifted(DS_.server_states[j], ds_.server_states[j]) && node_inv(ds_.server_states[j], DS_.server_states[j]) by {
        if j == i { assert(DS_.server_states[i] == S_); } else { assert(DS_.server_states[j] == DS1.server_states[j]); }
    }
    assert forall|j: int| #![trigger ds_.server_constants[j]] #![trigger DS_.server_constants[j]] 0 <= j < ds_.num_servers implies
        DS_.server_constants[j] == lift_c(ds_.server_constants[j]) by {}
    lemma_match_step(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg);
    lemma_ack_step(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg);
    lemma_hb_step(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg);
    lemma_resp_term_step(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg);
    lemma_clean_post(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg);
}

// ---------------------------------------------------------------
// The step
// ---------------------------------------------------------------

/// What the lift of a step gives: a RaftOR run from `DS` of one or two steps, ending in relation with `ds_`.
pub open spec fn lifts_to(ds_: RS::RaftDistributedState, DS: OS::RaftDistributedState, B: Seq<OS::RaftDistributedState>) -> bool {
    &&& B.len() >= 2
    &&& B[0] == DS
    &&& forall|k: int| #![trigger B[k]] 0 <= k < B.len() - 1 ==> OS::RaftDistributedNext(B[k], B[k + 1])
    &&& sim(ds_, B.last())
    &&& clean(ds_)
}

/// The witnesses of a raft-rs step, and what `clean_step` makes of them.
pub open spec fn step_witness(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, i: int, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>) -> bool {
    &&& 0 <= i < ds.num_servers
    &&& ds_.num_servers == ds.num_servers
    &&& ds_.server_constants == ds.server_constants
    &&& ds_.server_states.len() == ds.server_states.len()
    &&& forall|j: int| #![trigger ds_.server_states[j]] 0 <= j < ds.num_servers && j != i ==> ds_.server_states[j] == ds.server_states[j]
    &&& RS::RaftActionProducesT(ds, i, ds.server_states[i], ds_.server_states[i], ds.server_constants[i], sp, rf, tg)
    &&& net_step(ds, ds_, i, sp, rf, tg)
    &&& rf is Some ==> tg is None
    &&& tg matches Some(f) ==> f != i   // [T1]
}

pub proof fn lemma_step_witness(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState) -> (w: (int, Seq<R::LRaftMessage>, Option<int>, Option<int>))
    requires RS::RaftDistributedNext(ds, ds_), clean_step(ds, ds_),
    ensures step_witness(ds, ds_, w.0, w.1, w.2, w.3),
{
    let i = choose|i: int| #![trigger ds.server_states[i]] {
        &&& 0 <= i < ds.num_servers
        &&& (forall|j: int| #![trigger ds_.server_states[j]] 0 <= j < ds.num_servers && j != i ==> ds_.server_states[j] == ds.server_states[j])
        &&& RS::RaftServerStepWithNetwork(ds, ds_, i)
    };
    let (s, c) = (ds.server_states[i], ds.server_constants[i]);
    let s_ = ds_.server_states[i];
    let (sp, rf, tg) = choose|sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>|
        #![trigger RS::RaftActionProducesT(ds, i, s, s_, c, sp, rf, tg)] {
        &&& RS::RaftActionProducesT(ds, i, s, s_, c, sp, rf, tg)
        &&& (forall|pkt: R::LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt))
        &&& (forall|pkt: R::LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
            ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                &&& pkt.src == i
                &&& 0 <= pkt.dst < ds.num_servers
                &&& (exists|j: int| 0 <= j < sp.len() && pkt.msg == sp[j])
                &&& RS::routed_msg(rf, tg, pkt)
            })
        &&& RS::ghost_step(ds, ds_, i, s, s_, c, sp)
    };
    assert(tg matches Some(f) ==> f != i) by {
        if tg == Some(i) { assert(!RS::RaftActionProducesT(ds, i, ds.server_states[i], ds_.server_states[i], ds.server_constants[i], sp, rf, Some(i))); }
    }
    assert(rf is Some ==> tg is None);
    assert(ds_.server_states.len() == ds.server_states.len()) by { assert(RS::WellFormedRaftDistributed(ds_)); }
    (i, sp, rf, tg)
}

/// The RaftOR run of a step whose node lemma gave `S1` (the flushed lift, or the lift itself) and `S_`.
pub proof fn lemma_assemble(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS: OS::RaftDistributedState,
                            i: int, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>, S1: O::LState, S_: O::LState) -> (B: Seq<OS::RaftDistributedState>)
    requires
        sim(ds, DS), clean(ds), OS::WellFormedRaftDistributed(DS),
        step_witness(ds, ds_, i, sp, rf, tg),
        S1 == DS.server_states[i] || (S1 == flush_post(DS.server_states[i])
            && OA::LFlush(DS.server_states[i], S1, DS.server_constants[i], DS.server_states[i].log.len() as int, Seq::<O::LRaftMessage>::empty())),
        lifted(S1, ds.server_states[i]), node_inv(ds.server_states[i], S1),
        OS::RaftActionProducesT(DS, i, S1, S_, DS.server_constants[i], lift_msgs(sp), rf, tg),
        node_step_ok(i, ds, ds.server_states[i], ds_.server_states[i], DS.server_states[i], S_, sp, tg),
        rf matches Some(src) ==> exists|pkt: R::LRaftPacket| #[trigger] ds.network.contains(pkt) && pkt.dst == i && pkt.src == src
            && (!(pkt.msg is AppendEntries || pkt.msg is Snapshot) ==> sends_plain(sp)),
        rf is None ==> forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),
    ensures lifts_to(ds_, DS, B),
{
    let (S, C) = (DS.server_states[i], DS.server_constants[i]);
    let s_ = ds_.server_states[i];
    let empty = Seq::<O::LRaftMessage>::empty();
    let DS1 = if S1 == S { DS } else { step_ds(DS, i, S1, empty, DS.network) };
    if S1 != S {
        lemma_flush_step(ds, DS, i, S1);
    }
    assert(sim(ds, DS1) && DS1.network == DS.network && DS1.server_states[i] == S1 && DS1.server_constants == DS.server_constants
        && DS1.num_servers == DS.num_servers && DS1.server_states.len() == DS.server_states.len());
    assert(claim(S) == claim(S1));
    lemma_wf_update(DS, DS1);
    lemma_rapt_net(DS, DS1, i, S1, S_, C, lift_msgs(sp), rf, tg);
    lemma_net_step(ds, ds_, i, sp, rf, tg);
    let DS_ = step_ds(DS1, i, S_, lift_msgs(sp), lift_net(ds_.network));
    lemma_or_step(DS1, i, S_, lift_msgs(sp), rf, tg, lift_net(ds_.network));
    assert(ds.num_servers <= u64::MAX as int);
    assert(step_pre(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg));
    lemma_sim_step(ds, ds_, DS1, DS_, i, S, s_, S_, sp, rf, tg);
    let B = if S1 == S { seq![DS, DS_] } else { seq![DS, DS1, DS_] };
    assert(B[0] == DS && B.last() == DS_);
    assert forall|k: int| #![trigger B[k]] 0 <= k < B.len() - 1 implies OS::RaftDistributedNext(B[k], B[k + 1]) by {
        if S1 == S { assert(k == 0); } else { assert(k == 0 || k == 1); }
    }
    B
}

/// One raft-rs step, under the relation and raft-rs's invariant, lifts.
pub proof fn lemma_lift_step(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS: OS::RaftDistributedState) -> (B: Seq<OS::RaftDistributedState>)
    requires sim(ds, DS), RI::RaftSafetyInvariant(ds), clean(ds), clean_step(ds, ds_), RS::RaftDistributedNext(ds, ds_),
    ensures lifts_to(ds_, DS, B),
{
    let (i, sp, rf, tg) = lemma_step_witness(ds, ds_);
    lemma_wf_lift(ds, DS);
    let (S1, S_) = lemma_lift_action(ds, DS, i, ds_.server_states[i], sp, rf, tg);
    lemma_assemble(ds, ds_, DS, i, sp, rf, tg, S1, S_)
}

} // verus!

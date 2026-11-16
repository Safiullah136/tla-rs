//! [B45, M3] The subsumption⁺: every clean Raft⁺ run lifts, prefix by prefix, to a valid RaftOR behavior whose last
//! state is in relation with the run's, durable lengths included (`theorem_subsumption_plus`). RaftOR's safety
//! invariant then holds at every lifted state (`theorem_subsumption_plus_safety`).
//!
//! The relation `sim_plus` is `sim` (every raft-rs field lifted, the history variables bounded, the claims bounding
//! the leader's matches, the acknowledgements and the heartbeats in flight) plus: the lift's durable length is the
//! run's. Unlike `theorem_subsumption`, the durable length is not the lift's to choose.
//! - **Flush:** `LFlush` to the new length (`lemma_flush_to`); no claim changes.
//! - **Act:** a flush to `pre`, the kind's RaftOR action (`plus_node::lemma_lift_kind`, which leaves the durable length
//!   the kind's rule gives), a flush to `post`. The relation after the action is `step::lemma_sim_step`'s.
//! - **Restart:** a flush to `pre`, then RaftOR's `LRestart` with `resume == false` (`lemma_restart_or`). A follower
//!   keeps its accepted prefix (S8-4), its log and its commit index (Raft⁺'s restart), so its claim stays; a candidate
//!   or a leader has no acknowledgement, recorded match or heartbeat at its term (the bounds say so: they ask the
//!   node to be a follower), so it has nothing to keep.
//!
//! The node facts the action lemmas read come from RaftOR's invariant at the lifted state, which the induction carries
//! (R4).
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::raft as RA;
use crate::protocol::Raft::refinement_proof::state_machine as RS;
use crate::protocol::Raft::refinement_proof::step_kinds as SK;
use crate::protocol::Raft::refinement_proof::membership_invariants as RMB;
use crate::protocol::Raft::crash::{LRestartRS, superseded_conf_committed_rs, conf_entry_rs};
use crate::protocol::RaftOR::types as O;
use crate::protocol::RaftOR::raft as OA;
use crate::protocol::RaftOR::refinement_proof::state_machine as OS;
use crate::protocol::RaftOR::refinement_proof::invariants as OI;
use crate::protocol::RaftOR::refinement_proof::induction as OInd;
use crate::protocol::RaftOR::refinement_proof::log_invariants as OLI;
use crate::protocol::RaftOR::subsumption::map::*;
use crate::protocol::RaftOR::subsumption::lifts::*;
use crate::protocol::RaftOR::subsumption::sim::*;
use crate::protocol::RaftOR::subsumption::node::*;
use crate::protocol::RaftOR::subsumption::step::*;
use crate::protocol::RaftOR::subsumption::behavior::lemma_append_run;
use crate::protocol::RaftOR::subsumption::plus::*;
use crate::protocol::RaftOR::subsumption::plus_node::*;

verus! {

/// The relation: raft-rs's, and each server's durable length is the lift's.
pub open spec fn sim_plus(p: PlusState, DS: OS::RaftDistributedState) -> bool {
    &&& sim(p.ds, DS)
    &&& p.durable.len() == p.ds.num_servers
    &&& forall|i: int| #![trigger DS.server_states[i]] 0 <= i < p.ds.num_servers ==> DS.server_states[i].durable_len == p.durable[i]
}

/// A RaftOR run: consecutive states are steps.
pub open spec fn or_run(B: Seq<OS::RaftDistributedState>) -> bool {
    &&& B.len() >= 1
    &&& forall|k: int| #![trigger B[k]] 0 <= k < B.len() - 1 ==> OS::RaftDistributedNext(B[k], B[k + 1])
}

/// Two runs, the second from the first's last state.
pub proof fn lemma_run_concat(A: Seq<OS::RaftDistributedState>, B: Seq<OS::RaftDistributedState>)
    requires or_run(A), or_run(B), B[0] == A.last(),
    ensures
        or_run(A + B.skip(1)),
        (A + B.skip(1))[0] == A[0],
        (A + B.skip(1)).last() == B.last(),
        (A + B.skip(1)).len() == A.len() + B.len() - 1,
{
    let C = A + B.skip(1);
    let n = A.len() as int;
    assert forall|k: int| #![trigger C[k]] 0 <= k < C.len() - 1 implies OS::RaftDistributedNext(C[k], C[k + 1]) by {
        if k + 1 < n {
            assert(C[k] == A[k] && C[k + 1] == A[k + 1]);
        } else if k + 1 == n {
            assert(C[k] == A[n - 1] && C[k + 1] == B[1]);
            assert(B[0] == A[n - 1]);
        } else {
            assert(C[k] == B[k - n + 1] && C[k + 1] == B[k - n + 2]);
        }
    }
    if B.len() > 1 {
        assert(C.last() == B[B.len() - 1]);
    } else {
        assert(C =~= A);
    }
}

// ---------------------------------------------------------------
// Flushes
// ---------------------------------------------------------------

/// A lift with its durable length set to `len`.
pub open spec fn flushed(S: O::LState, len: int) -> O::LState {
    O::LState { durable_len: len, ..S }
}

/// What a flush of node `i` to `len` gives: a run to a state in relation, where only node `i`'s durable length moved.
pub open spec fn flush_post_ok(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, len: int,
                               r: (OS::RaftDistributedState, Seq<OS::RaftDistributedState>)) -> bool {
    &&& or_run(r.1)
    &&& r.1.len() == (if len == DS.server_states[i].durable_len { 1int } else { 2int })
    &&& r.1[0] == DS
    &&& r.1.last() == r.0
    &&& sim(ds, r.0)
    &&& OS::WellFormedRaftDistributed(r.0)
    &&& r.0.server_states == DS.server_states.update(i, flushed(DS.server_states[i], len))
    &&& r.0.network == DS.network
    &&& r.0.server_constants == DS.server_constants
    &&& r.0.num_servers == DS.num_servers
}

/// Node `i`'s durable length brought to `len` (no step when it is there already).
pub proof fn lemma_flush_upto(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, len: int)
    -> (r: (OS::RaftDistributedState, Seq<OS::RaftDistributedState>))
    requires
        sim(ds, DS), OS::WellFormedRaftDistributed(DS), 0 <= i < ds.num_servers,
        DS.server_states[i].durable_len <= len <= DS.server_states[i].log.len(),
    ensures flush_post_ok(ds, DS, i, len, r),
{
    let (S, C) = (DS.server_states[i], DS.server_constants[i]);
    let S1 = flushed(S, len);
    if len == S.durable_len {
        assert(S1 == S);
        assert(DS.server_states.update(i, S1) =~= DS.server_states);
        let B = seq![DS];
        assert(B.last() == DS);
        (DS, B)
    } else {
        let empty = Seq::<O::LRaftMessage>::empty();
        assert(OA::LFlush(S, S1, C, len, empty));
        assert(OS::RaftActionProducesT(DS, i, S, S1, C, empty, None, None));
        lemma_or_step(DS, i, S1, empty, None, None, DS.network);
        let DS1 = step_ds(DS, i, S1, empty, DS.network);
        lemma_wf_update(DS, DS1);
        assert forall|j: int| #![trigger DS1.server_states[j]] 0 <= j < ds.num_servers implies
            lifted(DS1.server_states[j], ds.server_states[j]) && node_inv(ds.server_states[j], DS1.server_states[j])
            && claim(DS1.server_states[j]) == claim(DS.server_states[j]) by {
            if j == i {
                assert(DS1.server_states[i] == S1);
                assert(lifted(S, ds.server_states[i]) && node_inv(ds.server_states[i], S));
                assert(lift_state(ds.server_states[i], aux_of(S1)) == S1);
            } else {
                assert(DS1.server_states[j] == DS.server_states[j]);
            }
        }
        lemma_sim_claims(ds, DS, DS1);
        let B = seq![DS, DS1];
        assert forall|k: int| #![trigger B[k]] 0 <= k < B.len() - 1 implies OS::RaftDistributedNext(B[k], B[k + 1]) by {
            assert(k == 0);
        }
        (DS1, B)
    }
}


// ---------------------------------------------------------------
// Facts, unpacked once (the step lemmas keep the big definitions hidden)
// ---------------------------------------------------------------

/// What the relation says of node `i`.
pub proof fn lemma_sim_node(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int)
    requires sim(ds, DS), 0 <= i < ds.num_servers,
    ensures
        lifted(DS.server_states[i], ds.server_states[i]), node_inv(ds.server_states[i], DS.server_states[i]),
        DS.server_states[i].log.len() == ds.server_states[i].log.len(),
        DS.server_constants[i] == lift_c(ds.server_constants[i]),
        DS.network == lift_net(ds.network), DS.num_servers == ds.num_servers,
        DS.server_states.len() == ds.num_servers, ds.server_states.len() == ds.num_servers,
{
    lemma_lifted_fields(DS.server_states[i], ds.server_states[i]);
}

/// What RaftOR's invariant at the lift gives at node `i`: the case lemmas' facts, raft-rs's sender facts, the
/// accepted prefix within the log.
pub proof fn lemma_or_facts(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int)
    requires sim(ds, DS), OI::RaftSafetyInvariant(DS), RS::WellFormedRaftDistributed(ds), 0 <= i < ds.num_servers,
    ensures
        case_pre(i, ds.server_states[i], ds.server_constants[i], DS.server_states[i], DS.server_constants[i]),
        crate::protocol::Raft::refinement_proof::message_invariants::SenderIntegrity(ds),
        0 <= DS.server_states[i].accepted <= DS.server_states[i].log.len(),
{
    lemma_case_pre_or(ds, DS, i);
    lemma_sender_integrity_lift(ds, DS);
    assert(OLI::LogInvariants(DS));
    assert(OLI::AcceptedAgrees(DS));
}

/// An `Act` step, unpacked.
pub proof fn lemma_act_facts(p: PlusState, p_: PlusState, st: SK::Step, pre: int, post: int)
    requires act_ok(p, p_, st, pre, post),
    ensures ({
        let (ds, ds_, i) = (p.ds, p_.ds, st.server_id);
        &&& 0 <= i < ds.num_servers
        &&& RS::WellFormedRaftDistributed(ds)
        &&& RS::WellFormedRaftDistributed(ds_)
        &&& ds_.num_servers == ds.num_servers
        &&& ds_.server_constants == ds.server_constants
        &&& ds_.server_states.len() == ds.server_states.len()
        &&& forall|j: int| #![trigger ds_.server_states[j]] 0 <= j < ds.num_servers && j != i ==> ds_.server_states[j] == ds.server_states[j]
        &&& net_step(ds, ds_, i, st.sent, st.received_from, st.target)
        &&& (st.received_from is Some ==> st.target is None)
        &&& SK::step_ok(ds, ds_, st)
        &&& RS::RaftActionProducesT(ds, i, ds.server_states[i], ds_.server_states[i], ds.server_constants[i], st.sent, st.received_from, st.target)
        &&& p.durable.len() == ds.num_servers
        &&& p.durable[i] <= pre <= ds.server_states[i].log.len()
        &&& plus_guard(st.kind, ds.server_states[i], ds.server_constants[i], pre)
        &&& durable_after(st.kind, ds.server_states[i], ds_.server_states[i], pre) <= post <= ds_.server_states[i].log.len()
        &&& p_.durable == p.durable.update(i, post)
    }),
{
    lemma_kind_pkt_target(st.kind);
}

// ---------------------------------------------------------------
// What a step lifts to
// ---------------------------------------------------------------

/// A RaftOR run from `DS` of at least one step, ending in relation with `p_`.
pub open spec fn lifts_plus(p_: PlusState, DS: OS::RaftDistributedState, B: Seq<OS::RaftDistributedState>) -> bool {
    &&& B.len() >= 2
    &&& B[0] == DS
    &&& or_run(B)
    &&& sim_plus(p_, B.last())
    &&& clean(p_.ds)
}

/// A kind with a received packet has no send target.
pub proof fn lemma_kind_pkt_target(k: SK::StepKind)
    ensures SK::kind_pkt(k) is Some ==> SK::kind_target(k) is None,
{
}

/// A flush step of Raft⁺.
pub proof fn lemma_flush_step_plus(p: PlusState, p_: PlusState, i: int, len: int, DS: OS::RaftDistributedState) -> (B: Seq<OS::RaftDistributedState>)
    requires sim_plus(p, DS), clean(p.ds), flush_ok(p, p_, i, len),
    ensures lifts_plus(p_, DS, B),
{
    hide(sim);
    hide(clean);
    hide(OS::RaftDistributedNext);
    let ds = p.ds;
    lemma_wf_lift(ds, DS);
    assert(DS.server_states[i].durable_len == p.durable[i]);
    lemma_sim_node(ds, DS, i);
    let r = lemma_flush_upto(ds, DS, i, len);
    assert forall|j: int| #![trigger r.0.server_states[j]] 0 <= j < p_.ds.num_servers implies r.0.server_states[j].durable_len == p_.durable[j] by {
        if j == i {} else { assert(r.0.server_states[j] == DS.server_states[j]); }
    }
    assert(r.1.len() == 2);
    r.1
}

/// An `Act` step of Raft⁺.
pub proof fn lemma_act_step_plus(p: PlusState, p_: PlusState, st: SK::Step, pre: int, post: int, DS: OS::RaftDistributedState) -> (B: Seq<OS::RaftDistributedState>)
    requires
        sim_plus(p, DS), OI::RaftSafetyInvariant(DS), clean(p.ds), act_ok(p, p_, st, pre, post),
        st.target != Some(st.server_id),   // [T1]
    ensures lifts_plus(p_, DS, B),
{
    hide(sim);
    hide(clean);
    hide(OI::RaftSafetyInvariant);
    hide(OS::RaftDistributedNext);
    hide(OS::RaftActionProducesT);
    hide(RS::RaftActionProducesT);
    hide(SK::step_ok);
    hide(act_ok);
    hide(node_step_ok);
    let (ds, ds_) = (p.ds, p_.ds);
    let i = st.server_id;
    let (s, s_, c) = (ds.server_states[i], ds_.server_states[i], ds.server_constants[i]);
    let (sp, rf, tg) = (st.sent, st.received_from, st.target);
    lemma_act_facts(p, p_, st, pre, post);
    lemma_wf_lift(ds, DS);
    lemma_or_facts(ds, DS, i);
    assert(DS.server_states[i].durable_len == p.durable[i]);
    lemma_sim_node(ds, DS, i);
    // the flush before
    let r1 = lemma_flush_upto(ds, DS, i, pre);
    let DS1 = r1.0;
    let S1 = DS1.server_states[i];
    assert(S1 == flushed(DS.server_states[i], pre));
    assert(DS1.server_constants[i] == DS.server_constants[i]);
    lemma_sim_node(ds, DS1, i);
    assert(case_pre(i, s, c, S1, DS1.server_constants[i]));
    assert(kind_pre(ds, DS1, i));
    // the action
    let S_ = lemma_lift_kind(ds, ds_, DS1, st);
    let C = DS1.server_constants[i];
    lemma_net_step(ds, ds_, i, sp, rf, tg);
    let DS2 = step_ds(DS1, i, S_, lift_msgs(sp), lift_net(ds_.network));
    lemma_or_step(DS1, i, S_, lift_msgs(sp), rf, tg, lift_net(ds_.network));
    assert(ds.num_servers <= u64::MAX as int);
    assert(step_pre(ds, ds_, DS1, DS2, i, S1, s_, S_, sp, rf, tg));
    lemma_sim_step(ds, ds_, DS1, DS2, i, S1, s_, S_, sp, rf, tg);
    lemma_wf_update(DS1, DS2);
    // the flush after
    assert(DS2.server_states[i] == S_);
    lemma_sim_node(ds_, DS2, i);
    let r3 = lemma_flush_upto(ds_, DS2, i, post);
    let DS3 = r3.0;
    assert forall|j: int| #![trigger DS3.server_states[j]] 0 <= j < p_.ds.num_servers implies DS3.server_states[j].durable_len == p_.durable[j] by {
        if j != i {
            assert(DS3.server_states[j] == DS2.server_states[j]);
            assert(DS2.server_states[j] == DS1.server_states[j]);
            assert(DS1.server_states[j] == DS.server_states[j]);
        }
    }
    // the run
    let A2 = seq![DS1, DS2];
    assert(or_run(A2)) by {
        assert forall|k: int| #![trigger A2[k]] 0 <= k < A2.len() - 1 implies OS::RaftDistributedNext(A2[k], A2[k + 1]) by { assert(k == 0); }
    }
    lemma_run_concat(r1.1, A2);
    let B12 = r1.1 + A2.skip(1);
    lemma_run_concat(B12, r3.1);
    let B = B12 + r3.1.skip(1);
    B
}

// ---------------------------------------------------------------
// The restart
// ---------------------------------------------------------------

/// The history variables after a restart at `pre`: a follower keeps its accepted prefix (S8-4).
pub open spec fn aux_restart(S: O::LState, s: R::LState, pre: int) -> Aux {
    Aux { accepted: if s.role is Follower { S.accepted } else { 0int }, durable_len: pre, sent_len: 0int, conf_committed: S.conf_committed }
}

/// K13 lifts.
pub proof fn lemma_superseded_lift(l: Seq<R::LLogEntry>, nc: int)
    requires superseded_conf_committed_rs(l, nc),
    ensures OA::superseded_conf_committed(lift_log(l), nc),
{
    assert forall|j1: int, j2: int| #![trigger OA::conf_entry(lift_log(l), j1), OA::conf_entry(lift_log(l), j2)]
        OA::conf_entry(lift_log(l), j1) && OA::conf_entry(lift_log(l), j2) && j1 < j2 implies nc >= j1 by {
        assert(lift_log(l)[j1 - 1] == lift_entry(l[j1 - 1]));
        assert(lift_log(l)[j2 - 1] == lift_entry(l[j2 - 1]));
        lemma_lift_change_nochange(l[j1 - 1].change);
        lemma_lift_change_nochange(l[j2 - 1].change);
        assert(conf_entry_rs(l, j1) && conf_entry_rs(l, j2));
    }
}

/// raft-rs's restart, lifted, is RaftOR's (`resume == false`).
pub proof fn lemma_restart_or(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, pre: int, nc: int, na: int)
    requires
        lifted(S, s), node_inv(s, S), S.durable_len == pre,
        LRestartRS(s, s_, c, pre, nc, na, Seq::<R::LRaftMessage>::empty()),
        0 <= S.accepted <= S.log.len(),
        s.role is Follower ==> pre == s.log.len(),
    ensures
        OA::LRestart(S, lift_state(s_, aux_restart(S, s, pre)), lift_c(c), false, nc, na, Seq::<O::LRaftMessage>::empty()),
{
    lemma_lifted_fields(S, s);
    let C = lift_c(c);
    let dlog = s.log.take(pre);
    lemma_lift_log_take(s.log, pre);
    let dlogO = S.log.take(pre);
    assert(dlogO == lift_log(dlog));
    lemma_lift_log_take(dlog, na);
    lemma_last_conf_index_lift(dlog.take(na));
    let k = RA::last_conf_index(dlog.take(na));
    assert(OA::restart_conf_index(C, dlogO, na) == k);
    RMB::lemma_last_conf_index_facts(dlog.take(na));
    lemma_lift_log_take(dlog, k);
    lemma_prefix_config_lift(c, dlog.take(k));
    lemma_superseded_lift(dlog, nc);
    lemma_lift_reads_empty();
    lemma_lift_msgs_empty();
    let S_ = lift_state(s_, aux_restart(S, s, pre));
    assert(OA::restart_accepted_ok(S, S_, false));
}

/// A node's bound, kept across a restart that keeps a follower's claim.
pub proof fn lemma_restart_bound(s: R::LState, s_: R::LState, S1: O::LState, S_: O::LState, t: int, m: int)
    requires
        s.current_term >= t,
        s.current_term == t ==> s.role is Follower && m <= claim(S1),
        s_.current_term == s.current_term, s_.role is Follower,
        s.role is Follower ==> claim(S_) == claim(S1),
    ensures
        s_.current_term >= t,
        s_.current_term == t ==> s_.role is Follower && m <= claim(S_),
{
}

/// The relation after a restart of node `i`.
pub proof fn lemma_sim_restart(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS1: OS::RaftDistributedState, DS2: OS::RaftDistributedState, i: int)
    requires
        sim(ds, DS1), clean(ds), 0 <= i < ds.num_servers,
        ds_.network == ds.network, ds_.num_servers == ds.num_servers, ds_.server_constants == ds.server_constants,
        ds_.server_states.len() == ds.server_states.len(),
        forall|j: int| #![trigger ds_.server_states[j]] 0 <= j < ds.num_servers && j != i ==> ds_.server_states[j] == ds.server_states[j],
        DS2.num_servers == DS1.num_servers, DS2.server_constants == DS1.server_constants, DS2.network == DS1.network,
        DS2.server_states == DS1.server_states.update(i, DS2.server_states[i]),
        lifted(DS2.server_states[i], ds_.server_states[i]), node_inv(ds_.server_states[i], DS2.server_states[i]),
        ds_.server_states[i].current_term == ds.server_states[i].current_term,
        ds_.server_states[i].role is Follower,
        ds.server_states[i].role is Follower ==> claim(DS2.server_states[i]) == claim(DS1.server_states[i]),
    ensures sim(ds_, DS2), clean(ds_),
{
    let (s, s_, S1, S_) = (ds.server_states[i], ds_.server_states[i], DS1.server_states[i], DS2.server_states[i]);
    assert forall|j: int| #![trigger ds_.server_states[j]] #![trigger DS2.server_states[j]] 0 <= j < ds_.num_servers implies
        lifted(DS2.server_states[j], ds_.server_states[j]) && node_inv(ds_.server_states[j], DS2.server_states[j]) by {
        if j != i { assert(DS2.server_states[j] == DS1.server_states[j]); }
    }
    assert forall|j: int| #![trigger ds_.server_constants[j]] #![trigger DS2.server_constants[j]] 0 <= j < ds_.num_servers implies
        DS2.server_constants[j] == lift_c(ds_.server_constants[j]) by {}
    assert(match_inv(ds_, DS2)) by {
        assert forall|l: int, f: int| #![trigger ds_.server_states[l].match_index[f as u64], ds_.server_states[f]]
            0 <= l < ds_.num_servers && 0 <= f < ds_.num_servers && ds_.server_states[l].role is Leader
            && ds_.server_states[l].match_index.contains_key(f as u64) && ds_.server_states[l].match_index[f as u64] > 0 implies {
                let t = ds_.server_states[l].current_term;
                &&& ds_.server_states[f].current_term >= t
                &&& ds_.server_states[f].current_term == t ==> ds_.server_states[f].role is Follower
                        && ds_.server_states[l].match_index[f as u64] as int <= claim(DS2.server_states[f])
            } by {
            assert(l != i);
            assert(ds_.server_states[l] == ds.server_states[l]);
            let t = ds.server_states[l].current_term;
            let m = ds.server_states[l].match_index[f as u64] as int;
            assert(ds.server_states[l].match_index[f as u64] == ds_.server_states[l].match_index[f as u64]);
            if f == i {
                lemma_restart_bound(s, s_, S1, S_, t, m);
            } else {
                assert(ds_.server_states[f] == ds.server_states[f] && DS2.server_states[f] == DS1.server_states[f]);
            }
        }
    }
    assert(ack_inv(ds_, DS2)) by {
        assert forall|p: R::LRaftPacket| #[trigger] ds_.network.contains(p) && 0 <= p.src < ds_.num_servers implies match p.msg {
            R::LRaftMessage::AppendResponse { term, success, match_index, .. } => success && match_index > 0 ==> {
                &&& ds_.server_states[p.src].current_term >= term
                &&& ds_.server_states[p.src].current_term == term ==> ds_.server_states[p.src].role is Follower
                        && match_index <= claim(DS2.server_states[p.src])
            },
            _ => true,
        } by {
            assert(ds.network.contains(p));
            if p.msg is AppendResponse && p.msg->AppendResponse_success && p.msg->AppendResponse_match_index > 0 {
                if p.src == i {
                    lemma_restart_bound(s, s_, S1, S_, p.msg->AppendResponse_term, p.msg->AppendResponse_match_index);
                } else {
                    assert(ds_.server_states[p.src] == ds.server_states[p.src] && DS2.server_states[p.src] == DS1.server_states[p.src]);
                }
            }
        }
    }
    assert(hb_inv(ds_, DS2)) by {
        assert forall|p: R::LRaftPacket| #[trigger] ds_.network.contains(p) && 0 <= p.dst < ds_.num_servers implies match p.msg {
            R::LRaftMessage::AppendEntries { term, prev_index, has_entry, leader_commit, .. } => !has_entry && prev_index == 0 && leader_commit > 0 ==> {
                &&& ds_.server_states[p.dst].current_term >= term
                &&& ds_.server_states[p.dst].current_term == term ==> ds_.server_states[p.dst].role is Follower
                        && leader_commit <= claim(DS2.server_states[p.dst])
            },
            _ => true,
        } by {
            assert(ds.network.contains(p));
            if p.msg is AppendEntries && !p.msg->AppendEntries_has_entry && p.msg->AppendEntries_prev_index == 0 && p.msg->AppendEntries_leader_commit > 0 {
                if p.dst == i {
                    lemma_restart_bound(s, s_, S1, S_, p.msg->AppendEntries_term, p.msg->AppendEntries_leader_commit);
                } else {
                    assert(ds_.server_states[p.dst] == ds.server_states[p.dst] && DS2.server_states[p.dst] == DS1.server_states[p.dst]);
                }
            }
        }
    }
    assert(resp_term_inv(ds_)) by {
        assert forall|p: R::LRaftPacket| #[trigger] ds_.network.contains(p) && 0 <= p.src < ds_.num_servers implies match p.msg {
            R::LRaftMessage::AppendResponse { term, .. } => term <= ds_.server_states[p.src].current_term,
            _ => true,
        } by {
            assert(ds.network.contains(p));
            if p.src != i { assert(ds_.server_states[p.src] == ds.server_states[p.src]); }
        }
    }
    assert(clean(ds_)) by {
        assert forall|p: R::LRaftPacket| #[trigger] ds_.network.contains(p) && (p.msg is AppendEntries || p.msg is AppendResponse || p.msg is Snapshot)
            implies p.src != p.dst by { assert(ds.network.contains(p)); }
    }
}

/// A restart step, unpacked.
pub proof fn lemma_restart_facts(p: PlusState, p_: PlusState, i: int, pre: int, nc: int, na: int)
    requires restart_ok(p, p_, i, pre, nc, na),
    ensures
        RS::WellFormedRaftDistributed(p.ds), 0 <= i < p.ds.num_servers, p.durable.len() == p.ds.num_servers,
        p.durable[i] <= pre <= p.ds.server_states[i].log.len(),
        p.ds.server_states[i].role is Follower ==> pre == p.ds.server_states[i].log.len() && nc == p.ds.server_states[i].commit_index,
        LRestartRS(p.ds.server_states[i], p_.ds.server_states[i], p.ds.server_constants[i], pre, nc, na, Seq::<R::LRaftMessage>::empty()),
        p_.durable == p.durable.update(i, pre),
{
}

/// A restart step of Raft⁺.
pub proof fn lemma_restart_step_plus(p: PlusState, p_: PlusState, i: int, pre: int, nc: int, na: int, DS: OS::RaftDistributedState) -> (B: Seq<OS::RaftDistributedState>)
    requires sim_plus(p, DS), OI::RaftSafetyInvariant(DS), clean(p.ds), restart_ok(p, p_, i, pre, nc, na),
    ensures lifts_plus(p_, DS, B),
{
    hide(sim);
    hide(clean);
    hide(OI::RaftSafetyInvariant);
    hide(OS::RaftDistributedNext);
    hide(restart_ok);
    let (ds, ds_) = (p.ds, p_.ds);
    let (s, s_, c) = (ds.server_states[i], ds_.server_states[i], ds.server_constants[i]);
    lemma_restart_facts(p, p_, i, pre, nc, na);
    lemma_restart_frame(p, p_, i, pre, nc, na);
    lemma_wf_lift(ds, DS);
    lemma_or_facts(ds, DS, i);
    assert(DS.server_states[i].durable_len == p.durable[i]);
    lemma_sim_node(ds, DS, i);
    // the flush to the cut
    let r1 = lemma_flush_upto(ds, DS, i, pre);
    let DS1 = r1.0;
    let S1 = DS1.server_states[i];
    let C = DS1.server_constants[i];
    assert(S1 == flushed(DS.server_states[i], pre));
    lemma_sim_node(ds, DS1, i);
    assert(C == lift_c(c));
    // the restart
    let S_ = lift_state(s_, aux_restart(S1, s, pre));
    let empty = Seq::<O::LRaftMessage>::empty();
    lemma_restart_or(S1, s, s_, c, pre, nc, na);
    assert(OA::LRestart(S1, S_, C, false, nc, na, empty));
    assert(OS::RaftActionProducesT(DS1, i, S1, S_, C, empty, None, None));
    lemma_or_step(DS1, i, S_, empty, None, None, DS1.network);
    let DS2 = step_ds(DS1, i, S_, empty, DS1.network);
    lemma_wf_update(DS1, DS2);
    // the relation
    assert(LRestartRS(s, s_, c, pre, nc, na, Seq::<R::LRaftMessage>::empty()));
    assert(lifted(S_, s_));
    assert(node_inv(s_, S_));
    assert(s.role is Follower ==> claim(S_) == claim(S1)) by {
        if s.role is Follower {
            assert(nc == s.commit_index);
            assert(S_.commit_index == S1.commit_index && S_.accepted == S1.accepted);
        }
    }
    assert(DS2.server_states == DS1.server_states.update(i, DS2.server_states[i]));
    lemma_sim_restart(ds, ds_, DS1, DS2, i);
    assert forall|j: int| #![trigger DS2.server_states[j]] 0 <= j < p_.ds.num_servers implies DS2.server_states[j].durable_len == p_.durable[j] by {
        if j != i {
            assert(DS2.server_states[j] == DS1.server_states[j]);
            assert(DS1.server_states[j] == DS.server_states[j]);
        }
    }
    let A2 = seq![DS1, DS2];
    assert(or_run(A2)) by {
        assert forall|k: int| #![trigger A2[k]] 0 <= k < A2.len() - 1 implies OS::RaftDistributedNext(A2[k], A2[k + 1]) by { assert(k == 0); }
    }
    lemma_run_concat(r1.1, A2);
    r1.1 + A2.skip(1)
}

// ---------------------------------------------------------------
// The theorem
// ---------------------------------------------------------------

/// One step of a clean Raft⁺ run lifts.
pub proof fn lemma_plus_step_lift(p: PlusState, p_: PlusState, step: PlusStep, DS: OS::RaftDistributedState) -> (B: Seq<OS::RaftDistributedState>)
    requires
        sim_plus(p, DS), OI::RaftSafetyInvariant(DS), clean(p.ds), plus_step_ok(p, p_, step),
        step matches PlusStep::Act { st, .. } ==> st.target != Some(st.server_id),
    ensures lifts_plus(p_, DS, B),
{
    match step {
        PlusStep::Act { st, pre, post } => lemma_act_step_plus(p, p_, st, pre, post, DS),
        PlusStep::Flush { i, len } => lemma_flush_step_plus(p, p_, i, len, DS),
        PlusStep::Restart { i, pre, new_commit, new_applied } => lemma_restart_step_plus(p, p_, i, pre, new_commit, new_applied, DS),
    }
}

/// The initial state lifts.
pub proof fn lemma_plus_init_lift(p: PlusState) -> (B: OS::RaftBehavior)
    requires plus_init(p),
    ensures OS::IsValidRaftBehavior(B), sim_plus(p, B.last()), clean(p.ds), B.len() == 1,
{
    let ds = p.ds;
    assert(clean(ds)) by {
        assert forall|q: R::LRaftPacket| #[trigger] ds.network.contains(q) && (q.msg is AppendEntries || q.msg is AppendResponse || q.msg is Snapshot)
            implies q.src != q.dst by {
            assert(ds.network == Set::<R::LRaftPacket>::empty());
        }
    }
    lemma_init_lift(ds);
    let DS = lift_init(ds);
    assert forall|i: int| #![trigger DS.server_states[i]] 0 <= i < ds.num_servers implies DS.server_states[i].durable_len == p.durable[i] by {
        assert(DS.server_states[i] == lift_state(ds.server_states[i], aux_zero()));
    }
    let B = seq![DS];
    assert(B.last() == DS);
    B
}

/// Every prefix of a clean Raft⁺ run lifts to a valid RaftOR behavior ending in relation with its last state.
pub proof fn theorem_subsumption_plus(b: Seq<PlusState>, steps: Seq<PlusStep>, k: int) -> (B: OS::RaftBehavior)
    requires plus_run(b, steps), plus_clean(steps), 0 <= k < b.len(),
    ensures OS::IsValidRaftBehavior(B), sim_plus(b[k], B.last()), clean(b[k].ds),
    decreases k,
{
    if k == 0 {
        lemma_plus_init_lift(b[0])
    } else {
        let B0 = theorem_subsumption_plus(b, steps, k - 1);
        OInd::lemma_invariant_holds_throughout_behavior(B0, B0.len() - 1);
        assert(plus_step_ok(b[k - 1], b[k], steps[k - 1]));
        let B1 = lemma_plus_step_lift(b[k - 1], b[k], steps[k - 1], B0.last());
        lemma_append_run(B0, B1);
        B0 + B1.skip(1)
    }
}

/// RaftOR's safety invariant holds at the lift of every state of a clean Raft⁺ run.
pub proof fn theorem_subsumption_plus_safety(b: Seq<PlusState>, steps: Seq<PlusStep>, k: int) -> (DS: OS::RaftDistributedState)
    requires plus_run(b, steps), plus_clean(steps), 0 <= k < b.len(),
    ensures sim_plus(b[k], DS), OI::RaftSafetyInvariant(DS),
{
    let B = theorem_subsumption_plus(b, steps, k);
    OInd::lemma_invariant_holds_throughout_behavior(B, B.len() - 1);
    B.last()
}

} // verus!

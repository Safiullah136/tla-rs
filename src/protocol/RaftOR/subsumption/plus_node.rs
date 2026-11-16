//! [B45, M3] One raft-rs step of a Raft⁺ run, lifted by its kind.
//!
//! `node::lemma_lift_action` finds the action of a raft-rs step itself, from `RaftActionProducesT`. A Raft⁺ step names
//! its kind (`plus::PlusStep::Act`), and the durable length after it follows that kind's rule (`plus::durable_after`),
//! so the lift must take that kind's RaftOR action and no other: two actions can explain one step (an entry-less
//! append at 0 is a heartbeat and an accept), and their durable lengths differ. The dispatchers here match on the kind
//! and call the action's case lemma (`node`), which states the lifted durable length.
//!
//! Two kinds lift differently from `node`:
//! - a campaign: Raft⁺'s guard asks for a durable log, so no flush is needed before `LTimeout`;
//! - a commit: Raft⁺'s guard counts the leader only up to its durable length, which is RaftOR's `replicator_set`, so
//!   `LAdvanceCommitIndex` goes through with no flush (`case_advance_commit_plus`; `node` flushed the whole log).
//!
//! The node facts the case lemmas read (`case_pre`) and the sender facts come from RaftOR's invariant at the lifted
//! state (`lemma_case_pre_or`, `lemma_sender_integrity_lift`), not from raft-rs's, which a run with crashes does not
//! have (R4).
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::raft as RA;
use crate::protocol::Raft::refinement_proof::state_machine as RS;
use crate::protocol::Raft::refinement_proof::step_kinds as SK;
use crate::protocol::Raft::refinement_proof::message_invariants as RMI;
use crate::protocol::RaftOR::types as O;
use crate::protocol::RaftOR::raft as OA;
use crate::protocol::RaftOR::refinement_proof::state_machine as OS;
use crate::protocol::RaftOR::refinement_proof::invariants as OI;
use crate::protocol::RaftOR::refinement_proof::message_invariants as OMI;
use crate::protocol::RaftOR::refinement_proof::log_invariants as OLI;
use crate::protocol::RaftOR::refinement_proof::membership_invariants as OMB;
use crate::protocol::RaftOR::refinement_proof::read_invariants as ORI;
use crate::protocol::RaftOR::subsumption::map::*;
use crate::protocol::RaftOR::subsumption::sim::*;
use crate::protocol::RaftOR::subsumption::reads::ctxs_distinct;
use crate::protocol::RaftOR::subsumption::node::*;
use crate::protocol::RaftOR::subsumption::plus::*;

verus! {

// ---------------------------------------------------------------
// Node facts from RaftOR's invariant (R4)
// ---------------------------------------------------------------

/// What the case lemmas read of node `i`, from RaftOR's invariant at a state in relation.
pub proof fn lemma_case_pre_or(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int)
    requires sim(ds, DS), OI::RaftSafetyInvariant(DS), RS::WellFormedRaftDistributed(ds), 0 <= i < ds.num_servers,
    ensures case_pre(i, ds.server_states[i], ds.server_constants[i], DS.server_states[i], DS.server_constants[i]),
{
    let (s, S) = (ds.server_states[i], DS.server_states[i]);
    assert(lifted(S, s) && node_inv(s, S));
    lemma_lifted_fields(S, s);
    assert(ds.server_constants[i].my_id == i);
    assert(OI::CommitIndexBounded(DS));
    assert(S.commit_index <= S.log.len());
    assert(OLI::LogInvariants(DS));
    assert(OMB::MembershipInvariants(DS));
    assert(OMB::ConfIndexOk(DS));
    assert(DS.server_constants[0] == lift_c(ds.server_constants[0]));
    assert(OMB::conf_srv_ok(OMB::init_config_of(DS), OMB::conf_eager_of(DS), S));
    assert(!OMB::conf_eager_of(DS));
    assert(s.conf_index <= s.commit_index);
    if s.role is Leader {
        assert(ORI::ReadInvariants(DS));
        assert(ORI::ReadsWellFormed(DS));
        assert forall|j1: int, j2: int| #![trigger s.pending_reads[j1], s.pending_reads[j2]]
            0 <= j1 < s.pending_reads.len() && 0 <= j2 < s.pending_reads.len() && j1 != j2 implies s.pending_reads[j1].ctx != s.pending_reads[j2].ctx by {
            assert(S.pending_reads == lift_reads(s.pending_reads));
            assert(S.pending_reads[j1] == lift_read(s.pending_reads[j1]));
            assert(S.pending_reads[j2] == lift_read(s.pending_reads[j2]));
            assert(ORI::pending_read_ok(DS, i, S, j1));
            assert(S.pending_reads[j2].ctx != S.pending_reads[j1].ctx);
        }
        assert(ctxs_distinct(s.pending_reads));
    }
}

/// raft-rs's sender facts from RaftOR's, through the lifted network.
pub proof fn lemma_sender_integrity_lift(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState)
    requires sim(ds, DS), OMI::SenderIntegrity(DS),
    ensures RMI::SenderIntegrity(ds),
{
    assert forall|p: R::LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) implies {
        &&& 0 <= p.src < ds.num_servers
        &&& 0 <= p.dst < ds.num_servers
        &&& match p.msg {
            R::LRaftMessage::RequestVote { candidate, .. } => p.src == candidate,
            R::LRaftMessage::VoteResponse { voter, .. } => p.src == voter,
            R::LRaftMessage::AppendEntries { leader, .. } => p.src == leader,
            R::LRaftMessage::AppendResponse { follower, .. } => p.src == follower,
            R::LRaftMessage::CommitInfo { .. } => true,
            R::LRaftMessage::ReadIndexResp { .. } => true,
            R::LRaftMessage::Snapshot { .. } => true,
        }
    } by {
        lemma_lift_net_contains(ds.network, p);
        assert(DS.network.contains(lift_pkt(p)));
    }
}

/// A step down on a message's term is RaftOR's action on that message.
pub proof fn lemma_rma_step_down(S: O::LState, S_: O::LState, C: O::LConstants, m: R::LRaftMessage, msgs: Seq<O::LRaftMessage>)
    requires OA::LStepDown(S, S_, C, SK::msg_term_of(m), msgs),
    ensures OS::RaftMessageAction(S, S_, C, lift_msg(m), msgs),
{
}

// ---------------------------------------------------------------
// The commit, without a flush
// ---------------------------------------------------------------

/// [S8] A commit the leader counts itself in only up to its durable length: RaftOR's `replicator_set`.
pub proof fn case_advance_commit_plus(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, nci: int) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), RA::LAdvanceCommitIndex(s, s_, c, nci, sp),
        RA::quorum_ok(replicator_set_plus(s, c, nci, S.durable_len), s.config, s.outgoing),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),
        S_.durable_len == S.durable_len,
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
    let S_ = lift_state(s_, aux_of(S));
    assert(S.log[nci - 1] == lift_entry(s.log[nci - 1]));
    assert(OA::replicator_set(S, C, nci) =~= replicator_set_plus(s, c, nci, S.durable_len));
    assert(OA::LAdvanceCommitIndex(S, S_, C, nci, lift_msgs(sp)));
    assert(OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, None));
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

// ---------------------------------------------------------------
// The dispatchers
// ---------------------------------------------------------------

/// A spontaneous kind: its RaftOR action, with the durable length its rule gives.
pub proof fn lemma_lift_kind_spont(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, k: SK::StepKind, tg: Option<int>) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C),
        SK::kind_pkt(k) is None,
        SK::kind_holds(k, ds, i, s, s_, c, sp),
        tg == SK::kind_target(k),
        RS::RaftActionProducesT(ds, i, s, s_, c, sp, None, tg),
        tg != Some(i),
        plus_guard(k, s, c, S.durable_len),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, tg),
        node_step_ok(i, ds, s, s_, S, S_, sp, tg),
        forall|j: int| 0 <= j < sp.len() ==> !(#[trigger] sp[j] is AppendResponse),
        S_.durable_len == durable_after(k, s, s_, S.durable_len),
{
    lemma_lifted_fields(S, s);
    match k {
        SK::StepKind::Timeout => {
            let r = case_timeout(ds, DS, i, s, c, S, C, s_, sp);
            assert(r.0 == S);
            r.1
        },
        SK::StepKind::ClientRequest { value } => case_client_request(ds, DS, i, s, c, S, C, s_, sp, value),
        SK::StepKind::SendAppend { follower, .. } => {
            assert(sp[0] is AppendEntries);
            assert(!(exists|f2: int, si: int| RA::LSendSnapshot(s, s_, c, f2, si, sp) && tg == Some(f2))) by {
                if exists|f2: int, si: int| RA::LSendSnapshot(s, s_, c, f2, si, sp) && tg == Some(f2) {
                    let (f2, si) = choose|f2: int, si: int| RA::LSendSnapshot(s, s_, c, f2, si, sp) && tg == Some(f2);
                    assert(sp[0] is Snapshot);
                }
            }
            let (f2, et, ev, ec, pli, plt, he, lc, rc) = choose|f2: int, et: int, ev: int, ec: R::LConfChange, pli: int, plt: int, he: bool, lc: int, rc: int|
                RA::LSendAppendEntries(s, s_, c, f2, et, ev, ec, pli, plt, he, lc, rc, sp) && tg == Some(f2);
            case_send_append_entries(ds, DS, i, s, c, S, C, s_, sp, f2, et, ev, ec, pli, plt, he, lc, rc)
        },
        SK::StepKind::AdvanceCommit { nci } => case_advance_commit_plus(ds, DS, i, s, c, S, C, s_, sp, nci),
        SK::StepKind::BecomeLeader => case_become_leader(ds, DS, i, s, c, S, C, s_, sp),
        SK::StepKind::StepAside => case_step_aside(ds, DS, i, s, c, S, C, s_, sp),
        SK::StepKind::ShareCommit { commit, commit_term } => {
            case_share_commit(ds, DS, i, s, c, S, C, s_, sp, commit, commit_term);
            S
        },
        SK::StepKind::ReadRequest { ctx, tag, has_origin, origin } => case_read_request(ds, DS, i, s, c, S, C, s_, sp, ctx, tag, has_origin, origin),
        SK::StepKind::ReadAnswer { ctx } => case_read_answer(ds, DS, i, s, c, S, C, s_, sp, ctx),
        SK::StepKind::LoadConfig => case_load_config(ds, DS, i, s, c, S, C, s_, sp),
        SK::StepKind::ProposeConfChange { change } => case_propose(ds, DS, i, s, c, S, C, s_, sp, change),
        SK::StepKind::ApplyConfChange { conf_index } => case_apply(ds, DS, i, s, c, S, C, s_, sp, conf_index),
        SK::StepKind::SendSnapshot { follower, snap_index } => case_send_snapshot(ds, DS, i, s, c, S, C, s_, sp, follower, snap_index),
        _ => {
            assert(false);
            S
        },
    }
}

/// A message kind: RaftOR's action on the lifted message, with the durable length its rule gives.
pub proof fn lemma_lift_kind_msg(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, k: SK::StepKind) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C),
        SK::kind_pkt(k) is Some,
        SK::kind_holds(k, ds, i, s, s_, c, sp),
        pkt_facts(ds, i, s, S, SK::kind_pkt(k).unwrap()),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(SK::kind_pkt(k).unwrap().msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        !(SK::kind_pkt(k).unwrap().msg is AppendEntries || SK::kind_pkt(k).unwrap().msg is Snapshot) ==> sends_plain(sp),
        S_.durable_len == durable_after(k, s, s_, S.durable_len),
{
    lemma_lifted_fields(S, s);
    match k {
        SK::StepKind::StepDown { pkt, new_term } => {
            let S_ = case_step_down(ds, DS, i, s, c, S, C, s_, sp, new_term);
            lemma_rma_step_down(S, S_, C, pkt.msg, lift_msgs(sp));
            S_
        },
        SK::StepKind::GrantVote { pkt, .. } => case_grant_vote(ds, DS, i, s, c, S, C, s_, sp, pkt),
        SK::StepKind::RejectVote { pkt, .. } => case_reject_vote(ds, DS, i, s, c, S, C, s_, sp, pkt),
        SK::StepKind::ReceiveVoteGranted { pkt, .. } => case_vote_granted(ds, DS, i, s, c, S, C, s_, sp, pkt),
        SK::StepKind::LearnCommit { pkt, term, commit, commit_term } => {
            assert(pkt.msg is CommitInfo ==> pkt.msg == (R::LRaftMessage::CommitInfo { term, commit, commit_term }));
            case_learn_commit(ds, DS, i, s, c, S, C, s_, sp, pkt, term, commit, commit_term)
        },
        SK::StepKind::FollowerHeartbeat { pkt, .. } => case_heartbeat(ds, DS, i, s, c, S, C, s_, sp, pkt),
        SK::StepKind::FollowerAppend { pkt, .. } => case_follower_append(ds, DS, i, s, c, S, C, s_, sp, pkt),
        SK::StepKind::RejectAppend { pkt, .. } => case_reject_append(ds, DS, i, s, c, S, C, s_, sp, pkt),
        SK::StepKind::StaleAppend { pkt, .. } => case_stale_append(ds, DS, i, s, c, S, C, s_, sp, pkt),
        SK::StepKind::HandleAppendResponse { pkt, match_index, follower, .. } =>
            case_append_resp(ds, DS, i, s, c, S, C, s_, sp, pkt, follower as u64, match_index as u64),
        SK::StepKind::HandleAppendReject { pkt, follower, new_next, .. } =>
            case_append_reject_resp(ds, DS, i, s, c, S, C, s_, sp, pkt, follower as u64, new_next as u64),
        SK::StepKind::ReadRecvAck { pkt, .. } => case_read_ack(ds, DS, i, s, c, S, C, s_, sp, pkt),
        SK::StepKind::TakeReadAnswer { pkt } => case_take_read_answer(ds, DS, i, s, c, S, C, s_, sp, pkt),
        SK::StepKind::InstallSnapshot { pkt, .. } => case_install_snapshot(ds, DS, i, s, c, S, C, s_, sp, pkt),
        _ => {
            assert(false);
            S
        },
    }
}

/// The hypotheses of the lift of node `i`'s step: the relation, a clean network, the node and sender facts.
pub open spec fn kind_pre(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int) -> bool {
    &&& sim(ds, DS)
    &&& clean(ds)
    &&& RS::WellFormedRaftDistributed(ds)
    &&& OS::WellFormedRaftDistributed(DS)
    &&& RMI::SenderIntegrity(ds)
    &&& 0 <= i < ds.num_servers
    &&& case_pre(i, ds.server_states[i], ds.server_constants[i], DS.server_states[i], DS.server_constants[i])
}

/// A raft-rs step of node `st.server_id`, annotated with its kind, lifts to that kind's RaftOR action from the lifted
/// state, with the durable length the kind's rule gives.
pub proof fn lemma_lift_kind(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState, DS: OS::RaftDistributedState, st: SK::Step) -> (S_: O::LState)
    requires
        kind_pre(ds, DS, st.server_id),
        SK::step_ok(ds, ds_, st),
        RS::RaftActionProducesT(ds, st.server_id, ds.server_states[st.server_id], ds_.server_states[st.server_id],
            ds.server_constants[st.server_id], st.sent, st.received_from, st.target),
        plus_guard(st.kind, ds.server_states[st.server_id], ds.server_constants[st.server_id], DS.server_states[st.server_id].durable_len),
        st.target != Some(st.server_id),   // [T1]
    ensures ({
        let i = st.server_id;
        let (s, s_, S) = (ds.server_states[i], ds_.server_states[i], DS.server_states[i]);
        &&& OS::RaftActionProducesT(DS, i, S, S_, DS.server_constants[i], lift_msgs(st.sent), st.received_from, st.target)
        &&& node_step_ok(i, ds, s, s_, S, S_, st.sent, st.target)
        &&& (st.received_from matches Some(src) ==> exists|pkt: R::LRaftPacket| #[trigger] ds.network.contains(pkt) && pkt.dst == i && pkt.src == src
                && (!(pkt.msg is AppendEntries || pkt.msg is Snapshot) ==> sends_plain(st.sent)))
        &&& (st.received_from is None ==> forall|j: int| 0 <= j < st.sent.len() ==> !(#[trigger] st.sent[j] is AppendResponse))
        &&& S_.durable_len == durable_after(st.kind, s, s_, S.durable_len)
    }),
{
    let i = st.server_id;
    let (s, s_, c) = (ds.server_states[i], ds_.server_states[i], ds.server_constants[i]);
    let (S, C) = (DS.server_states[i], DS.server_constants[i]);
    let sp = st.sent;
    assert(SK::kind_holds(st.kind, ds, i, s, s_, c, sp));
    if SK::kind_pkt(st.kind) is None {
        assert(st.received_from is None);
        assert(st.target == SK::kind_target(st.kind));
        lemma_lift_kind_spont(ds, DS, i, s, c, S, C, s_, sp, st.kind, st.target)
    } else {
        let pkt = SK::kind_pkt(st.kind).unwrap();
        assert(st.received_from == Some(pkt.src));
        assert(st.target is None);
        assert(ds.network.contains(pkt) && pkt.dst == i);
        assert(hb_inv(ds, DS));
        lemma_pkt_facts(ds, DS, i, pkt);
        let S_ = lemma_lift_kind_msg(ds, DS, i, s, c, S, C, s_, sp, st.kind);
        lemma_lift_net_contains(ds.network, pkt);
        assert(OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), st.received_from, st.target)) by {
            let P = lift_pkt(pkt);
            assert(DS.network.contains(P) && P.dst == i && st.received_from == Some(P.src));
            assert(OS::RaftMessageAction(S, S_, C, P.msg, lift_msgs(sp)));
        }
        S_
    }
}

} // verus!

//! [O9] One raft-rs step of a node, lifted: the case analysis over `RaftActionProducesT`'s disjuncts, each handed to
//! its action lemma; what the step tells about the node (`node_step_ok`) for the invariants' preservation.
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::raft as RA;
use crate::protocol::Raft::read_index as RR;
use crate::protocol::Raft::membership as RM;
use crate::protocol::Raft::refinement_proof::state_machine as RS;
use crate::protocol::Raft::refinement_proof::invariants as RI;
use crate::protocol::Raft::refinement_proof::read_invariants as RRI;
use crate::protocol::RaftOR::types as O;
use crate::protocol::RaftOR::raft as OA;
use crate::protocol::RaftOR::read_index as OR;
use crate::protocol::RaftOR::membership as OM;
use crate::protocol::RaftOR::refinement_proof::state_machine as OS;
use crate::protocol::RaftOR::subsumption::map::*;
use crate::protocol::RaftOR::subsumption::lifts::*;
use crate::protocol::RaftOR::subsumption::actions::*;
use crate::protocol::RaftOR::subsumption::follower::*;
use crate::protocol::RaftOR::subsumption::reads::*;
use crate::protocol::RaftOR::subsumption::members::*;
use crate::protocol::RaftOR::subsumption::sim::*;

verus! {

/// What one step of node `i` from `s` to `s_` (sending `sp`, to `tg`) tells about the lift `S_` of `s_`.
pub open spec fn node_step_ok(i: int, ds: RS::RaftDistributedState, s: R::LState, s_: R::LState, S: O::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, tg: Option<int>) -> bool {
    &&& lifted(S_, s_)
    &&& node_inv(s_, S_)
    &&& s_.current_term >= s.current_term
    // a follower at the same term stays one, and its claim does not drop
    &&& (s.role is Follower && s_.current_term == s.current_term) ==> (s_.role is Follower && claim(S_) >= claim(S))
    // a leader's match table: an entry is kept from a leader at the same term, or set from a reply received now
    &&& s_.role is Leader ==> forall|f: u64| #[trigger] s_.match_index.contains_key(f) ==>
            (s.role is Leader && s_.current_term == s.current_term && s.match_index.contains_key(f) && s_.match_index[f] == s.match_index[f])
            || (exists|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && p.dst == i && p.src == f as int
                && p.msg is AppendResponse && p.msg->AppendResponse_term == s_.current_term && p.msg->AppendResponse_success
                && p.msg->AppendResponse_match_index == s_.match_index[f] as int)
    // the sends: a reply at most the node's term, a success reply within the claim; a heartbeat's commit within the
    // leader's recorded match for its target
    &&& forall|k: int| 0 <= k < sp.len() ==> match #[trigger] sp[k] {
            R::LRaftMessage::AppendResponse { term, success, match_index, .. } =>
                term <= s_.current_term && (success && match_index > 0 ==> term == s_.current_term && s_.role is Follower && match_index <= claim(S_)),
            R::LRaftMessage::AppendEntries { term, prev_index, has_entry, leader_commit, .. } =>
                tg is Some && term == s.current_term && (!has_entry && prev_index == 0 && leader_commit > 0 ==>
                    (tg matches Some(f) && s.role is Leader && s_.current_term == s.current_term && 0 <= f <= u64::MAX as int
                     && s.match_index.contains_key(f as u64) && leader_commit <= s.match_index[f as u64] as int)),
            R::LRaftMessage::Snapshot { .. } => tg is Some,
            _ => true,
        }
}

/// The hypotheses of the lift at node `i`: the relation, raft-rs's invariants, a clean network.
pub open spec fn lift_pre(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int) -> bool {
    &&& sim(ds, DS)
    &&& RI::RaftSafetyInvariant(ds)
    &&& clean(ds)
    &&& 0 <= i < ds.num_servers
}

/// The facts of raft-rs's invariant the action lemmas read, at node `i`.
pub proof fn lemma_node_facts(ds: RS::RaftDistributedState, i: int)
    requires RI::RaftSafetyInvariant(ds), 0 <= i < ds.num_servers,
    ensures
        ds.server_states[i].commit_index <= ds.server_states[i].log.len(),
        ds.server_states[i].conf_index <= ds.server_states[i].commit_index,
        ds.server_states[i].role is Leader ==> ctxs_distinct(ds.server_states[i].pending_reads),
{
    let s = ds.server_states[i];
    assert(RI::CommitIndexBounded(ds));
    assert(crate::protocol::Raft::refinement_proof::membership_invariants::ConfIndexOk(ds));
    if s.role is Leader {
        assert(RRI::ReadsWellFormed(ds));
        assert forall|j1: int, j2: int| #![trigger s.pending_reads[j1], s.pending_reads[j2]]
            0 <= j1 < s.pending_reads.len() && 0 <= j2 < s.pending_reads.len() && j1 != j2 implies s.pending_reads[j1].ctx != s.pending_reads[j2].ctx by {
            assert(RRI::pending_read_ok(ds, i, s, j1));
        }
    }
}


// ---------------------------------------------------------------
// `node_step_ok` from its parts
// ---------------------------------------------------------------

/// No reply and no append among the sends.
pub open spec fn sends_plain(sp: Seq<R::LRaftMessage>) -> bool {
    forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse) && !(sp[k] is AppendEntries)
}

/// The match clause of `node_step_ok`.
pub open spec fn match_clause(i: int, ds: RS::RaftDistributedState, s: R::LState, s_: R::LState) -> bool {
    s_.role is Leader ==> forall|f: u64| #[trigger] s_.match_index.contains_key(f) ==>
        (s.role is Leader && s_.current_term == s.current_term && s.match_index.contains_key(f) && s_.match_index[f] == s.match_index[f])
        || (exists|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && p.dst == i && p.src == f as int
            && p.msg is AppendResponse && p.msg->AppendResponse_term == s_.current_term && p.msg->AppendResponse_success
            && p.msg->AppendResponse_match_index == s_.match_index[f] as int)
}

/// The match table is kept as it was, by a leader staying at its term.
pub open spec fn match_kept(s: R::LState, s_: R::LState) -> bool {
    s_.role is Leader ==> s.role is Leader && s_.current_term == s.current_term
        && forall|f: u64| #[trigger] s_.match_index.contains_key(f) ==> s.match_index.contains_key(f) && s_.match_index[f] == s.match_index[f]
}

pub open spec fn follower_clause(s: R::LState, s_: R::LState, S: O::LState, S_: O::LState) -> bool {
    (s.role is Follower && s_.current_term == s.current_term) ==> (s_.role is Follower && claim(S_) >= claim(S))
}

/// No snapshot among the sends.
pub open spec fn no_snapshot(sp: Seq<R::LRaftMessage>) -> bool {
    forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is Snapshot)
}

pub proof fn lemma_nso_plain(i: int, ds: RS::RaftDistributedState, s: R::LState, s_: R::LState, S: O::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, tg: Option<int>)
    requires
        lifted(S_, s_), node_inv(s_, S_), s_.current_term >= s.current_term, follower_clause(s, s_, S, S_), sends_plain(sp), match_clause(i, ds, s, s_),
        tg is Some || no_snapshot(sp),
    ensures node_step_ok(i, ds, s, s_, S, S_, sp, tg),
{
}

pub proof fn lemma_match_kept_clause(i: int, ds: RS::RaftDistributedState, s: R::LState, s_: R::LState)
    requires match_kept(s, s_),
    ensures match_clause(i, ds, s, s_),
{
}

/// The sends are one reply.
pub proof fn lemma_nso_reply(i: int, ds: RS::RaftDistributedState, s: R::LState, s_: R::LState, S: O::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, tg: Option<int>, term: int, success: bool, m: int)
    requires
        lifted(S_, s_), node_inv(s_, S_), s_.current_term >= s.current_term, follower_clause(s, s_, S, S_), match_clause(i, ds, s, s_),
        sp.len() == 1, sp[0] is AppendResponse, sp[0]->AppendResponse_term == term, sp[0]->AppendResponse_success == success, sp[0]->AppendResponse_match_index == m,
        term <= s_.current_term, (success && m > 0) ==> (term == s_.current_term && s_.role is Follower && m <= claim(S_)),
    ensures node_step_ok(i, ds, s, s_, S, S_, sp, tg),
{
    assert forall|k: int| 0 <= k < sp.len() implies match #[trigger] sp[k] {
            R::LRaftMessage::AppendResponse { term, success, match_index, .. } =>
                term <= s_.current_term && (success && match_index > 0 ==> term == s_.current_term && s_.role is Follower && match_index <= claim(S_)),
            R::LRaftMessage::AppendEntries { term, prev_index, has_entry, leader_commit, .. } =>
                tg is Some && term == s.current_term && (!has_entry && prev_index == 0 && leader_commit > 0 ==>
                    (tg matches Some(f) && s.role is Leader && s_.current_term == s.current_term && 0 <= f <= u64::MAX as int
                     && s.match_index.contains_key(f as u64) && leader_commit <= s.match_index[f as u64] as int)),
            R::LRaftMessage::Snapshot { .. } => tg is Some,
            _ => true,
        } by {
        assert(k == 0);
    }
}

/// The sends are one append (an entry or a heartbeat), to `tg`.
pub proof fn lemma_nso_send(i: int, ds: RS::RaftDistributedState, s: R::LState, s_: R::LState, S: O::LState, S_: O::LState, sp: Seq<R::LRaftMessage>, follower: int, lc: int, he: bool, pli: int)
    requires
        lifted(S_, s_), node_inv(s_, S_), s_.current_term == s.current_term, s.role is Leader, s_.role is Leader, follower_clause(s, s_, S, S_), match_kept(s, s_),
        sp.len() == 1, sp[0] is AppendEntries, sp[0]->AppendEntries_leader_commit == lc, sp[0]->AppendEntries_has_entry == he, sp[0]->AppendEntries_prev_index == pli,
        sp[0]->AppendEntries_term == s.current_term,
        (!he && pli == 0 && lc > 0) ==> (0 <= follower <= u64::MAX as int && s.match_index.contains_key(follower as u64) && lc <= s.match_index[follower as u64] as int),
    ensures node_step_ok(i, ds, s, s_, S, S_, sp, Some(follower)),
{
    lemma_match_kept_clause(i, ds, s, s_);
    assert forall|k: int| 0 <= k < sp.len() implies match #[trigger] sp[k] {
            R::LRaftMessage::AppendResponse { term, success, match_index, .. } =>
                term <= s_.current_term && (success && match_index > 0 ==> term == s_.current_term && s_.role is Follower && match_index <= claim(S_)),
            R::LRaftMessage::AppendEntries { term, prev_index, has_entry, leader_commit, .. } =>
                Some(follower) is Some && term == s.current_term && (!has_entry && prev_index == 0 && leader_commit > 0 ==>
                    (Some(follower) matches Some(f) && s.role is Leader && s_.current_term == s.current_term && 0 <= f <= u64::MAX as int
                     && s.match_index.contains_key(f as u64) && leader_commit <= s.match_index[f as u64] as int)),
            R::LRaftMessage::Snapshot { .. } => Some(follower) is Some,
            _ => true,
        } by {
        assert(k == 0);
    }
}

// ---------------------------------------------------------------
// The spontaneous actions, one lemma each
// ---------------------------------------------------------------

/// What a case lemma reads of the pre-state: the lift, the node invariant, and raft-rs's invariant facts at `i`.
pub open spec fn case_pre(i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants) -> bool {
    &&& lifted(S, s)
    &&& node_inv(s, S)
    &&& C == lift_c(c)
    &&& c.my_id == i
    &&& 0 <= s.commit_index <= s.log.len()
    &&& s.conf_index <= s.commit_index
    &&& s.role is Leader ==> ctxs_distinct(s.pending_reads)
}

/// What a message case reads of the packet.
pub open spec fn pkt_facts(ds: RS::RaftDistributedState, i: int, s: R::LState, S: O::LState, pkt: R::LRaftPacket) -> bool {
    &&& ds.network.contains(pkt)
    &&& pkt.dst == i
    &&& pkt.msg is AppendResponse ==> pkt.src == pkt.msg->AppendResponse_follower
    &&& (pkt.msg is AppendEntries && !pkt.msg->AppendEntries_has_entry && pkt.msg->AppendEntries_prev_index == 0 && pkt.msg->AppendEntries_leader_commit > 0)
        ==> s.current_term >= pkt.msg->AppendEntries_term
            && (s.current_term == pkt.msg->AppendEntries_term ==> s.role is Follower && pkt.msg->AppendEntries_leader_commit <= claim(S))
}

pub proof fn lemma_case_pre(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int)
    requires lift_pre(ds, DS, i),
    ensures case_pre(i, ds.server_states[i], ds.server_constants[i], DS.server_states[i], DS.server_constants[i]),
{
    lemma_node_facts(ds, i);
    assert(ds.server_constants[i].my_id == i) by { assert(RS::WellFormedRaftDistributed(ds)); }
}

pub proof fn lemma_pkt_facts(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, pkt: R::LRaftPacket)
    requires
        hb_inv(ds, DS), crate::protocol::Raft::refinement_proof::message_invariants::SenderIntegrity(ds),
        0 <= i < ds.num_servers, ds.network.contains(pkt), pkt.dst == i,
    ensures pkt_facts(ds, i, ds.server_states[i], DS.server_states[i], pkt),
{
    assert(ds.network.contains(pkt));
}

pub proof fn case_timeout(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>) -> (r: (O::LState, O::LState))
    requires case_pre(i, s, c, S, C), RA::LTimeout(s, s_, c, sp), RM::timeout_ok(s, c),
    ensures
        r.0 == flush_post(S), OA::LFlush(S, r.0, C, S.log.len() as int, Seq::<O::LRaftMessage>::empty()) || r.0 == S,
        lifted(r.0, s), node_inv(s, r.0),
        OS::RaftActionProducesT(DS, i, r.0, r.1, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, r.1, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        r.1.durable_len == S.log.len(),   // [B45] the campaign's log is durable
{
    lift_timeout(S, s, s_, c, sp);
    lift_timeout_ok(S, s, c);
    lemma_flush(S, c);
    let S1 = flush_post(S);
    let S_ = lift_state(s_, aux_timeout(S));
    assert(OM::timeout_ok(S1, C)) by {
        assert(OA::voters_of(S1) == OA::voters_of(S));
        assert forall|k: int| S1.conf_index < k <= S1.commit_index && k <= S1.log.len() implies !#[trigger] OA::conf_entry_at(S1, k) by {
            assert(!OA::conf_entry_at(S, k));
        }
    }
    assert(OA::LTimeout(S1, S_, C, s.current_term + 1, lift_msgs(sp)));
    assert(OS::RaftActionProducesT(DS, i, S1, S_, C, lift_msgs(sp), None, None));
    lemma_sends_timeout(s, s_, c, sp);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    (S1, S_)
}

pub proof fn case_client_request(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, value: int) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RA::LClientRequest(s, s_, c, value, sp),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        S_.durable_len == S.durable_len,   // [B45] the durable prefix is kept
{
    lift_client_request(S, s, s_, c, value, sp);
    let S_ = lift_state(s_, aux_client_request(S));
    assert(OA::LClientRequest(S, S_, C, value, lift_msgs(sp)));
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_send_append_entries(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, follower: int, et: int, ev: int, ec: R::LConfChange, pli: int, plt: int, he: bool, lc: int, rc: int) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RA::LSendAppendEntries(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, rc, sp), follower != i,
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, Some(follower)),
        node_step_ok(i, ds, s, s_, S, S_, sp, Some(follower)),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        S_.durable_len == S.durable_len,   // [B45] the durable prefix is kept
{
    lift_send_append_entries(S, s, s_, c, follower, et, ev, ec, pli, plt, he, lc, rc, sp);
    let S_ = lift_state(s_, aux_sent(S, pli + OA::ae_entry_count(he)));
    assert(OA::LSendAppendEntries(S, S_, C, follower, et, ev, lift_change(ec), pli, plt, he, lc, rc, lift_msgs(sp)));
    lemma_sends_send(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, rc, sp);
    assert(sp == seq![sp[0]]);
    lemma_nso_send(i, ds, s, s_, S, S_, sp, follower, lc, he, pli);
    S_
}

pub proof fn case_advance_commit(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, nci: int) -> (r: (O::LState, O::LState))
    requires case_pre(i, s, c, S, C), RA::LAdvanceCommitIndex(s, s_, c, nci, sp),
    ensures
        r.0 == flush_post(S), OA::LFlush(S, r.0, C, S.log.len() as int, Seq::<O::LRaftMessage>::empty()) || r.0 == S,
        lifted(r.0, s), node_inv(s, r.0),
        OS::RaftActionProducesT(DS, i, r.0, r.1, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, r.1, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
{
    lift_advance_commit_index(S, s, s_, c, nci, sp);
    lemma_flush(S, c);
    let S1 = flush_post(S);
    let S_ = lift_state(s_, aux_flushed(S));
    assert(OA::LAdvanceCommitIndex(S1, S_, C, nci, lift_msgs(sp)));
    assert(OS::RaftActionProducesT(DS, i, S1, S_, C, lift_msgs(sp), None, None));
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    (S1, S_)
}

pub proof fn case_become_leader(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RA::LBecomeLeader(s, s_, c, sp),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        S_.durable_len == S.durable_len,   // [B45] the durable prefix is kept
{
    lift_become_leader(S, s, s_, c, sp);
    let S_ = lift_state(s_, aux_become_leader(S));
    assert(OA::LBecomeLeader(S, S_, C, lift_msgs(sp)));
    assert(match_clause(i, ds, s, s_)) by {
        assert forall|f: u64| #[trigger] s_.match_index.contains_key(f) implies false by { assert(s_.match_index == Map::<u64, u64>::empty()); }
    }
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_step_aside(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RA::LStepAside(s, s_, c, sp),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        S_.durable_len == S.durable_len,   // [B45] the durable prefix is kept
{
    lift_step_aside(S, s, s_, c, sp);
    let S_ = lift_state(s_, aux_step_aside_of(S, s));
    assert(OA::LStepAside(S, S_, C, lift_msgs(sp)));
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_share_commit(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, cm: int, ct: int)
    requires case_pre(i, s, c, S, C), RA::LShareCommit(s, s_, c, cm, ct, sp),
    ensures
        OS::RaftActionProducesT(DS, i, S, S, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, S, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
{
    lift_share_commit(S, s, s_, c, cm, ct, sp);
    assert(OA::LShareCommit(S, S, C, cm, ct, lift_msgs(sp)));
    lemma_sends_share(s, s_, c, cm, ct, sp);
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S, sp, None);
}

pub proof fn case_read_request(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, ctx: int, tag: int, ho: bool, o: int) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RR::LReadRequest(s, s_, c, ctx, tag, ho, o, sp),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        S_.durable_len == S.durable_len,   // [B45] the durable prefix is kept
{
    lift_read_request(S, s, s_, c, ctx, tag, ho, o, sp);
    let S_ = lift_state(s_, aux_of(S));
    assert(OR::LReadRequest(S, S_, C, ctx, tag, s.commit_index, ho, o, lift_msgs(sp)));
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_read_answer(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, ctx: int) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RR::LReadAnswer(s, s_, c, ctx, sp),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        S_.durable_len == S.durable_len,   // [B45] the durable prefix is kept
{
    lift_read_answer(S, s, s_, c, ctx, sp);
    let S_ = lift_state(s_, aux_of(S));
    assert(OR::LReadAnswer(S, S_, C, ctx, lift_msgs(sp)));
    lemma_sends_answer(s, s_, c, ctx, sp);
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_load_config(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RA::LLoadConfig(s, s_, c, sp),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        S_.durable_len == S.durable_len,   // [B45] the durable prefix is kept
{
    lift_load_config(S, s, s_, c, sp);
    let S_ = lift_state(s_, aux_of(S));
    assert(OA::LLoadConfig(S, S_, C, lift_msgs(sp)));
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_propose(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, ch: R::LConfChange) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RM::LProposeConfChange(s, s_, c, ch, sp),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        S_.durable_len == S.durable_len,   // [B45] the durable prefix is kept
{
    lift_propose_conf_change(S, s, s_, c, ch, sp);
    let S_ = lift_state(s_, aux_propose(S));
    assert(OM::LProposeConfChange(S, S_, C, lift_change(ch), lift_msgs(sp)));
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_apply(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, j: int) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RM::LApplyConfChange(s, s_, c, j, sp),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, None),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        S_.durable_len == S.durable_len,   // [B45] the durable prefix is kept
{
    lift_apply_conf_change(S, s, s_, c, j, sp);
    let S_ = lift_state(s_, aux_of(S));
    assert(OM::LApplyConfChange(S, S_, C, j, lift_msgs(sp)));
    lemma_match_shrunk_keeps(s, s_);
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_send_snapshot(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, follower: int, si: int) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RA::LSendSnapshot(s, s_, c, follower, si, sp),
    ensures
        OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), None, Some(follower)),
        node_step_ok(i, ds, s, s_, S, S_, sp, Some(follower)),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
        S_.durable_len == S.durable_len,   // [B45] the durable prefix is kept
{
    lift_send_snapshot(S, s, s_, c, follower, si, sp);
    let S_ = lift_state(s_, aux_sent(S, si));
    assert(OA::LSendSnapshot(S, S_, C, follower, si, lift_msgs(sp)));
    lemma_sends_snapshot(s, s_, c, follower, si, sp);
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, Some(follower));
    S_
}

/// A spontaneous raft-rs step of node `i` lifts (no packet received).
pub proof fn lemma_lift_spontaneous(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, tg: Option<int>) -> (r: (O::LState, O::LState))
    requires
        case_pre(i, s, c, S, C),
        RS::RaftActionProducesT(ds, i, s, s_, c, sp, None, tg),
        tg matches Some(f) ==> f != i,   // [T1] the step addresses no message to its sender
    ensures
        r.0 == S || (r.0 == flush_post(S) && OA::LFlush(S, r.0, C, S.log.len() as int, Seq::<O::LRaftMessage>::empty())),
        lifted(r.0, s), node_inv(s, r.0),
        OS::RaftActionProducesT(DS, i, r.0, r.1, C, lift_msgs(sp), None, tg),
        node_step_ok(i, ds, s, s_, S, r.1, sp, tg),
        forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),   // a spontaneous step sends no reply
{
    if tg is None && RA::LTimeout(s, s_, c, sp) && RM::timeout_ok(s, c) {
        case_timeout(ds, DS, i, s, c, S, C, s_, sp)
    } else if tg is None && exists|value: int| RA::LClientRequest(s, s_, c, value, sp) {
        let value = choose|value: int| RA::LClientRequest(s, s_, c, value, sp);
        (S, case_client_request(ds, DS, i, s, c, S, C, s_, sp, value))
    } else if exists|follower: int, et: int, ev: int, ec: R::LConfChange, pli: int, plt: int, he: bool, lc: int, rc: int|
            RA::LSendAppendEntries(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, rc, sp) && tg == Some(follower) {
        let (follower, et, ev, ec, pli, plt, he, lc, rc) = choose|follower: int, et: int, ev: int, ec: R::LConfChange, pli: int, plt: int, he: bool, lc: int, rc: int|
            RA::LSendAppendEntries(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, rc, sp) && tg == Some(follower);
        (S, case_send_append_entries(ds, DS, i, s, c, S, C, s_, sp, follower, et, ev, ec, pli, plt, he, lc, rc))
    } else if tg is None && exists|nci: int| RA::LAdvanceCommitIndex(s, s_, c, nci, sp) {
        let nci = choose|nci: int| RA::LAdvanceCommitIndex(s, s_, c, nci, sp);
        case_advance_commit(ds, DS, i, s, c, S, C, s_, sp, nci)
    } else if tg is None && RA::LBecomeLeader(s, s_, c, sp) {
        (S, case_become_leader(ds, DS, i, s, c, S, C, s_, sp))
    } else if tg is None && RA::LStepAside(s, s_, c, sp) {
        (S, case_step_aside(ds, DS, i, s, c, S, C, s_, sp))
    } else if tg is None && exists|cm: int, ct: int| RA::LShareCommit(s, s_, c, cm, ct, sp) {
        let (cm, ct) = choose|cm: int, ct: int| RA::LShareCommit(s, s_, c, cm, ct, sp);
        case_share_commit(ds, DS, i, s, c, S, C, s_, sp, cm, ct);
        (S, S)
    } else if tg is None && exists|ctx: int, rt: int, ho: bool, o: int| RR::LReadRequest(s, s_, c, ctx, rt, ho, o, sp) {
        let (ctx, rt, ho, o) = choose|ctx: int, rt: int, ho: bool, o: int| RR::LReadRequest(s, s_, c, ctx, rt, ho, o, sp);
        (S, case_read_request(ds, DS, i, s, c, S, C, s_, sp, ctx, rt, ho, o))
    } else if tg is None && exists|ctx: int| RR::LReadAnswer(s, s_, c, ctx, sp) {
        let ctx = choose|ctx: int| RR::LReadAnswer(s, s_, c, ctx, sp);
        (S, case_read_answer(ds, DS, i, s, c, S, C, s_, sp, ctx))
    } else if tg is None && RA::LLoadConfig(s, s_, c, sp) {
        (S, case_load_config(ds, DS, i, s, c, S, C, s_, sp))
    } else if tg is None && exists|ch: R::LConfChange| RM::LProposeConfChange(s, s_, c, ch, sp) {
        let ch = choose|ch: R::LConfChange| RM::LProposeConfChange(s, s_, c, ch, sp);
        (S, case_propose(ds, DS, i, s, c, S, C, s_, sp, ch))
    } else if tg is None && exists|j: int| RM::LApplyConfChange(s, s_, c, j, sp) {
        let j = choose|j: int| RM::LApplyConfChange(s, s_, c, j, sp);
        (S, case_apply(ds, DS, i, s, c, S, C, s_, sp, j))
    } else {
        let (follower, si) = choose|follower: int, si: int| RA::LSendSnapshot(s, s_, c, follower, si, sp) && tg == Some(follower);
        (S, case_send_snapshot(ds, DS, i, s, c, S, C, s_, sp, follower, si))
    }
}

/// A raft-rs step of node `i` lifts: from `S` (or `S` flushed), a RaftOR action to `S_` with the lifted messages,
/// the same receive and target; `S_` as `node_step_ok` says.
pub proof fn lemma_lift_action(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s_: R::LState, sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>) -> (r: (O::LState, O::LState))
    requires
        lift_pre(ds, DS, i),
        RS::RaftActionProducesT(ds, i, ds.server_states[i], s_, ds.server_constants[i], sp, rf, tg),
        tg matches Some(f) ==> f != i,   // [T1] the step addresses no message to its sender
    ensures
        r.0 == DS.server_states[i] || (r.0 == flush_post(DS.server_states[i]) && OA::LFlush(DS.server_states[i], r.0, DS.server_constants[i], DS.server_states[i].log.len() as int, Seq::<O::LRaftMessage>::empty())),
        lifted(r.0, ds.server_states[i]), node_inv(ds.server_states[i], r.0),
        OS::RaftActionProducesT(DS, i, r.0, r.1, DS.server_constants[i], lift_msgs(sp), rf, tg),
        node_step_ok(i, ds, ds.server_states[i], s_, DS.server_states[i], r.1, sp, tg),
        rf matches Some(src) ==> exists|pkt: R::LRaftPacket| #[trigger] ds.network.contains(pkt) && pkt.dst == i && pkt.src == src
            && (!(pkt.msg is AppendEntries || pkt.msg is Snapshot) ==> sends_plain(sp)),
        rf is None ==> forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse),
{
    let (s, c, S, C) = (ds.server_states[i], ds.server_constants[i], DS.server_states[i], DS.server_constants[i]);
    lemma_case_pre(ds, DS, i);
    if rf is None {
        lemma_lift_spontaneous(ds, DS, i, s, c, S, C, s_, sp, tg)
    } else {
        let pkt = choose|pkt: R::LRaftPacket| #![trigger ds.network.contains(pkt)] {
            &&& rf == Some(pkt.src)
            &&& ds.network.contains(pkt)
            &&& pkt.dst == i
            &&& RS::RaftMessageAction(s, s_, c, pkt.msg, sp)
        };
        assert(hb_inv(ds, DS));
        assert(crate::protocol::Raft::refinement_proof::message_invariants::SenderIntegrity(ds));
        lemma_pkt_facts(ds, DS, i, pkt);
        let S_ = lemma_lift_message(ds, DS, i, s, c, S, C, s_, sp, pkt);
        lemma_lift_net_contains(ds.network, pkt);
        assert(OS::RaftActionProducesT(DS, i, S, S_, C, lift_msgs(sp), rf, tg)) by {
            let P = lift_pkt(pkt);
            assert(DS.network.contains(P) && P.dst == i && rf == Some(P.src));
            assert(OS::RaftMessageAction(S, S_, C, P.msg, lift_msgs(sp)));
        }
        (S, S_)
    }
}

/// The sends of a campaign carry no reply and no append.
pub proof fn lemma_sends_timeout(s: R::LState, s_: R::LState, c: R::LConstants, sp: Seq<R::LRaftMessage>)
    requires RA::LTimeout(s, s_, c, sp),
    ensures forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse) && !(sp[k] is AppendEntries) && !(sp[k] is Snapshot),
{
    assert(sp == seq![sp[0]]);
}

pub proof fn lemma_sends_share(s: R::LState, s_: R::LState, c: R::LConstants, cm: int, ct: int, sp: Seq<R::LRaftMessage>)
    requires RA::LShareCommit(s, s_, c, cm, ct, sp),
    ensures forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse) && !(sp[k] is AppendEntries) && !(sp[k] is Snapshot),
{
}

pub proof fn lemma_sends_snapshot(s: R::LState, s_: R::LState, c: R::LConstants, follower: int, si: int, sp: Seq<R::LRaftMessage>)
    requires RA::LSendSnapshot(s, s_, c, follower, si, sp),
    ensures forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse) && !(sp[k] is AppendEntries),
{
}

/// A read's answers are `ReadIndexResp`s.
pub proof fn lemma_sends_answer(s: R::LState, s_: R::LState, c: R::LConstants, ctx: int, sp: Seq<R::LRaftMessage>)
    requires RR::LReadAnswer(s, s_, c, ctx, sp),
    ensures forall|k: int| 0 <= k < sp.len() ==> !(#[trigger] sp[k] is AppendResponse) && !(sp[k] is AppendEntries) && !(sp[k] is Snapshot),
{
    let reads = s.pending_reads;
    let k = RR::read_pos(reads, ctx);
    lemma_responses_kind(s.current_term, reads.take(k + 1));
}

pub proof fn lemma_responses_kind(term: int, popped: Seq<R::LReadReq>)
    ensures forall|k: int| 0 <= k < RR::read_responses(term, popped).len() ==> (#[trigger] RR::read_responses(term, popped)[k]) is ReadIndexResp,
    decreases popped.len(),
{
    if popped.len() > 0 {
        lemma_responses_kind(term, popped.drop_last());
        let r = RR::read_responses(term, popped.drop_last());
        let all = RR::read_responses(term, popped);
        assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]) is ReadIndexResp by {
            if k < r.len() { assert(all[k] == r[k]); }
        }
    }
}

/// A leader's send of an entry or heartbeat: the heartbeat's commit is within the recorded match (raft-rs's
/// `heartbeat_commit_ok`).
pub proof fn lemma_sends_send(s: R::LState, s_: R::LState, c: R::LConstants, follower: int, et: int, ev: int, ec: R::LConfChange, pli: int, plt: int, he: bool, lc: int, rc: int, sp: Seq<R::LRaftMessage>)
    requires RA::LSendAppendEntries(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, rc, sp),
    ensures forall|k: int| 0 <= k < sp.len() ==> match #[trigger] sp[k] {
        R::LRaftMessage::AppendResponse { .. } => false,
        R::LRaftMessage::AppendEntries { term, prev_index, has_entry, leader_commit, .. } =>
            term == s.current_term && (!has_entry && prev_index == 0 && leader_commit > 0 ==> (s.role is Leader && 0 <= follower <= u64::MAX as int
                && s.match_index.contains_key(follower as u64) && leader_commit <= s.match_index[follower as u64] as int)),
        _ => true,
    },
{
    assert(sp == seq![sp[0]]);
}

/// `match_shrunk` keeps entries as they were.
pub proof fn lemma_match_shrunk_keeps(s: R::LState, s_: R::LState)
    requires RM::match_shrunk(s_.match_index, s.match_index),
    ensures forall|f: u64| #[trigger] s_.match_index.contains_key(f) ==> s.match_index.contains_key(f) && s_.match_index[f] == s.match_index[f],
{
}


// ---------------------------------------------------------------
// The message-triggered actions, one lemma per message kind
// ---------------------------------------------------------------

/// RaftOR's message action from one of its disjuncts: a refusal.
pub proof fn lemma_rma_reject(S: O::LState, C: O::LConstants, m: R::LRaftMessage, msgs: Seq<O::LRaftMessage>)
    requires
        m is AppendEntries,
        OA::LRejectAppendEntries(S, S, C, m->AppendEntries_term, m->AppendEntries_prev_index, m->AppendEntries_prev_term, m->AppendEntries_has_entry, m->AppendEntries_read_ctx, 0int, msgs),
    ensures OS::RaftMessageAction(S, S, C, lift_msg(m), msgs),
{
}

/// RaftOR's message action from one of its disjuncts: a counted success.
pub proof fn lemma_rma_resp(S: O::LState, S_: O::LState, C: O::LConstants, m: R::LRaftMessage, msgs: Seq<O::LRaftMessage>, f: u64, nmi: u64)
    requires
        m is AppendResponse,
        OA::LHandleAppendResponse(S, S_, C, m->AppendResponse_term, m->AppendResponse_success, m->AppendResponse_match_index, m->AppendResponse_follower, f, nmi, msgs),
        f as int == m->AppendResponse_follower, nmi as int == m->AppendResponse_match_index, m->AppendResponse_term == S.current_term,
    ensures OS::RaftMessageAction(S, S_, C, lift_msg(m), msgs),
{
    let M = lift_msg(m);
    assert(M is AppendResponse && M->AppendResponse_term == m->AppendResponse_term && M->AppendResponse_success == m->AppendResponse_success
        && M->AppendResponse_match_index == m->AppendResponse_match_index && M->AppendResponse_follower == m->AppendResponse_follower);
    assert(exists|f: u64, nmi: u64| OA::LHandleAppendResponse(S, S_, C, M->AppendResponse_term, M->AppendResponse_success, M->AppendResponse_match_index, M->AppendResponse_follower, f, nmi, msgs)
        && f as int == M->AppendResponse_follower && nmi as int == M->AppendResponse_match_index && M->AppendResponse_term == S.current_term);
    assert(OS::RaftMessageAction(S, S_, C, M, msgs));
}

/// RaftOR's message action from one of its disjuncts: a counted refusal.
pub proof fn lemma_rma_reject_resp(S: O::LState, S_: O::LState, C: O::LConstants, m: R::LRaftMessage, msgs: Seq<O::LRaftMessage>, f: u64, nni: u64)
    requires
        m is AppendResponse,
        OA::LHandleAppendReject(S, S_, C, m->AppendResponse_term, m->AppendResponse_success, m->AppendResponse_match_index, m->AppendResponse_follower, f, nni, msgs),
        f as int == m->AppendResponse_follower,
    ensures OS::RaftMessageAction(S, S_, C, lift_msg(m), msgs),
{
    let M = lift_msg(m);
    assert(M is AppendResponse && M->AppendResponse_term == m->AppendResponse_term && M->AppendResponse_success == m->AppendResponse_success
        && M->AppendResponse_match_index == m->AppendResponse_match_index && M->AppendResponse_follower == m->AppendResponse_follower);
    assert(exists|f: u64, nni: u64| OA::LHandleAppendReject(S, S_, C, M->AppendResponse_term, M->AppendResponse_success, M->AppendResponse_match_index, M->AppendResponse_follower, f, nni, msgs)
        && f as int == M->AppendResponse_follower);
    assert(OS::RaftMessageAction(S, S_, C, M, msgs));
}

/// RaftOR's message action from one of its disjuncts: a counted read acknowledgement.
pub proof fn lemma_rma_ack(S: O::LState, S_: O::LState, C: O::LConstants, m: R::LRaftMessage, msgs: Seq<O::LRaftMessage>, lo: int)
    requires
        m is AppendResponse, m->AppendResponse_read_ctx != 0,
        OR::LReadRecvAck(S, S_, C, m->AppendResponse_term, m->AppendResponse_read_ctx, m->AppendResponse_follower, lo, msgs),
    ensures OS::RaftMessageAction(S, S_, C, lift_msg(m), msgs),
{
    let M = lift_msg(m);
    assert(M is AppendResponse && M->AppendResponse_term == m->AppendResponse_term && M->AppendResponse_read_ctx == m->AppendResponse_read_ctx
        && M->AppendResponse_follower == m->AppendResponse_follower);
    assert(exists|lo: int| OR::LReadRecvAck(S, S_, C, M->AppendResponse_term, M->AppendResponse_read_ctx, M->AppendResponse_follower, lo, msgs));
    assert(OS::RaftMessageAction(S, S_, C, M, msgs));
}

pub proof fn case_step_down(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, term: int) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), RA::LStepDown(s, s_, c, term, sp),
    ensures
        OA::LStepDown(S, S_, C, term, lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
        S_.durable_len == S.durable_len,   // [B45]
{
    lift_step_down(S, s, s_, c, term, sp);
    let S_ = lift_state(s_, aux_step_aside(S));
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

// [B45, M3] One lemma per message action, so that a step annotated with its kind lifts to that kind's RaftOR action
// (`plus_node`); `case_msg_*` below dispatch on the message as before.

pub proof fn case_grant_vote(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt.msg is RequestVote, RS::RaftMessageAction(s, s_, c, pkt.msg, sp),
        RA::LGrantVote(s, s_, c, pkt.msg->RequestVote_term, pkt.msg->RequestVote_last_log_term, pkt.msg->RequestVote_last_log_index, pkt.msg->RequestVote_candidate, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
        S_.durable_len == S.durable_len,   // [B45]
{
    lemma_lifted_fields(S, s);
    let (term, candidate, last_log_index, last_log_term) = (pkt.msg->RequestVote_term, pkt.msg->RequestVote_candidate, pkt.msg->RequestVote_last_log_index, pkt.msg->RequestVote_last_log_term);
    lift_grant_vote(S, s, s_, c, term, last_log_term, last_log_index, candidate, sp);
    let S_ = lift_state(s_, aux_grant_vote(S, term));
    assert(sp == seq![sp[0]]);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_reject_vote(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt.msg is RequestVote,
        RA::LRejectVote(s, s_, c, pkt.msg->RequestVote_term, pkt.msg->RequestVote_last_log_term, pkt.msg->RequestVote_last_log_index, pkt.msg->RequestVote_candidate, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
        S_ == S,
{
    lemma_lifted_fields(S, s);
    let (term, candidate, last_log_index, last_log_term) = (pkt.msg->RequestVote_term, pkt.msg->RequestVote_candidate, pkt.msg->RequestVote_last_log_index, pkt.msg->RequestVote_last_log_term);
    lift_reject_vote(S, s, s_, c, term, last_log_term, last_log_index, candidate, sp);
    assert(sp == seq![sp[0]]);
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S, sp, None);
    S
}

pub proof fn case_msg_vote(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), pkt_facts(ds, i, s, S, pkt), pkt.msg is RequestVote, RS::RaftMessageAction(s, s_, c, pkt.msg, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
{
    lemma_lifted_fields(S, s);
    let (term, candidate, last_log_index, last_log_term) = (pkt.msg->RequestVote_term, pkt.msg->RequestVote_candidate, pkt.msg->RequestVote_last_log_index, pkt.msg->RequestVote_last_log_term);
    if RA::LStepDown(s, s_, c, term, sp) {
        case_step_down(ds, DS, i, s, c, S, C, s_, sp, term)
    } else if RA::LGrantVote(s, s_, c, term, last_log_term, last_log_index, candidate, sp) {
        case_grant_vote(ds, DS, i, s, c, S, C, s_, sp, pkt)
    } else {
        case_reject_vote(ds, DS, i, s, c, S, C, s_, sp, pkt)
    }
}

pub proof fn case_vote_granted(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt.msg is VoteResponse, RS::RaftMessageAction(s, s_, c, pkt.msg, sp),
        RA::LReceiveVoteGranted(s, s_, c, pkt.msg->VoteResponse_term, pkt.msg->VoteResponse_granted, pkt.msg->VoteResponse_voter, sp),
        pkt.msg->VoteResponse_term == s.current_term,
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
        S_.durable_len == S.durable_len,   // [B45]
{
    lemma_lifted_fields(S, s);
    let (term, granted, voter) = (pkt.msg->VoteResponse_term, pkt.msg->VoteResponse_granted, pkt.msg->VoteResponse_voter);
    lift_receive_vote_granted(S, s, s_, c, term, granted, voter, sp);
    let S_ = lift_state(s_, aux_of(S));
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_msg_vote_resp(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), pkt_facts(ds, i, s, S, pkt), pkt.msg is VoteResponse, RS::RaftMessageAction(s, s_, c, pkt.msg, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
{
    lemma_lifted_fields(S, s);
    let term = pkt.msg->VoteResponse_term;
    if RA::LStepDown(s, s_, c, term, sp) {
        case_step_down(ds, DS, i, s, c, S, C, s_, sp, term)
    } else {
        case_vote_granted(ds, DS, i, s, c, S, C, s_, sp, pkt)
    }
}

pub proof fn case_heartbeat(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt_facts(ds, i, s, S, pkt), pkt.msg is AppendEntries,
        RA::LFollowerHeartbeat(s, s_, c, pkt.msg->AppendEntries_term, pkt.msg->AppendEntries_leader_commit, pkt.msg->AppendEntries_read_ctx, sp),
        !pkt.msg->AppendEntries_has_entry, pkt.msg->AppendEntries_prev_index == 0,
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        S_.durable_len == S.durable_len,   // [B45]
{
    lemma_lifted_fields(S, s);
    let m = pkt.msg;
    let (term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, read_ctx) =
        (m->AppendEntries_term, m->AppendEntries_leader, m->AppendEntries_prev_index, m->AppendEntries_prev_term, m->AppendEntries_entry_term,
         m->AppendEntries_value, m->AppendEntries_entry_change, m->AppendEntries_has_entry, m->AppendEntries_leader_commit, m->AppendEntries_read_ctx);
    assert(hb_bound(S, s, term, leader_commit));
    lift_follower_heartbeat(S, s, s_, c, term, leader_commit, read_ctx, sp);
    let S_ = lift_state(s_, aux_heartbeat(S, term));
    assert(sp == seq![sp[0]]);
    assert(OA::LFollowerHeartbeat(S, S_, C, term, leader_commit, read_ctx, lift_msgs(sp)));
    assert(lift_msg(m) == O::LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change: lift_change(entry_change), has_entry, leader_commit, read_ctx });
    assert(OS::RaftMessageAction(S, S_, C, lift_msg(m), lift_msgs(sp)));
    lemma_nso_reply(i, ds, s, s_, S, S_, sp, None, term, true, 0int);
    S_
}

pub proof fn case_reject_append(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt.msg is AppendEntries,
        RA::LRejectAppendEntries(s, s_, c, pkt.msg->AppendEntries_term, pkt.msg->AppendEntries_prev_index, pkt.msg->AppendEntries_prev_term, pkt.msg->AppendEntries_has_entry, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        S_ == S,
{
    lemma_lifted_fields(S, s);
    let m = pkt.msg;
    let (term, prev_index, prev_term, has_entry, read_ctx) =
        (m->AppendEntries_term, m->AppendEntries_prev_index, m->AppendEntries_prev_term, m->AppendEntries_has_entry, m->AppendEntries_read_ctx);
    lift_reject_append_entries(S, s, s_, c, term, prev_index, prev_term, has_entry, read_ctx, sp);
    assert(sp == seq![sp[0]]);
    assert(OA::LRejectAppendEntries(S, S, C, term, prev_index, prev_term, has_entry, read_ctx, 0int, lift_msgs(sp)));
    lemma_rma_reject(S, C, m, lift_msgs(sp));
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_reply(i, ds, s, s_, S, S, sp, None, s.current_term, false, 0int);
    S
}

pub proof fn case_follower_append(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt.msg is AppendEntries,
        RA::LFollowerAppendEntries(s, s_, c, pkt.msg->AppendEntries_term, pkt.msg->AppendEntries_leader, pkt.msg->AppendEntries_prev_index, pkt.msg->AppendEntries_prev_term,
            pkt.msg->AppendEntries_entry_term, pkt.msg->AppendEntries_value, pkt.msg->AppendEntries_entry_change, pkt.msg->AppendEntries_has_entry, pkt.msg->AppendEntries_leader_commit, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        S_.durable_len == s_.log.len(),   // [B45] the accepted log is durable when the reply is sent
{
    lemma_lifted_fields(S, s);
    let m = pkt.msg;
    let (term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit) =
        (m->AppendEntries_term, m->AppendEntries_leader, m->AppendEntries_prev_index, m->AppendEntries_prev_term, m->AppendEntries_entry_term,
         m->AppendEntries_value, m->AppendEntries_entry_change, m->AppendEntries_has_entry, m->AppendEntries_leader_commit);
    lift_follower_append_entries(S, s, s_, c, term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, sp);
    let lni = prev_index + OA::ae_entry_count(has_entry);
    let S_ = lift_state(s_, aux_follower_append(S, term, lni, s_.log.len() as int));
    assert(sp == seq![sp[0]]);
    assert(S_.accepted == OA::ae_accepted_after(S, term, lni) && S_.accepted >= lni);
    assert(OA::LFollowerAppendEntries(S, S_, C, term, leader, prev_index, prev_term, entry_term, value, lift_change(entry_change), has_entry, leader_commit, lift_msgs(sp)));
    assert(OS::RaftMessageAction(S, S_, C, lift_msg(m), lift_msgs(sp)));
    lemma_nso_reply(i, ds, s, s_, S, S_, sp, None, term, true, lni);
    S_
}

pub proof fn case_stale_append(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt.msg is AppendEntries,
        RA::LFollowerStaleAppend(s, s_, c, pkt.msg->AppendEntries_term, pkt.msg->AppendEntries_prev_index, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        S_.durable_len == OA::durable_covering(S, S.commit_index),   // [B45] the reply's position is durable
{
    lemma_lifted_fields(S, s);
    let m = pkt.msg;
    let (term, prev_index) = (m->AppendEntries_term, m->AppendEntries_prev_index);
    lift_follower_stale_append(S, s, s_, c, term, prev_index, sp);
    let S_ = lift_state(s_, aux_stale(S, term));
    assert(sp == seq![sp[0]]);
    assert(OA::LFollowerStaleAppend(S, S_, C, term, prev_index, lift_msgs(sp)));
    assert(OS::RaftMessageAction(S, S_, C, lift_msg(m), lift_msgs(sp)));
    lemma_nso_reply(i, ds, s, s_, S, S_, sp, None, term, true, s.commit_index);
    S_
}

pub proof fn case_msg_append(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), pkt_facts(ds, i, s, S, pkt), pkt.msg is AppendEntries, RS::RaftMessageAction(s, s_, c, pkt.msg, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
{
    lemma_lifted_fields(S, s);
    let m = pkt.msg;
    let (term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, read_ctx) =
        (m->AppendEntries_term, m->AppendEntries_leader, m->AppendEntries_prev_index, m->AppendEntries_prev_term, m->AppendEntries_entry_term,
         m->AppendEntries_value, m->AppendEntries_entry_change, m->AppendEntries_has_entry, m->AppendEntries_leader_commit, m->AppendEntries_read_ctx);
    if RA::LStepDown(s, s_, c, term, sp) {
        case_step_down(ds, DS, i, s, c, S, C, s_, sp, term)
    } else if RA::LFollowerHeartbeat(s, s_, c, term, leader_commit, read_ctx, sp) && !has_entry && prev_index == 0 {
        case_heartbeat(ds, DS, i, s, c, S, C, s_, sp, pkt)
    } else if RA::LRejectAppendEntries(s, s_, c, term, prev_index, prev_term, has_entry, sp) {
        case_reject_append(ds, DS, i, s, c, S, C, s_, sp, pkt)
    } else if RA::LFollowerAppendEntries(s, s_, c, term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, sp) {
        case_follower_append(ds, DS, i, s, c, S, C, s_, sp, pkt)
    } else {
        case_stale_append(ds, DS, i, s, c, S, C, s_, sp, pkt)
    }
}

pub proof fn case_append_resp(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket, f: u64, nmi: u64) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt_facts(ds, i, s, S, pkt), pkt.msg is AppendResponse,
        RA::LHandleAppendResponse(s, s_, c, pkt.msg->AppendResponse_term, pkt.msg->AppendResponse_success, pkt.msg->AppendResponse_match_index, pkt.msg->AppendResponse_follower, f, nmi, sp),
        f as int == pkt.msg->AppendResponse_follower, nmi as int == pkt.msg->AppendResponse_match_index, pkt.msg->AppendResponse_term == s.current_term,
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
        S_.durable_len == S.durable_len,   // [B45]
{
    lemma_lifted_fields(S, s);
    let m = pkt.msg;
    let (term, success, match_index, follower) = (m->AppendResponse_term, m->AppendResponse_success, m->AppendResponse_match_index, m->AppendResponse_follower);
    lift_handle_append_response(S, s, s_, c, term, success, match_index, follower, f, nmi, sp);
    let S_ = lift_state(s_, aux_of(S));
    assert(OA::LHandleAppendResponse(S, S_, C, term, success, match_index, follower, f, nmi, lift_msgs(sp)));
    lemma_rma_resp(S, S_, C, m, lift_msgs(sp), f, nmi);
    assert(match_clause(i, ds, s, s_)) by {
        assert forall|g: u64| #[trigger] s_.match_index.contains_key(g) implies
            (s.role is Leader && s_.current_term == s.current_term && s.match_index.contains_key(g) && s_.match_index[g] == s.match_index[g])
            || (exists|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && p.dst == i && p.src == g as int
                && p.msg is AppendResponse && p.msg->AppendResponse_term == s_.current_term && p.msg->AppendResponse_success
                && p.msg->AppendResponse_match_index == s_.match_index[g] as int) by {
            if g == f { assert(ds.network.contains(pkt) && pkt.src == follower); }
        }
    }
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_append_reject_resp(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket, f: u64, nni: u64) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt.msg is AppendResponse,
        RA::LHandleAppendReject(s, s_, c, pkt.msg->AppendResponse_term, pkt.msg->AppendResponse_success, pkt.msg->AppendResponse_match_index, pkt.msg->AppendResponse_follower, f, nni, sp),
        f as int == pkt.msg->AppendResponse_follower,
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
        S_.durable_len == S.durable_len,   // [B45]
{
    lemma_lifted_fields(S, s);
    let m = pkt.msg;
    let (term, success, match_index, follower) = (m->AppendResponse_term, m->AppendResponse_success, m->AppendResponse_match_index, m->AppendResponse_follower);
    lift_handle_append_reject(S, s, s_, c, term, success, match_index, follower, f, nni, sp);
    let S_ = lift_state(s_, aux_of(S));
    lemma_rma_reject_resp(S, S_, C, m, lift_msgs(sp), f, nni);
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_read_ack(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt.msg is AppendResponse, pkt.msg->AppendResponse_read_ctx != 0,
        RR::LReadRecvAck(s, s_, c, pkt.msg->AppendResponse_term, pkt.msg->AppendResponse_read_ctx, pkt.msg->AppendResponse_follower, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
        S_.durable_len == S.durable_len,   // [B45]
{
    lemma_lifted_fields(S, s);
    let m = pkt.msg;
    let (term, follower, read_ctx) = (m->AppendResponse_term, m->AppendResponse_follower, m->AppendResponse_read_ctx);
    lift_read_recv_ack(S, s, s_, c, term, read_ctx, follower, sp);
    let S_ = lift_state(s_, aux_of(S));
    assert(OR::LReadRecvAck(S, S_, C, term, read_ctx, follower, RR::read_pos(s.pending_reads, read_ctx), lift_msgs(sp)));
    lemma_rma_ack(S, S_, C, m, lift_msgs(sp), RR::read_pos(s.pending_reads, read_ctx));
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_msg_resp(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), pkt_facts(ds, i, s, S, pkt), pkt.msg is AppendResponse, RS::RaftMessageAction(s, s_, c, pkt.msg, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
{
    lemma_lifted_fields(S, s);
    let m = pkt.msg;
    let (term, success, match_index, follower, read_ctx) = (m->AppendResponse_term, m->AppendResponse_success, m->AppendResponse_match_index, m->AppendResponse_follower, m->AppendResponse_read_ctx);
    if RA::LStepDown(s, s_, c, term, sp) {
        case_step_down(ds, DS, i, s, c, S, C, s_, sp, term)
    } else if exists|f: u64, nmi: u64| RA::LHandleAppendResponse(s, s_, c, term, success, match_index, follower, f, nmi, sp) && f as int == follower && nmi as int == match_index && term == s.current_term {
        let (f, nmi) = choose|f: u64, nmi: u64| RA::LHandleAppendResponse(s, s_, c, term, success, match_index, follower, f, nmi, sp) && f as int == follower && nmi as int == match_index && term == s.current_term;
        case_append_resp(ds, DS, i, s, c, S, C, s_, sp, pkt, f, nmi)
    } else if exists|f: u64, nni: u64| RA::LHandleAppendReject(s, s_, c, term, success, match_index, follower, f, nni, sp) && f as int == follower {
        let (f, nni) = choose|f: u64, nni: u64| RA::LHandleAppendReject(s, s_, c, term, success, match_index, follower, f, nni, sp) && f as int == follower;
        case_append_reject_resp(ds, DS, i, s, c, S, C, s_, sp, pkt, f, nni)
    } else {
        case_read_ack(ds, DS, i, s, c, S, C, s_, sp, pkt)
    }
}

/// A commit position learned from a CommitInfo or a read answer.
pub proof fn case_learn_commit(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket, term: int, commit: int, commit_term: int) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C),
        RA::LLearnCommit(s, s_, c, term, commit, commit_term, sp),
        pkt.msg == (R::LRaftMessage::CommitInfo { term, commit, commit_term })
            || (pkt.msg is ReadIndexResp && pkt.msg->ReadIndexResp_term == term && pkt.msg->ReadIndexResp_index == commit && commit_term == term),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
        S_.durable_len == S.durable_len,   // [B45]
{
    lemma_lifted_fields(S, s);
    lift_learn_commit(S, s, s_, c, term, commit, commit_term, sp);
    let S_ = lift_state(s_, aux_of(S));
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S_, sp, None);
    S_
}

pub proof fn case_msg_commit_info(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), pkt_facts(ds, i, s, S, pkt), pkt.msg is CommitInfo, RS::RaftMessageAction(s, s_, c, pkt.msg, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
{
    lemma_lifted_fields(S, s);
    let (term, commit, commit_term) = (pkt.msg->CommitInfo_term, pkt.msg->CommitInfo_commit, pkt.msg->CommitInfo_commit_term);
    if RA::LStepDown(s, s_, c, term, sp) {
        case_step_down(ds, DS, i, s, c, S, C, s_, sp, term)
    } else {
        case_learn_commit(ds, DS, i, s, c, S, C, s_, sp, pkt, term, commit, commit_term)
    }
}

pub proof fn case_take_read_answer(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), pkt.msg is ReadIndexResp, RR::LTakeReadAnswer(s, s_, c, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
        S_ == S,
{
    lemma_lifted_fields(S, s);
    lift_take_read_answer(S, s, s_, c, sp);
    lemma_match_kept_clause(i, ds, s, s_);
    lemma_nso_plain(i, ds, s, s_, S, S, sp, None);
    S
}

pub proof fn case_msg_read_resp(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), pkt_facts(ds, i, s, S, pkt), pkt.msg is ReadIndexResp, RS::RaftMessageAction(s, s_, c, pkt.msg, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        sends_plain(sp),
{
    lemma_lifted_fields(S, s);
    let (term, ctx, index) = (pkt.msg->ReadIndexResp_term, pkt.msg->ReadIndexResp_ctx, pkt.msg->ReadIndexResp_index);
    if RA::LStepDown(s, s_, c, term, sp) {
        case_step_down(ds, DS, i, s, c, S, C, s_, sp, term)
    } else if RA::LLearnCommit(s, s_, c, term, index, term, sp) {
        case_learn_commit(ds, DS, i, s, c, S, C, s_, sp, pkt, term, index, term)
    } else {
        case_take_read_answer(ds, DS, i, s, c, S, C, s_, sp, pkt)
    }
}

pub proof fn case_install_snapshot(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires
        case_pre(i, s, c, S, C), pkt.msg is Snapshot,
        RA::LInstallSnapshot(s, s_, c, pkt.msg->Snapshot_term, pkt.msg->Snapshot_index, pkt.msg->Snapshot_snap_term, pkt.msg->Snapshot_prefix, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        S_.durable_len == aux_install(S, s, s_, pkt.msg->Snapshot_index).durable_len,   // [B45] the reply's position is durable
{
    lemma_lifted_fields(S, s);
    let (term, index, snap_term, prefix) = (pkt.msg->Snapshot_term, pkt.msg->Snapshot_index, pkt.msg->Snapshot_snap_term, pkt.msg->Snapshot_prefix);
    lift_install_snapshot(S, s, s_, c, term, index, snap_term, prefix, sp);
    let S_ = lift_state(s_, aux_install(S, s, s_, index));
    assert(sp == seq![sp[0]]);
    lemma_nso_reply(i, ds, s, s_, S, S_, sp, None, s.current_term, s_.commit_index > 0, s_.commit_index);
    S_
}

pub proof fn case_msg_snapshot(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), pkt_facts(ds, i, s, S, pkt), pkt.msg is Snapshot, RS::RaftMessageAction(s, s_, c, pkt.msg, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
{
    lemma_lifted_fields(S, s);
    let term = pkt.msg->Snapshot_term;
    if RA::LStepDown(s, s_, c, term, sp) {
        case_step_down(ds, DS, i, s, c, S, C, s_, sp, term)
    } else {
        case_install_snapshot(ds, DS, i, s, c, S, C, s_, sp, pkt)
    }
}

/// A message-triggered raft-rs step lifts to RaftOR's message action on the lifted message.
pub proof fn lemma_lift_message(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState, i: int, s: R::LState, c: R::LConstants, S: O::LState, C: O::LConstants, s_: R::LState, sp: Seq<R::LRaftMessage>, pkt: R::LRaftPacket) -> (S_: O::LState)
    requires case_pre(i, s, c, S, C), pkt_facts(ds, i, s, S, pkt), RS::RaftMessageAction(s, s_, c, pkt.msg, sp),
    ensures
        OS::RaftMessageAction(S, S_, C, lift_msg(pkt.msg), lift_msgs(sp)),
        node_step_ok(i, ds, s, s_, S, S_, sp, None),
        !(pkt.msg is AppendEntries || pkt.msg is Snapshot) ==> sends_plain(sp),   // a reply answers an append or a snapshot
{
    match pkt.msg {
        R::LRaftMessage::RequestVote { .. } => case_msg_vote(ds, DS, i, s, c, S, C, s_, sp, pkt),
        R::LRaftMessage::VoteResponse { .. } => case_msg_vote_resp(ds, DS, i, s, c, S, C, s_, sp, pkt),
        R::LRaftMessage::AppendEntries { .. } => case_msg_append(ds, DS, i, s, c, S, C, s_, sp, pkt),
        R::LRaftMessage::AppendResponse { .. } => case_msg_resp(ds, DS, i, s, c, S, C, s_, sp, pkt),
        R::LRaftMessage::CommitInfo { .. } => case_msg_commit_info(ds, DS, i, s, c, S, C, s_, sp, pkt),
        R::LRaftMessage::ReadIndexResp { .. } => case_msg_read_resp(ds, DS, i, s, c, S, C, s_, sp, pkt),
        R::LRaftMessage::Snapshot { .. } => case_msg_snapshot(ds, DS, i, s, c, S, C, s_, sp, pkt),
    }
}

} // verus!

//! [O9] The follower's side: accept, heartbeat, stale append, refusal, snapshot install.
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::raft as RA;
use crate::protocol::RaftOR::types as O;
use crate::protocol::RaftOR::raft as OA;
use crate::protocol::RaftOR::subsumption::map::*;
use crate::protocol::RaftOR::subsumption::lifts::*;

verus! {

pub open spec fn aux_follower_append(S: O::LState, ae_term: int, last_new_index: int, new_len: int) -> Aux {
    Aux { accepted: OA::ae_accepted_after(S, ae_term, last_new_index), durable_len: new_len, sent_len: 0int, conf_committed: S.conf_committed }
}

/// `ae_log_after` commutes with the lift.
pub proof fn lemma_ae_log_after_lift(S: O::LState, s: R::LState, pi: int, et: int, ev: int, ec: R::LConfChange, he: bool)
    requires lifted(S, s), 0 <= pi <= s.log.len(),
    ensures
        lift_log(RA::ae_log_after(s, pi, et, ev, ec, he)) == OA::ae_log_after(S, pi, et, ev, lift_change(ec), he),
        RA::ae_log_after(s, pi, et, ev, ec, he).len() == OA::ae_log_after(S, pi, et, ev, lift_change(ec), he).len(),
{
    lemma_lifted_fields(S, s);
    let e = R::LLogEntry { term: et, value: ev, change: ec };
    if he && pi < s.log.len() { assert(S.log[pi] == lift_entry(s.log[pi])); }
    if !he {
    } else if pi == s.log.len() {
        lemma_lift_log_push(s.log, e);
    } else if s.log[pi].term == et {
    } else {
        lemma_lift_log_take(s.log, pi);
        lemma_lift_log_push(s.log.take(pi), e);
    }
}

/// [S4, S6, S6', S9] raft-rs's accept is RaftOR's: its prev check is RaftOR's first disjunct, its commit
/// `min(leader commit, last new index)` lies within `follower_commit_ok`'s range (the accepted prefix reaches the
/// payload), and at commit the configuration fields stay (the cut never goes below the applied entry: `ConfIndexOk`).
pub proof fn lift_follower_append_entries(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, at: int, al: int, api: int, apt: int, aet: int, av: int, ac: R::LConfChange, ahe: bool, alc: int, sent: Seq<R::LRaftMessage>)
    requires
        lifted(S, s), RA::LFollowerAppendEntries(s, s_, c, at, al, api, apt, aet, av, ac, ahe, alc, sent),
        s.commit_index <= s.log.len(),   // CommitIndexBounded
        s.conf_index <= s.commit_index,   // ConfIndexOk
    ensures
        OA::LFollowerAppendEntries(S, lift_state(s_, aux_follower_append(S, at, api + OA::ae_entry_count(ahe), s_.log.len() as int)), lift_c(c), at, al, api, apt, aet, av, lift_change(ac), ahe, alc, lift_msgs(sent)),
        lifted(lift_state(s_, aux_follower_append(S, at, api + OA::ae_entry_count(ahe), s_.log.len() as int)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
    lemma_lift_reads_empty();
    lemma_step_down_lift(S, s, at);
    lemma_ae_log_after_lift(S, s, api, aet, av, ac, ahe);
    let C = lift_c(c);
    let lni = api + OA::ae_entry_count(ahe);
    let S_ = lift_state(s_, aux_follower_append(S, at, lni, s_.log.len() as int));
    if api > 0 && api <= s.log.len() { assert(S.log[api - 1] == lift_entry(s.log[api - 1])); }
    if ahe && api < s.log.len() { assert(S.log[api] == lift_entry(s.log[api])); }
    // the configuration fields: the kept prefix holds the applied entry
    let kept = OA::ae_kept(S, api, aet, ahe);
    assert(S.conf_index <= kept || kept >= S.log.len());
    assert(OA::conf_after_cut(C, S, kept) == (S.config, S.outgoing, S.conf_index));
    assert(OA::ae_conf_after(C, S, api, aet, lift_change(ac), ahe) == (S.config, S.outgoing, S.conf_index));
    assert(OA::ae_conf_committed_after(C, S, api, aet, lift_change(ac), ahe) == S.conf_committed);
    // the commit index lies in the range
    let acc = OA::ae_accepted_after(S, at, lni);
    assert(acc >= lni);
    assert(OA::ae_commit_after(S, alc, acc) >= RA::ae_commit_after(s, alc, lni));
    assert(OA::ae_commit_after(S, alc, OA::commit_reach(false, ahe, lift_change(ac), lni)) <= RA::ae_commit_after(s, alc, lni));
}

pub open spec fn aux_heartbeat(S: O::LState, ae_term: int) -> Aux {
    Aux { accepted: OA::accepted_after_step_down(S, ae_term), durable_len: S.durable_len, sent_len: 0int, conf_committed: S.conf_committed }
}

/// [S6] A heartbeat: raft-rs's follower commits `min(leader commit, log end)` under the sender's bound (the leader
/// sends at most the follower's acknowledged match); RaftOR bounds the commit by the accepted prefix. The hypothesis
/// `hb_bound` is what the lift of the behavior carries (the acknowledged match is within the accepted prefix).
pub open spec fn hb_bound(S: O::LState, s: R::LState, ae_term: int, lc: int) -> bool {
    lc <= s.commit_index || (ae_term == s.current_term && lc <= S.accepted)
}

pub proof fn lift_follower_heartbeat(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, at: int, alc: int, arc: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LFollowerHeartbeat(s, s_, c, at, alc, arc, sent), hb_bound(S, s, at, alc),
    ensures
        OA::LFollowerHeartbeat(S, lift_state(s_, aux_heartbeat(S, at)), lift_c(c), at, alc, arc, lift_msgs(sent)),
        lifted(lift_state(s_, aux_heartbeat(S, at)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
    lemma_lift_reads_empty();
    lemma_step_down_lift(S, s, at);
}

pub open spec fn aux_stale(S: O::LState, ae_term: int) -> Aux {
    Aux { accepted: OA::accepted_after_step_down(S, ae_term), durable_len: OA::durable_covering(S, S.commit_index), sent_len: 0int, conf_committed: S.conf_committed }
}

pub proof fn lift_follower_stale_append(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, at: int, api: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LFollowerStaleAppend(s, s_, c, at, api, sent),
    ensures
        OA::LFollowerStaleAppend(S, lift_state(s_, aux_stale(S, at)), lift_c(c), at, api, lift_msgs(sent)),
        lifted(lift_state(s_, aux_stale(S, at)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
    lemma_lift_reads_empty();
    lemma_step_down_lift(S, s, at);
}

/// [S3, S3'] raft-rs's refusal leaves the log alone (RaftOR's first disjunct) and echoes no context.
pub proof fn lift_reject_append_entries(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, at: int, api: int, apt: int, ahe: bool, arc: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LRejectAppendEntries(s, s_, c, at, api, apt, ahe, sent),
    ensures OA::LRejectAppendEntries(S, S, lift_c(c), at, api, apt, ahe, arc, 0int, lift_msgs(sent)), lifted(S, s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
    if api > 0 && api <= s.log.len() { assert(S.log[api - 1] == lift_entry(s.log[api - 1])); }
    let C = lift_c(c);
    assert(OA::conf_after_cut(C, S, S.log.len() as int) == (S.config, S.outgoing, S.conf_index));
}

/// The install's history variables, by outcome.
pub open spec fn aux_install(S: O::LState, s: R::LState, s_: R::LState, index: int) -> Aux {
    if s_ == s {
        Aux { accepted: S.accepted, durable_len: OA::durable_covering(S, S.commit_index), sent_len: S.sent_len, conf_committed: S.conf_committed }
    } else if s_.log == s.log {
        Aux { accepted: OA::install_accepted_after(S, index), durable_len: OA::durable_covering(S, index), sent_len: S.sent_len, conf_committed: S.conf_committed }
    } else {
        Aux { accepted: OA::install_accepted_after(S, index), durable_len: index, sent_len: S.sent_len, conf_committed: S.conf_committed }
    }
}

/// [S5, S11] raft-rs's install at the receiver's term is RaftOR's `install_at_term`, with the reply at the new
/// commit index (RaftOR's first option for the reply's match).
pub proof fn lift_install_snapshot(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, t: int, idx: int, st: int, pf: Seq<R::LLogEntry>, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LInstallSnapshot(s, s_, c, t, idx, st, pf, sent), s.commit_index <= s.log.len(),   // CommitIndexBounded
    ensures
        OA::LInstallSnapshot(S, lift_state(s_, aux_install(S, s, s_, idx)), lift_c(c), t, idx, st, lift_log(pf), lift_msgs(sent)),
        lifted(lift_state(s_, aux_install(S, s, s_, idx)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_one(sent[0]);
    assert(sent =~= seq![sent[0]]);
    let C = lift_c(c);
    let S_ = lift_state(s_, aux_install(S, s, s_, idx));
    assert(lift_log(pf)[idx - 1] == lift_entry(pf[idx - 1]));
    if idx <= s.log.len() { assert(S.log[idx - 1] == lift_entry(s.log[idx - 1])); }
    if s_ == s {
    } else if s_.log == s.log {
        assert(s.commit_index <= idx <= s.log.len() && s.log[idx - 1].term == st);
    } else {
        lemma_prefix_config_lift(c, pf);
        lemma_last_conf_index_lift(pf);
    }
    let m = lift_msgs(sent)[0]->AppendResponse_match_index;
    assert(m == S_.commit_index);
    assert(OA::install_at_term(S, S_, C, t, idx, st, lift_log(pf), lift_msgs(sent)));
}

} // verus!

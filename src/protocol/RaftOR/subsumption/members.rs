//! [O9] Membership: the load, the proposal, the apply (raft-rs's at-commit discipline is RaftOR's `conf_eager = false`).
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::raft as RA;
use crate::protocol::Raft::membership as RM;
use crate::protocol::RaftOR::types as O;
use crate::protocol::RaftOR::raft as OA;
use crate::protocol::RaftOR::membership as OM;
use crate::protocol::RaftOR::subsumption::map::*;
use crate::protocol::RaftOR::subsumption::lifts::*;

verus! {

pub proof fn lift_load_config(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RA::LLoadConfig(s, s_, c, sent),
    ensures OA::LLoadConfig(S, lift_state(s_, aux_of(S)), lift_c(c), lift_msgs(sent)), lifted(lift_state(s_, aux_of(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
}

pub open spec fn aux_propose(S: O::LState) -> Aux {
    Aux { accepted: S.log.len() as int + 1, durable_len: S.durable_len, sent_len: S.sent_len, conf_committed: S.conf_committed }
}

/// [S9] raft-rs's proposal: the applied entry is committed (`ConfIndexOk`), which is RaftOR's parent-committed
/// guard; the eager clauses are off; the configuration does not switch.
pub proof fn lift_propose_conf_change(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, ch: R::LConfChange, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RM::LProposeConfChange(s, s_, c, ch, sent), s.conf_index <= s.commit_index,   // ConfIndexOk
    ensures
        OM::LProposeConfChange(S, lift_state(s_, aux_propose(S)), lift_c(c), lift_change(ch), lift_msgs(sent)),
        lifted(lift_state(s_, aux_propose(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
    lemma_lift_change_nochange(ch);
    lemma_change_in_universe_lift(c, ch);
    lemma_change_legal_lift(s.config, s.outgoing, ch);
    lemma_no_conf_entry_in_lift(S, s, s.conf_index, s.log.len() as int);
    lemma_lift_log_push(s.log, R::LLogEntry { term: s.current_term, value: 0int, change: ch });
}

pub proof fn lift_apply_conf_change(S: O::LState, s: R::LState, s_: R::LState, c: R::LConstants, i: int, sent: Seq<R::LRaftMessage>)
    requires lifted(S, s), RM::LApplyConfChange(s, s_, c, i, sent),
    ensures
        OM::LApplyConfChange(S, lift_state(s_, aux_of(S)), lift_c(c), i, lift_msgs(sent)),
        lifted(lift_state(s_, aux_of(S)), s_),
{
    lemma_lifted_fields(S, s);
    lemma_lift_msgs_empty();
    lemma_conf_entry_at_lift(S, s, i);
    lemma_no_conf_entry_in_lift(S, s, s.conf_index, i - 1);
    assert(S.log[i - 1] == lift_entry(s.log[i - 1]));
    lemma_config_after_lift(s.config, s.outgoing, s.log[i - 1].change);
}

/// The campaign guard (`timeout_ok`) and the election quorum commute with the lift.
pub proof fn lift_timeout_ok(S: O::LState, s: R::LState, c: R::LConstants)
    requires lifted(S, s), RM::timeout_ok(s, c),
    ensures OM::timeout_ok(S, lift_c(c)),
{
    lemma_lifted_fields(S, s);
    lemma_no_conf_entry_in_lift(S, s, s.conf_index, s.commit_index);
}

} // verus!

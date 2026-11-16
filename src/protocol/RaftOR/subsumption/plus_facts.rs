//! [B45, M5] RaftOR's safety invariant at a Raft⁺ state's lift, read back on a raft-rs node there: the terms in its
//! log are at most its term, and what a restart from that state needs of its configuration (K13, and the applied
//! configuration is its log's at its configuration index). The crash composition reads these at earlier states of
//! a run (docs/ghost-log/raftrs/b45.md §3d).
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::raft as RA;
use crate::protocol::Raft::crash::{terms_bounded, restart_global_ok, superseded_conf_committed_rs, conf_entry_rs};
use crate::protocol::RaftOR::raft as OA;
use crate::protocol::RaftOR::refinement_proof::state_machine as OS;
use crate::protocol::RaftOR::refinement_proof::invariants as OI;
use crate::protocol::RaftOR::refinement_proof::log_invariants as OLI;
use crate::protocol::RaftOR::refinement_proof::membership_invariants as OMB;
use crate::protocol::RaftOR::subsumption::map::*;
use crate::protocol::RaftOR::subsumption::lifts::*;
use crate::protocol::RaftOR::subsumption::sim::*;
use crate::protocol::RaftOR::subsumption::plus::*;
use crate::protocol::RaftOR::subsumption::plus_step::sim_plus;

verus! {

/// The terms in a node's log are at most its term.
pub proof fn lemma_plus_terms_bounded(p: PlusState, DS: OS::RaftDistributedState, i: int)
    requires sim_plus(p, DS), OI::RaftSafetyInvariant(DS), 0 <= i < p.ds.num_servers,
    ensures terms_bounded(p.ds.server_states[i]),
{
    let s = p.ds.server_states[i];
    let S = DS.server_states[i];
    assert(lifted(S, s));
    assert forall|k: int| 0 <= k < s.log.len() implies (#[trigger] s.log[k]).term <= s.current_term by {
        assert(S.log[k] == lift_entry(s.log[k]));
        assert(DS.server_states[i].log[k].term <= DS.server_states[i].current_term);
    }
}

/// The membership facts of RaftOR's invariant at one server (kept apart: the invariant is large).
proof fn lemma_or_conf_facts(DS: OS::RaftDistributedState, i: int)
    requires OI::RaftSafetyInvariant(DS), 0 <= i < DS.num_servers, !OMB::conf_eager_of(DS),
    ensures
        OMB::conf_committed_log(DS.server_states[i].log, DS.server_states[i].commit_index),
        OMB::conf_srv_ok(OMB::init_config_of(DS), false, DS.server_states[i]),
        DS.server_states[i].commit_index <= DS.server_states[i].log.len(),
{
    assert(OLI::LogInvariants(DS));
    assert(OMB::MembershipInvariants(DS));
    assert(OMB::ConfCommitted(DS));
    assert(OMB::ConfIndexOk(DS));
}

/// What a restart from a node's state needs of its configuration, for a node that has loaded one.
pub proof fn lemma_plus_restart_global(p: PlusState, DS: OS::RaftDistributedState, i: int)
    requires
        sim_plus(p, DS), OI::RaftSafetyInvariant(DS), 0 <= i < p.ds.num_servers,
        OMB::loaded(DS.server_states[i]),
        p.ds.server_constants[i].init_config == p.ds.server_constants[0].init_config,
    ensures restart_global_ok(p.ds.server_states[i], p.ds.server_constants[i]),
{
    hide(OI::RaftSafetyInvariant);
    let s = p.ds.server_states[i];
    let c = p.ds.server_constants[i];
    let S = DS.server_states[i];
    assert(lifted(S, s));
    assert(S.log == lift_log(s.log));
    assert(DS.server_constants[0] == lift_c(p.ds.server_constants[0]));
    assert(!OMB::conf_eager_of(DS));
    lemma_or_conf_facts(DS, i);
    // K13
    assert forall|j1: int, j2: int| #![trigger conf_entry_rs(s.log, j1), conf_entry_rs(s.log, j2)]
        conf_entry_rs(s.log, j1) && conf_entry_rs(s.log, j2) && j1 < j2 implies s.commit_index >= j1 by {
        lemma_lift_change_nochange(s.log[j1 - 1].change);
        lemma_lift_change_nochange(s.log[j2 - 1].change);
        assert(S.log[j1 - 1] == lift_entry(s.log[j1 - 1]));
        assert(S.log[j2 - 1] == lift_entry(s.log[j2 - 1]));
        assert(OMB::is_conf_entry(S.log, j1) && OMB::is_conf_entry(S.log, j2));
    }
    // the configuration index
    let ci = s.conf_index;
    if ci > 0 {
        assert(OMB::is_conf_entry(S.log, ci));
        assert(S.log[ci - 1] == lift_entry(s.log[ci - 1]));
        lemma_lift_change_nochange(s.log[ci - 1].change);
        assert(s.log.take(ci).last() == s.log[ci - 1]);
    } else {
        assert(s.log.take(ci) =~= Seq::<R::LLogEntry>::empty());
    }
    // the configuration: the fold of the log to its index
    OMB::lemma_prefix_config_take(lift_c(c), S.log, ci);
    lemma_lift_log_take(s.log, ci);
    lemma_prefix_config_lift(c, s.log.take(ci));
}

/// A node's configuration halves are finite (RaftOR's `ConfigsInUniverse`: within the servers).
pub proof fn lemma_plus_configs_finite(p: PlusState, DS: OS::RaftDistributedState, i: int)
    requires sim_plus(p, DS), OI::RaftSafetyInvariant(DS), 0 <= i < p.ds.num_servers,
    ensures p.ds.server_states[i].config.finite(), p.ds.server_states[i].outgoing.finite(),
{
    hide(OI::RaftSafetyInvariant);
    let s = p.ds.server_states[i];
    let S = DS.server_states[i];
    assert(lifted(S, s));
    lemma_or_configs(DS, i);
    let r = Set::<int>::range(0, DS.num_servers);
    vstd::set_lib::lemma_int_range(0, DS.num_servers);
    assert(S.config =~= r.intersect(S.config));
    assert(S.outgoing =~= r.intersect(S.outgoing));
    assert(r.intersect(S.config).finite());
    assert(r.intersect(S.outgoing).finite());
}

proof fn lemma_or_configs(DS: OS::RaftDistributedState, i: int)
    requires OI::RaftSafetyInvariant(DS), 0 <= i < DS.num_servers,
    ensures
        DS.server_states[i].config.subset_of(Set::<int>::range(0, DS.num_servers)),
        DS.server_states[i].outgoing.subset_of(Set::<int>::range(0, DS.num_servers)),
{
    assert(OLI::LogInvariants(DS));
    assert(OMB::MembershipInvariants(DS));
    assert(OMB::ConfigsInUniverse(DS));
}

/// A node's commit index lies within its log (RaftOR's `CommitIndexBounded`).
pub proof fn lemma_plus_commit_bounded(p: PlusState, DS: OS::RaftDistributedState, i: int)
    requires sim_plus(p, DS), OI::RaftSafetyInvariant(DS), 0 <= i < p.ds.num_servers,
    ensures p.ds.server_states[i].commit_index <= p.ds.server_states[i].log.len(),
{
    hide(OI::RaftSafetyInvariant);
    let s = p.ds.server_states[i];
    let S = DS.server_states[i];
    assert(lifted(S, s));
    lemma_or_commit(DS, i);
}

proof fn lemma_or_commit(DS: OS::RaftDistributedState, i: int)
    requires OI::RaftSafetyInvariant(DS), 0 <= i < DS.num_servers,
    ensures DS.server_states[i].commit_index <= DS.server_states[i].log.len(),
{
    assert(OI::CommitIndexBounded(DS));
}

} // verus!

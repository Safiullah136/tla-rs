//! Port of openraft `openraft/src/engine/handler/establish_handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::engine::EngineConfig;
use crate::ports::openraft::proposer::Candidate;
use crate::ports::openraft::proposer::Leader;
use crate::ports::openraft::proposer::LeaderQuorumSet;
use crate::ports::openraft::proposer::LeaderState;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use vstd::prelude::*;

verus! {

/// Establish a leader for the Engine, when Candidate finishes voting stage.
pub struct EstablishHandler<'x>
{
    pub config: &'x mut EngineConfig,
    pub leader: &'x mut LeaderState,
}

impl<'x> EstablishHandler<'x>
{
    /// Consume the `candidate` state and establish a leader.
    pub(crate) fn establish(
        config: &mut EngineConfig,
        leader: &mut LeaderState,
        candidate: Candidate<LeaderQuorumSet>,
    ) -> (r: bool)   // [O3, T3] a returned `&mut` handle carries no contract (Verus): the caller re-fetches the leader from the field
        requires
            // [B row] the candidate holds this node's own uncommitted vote, at least its last log id's leader
            crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&candidate.vote.leader_id) == config.id,
            !candidate.vote.committed,
            match candidate.last_log_id { None => true, Some(l) => crate::ports::openraft::shims::verus_glue::is_ge(<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&candidate.vote.leader_id), &l.leader_id)) },
        ensures
            *old(leader) is None ==> r,   // [O4]
            r ==> ((*leader) matches Some(l) && (*l).wf() && (*l).transfer_to is None && (*l).committed_vote.leader_id == candidate.vote.leader_id && (*l).last_log_id == candidate.last_log_id
                && (*l).progress.quorum_set == candidate.quorum_set
                && (*l).clock_progress.quorum_set == (*l).progress.quorum_set   // [O4-7]
                && (forall|j: int| 0 <= j < (*l).progress.entries@.len() ==> (#[trigger] (*l).progress.entries@[j]).matching is None)   // [O4-3] its voters match nothing ([O8-3d] its learners too)
                && crate::ports::openraft::coupling::quorum::ids_from((*l).progress.entries@, <LeaderQuorumSet as crate::ports::openraft::quorum_set::QuorumSet>::ids_spec(&(*l).progress.quorum_set), candidate.learner_ids@)   // [contract audit, B row 13] every entry is a voter's or one of the candidate's learners
                && (*l).noop_log_id.leader_id == candidate.vote.leader_id   // [O4-7] the blank entry
                && match candidate.last_log_id { None => (*l).noop_log_id.index == 0, Some(x) => if x.leader_id == candidate.vote.leader_id { (*l).noop_log_id == x } else { (*l).noop_log_id.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index) } }),
            !r ==> *leader == *old(leader),
            *config == *old(config),
    {
        let vote = candidate.vote_ref().clone();

        crate::ports::openraft::shims::verus_glue::debug_assert_eq!(
            vote.leader_node_id(),
            &config.id,
            "it can only commit its own vote"
        );

        if let Some(l) = leader.as_ref() {
            #[allow(clippy::neg_cmp_op_on_partial_ord)]
            if !(vote.as_ref_vote() > l.committed_vote_ref().as_ref_vote()) {
                crate::ports::openraft::shims::tracing::warn_!(
                    "vote is not greater than current existing leader vote. Do not establish new leader and quit"
                );
                return false;
            }
        }

        proof { crate::ports::openraft::coupling::quorum::lemma_clone_qs(); broadcast use vstd::laws_cmp::group_laws_cmp; assert(<LeaderQuorumSet as crate::ports::openraft::quorum_set::QuorumSet>::ids_cond()); }   // [O4-3]; [contract audit, B row 13] the ids' order and copy
        let new_leader = candidate.into_leader();
        *leader = Some(Box::new(new_leader));

        true
    }
}

} // verus!

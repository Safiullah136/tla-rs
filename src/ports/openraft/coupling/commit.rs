//! [O4-3] V2 and the commit rule: what the leader's progress says against the spec's `match_index`, and the quorum
//! the progress accepts as the spec's `commit_quorum_ok`.

use vstd::prelude::*;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::quorum::{p_ge, lemma_vp_facts_log_id};
use crate::ports::openraft::quorum_set::{VecProgressEntry, QuorumSet};
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::type_config::alias::LogIdOf;

verus! {

/// A log id of the log stays one as the log grows (a leader's appends: the purged id, the held leaders and the term
/// are kept).
pub proof fn lemma_lid_in_grow(pre: RaftState, post: RaftState, m: LogIdOf)
    requires
        pre.lid_in(m),
        post.log_ids.purged == pre.log_ids.purged,
        post.log_ids.last_index_view() >= pre.log_ids.last_index_view(),
        post.log_ids.keeps_leaders(pre.log_ids),
        post.term_view() == pre.term_view(),
        post.universe() == pre.universe(),
    ensures
        post.lid_in(m),
{
    if post.log_ids.holds_index(m.index as int) {
        assert(pre.log_ids.holds_index(m.index as int));
    }
}

impl Engine {
    /// A new leader's progress (its voters match nothing) satisfies V2: nothing matched, and the accepted value is the
    /// bottom (no voter is at or above anything else, and the universe is no quorum of nobody).
    pub(crate) proof fn lemma_fresh_leader_ok(&self)
        requires
            self.leader is Some,
            self.leader.unwrap().progress.inv(),
            qs_static(self.leader.unwrap().progress.quorum_set, self.state.universe()),
            self.state.universe().contains(self.config.id),
            forall|j: int| 0 <= j < self.leader.unwrap().progress.voter_count ==> (#[trigger] self.leader.unwrap().progress.entries@[j]).matching is None,
        ensures
            self.leader_ok(),
    {
        let vp = self.leader.unwrap().progress;
        let u = self.state.universe();
        lemma_vp_facts_log_id();
        if vp.quorum_accepted is Some {
            let q = vp.quorum_accepted;
            assert(!p_ge(None::<LogIdOf>, q));
            assert(vp.voters_ge_with(-1, q, q) =~= Set::<u64>::empty()) by {
                broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
                assert(Set::<int>::range(0, vp.voter_count as int).filter(|j: int| p_ge(vp.pw(-1, q, j), q)) =~= Set::<int>::empty()) by {
                    assert forall|j: int| 0 <= j < vp.voter_count implies !p_ge(#[trigger] vp.pw(-1, q, j), q) by {
                        assert(vp.entries@[j].matching is None);
                    }
                }
            }
            let i = choose|i: int| 0 <= i < (*vp.quorum_set).configs.len() && (#[trigger] (*vp.quorum_set).configs[i])@ == u;
            assert(u.len() > 0) by { vstd::set_lib::lemma_set_empty_equivalency_len(u); }
            assert(!(*vp.quorum_set).configs[i].is_quorum_spec(Set::<u64>::empty())) by {
                assert(Set::<u64>::empty().intersect(u) =~= Set::<u64>::empty());
            }
            assert(!vp.quorum_set.is_quorum_spec(vp.voters_ge_with(-1, q, q)));
            assert(false);
        }
    }
}

} // verus!

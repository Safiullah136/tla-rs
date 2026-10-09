//! [O4-8] The replication stream's request builder (coupling.md §2.12): what a request's commit must be, and what the
//! committed channel gives.

use vstd::prelude::*;
use crate::ports::openraft::type_config::alias::{LogIdOf, LeaderIdOf};
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::quorum::p_gt;

verus! {

/// [O4-8] The core sent `c` on the committed channel while this node led at vote `v`: it ran a `ReplicateCommitted`
/// the Engine pushed at `v` (`try_commit_quorum_accepted`, after the share of `c` is recorded under `v`). Host row
/// K52 is what a read of the channel gives.
pub uninterp spec fn published(v: LeaderIdOf, c: LogIdOf) -> bool;

/// [O4-8] A request of the stream at vote `v` may carry the commit `c`: none, or one the leader of `v` published.
pub open spec fn stream_commit_ok(v: LeaderIdOf, c: Option<LogIdOf>) -> bool {
    c is None || published(v, c.unwrap())
}

/// [O4-8] A log id of the current vote's leader at or below the local commit (in log-id order) lies at or below it in
/// index: the local commit is a log id of this log, so its leader is at most the vote's, hence the same.
pub proof fn lemma_own_commit_index(st: RaftState, c: LogIdOf)
    requires
        st.commit_in(),
        st.universe().finite(),
        st.universe().contains(st.vote.data.leader_id.node_id),
        c.leader_id == st.vote.data.leader_id,
        st.vote.data.leader_id.term > 0,
        !p_gt(Some(c), st.io_state.apply_progress.accepted),
    ensures
        (c.index as int) <= st.commit_view(),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    assert(vstd::laws_cmp::obeys_cmp::<u64>());
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
    let u = st.universe();
    if let Some(a) = st.io_state.apply_progress.accepted {
        crate::ports::openraft::shims::verus_glue::lemma_log_id_order(a, c);
        assert(st.lid_in(a));
        if a.leader_id != c.leader_id {
            lemma_enc_order(u, c.leader_id.term, c.leader_id.node_id, a.leader_id.term, a.leader_id.node_id);
        }
    } else {
        assert(p_gt(Some(c), st.io_state.apply_progress.accepted));
    }
}

} // verus!

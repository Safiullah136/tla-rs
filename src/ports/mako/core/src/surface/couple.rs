// [A16 2026-10-17] The coupling of Mako's core: `ginv`, what the ghost log certifies at every
// step boundary. The log is a well-formed, fully closed group that refines the spec (`group_ok`,
// the library's), it replays to the state view, and beside it the facts the views need: no
// snapshot boundary term, no configured site is the "no vote" sentinel, a leader or candidate
// voted for itself, a candidate counts its own vote, every entry has a value and a term, and a
// leader's concrete match index never exceeds the spec's (`v2`). `fresh` is the constructor's
// state. Spec functions only. The index: `docs/ghost-log/mako/audit-surface.md`.

#[allow(unused_imports)]
use crate::*;
use vstd::prelude::*;
#[allow(unused_imports)]
use glr::protocol::Raft::types::*;
#[allow(unused_imports)]
use glr::protocol::Raft::raft::*;
#[allow(unused_imports)]
use glr::protocol::Raft::ghost_log::*;
#[allow(unused_imports)]
use glr::protocol::Raft::membership::*;
#[allow(unused_imports)]
use glr::protocol::Raft::ghost_log_compose::cluster_c;
#[allow(unused_imports)]
use super::views::*;
#[allow(unused_imports)]
use super::scope::*;
#[allow(unused_imports)]
use super::bindings::*;

verus! {

// The cluster theorem, instantiated (plan Phase 8's goal): n servers, each
// a core that keeps ginv, in an n-member configuration, at its own rank.
// Under any schedule of their ghost logs' segments that is causal -- the
// host contract (docs/verus/host-contract.md): the transport delivers only
// what a verified server's ghost log sent, and each server's segments run
// in its log's order -- the distributed model's safety invariant holds
// after every step: at most one leader per term, logs that match, committed
// entries never lost (glr ghost_log_compose.rs, theorem_compose_safety).
pub open spec fn cluster_logs<C>(cores: Seq<RaftCore<C>>) -> Seq<Seq<Entry>> {
    Seq::new(cores.len(), |i: int| cores[i].g_log_@)
}

impl<C> RaftCore<C> {
    // What the ghost log certifies at every step boundary, and the facts
    // the coupling keeps beside it: no snapshot boundary term (snapshots
    // are off under the gate, and only they write it), no configured site
    // is the "no vote" sentinel, and a leader or a candidate voted for
    // itself.
    pub open spec fn ginv(&self) -> bool {
        &&& group_ok(self.g_log_@, self.c_view())
        &&& fully_closed(self.g_log_@)
        &&& replay(self.g_log_@) == self.state_view()
        &&& self.snapterm_ == 0
        &&& !self.config_members_@.contains(RAFT_SERVER_INVALID_SITE_ID)
        &&& (!(self.role_view() is Follower) ==> self.vote_for_ == self.site_id_)
        &&& (self.role_view() is Candidate ==> self.votes_view().contains(self.my_rank()))
        &&& self.log_entries_ok()
        &&& self.v2()
    }

    // V2 (plan §4.3): a leader's match index for a follower never exceeds
    // the spec's (absent: 0), so the spec's quorum covers the exec's. The
    // exec raises it by max(); the spec writes it only when it rises past.
    pub open spec fn v2(&self) -> bool {
        self.is_leader_ ==> forall|o: int| 0 <= o < self.peers_.spec_len()
            ==> (#[trigger] self.peers_.spec_match(o)) as int
                <= match_of(self.match_view(), rank(self.config_members_@, self.peer_sites_@[o]))
    }

    // Every log entry's command has a value (bugs-found B16: the follower's
    // conflict scan reads a slot without one as absent), and its term is a
    // term (the handlers compare terms as u64).
    pub open spec fn log_entries_ok(&self) -> bool {
        forall|k: int| 0 <= k < self.raft_log_.view().len()
            ==> (#[trigger] self.raft_log_.view()[k]).spec_has_value()
                && self.raft_log_.view()[k].spec_term() >= 0
    }

    // A core as RaftCore::new builds it (ghost): the spec's initial state,
    // an empty ghost log, no configuration yet.
    pub open spec fn fresh(&self) -> bool {
        &&& self.g_log_@ == Seq::<Entry>::empty()
        &&& self.current_term_ == 0
        &&& !self.is_leader_
        &&& !self.election_in_progress_
        &&& self.vote_for_ == RAFT_SERVER_INVALID_SITE_ID
        &&& self.raft_log_.view().len() == 0
        &&& self.commit_index_ == 0
        &&& self.config_members_@.len() == 0
        &&& self.snapterm_ == 0
    }
}

} // verus!

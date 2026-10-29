// [A16 2026-10-17] The views of Mako's core: how the core's values read as the spec's. A site's
// rank in the sorted configuration (the spec's server id), a log entry as an `LLogEntry` through
// the uninterpreted `value_view` (the host contract's codec fidelity), the core as the spec's
// `LState` (`state_view`, generated from `view_schema.json` into `views_gen.rs` and read as
// `views.md`; the votes, match and next tables are read from the replay of the ghost log, the
// core's only history). Spec functions and the one axiom only; the proofs are in
// `coupling.rs`. The index: `docs/ghost-log/mako/audit-surface.md`.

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
use super::scope::*;
#[allow(unused_imports)]
use super::couple::*;
#[allow(unused_imports)]
use super::bindings::*;

verus! {

pub open spec fn rank(m: Seq<u16>, site: u16) -> int {
    if m.contains(site) {
        choose|k: int| 0 <= k < m.len() && m[k] == site
    } else {
        m.len() as int
    }
}

// The spec's match index for rank r (absent: 0).
pub open spec fn match_of(m: Map<u64, u64>, r: int) -> int {
    if m.contains_key(r as u64) { m[r as u64] as int } else { 0 }
}

// What a command means to the spec: uninterpreted, so every node reads a
// command the same way (the codec's fidelity is the host contract's).
pub uninterp spec fn value_view<C>(cmd: C) -> int;

pub open spec fn entry_view<C>(e: RaftEntry<C>) -> LLogEntry {
    LLogEntry {
        term: e.spec_term() as int,
        value: value_view(e.spec_cmd()),
        change: LConfChange::NoChange,
    }
}

/// Trusted (the host contract, host-contract.md §2 and §7): a command's value view survives a clone.
/// `value_view` is uninterpreted and `C: Clone` is the host's type, so this is a stated assumption
/// about the host's `Clone`, not a theorem.
#[verifier::external_body]
pub proof fn axiom_value_view_clone<C: Clone>(a: C, r: C)
    requires vstd::prelude::cloned::<C>(a, r),
    ensures value_view(r) == value_view(a),
{
}

impl<C> RaftCore<C> {
    // The cluster's size, this server's spec id, and the spec's constants
    // (the static configuration: every member is a voter).
    pub open spec fn n_view(&self) -> int {
        self.config_members_@.len() as int
    }

    pub open spec fn my_rank(&self) -> int {
        rank(self.config_members_@, self.site_id_)
    }

    pub open spec fn c_view(&self) -> LConstants {
        cluster_c(self.n_view(), Set::<int>::range(0, self.n_view()), self.my_rank())
    }

    // Leader; Candidate while a campaign of the current term runs; else
    // Follower.
    pub open spec fn role_view(&self) -> LServerRole {
        if self.is_leader_ {
            LServerRole::Leader
        } else if self.election_in_progress_ && self.election_term_ as int == self.current_term_ as int {
            LServerRole::Candidate
        } else {
            LServerRole::Follower
        }
    }

    pub open spec fn log_view(&self) -> Seq<LLogEntry> {
        self.raft_log_.view().map_values(|e: RaftEntry<C>| entry_view(e))
    }

    // [H 2026-10-15] The spec fields the core keeps no copy of -- the votes a
    // campaign holds, the leader's match and next tables -- are read from the
    // replay of the ghost log: the log is the core's only history (the
    // method's H; raft-rs's H1). They were three ghost caches before.
    pub open spec fn votes_view(&self) -> Set<int> {
        replay(self.g_log_@).votes_granted
    }

    pub open spec fn match_view(&self) -> Map<u64, u64> {
        replay(self.g_log_@).match_index
    }

    pub open spec fn next_view(&self) -> Map<u64, u64> {
        replay(self.g_log_@).next_index
    }

}

} // verus!

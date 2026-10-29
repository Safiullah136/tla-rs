//! Port of openraft `openraft/src/proposer/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! A proposer includes the Candidate(phase-1) state and Leader(phase-2) state.

pub(crate) mod candidate;
pub(crate) mod leader;
pub(crate) mod leader_state;

pub(crate) use candidate::Candidate;
pub(crate) use leader::Leader;
pub(crate) use leader_state::CandidateState;
pub(crate) use leader_state::LeaderQuorumSet;
pub(crate) use leader_state::LeaderState;
use vstd::prelude::*;

verus! {

} // verus!

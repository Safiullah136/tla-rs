//! Port of openraft `openraft/src/proposer/leader_state.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::sync::Arc;

use crate::ports::openraft::Membership;
use crate::ports::openraft::proposer::Candidate;
use crate::ports::openraft::proposer::Leader;
use crate::ports::openraft::type_config::alias::NodeIdOf;
use crate::ports::openraft::type_config::alias::NodeOf;

/// The quorum set type used by `Leader`.
pub(crate) type LeaderQuorumSet<C> = Arc<Membership<NodeIdOf<C>, NodeOf<C>>>;

pub(crate) type LeaderState<C> = Option<Box<Leader<C, LeaderQuorumSet<C>>>>;
pub(crate) type CandidateState<C> = Option<Candidate<C, LeaderQuorumSet<C>>>;

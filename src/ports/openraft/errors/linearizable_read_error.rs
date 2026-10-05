//! Port of openraft `openraft/src/errors/linearizable_read_error.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::TryAsRef;
use crate::ports::openraft::errors::ForwardToLeader;
use crate::ports::openraft::errors::QuorumNotEnough;

/// An error related to an is_leader request.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum LinearizableReadError<C>
where C: RaftTypeConfig
{
    /// This node is not the leader; request should be forwarded to the leader.
    ForwardToLeader(ForwardToLeader<C>),

    /// Cannot finish a request, such as elect or replicate, because a quorum is not available.
    QuorumNotEnough(QuorumNotEnough<C>),
}

impl<C> TryAsRef<ForwardToLeader<C>> for LinearizableReadError<C>
where C: RaftTypeConfig
{
    fn try_as_ref(&self) -> Option<&ForwardToLeader<C>> {
        match self {
            Self::ForwardToLeader(f) => Some(f),
            _ => None,
        }
    }
}

// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

impl<C> std::fmt::Display for LinearizableReadError<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ForwardToLeader(e) => std::fmt::Display::fmt(e, f),
            Self::QuorumNotEnough(e) => std::fmt::Display::fmt(e, f),
        }
    }
}

impl<C> std::error::Error for LinearizableReadError<C> where C: RaftTypeConfig {}

impl<C> From<ForwardToLeader<C>> for LinearizableReadError<C>
where C: RaftTypeConfig
{
    fn from(e: ForwardToLeader<C>) -> Self {
        Self::ForwardToLeader(e)
    }
}

impl<C> From<QuorumNotEnough<C>> for LinearizableReadError<C>
where C: RaftTypeConfig
{
    fn from(e: QuorumNotEnough<C>) -> Self {
        Self::QuorumNotEnough(e)
    }
}

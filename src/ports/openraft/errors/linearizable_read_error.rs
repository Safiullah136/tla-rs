//! Port of openraft `openraft/src/errors/linearizable_read_error.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::TryAsRef;
use crate::ports::openraft::errors::ForwardToLeader;
use crate::ports::openraft::errors::QuorumNotEnough;
use vstd::prelude::*;

verus! {

/// An error related to an is_leader request.
#[derive(Debug, Clone)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum LinearizableReadError
{
    /// This node is not the leader; request should be forwarded to the leader.
    ForwardToLeader(ForwardToLeader),

    /// Cannot finish a request, such as elect or replicate, because a quorum is not available.
    QuorumNotEnough(QuorumNotEnough),
}

impl TryAsRef<ForwardToLeader> for LinearizableReadError
{
    fn try_as_ref(&self) -> Option<&ForwardToLeader> {
        match self {
            Self::ForwardToLeader(f) => Some(f),
            _ => None,
        }
    }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::convert::FromSpecImpl<ForwardToLeader> for LinearizableReadError
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: ForwardToLeader) -> Self { arbitrary() }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::convert::FromSpecImpl<QuorumNotEnough> for LinearizableReadError
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: QuorumNotEnough) -> Self { arbitrary() }
}


// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

#[verifier::external]
impl std::fmt::Display for LinearizableReadError
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ForwardToLeader(e) => std::fmt::Display::fmt(e, f),
            Self::QuorumNotEnough(e) => std::fmt::Display::fmt(e, f),
        }
    }
}

impl std::error::Error for LinearizableReadError{}

impl From<ForwardToLeader> for LinearizableReadError
{
    fn from(e: ForwardToLeader) -> Self {
        Self::ForwardToLeader(e)
    }
}

impl From<QuorumNotEnough> for LinearizableReadError
{
    fn from(e: QuorumNotEnough) -> Self {
        Self::QuorumNotEnough(e)
    }
}

} // verus!

//! Port of openraft `openraft/src/raft/message/transfer_leader.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::fmt;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::VoteOf;
use vstd::prelude::*;

verus! {

/// A request to transfer leadership from the current leader to another node.
#[derive(Clone, Debug)]
#[derive(PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct TransferLeaderRequest
{
    /// The vote of the Leader that is transferring the leadership.
    pub(crate) from_leader: VoteOf,

    /// The assigned node to be the next Leader.
    pub(crate) to_node_id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,

    /// The last log id the `to_node_id` node should at least have to become Leader.
    pub(crate) last_log_id: Option<LogIdOf>,
}

impl TransferLeaderRequest
{
    /// Create a new transfer leader request.
    pub fn new(from: VoteOf, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, last_log_id: Option<LogIdOf>) -> Self {
        Self {
            from_leader: from,
            to_node_id: to,
            last_log_id,
        }
    }

    /// From which Leader the leadership is transferred.
    pub fn from_leader(&self) -> &VoteOf {
        &self.from_leader
    }

    /// To which node the leadership is transferred.
    pub fn to_node_id(&self) -> &<C as crate::ports::openraft::RaftTypeConfig>::NodeId {
        &self.to_node_id
    }

    /// The last log id on the `to_node_id` node should at least have to become Leader.
    ///
    /// This is the last log id on the Leader when the leadership is transferred.
    pub fn last_log_id(&self) -> Option<&LogIdOf> {
        self.last_log_id.as_ref()
    }
}

/// Result of a delivered transfer-leader request.
pub type TransferLeaderResponse = Result<(), TransferLeaderError>;

/// Non-fatal reason a transfer-leader request was rejected by the target node.
#[derive(Clone, Debug)]
#[derive(PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum TransferLeaderError
{
    /// The target observed a different vote before it could accept the transfer.
    VoteChanged {
        /// The leader vote carried by the transfer request.
        expected: VoteOf,
        /// The vote currently observed by the target.
        actual: VoteOf,
    },

    /// The target has not flushed the leader's expected log yet.
    LogNotFlushed {
        /// The last log id from the transferring leader.
        expected: Option<LogIdOf>,
        /// The target's local last log id.
        actual: Option<LogIdOf>,
    },
}

#[verifier::external]
impl fmt::Display for TransferLeaderRequest
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "(from_leader={}, to={}, last_log_id={})",
            self.from_leader,
            self.to_node_id,
            self.last_log_id.display()
        )
    }
}


// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

#[verifier::external]
impl fmt::Display for TransferLeaderError
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            // transfer_leader.rs:74
            Self::VoteChanged { expected, actual } => write!(
                f,
                "transfer leader rejected because vote changed; expected: {:?}, actual: {:?}",
                expected, actual
            ),
            // transfer_leader.rs:83
            Self::LogNotFlushed { expected, actual } => write!(
                f,
                "transfer leader rejected because log is not flushed; expected: {:?}, actual: {:?}",
                expected, actual
            ),
        }
    }
}

impl std::error::Error for TransferLeaderError{}

} // verus!

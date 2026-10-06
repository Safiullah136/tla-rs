//! Port of openraft `openraft/src/replication/replication_session_id.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt::Display;
use std::fmt::Formatter;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::type_config::alias::CommittedVoteOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// Uniquely identifies a replication session.
///
/// A replication session represents a set of replication streams from a leader to its followers.
/// For example, in a cluster of 3 nodes where node-1 is the leader, it maintains replication
/// streams to nodes {2,3}.
///
/// A replication session is uniquely identified by the leader's vote and the membership
/// configuration. When either changes, a new replication session is created.
///
/// See: [ReplicationSession](crate::ports::openraft::docs::data::replication_session)
#[derive(Debug, Clone)]
#[derive(PartialEq, Eq)]
pub(crate) struct ReplicationSessionId
{
    /// The Leader or Candidate this replication belongs to.
    pub(crate) leader_vote: CommittedVoteOf,

    /// The log id of the membership log this replication works for.
    pub(crate) membership_log_id: Option<LogIdOf>,
}

#[verifier::external]
impl Display for ReplicationSessionId
{
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "(leader_vote:{}, membership_log_id:{})",
            self.leader_vote,
            self.membership_log_id.display()
        )
    }
}

impl ReplicationSessionId
{
    pub(crate) fn new(vote: CommittedVoteOf, membership_log_id: Option<LogIdOf>) -> Self {
        Self {
            leader_vote: vote,
            membership_log_id,
        }
    }
}

} // verus!

//! Port of openraft `openraft/src/raft/linearizable_read/read_log_id.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;


use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::type_config::alias::CommittedLeaderIdOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// The least log ID through which a state machine must apply before linearizing a read.
///
/// This boundary is inclusive: the state machine must apply this log ID or a later one.
///
/// A read log ID is the maximum of the producing leader's no-op log ID and the local committed log
/// ID. Therefore, it belongs to the leadership that produced it, but the log entry itself may not
/// yet be committed or applied.
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Deserialize, serde::Serialize),
    serde(bound = "", transparent)
)]
pub struct ReadLogId
{
    pub log_id: LogIdOf,
}

impl Copy for ReadLogId
where
    LogIdOf: Copy,
{
}

#[verifier::external]
impl fmt::Display for ReadLogId
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.log_id.fmt(f)
    }
}

impl ReadLogId
{
    pub(crate) fn new(noop_log_id: LogIdOf, committed: Option<LogIdOf>) -> Self
        requires match committed { None => true, Some(c) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &noop_log_id) == Some(core::cmp::Ordering::Greater) ==> c.leader_id == noop_log_id.leader_id },
    {
        proof { if let Some(c) = committed { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(c, noop_log_id); } }
        let log_id = match committed {
            Some(committed) => std::cmp::max(noop_log_id.clone(), committed),
            None => noop_log_id.clone(),
        };

        crate::ports::openraft::shims::verus_glue::debug_assert_eq!(
            log_id.committed_leader_id(),
            noop_log_id.committed_leader_id(),
            "read log ID must belong to the producing leadership"
        );

        Self { log_id }
    }

    /// Rebuild a `ReadLogId` from a log ID previously produced by a leader.
    ///
    /// Use this on a follower to reconstruct the read log ID received through an
    /// application-defined wire format when implementing follower reads. The caller is
    /// responsible for the value originating from a leader, such as via
    /// [`LinearizeState::read_log_id()`]; this method does not verify it.
    ///
    /// [`LinearizeState::read_log_id()`]: crate::ports::openraft::raft::linearizable_read::LinearizeState::read_log_id
    pub fn from_log_id(log_id: LogIdOf) -> Self {
        Self { log_id }
    }

    /// Return the underlying log ID.
    pub fn log_id(&self) -> &LogIdOf {
        &self.log_id
    }

    /// Return the ID of the leadership that produced this read log ID.
    pub fn committed_leader_id(&self) -> &CommittedLeaderIdOf {
        self.log_id.committed_leader_id()
    }

    /// Return the log index of this read log ID.
    pub fn index(&self) -> u64 {
        self.log_id.index()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ports::openraft::engine::testing::UTConfig;
    use crate::ports::openraft::engine::testing::log_id;

    #[test]
    fn test_new() {
        let noop = log_id(2, 1, 2);

        let got = ReadLogId::<UTConfig>::new(noop, None);
        crate::ports::openraft::shims::verus_glue::assert_eq!(ReadLogId { log_id: noop }, got);

        let got = ReadLogId::<UTConfig>::new(noop, Some(log_id(1, 1, 3)));
        crate::ports::openraft::shims::verus_glue::assert_eq!(ReadLogId { log_id: noop }, got);

        let committed = log_id(2, 1, 4);
        let got = ReadLogId::<UTConfig>::new(noop, Some(committed));
        crate::ports::openraft::shims::verus_glue::assert_eq!(ReadLogId { log_id: committed }, got);
    }

    #[test]
    fn test_from_log_id() {
        let log_id = log_id(2, 1, 3);
        let got = ReadLogId::<UTConfig>::from_log_id(log_id);
        crate::ports::openraft::shims::verus_glue::assert_eq!(ReadLogId { log_id }, got);
    }

    #[test]
    fn test_accessors() {
        let log_id = log_id(2, 1, 3);
        let read_log_id = ReadLogId::<UTConfig>::new(log_id, None);

        crate::ports::openraft::shims::verus_glue::assert_eq!(&log_id, read_log_id.log_id());
        crate::ports::openraft::shims::verus_glue::assert_eq!(log_id.committed_leader_id(), read_log_id.committed_leader_id());
        crate::ports::openraft::shims::verus_glue::assert_eq!(log_id.index(), read_log_id.index());
    }
}

} // verus!

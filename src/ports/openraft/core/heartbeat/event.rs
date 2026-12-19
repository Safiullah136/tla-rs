//! Port of openraft `openraft/src/core/heartbeat/event.rs` (pinned: third_party/openraft.lock), monomorphized to `C`.
//! [O10-15] Seeded by hand (the struct verbatim); the `Clone`/`PartialEq`/`Eq` derives and the `Display` impl are
//! dropped (T1: only the host's worker and the tests use them), see docs/ghost-log/openraft/port-audit.md §17.

use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// The information for broadcasting a heartbeat.
#[derive(Debug)]
pub struct HeartbeatEvent
{
    /// The timestamp when this heartbeat is sent.
    ///
    /// The Leader uses this sending time to calculate the quorum acknowledge time, but not the
    /// receiving timestamp.
    pub time: InstantOf,

    /// The last known matching log id that has been confirmed replicated to the target follower.
    ///
    /// This is used as `prev_log_id` in heartbeat AppendEntries to ensure the follower has this
    /// log id, avoiding false conflict responses that could be misinterpreted as log reversion.
    pub matching: Option<LogIdOf>,

    /// The last known committed log id of the Leader.
    ///
    /// When there are no new logs to replicate, the Leader sends a heartbeat to replicate committed
    /// log id to followers to update their committed log id.
    pub cluster_committed: Option<LogIdOf>,
}

} // verus!

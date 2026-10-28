//! [O10-15] openraft `core/heartbeat/` (pinned: third_party/openraft.lock): the event a leader broadcasts to its
//! heartbeat workers (`event.rs`, ported) and the workers' handle (`handle.rs`, host code behind one contract, K row
//! 58: a worker sends, for the last event it read, `AppendEntries { vote: its leader's vote, prev_log_id: matching,
//! entries: [], leader_commit: cluster_committed }`, and it reads only events its own leadership broadcast).

pub(crate) mod event;

pub(crate) use event::HeartbeatEvent;

use crate::ports::openraft::config::Config;
use crate::ports::openraft::engine::Engine;
use vstd::prelude::*;

verus! {

/// [O10-15] Host: `core/heartbeat/handle.rs` `HeartbeatWorkersHandle` (one watch channel per follower's worker).
#[verifier::external_body]
pub struct HeartbeatWorkersHandle {
    _host: (),
}

impl HeartbeatWorkersHandle {
    /// [O10-15] Host: a handle with no workers (`HeartbeatWorkersHandle::new`; the core spawns them per leadership).
    #[verifier::external_body]
    pub(crate) fn new_host() -> Self {
        HeartbeatWorkersHandle { _host: () }
    }

    /// [O10-15, K row 58] Host: `HeartbeatWorkersHandle::broadcast`, each event sent on its target's channel. What it
    /// is handed is IOMatch's queue: the request each event becomes is a send the leader recorded
    /// (`coupling::heartbeat::hb_events_sent`, proved by the caller at the Engine `e` the events were built from).
    #[verifier::external_body]
    pub(crate) fn broadcast(&self, events: Vec<(u64, HeartbeatEvent)>, Ghost(e): Ghost<Engine>)
        requires crate::ports::openraft::coupling::heartbeat::hb_events_sent(e, events@),
    {
        unimplemented!("host: core/heartbeat/handle.rs broadcast")
    }
}

/// [O10-15] `Config::heartbeat_min_interval` (the accessor, verbatim in `config/mod.rs`).
pub assume_specification[ Config::heartbeat_min_interval ](c: &Config) -> u64;

} // verus!

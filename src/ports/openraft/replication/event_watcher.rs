//! Port of openraft `openraft/src/replication/event_watcher.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::replication::replicate::Replicate;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::WatchReceiverOf;
use vstd::prelude::*;

verus! {

#[derive(Clone)]
pub struct EventWatcher
{
    pub replicate_rx: WatchReceiverOf<Replicate>,
    pub committed_rx: WatchReceiverOf<Option<LogIdOf>>,

    pub io_accepted_rx: WatchReceiverOf<IOId>,
    pub io_submitted_rx: WatchReceiverOf<IOId>,
}

} // verus!

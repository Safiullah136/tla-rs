//! Port of openraft `openraft/src/engine/respond_command.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::engine::Respond;
use vstd::prelude::*;

verus! {

/// A respond waiting for an IO condition to be satisfied.
///
/// Stores the expected progress value that must be reached before sending the respond.
#[derive(Debug)]
pub(crate) struct PendingRespond<V>
{
    /// The expected progress value that must be reached before sending the respond.
    pub(crate) wait_for: V,
    pub(crate) respond: Respond,
}

impl<V> PendingRespond<V>
{
    pub(crate) fn new(wait_for: V, respond: Respond) -> Self {
        Self { wait_for, respond }
    }

    pub(crate) fn wait_for(&self) -> &V {
        &self.wait_for
    }

    pub(crate) fn into_respond(self) -> Respond {
        self.respond
    }
}

} // verus!

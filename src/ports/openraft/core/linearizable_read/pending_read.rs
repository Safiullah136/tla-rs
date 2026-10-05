//! Port of openraft `openraft/src/core/linearizable_read/pending_read.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::core::raft_msg::ClientReadTx;
use crate::ports::openraft::raft::linearizable_read::Linearizer;
use crate::ports::openraft::type_config::alias::InstantOf;

/// A linearizable read waiting for the quorum-acknowledgement clock to satisfy its threshold.
pub(crate) struct PendingRead
{
    /// The deadline for responding to this read request.
    pub(super) deadline: InstantOf,

    /// The Linearizer to send back to the client.
    pub(super) linearizer: Linearizer,

    /// The channel to send the linearizer back to the client.
    pub(super) response_tx: ClientReadTx,
}

impl PendingRead
{
    pub(crate) fn new(deadline: InstantOf, linearizer: Linearizer, response_tx: ClientReadTx) -> Self {
        Self {
            deadline,
            linearizer,
            response_tx,
        }
    }
}

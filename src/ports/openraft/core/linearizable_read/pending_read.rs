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
pub(crate) struct PendingRead<C>
where C: RaftTypeConfig
{
    /// The deadline for responding to this read request.
    pub(super) deadline: InstantOf<C>,

    /// The Linearizer to send back to the client.
    pub(super) linearizer: Linearizer<C>,

    /// The channel to send the linearizer back to the client.
    pub(super) response_tx: ClientReadTx<C>,
}

impl<C> PendingRead<C>
where C: RaftTypeConfig
{
    pub(crate) fn new(deadline: InstantOf<C>, linearizer: Linearizer<C>, response_tx: ClientReadTx<C>) -> Self {
        Self {
            deadline,
            linearizer,
            response_tx,
        }
    }
}

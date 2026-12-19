//! Port of openraft `openraft/src/storage/snapshot.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;


use crate::ports::openraft::base::OptionalSend;
use crate::ports::openraft::node::Node;
use crate::ports::openraft::node::NodeId;
use crate::ports::openraft::storage::SnapshotMeta;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

/// The data associated with the current snapshot.
#[derive(Debug, Clone)]
pub struct Snapshot<CLID, NID, N, SD>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
    N: Node,
    SD: OptionalSend + 'static,
{
    /// metadata of a snapshot
    pub meta: SnapshotMeta<CLID, NID, N>,

    /// A read handle to the associated snapshot.
    pub snapshot: SD,
}

impl<CLID, NID, N, SD> Snapshot<CLID, NID, N, SD>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
    N: Node,
    SD: OptionalSend + 'static,
{
    #[allow(dead_code)]
    pub(crate) fn new(meta: SnapshotMeta<CLID, NID, N>, snapshot: SD) -> Self {
        Self { meta, snapshot }
    }
}

#[verifier::external]
impl<CLID, NID, N, SD> fmt::Display for Snapshot<CLID, NID, N, SD>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
    N: Node,
    SD: OptionalSend + 'static,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Snapshot{{meta: {}}}", self.meta)
    }
}

} // verus!

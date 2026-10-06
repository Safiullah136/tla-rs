//! Port of openraft `openraft/src/vote/vote_status.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::committed::CommittedVote;
use crate::ports::openraft::vote::non_committed::UncommittedVote;
use vstd::prelude::*;

verus! {

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum VoteStatus<LID>
where LID: RaftLeaderId
{
    Committed(CommittedVote<LID>),
    Pending(UncommittedVote<LID>),
}

} // verus!

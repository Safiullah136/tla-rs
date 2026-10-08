//! [O4-8] The replication stream's request builder (coupling.md §2.12): what a request's commit must be, and what the
//! committed channel gives.

use vstd::prelude::*;
use crate::ports::openraft::type_config::alias::{LogIdOf, LeaderIdOf};

verus! {

/// [O4-8] The core sent `c` on the committed channel while this node led at vote `v`: it ran a `ReplicateCommitted`
/// the Engine pushed at `v` (`try_commit_quorum_accepted`, after the share of `c` is recorded under `v`). Host row
/// K52 is what a read of the channel gives.
pub uninterp spec fn published(v: LeaderIdOf, c: LogIdOf) -> bool;

/// [O4-8] A request of the stream at vote `v` may carry the commit `c`: none, or one the leader of `v` published.
pub open spec fn stream_commit_ok(v: LeaderIdOf, c: Option<LogIdOf>) -> bool {
    c is None || published(v, c.unwrap())
}

} // verus!

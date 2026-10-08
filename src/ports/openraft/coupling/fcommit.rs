//! [O4-4 (d)] The follower's commit at the carrier (coupling.md §2.9): the local commit the code computes from the
//! cluster commit and the accepted io, as the spec reads it.

use vstd::prelude::*;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;

verus! {

/// std's `min`: the first argument unless it is the greater.
pub open spec fn min_spec(x: Option<LogIdOf>, y: Option<LogIdOf>) -> Option<LogIdOf> {
    if <Option<LogIdOf> as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&x, &y) == core::cmp::Ordering::Greater { y } else { x }
}

/// `do_calculate_local_committed`: the smaller of the accepted and the cluster-committed log ids, when the accepted
/// io's vote is at least the cluster commit's; nothing otherwise.
pub open spec fn local_commit_spec(cc: Option<LogIOId>, acc: Option<IOId>) -> Option<LogIdOf> {
    match (cc, acc) {
        (Some(c), Some(IOId::Log(a))) =>
            if <crate::ports::openraft::type_config::alias::CommittedVoteOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a.committed_vote, &c.committed_vote) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) {
                min_spec(a.log_id, c.log_id)
            } else { None },
        _ => None,
    }
}

/// `MonotonicIncrease::try_update`: the greater of the current value and the new one.
pub open spec fn cc_after(cc: Option<LogIOId>, n: LogIOId) -> Option<LogIOId> {
    if <Option<LogIOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(n), &cc) == Some(core::cmp::Ordering::Greater) { Some(n) } else { cc }
}

} // verus!

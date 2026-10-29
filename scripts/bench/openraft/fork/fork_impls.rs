//! [O6 fork] Host code the port leaves out, which openraft's runtime calls. Each item is the pinned
//! original's, verbatim except for the monomorphized types (port-audit.md §13).
#![allow(unused_imports)]

use std::fmt;
use std::ops::RangeInclusive;

use crate::StorageError;
use crate::engine::LogIdList;
use crate::errors::ReplicationClosed;
use crate::log_id::raft_log_id::RaftLogId;
use crate::storage::RaftLogReader;
use crate::storage::RaftLogReaderExt;
use crate::type_config::alias::CommittedLeaderIdOf;
use crate::type_config::alias::LogIdOf;

/// `errors/replication_closed.rs`: the `thiserror` derive (`#[error("Replication is closed: {reason}")]`),
/// which the port drops (TO2).
impl fmt::Display for ReplicationClosed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Replication is closed: {}", self.reason)
    }
}

impl std::error::Error for ReplicationClosed {}

/// `engine/log_id_list.rs` `LogIdList::get_key_log_ids` (the async storage helper the port leaves out)
/// and `push_key_log_id` (private in the port's module), as free functions.
pub(crate) async fn get_key_log_ids<LR>(
    range: RangeInclusive<LogIdOf>,
    sto: &mut LR,
) -> Result<Vec<LogIdOf>, StorageError>
where
    LR: RaftLogReader + ?Sized,
{
    let first = range.start().clone();
    let last = range.end().clone();

    let mut res: Vec<LogIdOf> = vec![];

    // Recursion stack
    let mut stack = vec![(first, last)];

    loop {
        let Some((first, last)) = stack.pop() else {
            break;
        };

        // Case AA: Same leader for entire range - push the last
        if first.committed_leader_id() == last.committed_leader_id() {
            push_key_log_id(&mut res, last);
            continue;
        }

        // Two adjacent logs with different leader_id:
        // first is the last of leader A, last is the last of leader B (for this span)
        if first.index() + 1 == last.index() {
            push_key_log_id(&mut res, first);
            push_key_log_id(&mut res, last);
            continue;
        }

        // A*C cases:

        let mid_index = (first.index() + last.index()) / 2;
        let mid = sto.get_log_id(mid_index).await?;

        // Case AAC: boundary is between mid and last
        if first.committed_leader_id() == mid.committed_leader_id() {
            stack.push((mid, last));
            continue;
        }

        // Case ACC or ABC: search both halves.
        // - ACC: boundary in left half; right half finds where leader C actually ends
        // - ABC: boundaries in both halves
        stack.push((mid.clone(), last));
        stack.push((first, mid));
    }

    Ok(res)
}

fn push_key_log_id(res: &mut Vec<LogIdOf>, log_id: LogIdOf) {
    if let Some(last_ent) = res.last_mut()
        && last_ent.committed_leader_id() == log_id.committed_leader_id()
    {
        // Same leader: replace with the newer entry (which has greater or equal index)
        debug_assert!(
            log_id.index() >= last_ent.index(),
            "Binary search invariant violated: expected log_id.index({}) >= last_ent.index({})",
            log_id.index(),
            last_ent.index()
        );
        *last_ent = log_id;
        return;
    }

    // Different leader or empty result: push new entry
    res.push(log_id);
}

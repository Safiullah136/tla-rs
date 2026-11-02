//! Port of openraft `openraft/src/replication/inflight_append.rs` (pinned: third_party/openraft.lock), brought into
//! the tier by the F-O3 fix (branch `openraft-fix`): the one record type `InflightAppendQueue` keeps. Monomorphized
//! to the type config (T4); `C::now()` through the glue (T11); `Display` outside the region (T8).

use std::fmt;

use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// Tracks metadata for a single in-flight AppendEntries request.
///
/// Used by [`InflightAppendQueue`](`super::inflight_append_queue::InflightAppendQueue`)
/// to correlate responses with requests and measure round-trip time.
#[derive(Debug, Clone)]
pub(crate) struct InflightAppend
{
    /// The time when the AppendEntries request was created.
    pub(crate) sending_time: InstantOf,

    /// The log id immediately before the entries in this request.
    pub(crate) prev_log_id: Option<LogIdOf>,

    /// The last log id included in this request.
    pub(crate) last_log_id: Option<LogIdOf>,

    /// [fix, F-O3] Whether the response to this request has arrived. A stream returns one response per
    /// request, in request order, so a response answers the oldest unanswered request.
    pub(crate) answered: bool,
}

impl InflightAppend
{
    pub(crate) fn new(prev_log_id: Option<LogIdOf>, last_log_id: Option<LogIdOf>) -> (r: Self)
        ensures r.prev_log_id == prev_log_id, r.last_log_id == last_log_id, !r.answered,
    {
        Self {
            sending_time: crate::ports::openraft::shims::verus_glue::now(),   // [T11]
            prev_log_id,
            last_log_id,
            answered: false,   // [fix, F-O3]
        }
    }
}

} // verus!

#[verifier::external]
impl fmt::Display for InflightAppend
{
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(
            f,
            "InflightAppend{{sending_time:{:?}, prev_log_id:{:?}, last_log_id:{:?}}}",
            self.sending_time, self.prev_log_id, self.last_log_id
        )
    }
}

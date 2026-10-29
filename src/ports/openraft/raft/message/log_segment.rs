//! Port of openraft `openraft/src/raft/message/log_segment.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::fmt;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::display_more::DisplaySliceExt;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// A contiguous segment of log entries, anchored by the entry immediately preceding it.
///
/// - `prev_log_id`: the log id of the entry just before this segment; `None` means the segment
///   starts at the very beginning of the log.
/// - `entries`: the entries in this segment, each consecutive to the previous.
pub struct LogSegment {
    pub prev_log_id: Option<LogIdOf>,
    pub entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>,
}

impl LogSegment {
    pub fn new(prev_log_id: Option<LogIdOf>, entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>) -> (r: Self)
        ensures r.prev_log_id == prev_log_id, r.entries == entries,
    {
        Self { prev_log_id, entries }
    }

    /// The log id of the last entry, or `prev_log_id` if empty (`last`'s value).
    pub open spec fn seg_last(&self) -> Option<LogIdOf> {
        if self.entries@.len() > 0 { Some(self.entries@.last().log_id) } else { self.prev_log_id }
    }

    /// Returns the log id of the last entry in this segment, or `prev_log_id` if empty.
    pub fn last(&self) -> (r: Option<LogIdOf>)
        ensures r == self.seg_last(),
    {
        // [O10-10, T3] `self.entries.last().map(|e| e.log_id()).or_else(|| self.prev_log_id.clone())` written out:
        // the closures have no spec
        let n = self.entries.len();
        if n > 0 { Some(self.entries[n - 1].log_id()) } else { self.prev_log_id }
    }
}

#[verifier::external]
impl fmt::Display for LogSegment
where <C as crate::ports::openraft::RaftTypeConfig>::Entry: fmt::Display
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "prev:{}, entries:{}",
            self.prev_log_id.display(),
            self.entries.display()
        )
    }
}

#[cfg(test)]
#[verifier::external]
mod tests {
    use super::*;
    use crate::ports::openraft::engine::testing::log_id;
    use crate::ports::openraft::engine::testing::blank_ent;

    type Seg = LogSegment;

    #[test]
    fn test_last_empty_no_prev() {
        let seg = Seg::new(None, vec![]);
        assert_eq!(None, seg.last());
    }

    #[test]
    fn test_last_empty_with_prev() {
        let seg = Seg::new(Some(log_id(1, 1, 5)), vec![]);
        assert_eq!(Some(log_id(1, 1, 5)), seg.last());
    }

    #[test]
    fn test_last_with_entries() {
        let seg = Seg::new(Some(log_id(1, 1, 5)), vec![
            blank_ent(2, 1, 6),
            blank_ent(2, 1, 7),
        ]);
        assert_eq!(Some(log_id(2, 1, 7)), seg.last());
    }

    #[test]
    fn test_display() {
        let seg = Seg::new(Some(log_id(1, 1, 5)), vec![blank_ent(2, 1, 6)]);
        assert_eq!("prev:T1-N1.5, entries:[T2-N1.6:blank]", seg.to_string());
    }
}

} // verus!

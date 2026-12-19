//! Port of openraft `openraft/src/log_id/log_index_option_ext.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.


use vstd::prelude::*;

verus! {
/// This helper trait extracts information from an `Option<LogIndex>`.
///
/// In openraft, `LogIndex` is a `u64`.
pub trait LogIndexOptionExt {
    /// Return the next log index.
    ///
    /// If self is `None`, it returns 0.
    spec fn next_index_spec(&self) -> u64;

    fn next_index(&self) -> (r: u64)
        ensures r == self.next_index_spec();

    /// Return the previous log index.
    ///
    /// If self is `None`, it panics.
    /// [O3] `prev_index` aborts on `None`: available only when there is a value
    spec fn has_prev(&self) -> bool;

    fn prev_index(&self) -> Self where Self: Sized
        requires self.has_prev();
}

impl LogIndexOptionExt for Option<u64> {
    open spec fn next_index_spec(&self) -> u64 { match self { None => 0, Some(v) => crate::ports::openraft::shims::verus_glue::succ_spec(*v) } }

    open spec fn has_prev(&self) -> bool { self is Some }

    fn next_index(&self) -> (r: u64)
        ensures r == self.next_index_spec(),
    {
        match self {
            None => 0,
            Some(v) => crate::ports::openraft::shims::verus_glue::succ(*v),
        }
    }

    fn prev_index(&self) -> Self {
        match self {
            None => {
                proof { assert(self.has_prev()); }   // [O3] the precondition excludes this arm
                crate::ports::openraft::shims::verus_glue::panic!("None has no previous value");
            }
            Some(v) => {
                if *v == 0 {
                    None
                } else {
                    Some(*v - 1)
                }
            }
        }
    }
}

} // verus!

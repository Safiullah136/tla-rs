//! Port of openraft `openraft/src/vote/raft_term/raft_term_impls.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::vote::RaftTerm;
use vstd::prelude::*;

verus! {

/// Implement RaftTerm for types that infallibly convert to u64.
macro_rules! impl_raft_term_infallible {
    ($($t:ty),*) => {
        $(
            impl RaftTerm for $t {
                fn next(&self) -> Self {
                    self + 1
                }

                fn as_u64(&self) -> Option<u64> {
                    Some((*self).into())
                }
            }
        )*
    }
}

/// Implement RaftTerm for types that may fail to convert to u64.
macro_rules! impl_raft_term_fallible {
    ($($t:ty),*) => {
        $(
            impl RaftTerm for $t {
                fn next(&self) -> Self {
                    self + 1
                }

                fn as_u64(&self) -> Option<u64> {
                    (*self).try_into().ok()
                }
            }
        )*
    }
}

impl RaftTerm for u64 {
    fn next(&self) -> (r: Self)
        ensures r == crate::ports::openraft::shims::verus_glue::succ_spec(*self),
    {
        crate::ports::openraft::shims::verus_glue::succ(*self)
    }

    fn as_u64(&self) -> Option<u64> {
        Some((*self).into())
    }
}

#[cfg(any())]   // [O6] upstream test not run in the port: needs `RaftTerm` over several integer types (the port keeps u64)
mod tests {
    use super::*;

    #[test]
    fn test_raft_term_impls() {
        // Test unsigned integers
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_u8.next(), 2_u8);
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_u16.next(), 2_u16);
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_u32.next(), 2_u32);
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_u64.next(), 2_u64);
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_u128.next(), 2_u128);

        // Test signed integers
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_i8.next(), 2_i8);
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_i16.next(), 2_i16);
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_i32.next(), 2_i32);
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_i64.next(), 2_i64);
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_i128.next(), 2_i128);

        // Test default values
        crate::ports::openraft::shims::verus_glue::assert_eq!(u8::default().next(), 1_u8);
        crate::ports::openraft::shims::verus_glue::assert_eq!(u64::default().next(), 1_u64);
        crate::ports::openraft::shims::verus_glue::assert_eq!(i64::default().next(), 1_i64);

        // Test boundary cases
        crate::ports::openraft::shims::verus_glue::assert_eq!(254_u8.next(), 255_u8);
    }

    #[test]
    fn test_as_u64() {
        // Infallible conversions
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_u8.as_u64(), Some(1));
        crate::ports::openraft::shims::verus_glue::assert_eq!(255_u8.as_u64(), Some(255));
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_u16.as_u64(), Some(1));
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_u32.as_u64(), Some(1));
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_u64.as_u64(), Some(1));
        crate::ports::openraft::shims::verus_glue::assert_eq!(u64::MAX.as_u64(), Some(u64::MAX));

        // Fallible conversions - positive values
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_i8.as_u64(), Some(1));
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_i64.as_u64(), Some(1));
        crate::ports::openraft::shims::verus_glue::assert_eq!(1_u128.as_u64(), Some(1));

        // Fallible conversions - negative values return None
        crate::ports::openraft::shims::verus_glue::assert_eq!((-1_i8).as_u64(), None);
        crate::ports::openraft::shims::verus_glue::assert_eq!((-1_i64).as_u64(), None);

        // Fallible conversions - overflow returns None
        crate::ports::openraft::shims::verus_glue::assert_eq!((u64::MAX as u128 + 1).as_u64(), None);
    }
}

} // verus!

//! Port of quorum-set 0.2.0 `src/quorum/quorum_set.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::collections::BTreeSet;
use std::sync::Arc;

#[cfg(doc)]
use crate::ports::openraft::quorum_set::QuorumTree;
#[cfg(doc)]
use crate::ports::openraft::quorum_set::VecProgress;
#[cfg(doc)]
use crate::ports::openraft::quorum_set::verify_intersection;
use vstd::prelude::*;

verus! {

/// Common interface for every quorum rule supported by this crate.
///
/// A quorum is a collection of nodes that a read or write operation in a distributed system has to
/// contact. See: <http://web.mit.edu/6.033/2005/wwwdocs/quorum_note.html>
///
/// Every implementation must follow three rules:
///
/// - Upward-closed: adding IDs to an accepted quorum keeps it accepted. [`VecProgress`] and
///   [`verify_intersection`] rely on this rule.
/// - Closed over [`ids()`](Self::ids): an ID that `ids()` does not yield never changes the result
///   of [`is_quorum()`](Self::is_quorum). [`verify_intersection`] enumerates only the IDs that
///   `ids()` yields, so it relies on this rule.
/// - Duplicate-safe: an ID that appears more than once in the `is_quorum()` input counts once, so
///   callers may pass an iterator with repeats.
///
/// The crate provides implementations for flat majority sets, joint quorum sets, and hierarchical
/// [`QuorumTree`] rules.
pub trait QuorumSet {
    /// Node ID type in this quorum set.
    type Id;

    /// Iterator over every voter ID tracked by this quorum set.
    ///
    /// Implementations that combine multiple sub-rules return each ID once.
    /// Return `true` if the candidate IDs satisfy this quorum rule.
    ///
    /// Repeated IDs count once, and IDs that [`ids()`](Self::ids) does not yield are ignored.
    fn is_quorum<'a, I>(&self, ids: I) -> bool
    where
        Self::Id: 'a,
        I: Iterator<Item = &'a Self::Id> + Clone;

    /// Return all voter IDs in this quorum set.
    fn ids(&self) -> BTreeSet<Self::Id>;
}

impl<T> QuorumSet for Arc<T>
where T: QuorumSet
{
    type Id = T::Id;

    fn is_quorum<'a, I>(&self, ids: I) -> bool
    where
        Self::Id: 'a,
        I: Iterator<Item = &'a Self::Id> + Clone,
    {
        self.as_ref().is_quorum(ids)
    }

    fn ids(&self) -> BTreeSet<Self::Id> {
        self.as_ref().ids()
    }
}

} // verus!

//! Port of openraft `openraft/src/raft_state/io_state/io_progress.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::error::Error;
use std::fmt;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::validit::Validate;
use crate::ports::openraft::shims::validit::less_equal;
use vstd::prelude::*;

verus! {

/// Tracks the progress of I/O operations through three stages: accepted, submitted, and flushed.
///
/// `T`: A totally ordered type representing the I/O operation identifier (e.g., [`LogIOId`]).
///
/// Invariant: `flushed <= submitted <= accepted`
///
/// For a comprehensive explanation of the three-stage tracking and examples, see:
/// [Log I/O Progress](crate::ports::openraft::docs::data::log_io_progress).
///
/// [`LogIOId`]: crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId
#[derive(Debug, Clone)]
#[derive(PartialEq, Eq)]
pub struct IOProgress<T>
where T: PartialOrd + fmt::Debug
{
    /// The highest I/O operation accepted by RaftCore for execution.
    ///
    /// An accepted I/O will eventually be submitted and flushed.
    pub accepted: Option<T>,

    /// The highest I/O operation submitted to the storage layer.
    ///
    /// Set before submitting an I/O in RaftCore. Within the same task, seeing this
    /// set to `v` guarantees I/O `v` has been submitted; no such guarantee exists
    /// for other tasks due to potential reordering.
    pub submitted: Option<T>,

    /// The highest I/O operation confirmed as durably persisted.
    pub flushed: Option<T>,

    pub id: String,
    pub name: &'static str,
}

#[verifier::external]
impl<T> Validate for IOProgress<T>
where T: PartialOrd + fmt::Debug
{
    fn validate(&self) -> Result<(), Box<dyn Error>> {
        less_equal!(&self.flushed, &self.submitted);
        less_equal!(&self.submitted, &self.accepted);
        Ok(())
    }
}

#[verifier::external]
impl<T> fmt::Display for IOProgress<T>
where
    T: PartialOrd + fmt::Debug,
    T: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "id={:<2} {:>7}:(flushed/submitted:({}, {}], accepted: {})",
            self.id,
            self.name,
            self.flushed.display(),
            self.submitted.display(),
            self.accepted.display(),
        )
    }
}

impl<T> IOProgress<T>
where
    T: PartialOrd + fmt::Debug,
    T: fmt::Display,
{
    /// Create a new IOProgress with all cursors synchronized to the same value.
    ///
    /// Used for initialization or snapshot installation to align all IO tracking.
    pub(crate) fn new_synchronized(v: Option<T>, id: String, name: &'static str) -> Self
    where T: Clone {
        Self {
            accepted: v.clone(),
            submitted: v.clone(),
            flushed: v.clone(),
            id,
            name,
        }
    }

    pub(crate) fn set_id(&mut self, id: String) {
        self.id = id;
    }

    /// Update the `accept` cursor of the I/O progress.
    ///
    /// Enforces strict monotonicity - panics in debug mode if updates arrive out of order.
    pub(crate) fn accept(&mut self, new_accepted: T)
        requires crate::ports::openraft::shims::verus_glue::cursor_le::<T>(old(self).accepted, new_accepted),
        ensures self.accepted == Some(new_accepted), self.submitted == old(self).submitted, self.flushed == old(self).flushed,
    {
        crate::ports::openraft::shims::tracing::debug!("RAFT_io    {}; new_accepted: {}", self, new_accepted);
        Self::advance(&mut self.accepted, "accepted", new_accepted);
        crate::ports::openraft::shims::tracing::debug!("RAFT_io    {}", self);
    }

    /// Update the `submit` cursor of the I/O progress.
    ///
    /// Enforces strict monotonicity - panics in debug mode if updates arrive out of order.
    pub(crate) fn submit(&mut self, new_submitted: T)
        requires crate::ports::openraft::shims::verus_glue::cursor_le::<T>(old(self).submitted, new_submitted),
        ensures self.submitted == Some(new_submitted), self.accepted == old(self).accepted, self.flushed == old(self).flushed,
    {
        crate::ports::openraft::shims::tracing::debug!("RAFT_io    {}; new_submitted: {}", self, new_submitted);
        Self::advance(&mut self.submitted, "submitted", new_submitted);
        crate::ports::openraft::shims::tracing::debug!("RAFT_io    {}", self);
    }

    /// Update the `flush` cursor of the I/O progress.
    ///
    /// Enforces strict monotonicity - panics in debug mode if updates arrive out of order.
    /// Use [`Self::try_flush`] to tolerate out-of-order I/O completion notifications.
    pub(crate) fn flush(&mut self, new_flushed: T)
        requires crate::ports::openraft::shims::verus_glue::cursor_le::<T>(old(self).flushed, new_flushed),
        ensures self.flushed == Some(new_flushed), self.accepted == old(self).accepted, self.submitted == old(self).submitted,
    {
        crate::ports::openraft::shims::tracing::debug!("RAFT_io    {}; new_flushed: {}", self, new_flushed);
        Self::advance(&mut self.flushed, "flushed", new_flushed);
        crate::ports::openraft::shims::tracing::debug!("RAFT_io    {}", self);
    }

    /// Move one cursor forward to `new_value`.
    ///
    /// `stage` names the cursor in the assertion message, e.g. `"accepted"`.
    fn advance(cursor: &mut Option<T>, stage: &str, new_value: T)
        requires crate::ports::openraft::shims::verus_glue::cursor_le::<T>(*old(cursor), new_value),
        ensures *cursor == Some(new_value),
    {
        if true {
            crate::ports::openraft::shims::verus_glue::assert!(
                match cursor.as_ref() { None => true, Some(current) => current <= &new_value },
                "expect {}:{} < new_{}:{}",
                stage,
                cursor.display(),
                stage,
                new_value,
            );
        }

        *cursor = Some(new_value);
    }

    /// Conditionally update all three cursors (accepted, submitted, flushed) to the same value.
    ///
    /// Each cursor is only updated if it is behind the given value, ensuring monotonic progress.
    /// This is primarily used when snapshot building completes asynchronously - the snapshot
    /// progress may have already advanced through normal operations while the snapshot was being
    /// built, so we only update cursors that are actually behind.
    pub(crate) fn try_update_all(&mut self, value: T)
    where T: Clone
        requires <T as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(), crate::ports::openraft::shims::verus_glue::clone_is_identity::<T>(),
    {
        if self.accepted.as_ref() < Some(&value) {
            self.accept(value.clone());
        }
        if self.submitted.as_ref() < Some(&value) {
            self.submit(value.clone());
        }
        if self.flushed.as_ref() < Some(&value) {
            self.flush(value.clone());
        }

        crate::ports::openraft::shims::tracing::debug!("RAFT_io    {}", self);
    }

    /// Conditionally update the `accept` cursor if the new value is greater.
    #[allow(dead_code)]
    pub(crate) fn try_accept(&mut self, new_accepted: T)
        requires <T as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
    {
        if self.accepted.as_ref() < Some(&new_accepted) {
            self.accept(new_accepted);
        }
    }

    /// Conditionally update the `submit` cursor if the new value is greater.
    #[allow(dead_code)]
    pub(crate) fn try_submit(&mut self, new_submitted: T)
        requires <T as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
    {
        if self.submitted.as_ref() < Some(&new_submitted) {
            self.submit(new_submitted);
        }
    }

    /// Conditionally update the `flush` cursor if the new value is greater.
    pub(crate) fn try_flush(&mut self, new_flushed: T)
        requires <T as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
        ensures self.accepted == old(self).accepted, self.submitted == old(self).submitted,
    {
        if self.flushed.as_ref() < Some(&new_flushed) {
            self.flush(new_flushed);
        }
    }

    pub(crate) fn accepted(&self) -> (r: Option<&T>)
        ensures match r { Some(x) => self.accepted == Some(*x), None => self.accepted is None },
    {
        self.accepted.as_ref()
    }

    // Not used until Command reorder is implemented.
    #[allow(dead_code)]
    pub(crate) fn submitted(&self) -> (r: Option<&T>)
        ensures match r { Some(x) => self.submitted == Some(*x), None => self.submitted is None },
    {
        self.submitted.as_ref()
    }

    pub(crate) fn flushed(&self) -> (r: Option<&T>)
        ensures match r { Some(x) => self.flushed == Some(*x), None => self.flushed is None },
    {
        self.flushed.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_monotonic_updates() {
        let mut progress = IOProgress::new_synchronized(Some(10), 1, "test");

        // Monotonic updates should work
        progress.accept(11);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&11), progress.accepted());

        progress.submit(11);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&11), progress.submitted());

        progress.try_flush(11);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&11), progress.flushed());
    }

    #[test]
    #[should_panic(expected = "expect accepted:11 < new_accepted:10")]
    fn test_accept_enforces_strict_monotonicity() {
        let mut progress = IOProgress::new_synchronized(Some(10), 1, "test");
        progress.accept(11);
        progress.accept(10); // Should panic - out of order
    }

    #[test]
    #[should_panic(expected = "expect submitted:11 < new_submitted:10")]
    fn test_submit_enforces_strict_monotonicity() {
        let mut progress = IOProgress::new_synchronized(Some(10), 1, "test");
        progress.submit(11);
        progress.submit(10); // Should panic - out of order
    }

    #[test]
    fn test_flush_tolerates_out_of_order() {
        let mut progress = IOProgress::new_synchronized(Some(10), 1, "test");

        // Flush uses conditional update logic
        progress.try_flush(11);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&11), progress.flushed());

        // Out-of-order flush is ignored
        progress.try_flush(7);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&11), progress.flushed()); // Remains 11, doesn't revert to 7
    }

    #[test]
    fn test_try_update_all() {
        let mut progress = IOProgress::new_synchronized(Some(10), 1, "test");
        progress.try_update_all(15);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.accepted());
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.submitted());
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.flushed());

        // Try update with smaller value - should not update
        progress.try_update_all(12);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.accepted());
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.submitted());
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.flushed());
    }

    #[test]
    fn test_try_accept() {
        let mut progress = IOProgress::new_synchronized(Some(10), 1, "test");

        // Update with greater value - should update
        progress.try_accept(15);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.accepted());

        // Update with smaller value - should not update
        progress.try_accept(12);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.accepted());

        // Update with equal value - should not update
        progress.try_accept(15);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.accepted());

        // Update with greater value again - should update
        progress.try_accept(20);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&20), progress.accepted());
    }

    #[test]
    fn test_try_submit() {
        let mut progress = IOProgress::new_synchronized(Some(10), 1, "test");

        // Update with greater value - should update
        progress.try_submit(15);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.submitted());

        // Update with smaller value - should not update
        progress.try_submit(12);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.submitted());

        // Update with equal value - should not update
        progress.try_submit(15);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.submitted());

        // Update with greater value again - should update
        progress.try_submit(20);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&20), progress.submitted());
    }

    #[test]
    fn test_try_flush() {
        let mut progress = IOProgress::new_synchronized(Some(10), 1, "test");

        // Update with greater value - should update
        progress.try_flush(15);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.flushed());

        // Update with smaller value - should not update
        progress.try_flush(12);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.flushed());

        // Update with equal value - should not update
        progress.try_flush(15);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&15), progress.flushed());

        // Update with greater value again - should update
        progress.try_flush(20);
        crate::ports::openraft::shims::verus_glue::assert_eq!(Some(&20), progress.flushed());
    }
}

} // verus!

//! Port of openraft `openraft/src/batch/batch_trait.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::OptionalSend;

/// Trait defining the interface for a batch container.
///
/// A `Batch` is a collection that can be created from an iterator,
/// extended with new elements, iterated over, and viewed as a slice.
/// The default implementation is [`InlineBatch`](`super::InlineBatch`),
/// backed by `SmallVec<[T; 1]>`.
pub trait Batch<T>:
    AsRef<[T]> + Extend<T> + IntoIterator<Item = T, IntoIter: OptionalSend> + FromIterator<T> + OptionalSend
{
    /// Creates a `Batch` from any iterable.
    fn of(items: impl IntoIterator<Item = T>) -> Self {
        items.into_iter().collect()
    }

    /// Returns the number of elements.
    fn len(&self) -> usize {
        self.as_ref().len()
    }

    /// Returns `true` if the batch contains no elements.
    fn is_empty(&self) -> bool {
        self.as_ref().is_empty()
    }

    /// Returns a reference to the last element, or `None` if empty.
    fn last(&self) -> Option<&T> {
        self.as_ref().last()
    }
}

impl<T, B> Batch<T> for B where B: AsRef<[T]> + Extend<T> + IntoIterator<Item = T, IntoIter: OptionalSend> + FromIterator<T> + OptionalSend
{}

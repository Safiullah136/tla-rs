//! Port of openraft `openraft/src/storage/v2/entry_responder.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::raft::responder::core_responder::CoreResponder;
use crate::ports::openraft::storage::v2::apply_responder::ApplyResponder;
use crate::ports::openraft::storage::v2::apply_responder_inner::ApplyResponderInner;
use crate::ports::openraft::type_config::alias::EntryOf;

pub type EntryResponder = (EntryOf, Option<ApplyResponder>);

/// Internal builder for constructing [`EntryResponder`] tuples.
///
/// This struct optimizes memory usage by storing the entry and responder separately,
/// avoiding duplication of log_id and membership data (which are already in the entry).
/// The [`ApplyResponder`] is constructed lazily when [`into_parts()`](Self::into_parts)
/// is called.
///
/// This is an internal implementation detail. User code works with the public
/// [`EntryResponder`] type alias directly.
pub(crate) struct EntryResponderBuilder {
    pub(crate) entry: <C as crate::ports::openraft::RaftTypeConfig>::Entry,
    pub(crate) responder: Option<CoreResponder>,
}

impl EntryResponderBuilder {
    /// Consume this item and return the entry and optional responder.
    ///
    /// Returns `None` for the responder when this entry has no client waiting for a response
    /// (e.g., entries being applied on followers).
    ///
    /// This method extracts the log_id and membership from the entry to construct
    /// the appropriate [`ApplyResponder`] wrapper when a responder is present.
    pub(crate) fn into_parts(self) -> (<C as crate::ports::openraft::RaftTypeConfig>::Entry, Option<ApplyResponder>) {
        let responder = match self.responder {
            None => return (self.entry, None),
            Some(r) => r,
        };

        let log_id = self.entry.log_id();
        let membership = self.entry.get_membership();

        let inner = match membership {
            Some(membership) => ApplyResponderInner::Membership {
                log_id,
                membership,
                responder,
            },
            None => ApplyResponderInner::Normal { log_id, responder },
        };

        (self.entry, Some(ApplyResponder { inner }))
    }
}

impl std::fmt::Display for EntryResponderBuilder {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "EntryResponderBuilder(log_id={}, has_responder={}, has_membership={})",
            self.entry.log_id(),
            self.responder.is_some(),
            self.entry.get_membership().is_some()
        )
    }
}

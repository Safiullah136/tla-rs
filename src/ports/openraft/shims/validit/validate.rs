//! Port of validit 0.2.6 `src/validate.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::error::Error;

/// Defines how to validate variable internal state.
///
/// See [crate level documentation](crate) for more details.
pub trait Validate {
    /// Validate the internal state.
    fn validate(&self) -> Result<(), Box<dyn Error>>;
}

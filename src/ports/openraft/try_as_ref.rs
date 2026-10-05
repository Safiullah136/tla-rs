//! Port of openraft `openraft/src/try_as_ref.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

/// Similar to [`AsRef<T>`], it does a cheap reference-to-reference conversion, but with the ability
/// to return `None` if it is unable to perform the conversion to `&T`.
pub trait TryAsRef<T> {
    /// Try to convert this type into a shared reference of `T`.
    fn try_as_ref(&self) -> Option<&T>;
}

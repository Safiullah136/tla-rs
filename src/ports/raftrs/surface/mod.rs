//! [A16] The audit surface of the raft-rs port: the definitions a reviewer reads to trust
//! the theorem, and nothing else. `views.rs` (code values as the spec's), `scope.rs` (the
//! gate), `couple.rs` (the invariant `inv`), `bindings.rs` (what is emitted or consumed,
//! against the log). Proofs import from here and stay where they were. The generated
//! index of every item, with its category and where it is, is
//! `docs/ghost-log/raftrs/audit-surface.md` (`scripts/locality/audit_surface.py`).

pub mod views;
pub mod scope;
pub mod couple;
pub mod bindings;

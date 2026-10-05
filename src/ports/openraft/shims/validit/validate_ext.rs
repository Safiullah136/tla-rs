//! Port of validit 0.2.6 `src/validate_ext.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! Extension trait to ease the use of `Validate` trait.

use crate::ports::openraft::shims::validit::Valid;
use crate::ports::openraft::shims::validit::Validate;

pub trait ValidateExt: Validate {
    /// Return an always valid instance `Valid<Self>` that enables internal state validation.
    fn valid(self) -> Valid<Self>
    where Self: Sized;
}

impl<T: Validate> ValidateExt for T {
    fn valid(self) -> Valid<Self>
    where Self: Sized {
        Valid::new(self)
    }
}

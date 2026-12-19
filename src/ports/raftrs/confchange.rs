//! Port of raft-rs `src/confchange.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.
mod changer;
#[cfg(test)]
pub mod datadriven_test;
mod restore;

pub use self::changer::{Changer, MapChange, MapChangeType, simple_gated, enter_joint_gated, leave_joint_gated};
pub use self::restore::{restore, restore_gated};

use crate::ports::raftrs::tracker::Configuration;

#[inline]
pub(crate) fn joint(cfg: &Configuration) -> bool {
    !cfg.voters().outgoing.is_empty()
}

use vstd::prelude::*;

verus! {

/// [A9] `joint` for the verified region ([port, T3]: `outgoing.is_empty()`
/// through the `Deref` has no spec; `outgoing_is_empty` does).
pub fn joint_gated(cfg: &Configuration) -> (r: bool)
    ensures r == (cfg.voters.outgoing_view() != Set::<u64>::empty()),
{
    !cfg.voters.outgoing_is_empty()
}

} // verus!

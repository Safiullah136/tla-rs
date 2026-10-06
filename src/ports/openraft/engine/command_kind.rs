//! Port of openraft `openraft/src/engine/command_kind.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use vstd::prelude::*;

verus! {
/// Command kind is used to categorize commands.
///
/// Commands of different kinds can be parallelized.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy)]
#[derive(PartialEq, Eq)]
pub(crate) enum CommandKind {
    /// Log IO command
    Log,
    /// Network IO command
    Network,
    /// State machine IO command
    StateMachine,
    /// Command handled by RaftCore main thread.
    Main,
    /// Respond to caller. Can be executed in parallel with other commands.
    Respond,
}

} // verus!

//! Stage-2 A1: the raft-rs port. Module layout mirrors tikv/raft-rs `src/`
//! one-to-one (pinned at third_party/raft-rs.lock) so the port stays
//! drop-in shaped for the eventual tikv adapter shell (roadmap §5).
//!
//! Gated out at the file level (first-submission scope, roadmap §1 decisions):
//!   confchange/*   -- membership change (extension phase 1)
//!   read_only.rs   -- ReadIndex / lease reads (extension phase 3)
//!   */datadriven_test.rs -- test harnesses
//! Gated out at the path level inside retained files: see
//! docs/ghost-log/raftrs-port-audit.md §3.
//!
//! Discipline (audit doc §1): structure, decomposition, call graph and
//! statement order are preserved; only the transformations in the allowed
//! list are applied, each logged. Every ledger entry is measured by
//! scripts/port_diff.sh against the pinned original.
//!
//! A1 plan: all modules start `#[verifier::external]` until the crate
//! compiles (`verus --compile`); A2 removes the attribute module by module.

pub mod eraftpb;
pub mod errors;
pub mod config;
pub mod util;
pub mod status;
pub mod storage;
pub mod log_unstable;
pub mod raft_log;
pub mod quorum;
pub mod tracker;
pub mod raft;
pub mod raw_node;

//! Stage-2 A1: the raft-rs port. This file mirrors raft-rs `src/lib.rs`
//! (pinned at third_party/raft-rs.lock): the `fatal!` macro, the hash-map
//! aliases, the module tree and the public re-exports, so the port stays
//! drop-in shaped for the eventual tikv adapter shell (roadmap §4).
//!
//! Module bodies are seeded verbatim from the original by
//! scripts/port_seed.py (import re-anchoring only); every further edit is
//! logged in docs/ghost-log/raftrs/port-audit.md §4 and measured by
//! scripts/port_diff.sh. Two files are the port's own: `eraftpb.rs`
//! (protobuf types as plain structs, T2) and `shims.rs` (the external
//! crates raft-rs depends on, T1/T9).
//!
//! Gating (first-submission scope, roadmap §0 decisions) is by
//! configuration and host contract, not by deletion: confchange/*,
//! read_only.rs, prevote, snapshot, ... are ported so the sources stay
//! whole, and are pinned unreachable per audit doc §3. Only the
//! `*/datadriven_test.rs` harnesses are dropped (they are `cfg(test)`).
//!
//! Verus treats everything outside `verus!` as external, so at A1 the
//! port is compiled by rustc only; A2 brings modules into the verified
//! region one at a time.

#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
#![allow(unused_mut)]
#![allow(clippy::all)]
// raft-rs feature flags (`default-logger`, `failpoints`, `protobuf-codec`) are
// not features of this crate; the `cfg`s stay verbatim and evaluate to false.
#![allow(unexpected_cfgs)]
#![allow(unused_macros)]

use vstd::prelude::*;

// The port targets 64-bit hosts: `u64 as usize` is lossless (raft-rs
// converts log indices this way throughout). Declared before the
// panic-family shadow macros below, whose textual scope would otherwise
// capture the `panic!` this declaration expands to.
verus! {
global size_of usize == 8;
} // verus!

/// raft-rs `lib.rs`: `fatal!` logged at crit level and panicked. Under
/// Verus a panic is not supported, so it routes through the trusted
/// `shims::abort` (A2); the format string survives as the abort message,
/// the arguments are dropped (T1).
macro_rules! fatal {
    ($logger:expr, $msg:expr $(, $($arg:tt)*)?) => {{
        crate::ports::raftrs::shims::abort($msg)
    }};
}

// The panic family, shadowed textually for every module below (A2): same
// runtime behaviour (abort), but expressed in Verus-supported terms. The
// condition is still evaluated; the message is kept only for `assert!`.
macro_rules! assert {
    ($c:expr $(,)?) => { if !($c) { crate::ports::raftrs::shims::abort("assertion failed") } };
    ($c:expr, $msg:expr $(, $($arg:tt)*)?) => { if !($c) { crate::ports::raftrs::shims::abort($msg) } };
}
macro_rules! assert_eq {
    ($a:expr, $b:expr $(, $($arg:tt)*)?) => { if !($a == $b) { crate::ports::raftrs::shims::abort("assertion failed: left == right") } };
}
macro_rules! assert_ne {
    ($a:expr, $b:expr $(, $($arg:tt)*)?) => { if !($a != $b) { crate::ports::raftrs::shims::abort("assertion failed: left != right") } };
}
// `debug_assert*` keep std's semantics: checked only when debug assertions are
// compiled in (verification runs at opt-level 0, so the verifier sees the
// checks; an optimized build drops them, as raft-rs's release build does).
// No proof relies on them: the crate also verifies with `-C debug-assertions=off`.
macro_rules! debug_assert {
    ($($t:tt)*) => { if cfg!(debug_assertions) { assert!($($t)*) } };
}
macro_rules! debug_assert_eq {
    ($($t:tt)*) => { if cfg!(debug_assertions) { assert_eq!($($t)*) } };
}
macro_rules! debug_assert_ne {
    ($($t:tt)*) => { if cfg!(debug_assertions) { assert_ne!($($t)*) } };
}
// [0b-0] capacity-bookkeeping assertions route to the trusted `abort_alloc`
// (see shims.rs); every other assertion is a proof obligation.
macro_rules! debug_assert_alloc {
    ($c:expr $(,)?) => { if cfg!(debug_assertions) { if !($c) { crate::ports::raftrs::shims::abort_alloc("capacity assertion failed") } } };
}
macro_rules! unreachable {
    ($($t:tt)*) => { crate::ports::raftrs::shims::abort("internal error: entered unreachable code") };
}
macro_rules! unimplemented {
    ($($t:tt)*) => { crate::ports::raftrs::shims::abort("not implemented") };
}
macro_rules! panic {
    ($msg:expr $(, $($arg:tt)*)?) => { crate::ports::raftrs::shims::abort($msg) };
    () => { crate::ports::raftrs::shims::abort("explicit panic") };
}

/// slog's `warn!` as a no-op (T1). Textually scoped so every module below
/// sees it; see shims.rs for why it is not routed through `use`.
macro_rules! warn {
    ($($t:tt)*) => { () };
}

pub mod alpha; // [port, A3] abstraction vocabulary (port-owned)
pub mod coupling; // [port, A3] ghost-log coupling (port-owned)
pub mod ghost_fields_gen; // [A14 T2] generated from protocol/Raft/ghost_log_schema.json
pub mod certs; // [A11] the persistence certificates (port-owned)
pub mod outputs; // [A13] the read outputs, witnessed (port-owned)
pub mod compact; // [A23] a host compaction keeps the coupling (port-owned)
#[macro_use] // [A19] `step_contract!` (`surface/step.rs`), used by `raw_node`
pub mod surface; // [A16] the audit surface: views, scope, coupling, bindings (port-owned)
pub mod eraftpb;
pub mod shims;

mod confchange;
mod config;
mod errors;
mod log_unstable;
mod quorum;
mod raft;
mod raft_log;
pub(crate) mod raw_node; // [A26-2] not nameable outside the crate: a host holds a `Node`
pub mod node; // [A26-2] the node as a host holds it (generated: scripts/raftrs_node_gen.py)
mod read_only;
mod status;
pub mod storage;
mod tracker;
pub mod util;

pub use self::raft::{
    vote_resp_msg_type, Raft, SoftState, StateRole, CAMPAIGN_ELECTION, CAMPAIGN_PRE_ELECTION,
    CAMPAIGN_TRANSFER, INVALID_ID, INVALID_INDEX,
};
pub use confchange::{Changer, MapChange};
pub use config::Config;
pub use errors::{Error, Result, StorageError};
pub use log_unstable::Unstable;
pub use quorum::joint::Configuration as JointConfig;
pub use quorum::majority::Configuration as MajorityConfig;
pub use raft_log::{RaftLog, NO_LIMIT};
pub use shims::raft_proto::protocompat;
#[allow(deprecated)]
pub use raw_node::is_empty_snap;
pub use raw_node::{LightReady, Peer, Ready, SnapshotStatus};
pub(crate) use raw_node::RawNode;
pub use node::Node; // [A26-2]
pub use read_only::{ReadOnlyOption, ReadState};
pub use status::Status;
pub use storage::{GetEntriesContext, RaftState, Storage};
pub use tracker::{Inflights, Progress, ProgressState, ProgressTracker};
pub use util::majority;

pub mod prelude {
    pub use crate::ports::raftrs::shims::raft_proto::prelude::*;

    pub use crate::ports::raftrs::config::Config;
    pub use crate::ports::raftrs::raft::Raft;
    pub use crate::ports::raftrs::storage::{RaftState, Storage};
    pub use crate::ports::raftrs::raw_node::{Peer, Ready, SnapshotStatus};
    pub(crate) use crate::ports::raftrs::raw_node::RawNode;
    pub use crate::ports::raftrs::Progress;
    pub use crate::ports::raftrs::status::Status;
    pub use crate::ports::raftrs::read_only::{ReadOnlyOption, ReadState};
}

/// raft-rs `lib.rs` used `fxhash`; the port carries the same hash function in
/// `shims::fx` (T7: the crate is replaced by its 20-line algorithm). SipHash
/// was 18% of the port's instructions on the cluster benchmark (audit §9).
pub type DefaultHashBuilder = crate::ports::raftrs::shims::fx::FxBuildHasher;
pub type HashMap<K, V> = std::collections::HashMap<K, V, DefaultHashBuilder>;
pub type HashSet<K> = std::collections::HashSet<K, DefaultHashBuilder>;

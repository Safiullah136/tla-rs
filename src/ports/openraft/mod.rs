//! [O1] The openraft port. This file mirrors the slice of openraft
//! `openraft/src/lib.rs` (pinned at third_party/openraft.lock) that the
//! protocol tier reaches: the `func_name!` macro, the module tree, the
//! crate-root re-exports and the two `AppData*` traits.
//!
//! Module bodies are seeded verbatim from the original by
//! scripts/port_seed_openraft.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md and measured by
//! scripts/port_diff_openraft.sh. Port-own files are this one, `shims/`
//! (external crates and the runtime traits), `quorum_set/mod.rs`, and the
//! shim `mod.rs` of each boundary directory (`base`, `batch`, `config`,
//! `core`, `display_ext`, `errors`, `raft`, `replication`, `storage`), which
//! declare the seeded boundary files the tier names and carry the few items
//! lifted from the runtime (TO1).
//!
//! Verus treats everything outside `verus!` as external, so at O1 the port
//! is compiled by rustc only; O2 brings modules into the verified region.

#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
#![allow(unused_mut)]
#![allow(clippy::all)]
// openraft feature flags (`serde`, `tokio-rt`, `bench`, `type-alias`, ...) are not features of this
// crate; the `cfg`s stay verbatim and evaluate to false.
#![allow(unexpected_cfgs)]
#![allow(unused_macros)]
#![allow(deprecated)]

// openraft/src/lib.rs:16-28, verbatim.
macro_rules! func_name {
    () => {{
        fn f() {}
        fn type_name_of<T>(_: T) -> &'static str {
            std::any::type_name::<T>()
        }
        let name = type_name_of(f);
        let n = &name[..name.len() - 3];
        let nn = n.replace("::{{closure}}", "");
        nn
        // nn.split("::").last().unwrap_or_default()
    }};
}

mod change_members;
mod config;
mod core;
mod display_ext;
mod metrics;
mod node;
mod progress;
mod quorum;
mod raft_types;
mod replication;
mod try_as_ref;

pub mod base;
pub mod entry;
pub mod errors;
pub mod impls;
pub mod log_id;
pub mod membership;
pub mod raft;
pub mod storage;
pub mod type_config;
pub mod type_config_impl; // [O2, T4] the one type configuration
pub mod vote;

pub mod batch;

// Reached by the tier but private in the original crate root.
pub mod engine;
pub mod log_id_range;
pub mod proposer;
pub mod raft_state;
pub mod utime;

// Port's own.
pub mod quorum_set;
pub mod coupling; // [O4] the ghost log and the coupling (docs/ghost-log/openraft/coupling.md)
pub mod shims;

use std::fmt;

pub use errors::storage_error::ErrorSubject;
pub use errors::storage_error::ErrorVerb;
pub use errors::storage_error::StorageError;
pub use errors::storage_error::StorageIOError;
pub use errors::storage_error::ToStorageResult;
pub use shims::openraft_rt as rt;
pub use type_config::AsyncRuntime;
pub use type_config::async_runtime;
pub use type_config::async_runtime::Instant;
pub use type_config::async_runtime::WatchSender;

pub use self::storage::LogState;
pub use self::storage::RaftLogReader;
pub use self::storage::RaftSnapshotBuilder;
pub use self::storage::Snapshot;
pub use self::storage::SnapshotMeta;
use crate::ports::openraft::base::OptionalFeatures;
pub use crate::ports::openraft::base::OptionalSend;
pub use crate::ports::openraft::base::OptionalSerde;
pub use crate::ports::openraft::base::OptionalSync;
pub use crate::ports::openraft::change_members::ChangeMembers;
pub use crate::ports::openraft::config::Config;
pub use crate::ports::openraft::core::ServerState;
pub use crate::ports::openraft::entry::Entry;
pub use crate::ports::openraft::entry::EntryPayload;
pub use crate::ports::openraft::log_id::LogId;
pub use crate::ports::openraft::log_id::LogIdOptionExt;
pub use crate::ports::openraft::log_id::LogIndexOptionExt;
pub use crate::ports::openraft::membership::Membership;
pub use crate::ports::openraft::membership::StoredMembership;
pub use crate::ports::openraft::node::BasicNode;
pub use crate::ports::openraft::node::EmptyNode;
pub use crate::ports::openraft::node::Node;
pub use crate::ports::openraft::node::NodeId;
pub use crate::ports::openraft::node::NodeInfo;
pub use crate::ports::openraft::raft_state::MembershipState;
pub use crate::ports::openraft::raft_state::RaftState;
pub use crate::ports::openraft::raft_types::SnapshotId;
pub use crate::ports::openraft::try_as_ref::TryAsRef;
pub use crate::ports::openraft::type_config::RaftTypeConfig;
pub use crate::ports::openraft::vote::Vote;

// openraft/src/lib.rs:175-199, verbatim (doc comments omitted).
pub trait AppData: OptionalFeatures + fmt::Debug + fmt::Display + 'static {}

impl<T> AppData for T where T: OptionalFeatures + fmt::Debug + fmt::Display + 'static {}

pub trait AppDataResponse: OptionalFeatures + 'static {}

impl<T> AppDataResponse for T where T: OptionalFeatures + 'static {}

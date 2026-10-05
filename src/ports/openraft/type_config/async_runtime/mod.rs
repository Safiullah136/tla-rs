//! Port of openraft `openraft/src/type_config/async_runtime/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! `async` runtime interface.
//!
//! `async` runtime is an abstraction over different asynchronous runtimes, such as `tokio`,
//! `async-std`, etc.
//!
//! This module re-exports types from the `openraft-async-runtime` crate.

// Re-export all public items from openraft-async-runtime
pub use crate::ports::openraft::shims::openraft_rt::AsyncRuntime;
pub use crate::ports::openraft::shims::openraft_rt::Instant;
pub use crate::ports::openraft::shims::openraft_rt::Mpsc;
pub use crate::ports::openraft::shims::openraft_rt::MpscReceiver;
pub use crate::ports::openraft::shims::openraft_rt::MpscSender;
pub use crate::ports::openraft::shims::openraft_rt::MpscWeakSender;
pub use crate::ports::openraft::shims::openraft_rt::Mutex;
pub use crate::ports::openraft::shims::openraft_rt::Oneshot;
pub use crate::ports::openraft::shims::openraft_rt::OneshotSender;
pub use crate::ports::openraft::shims::openraft_rt::RecvError;
pub use crate::ports::openraft::shims::openraft_rt::SendError;
pub use crate::ports::openraft::shims::openraft_rt::TryRecvError;
pub use crate::ports::openraft::shims::openraft_rt::Watch;
pub use crate::ports::openraft::shims::openraft_rt::WatchReceiver;
pub use crate::ports::openraft::shims::openraft_rt::WatchSender;
pub use crate::ports::openraft::shims::openraft_rt::instant;
pub use crate::ports::openraft::shims::openraft_rt::mpsc;
pub use crate::ports::openraft::shims::openraft_rt::mutex;
pub use crate::ports::openraft::shims::openraft_rt::oneshot;
pub use crate::ports::openraft::shims::openraft_rt::watch;
#[cfg(feature = "tokio-rt")]
#[deprecated(since = "0.10.0", note = "use `openraft_rt_tokio::TokioInstant` directly")]
pub use openraft_rt_tokio::TokioInstant;

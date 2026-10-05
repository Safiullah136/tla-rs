//! Port of openraft `openraft/src/core/sm/command.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;
use std::fmt::Debug;
use std::fmt::Formatter;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::base::BoxAsyncOnceMut;
use crate::ports::openraft::engine::SMCommandName;
use crate::ports::openraft::raft::responder::core_responder::CoreResponder;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::OneshotSenderOf;
use crate::ports::openraft::type_config::alias::SmSnapshotOf;

/// The payload of a state machine command.
pub(crate) enum Command<SM = ()>
where
    SM: RaftStateMachine,
{
    /// Instruct the state machine to create a snapshot based on its most recent view.
    BuildSnapshot,

    /// Get the latest built snapshot.
    GetSnapshot {
        tx: OneshotSenderOf<Option<SmSnapshotOf<SM>>>,
    },

    InstallFullSnapshot {
        /// The Log IO id used to update IO progress.
        ///
        /// Installing a snapshot is considered as an IO of AppendEntries `[0,
        /// snapshot.last_log_id]`
        log_io_id: LogIOId,
        snapshot: SmSnapshotOf<SM>,
    },

    /// Apply the log entries to the state machine.
    Apply {
        /// The first log id to apply, inclusive.
        first: LogIdOf,

        /// The last log id to apply, inclusive.
        last: LogIdOf,

        /// Client responders as a vector of (log_index, responder) pairs.
        /// The vector is sorted by log_index in ascending order.
        client_resp_channels: Vec<(u64, CoreResponder)>,
    },

    /// Apply a typed function to the state machine.
    ///
    /// The function receives a mutable reference to the concrete state machine type `SM`.
    ExternalFunc { func: BoxAsyncOnceMut<'static, SM> },
}

impl<SM> Command<SM>
where
    SM: RaftStateMachine,
{
    #[allow(dead_code)]
    pub(crate) fn name(&self) -> SMCommandName {
        match self {
            Command::BuildSnapshot => SMCommandName::BuildSnapshot,
            Command::GetSnapshot { .. } => SMCommandName::GetSnapshot,
            Command::InstallFullSnapshot { .. } => SMCommandName::InstallFullSnapshot,
            Command::Apply { .. } => SMCommandName::Apply,
            Command::ExternalFunc { .. } => SMCommandName::ExternalFunc,
        }
    }

    pub(crate) fn build_snapshot() -> Self {
        Command::BuildSnapshot
    }

    pub(crate) fn get_snapshot(tx: OneshotSenderOf<Option<SmSnapshotOf<SM>>>) -> Self {
        Command::GetSnapshot { tx }
    }

    pub(crate) fn install_full_snapshot(snapshot: SmSnapshotOf<SM>, log_io_id: LogIOId) -> Self {
        Command::InstallFullSnapshot { log_io_id, snapshot }
    }

    /// Applies log ids within the inclusive range `[first, last]`.
    pub(crate) fn apply(
        first: LogIdOf,
        last: LogIdOf,
        client_resp_channels: Vec<(u64, CoreResponder)>,
    ) -> Self {
        Command::Apply {
            first,
            last,
            client_resp_channels,
        }
    }

    /// Return the [`IOId`] of the log-related I/O progress to submit if this command submits any
    /// log I/O.
    ///
    /// Log-related I/O progress includes both Vote and AppendEntries operations.
    pub(crate) fn get_log_progress(&self) -> Option<IOId> {
        match self {
            Command::BuildSnapshot => None,
            Command::GetSnapshot { .. } => None,
            Command::InstallFullSnapshot { log_io_id, .. } => Some(IOId::Log(log_io_id.clone())),
            Command::Apply { .. } => None,
            Command::ExternalFunc { .. } => None,
        }
    }

    /// Return the last-applied log id if this command updates the `last_applied` of the state
    /// machine.
    ///
    /// The caller can use this information to update the `apply_progress.submitted()` in `IOState`,
    /// which tracks the highest log id that has been submitted to be applied to the state machine.
    pub(crate) fn get_apply_progress(&self) -> Option<LogIdOf> {
        match self {
            Command::BuildSnapshot => None,
            Command::GetSnapshot { .. } => None,
            Command::InstallFullSnapshot { log_io_id, .. } => log_io_id.last_log_id().cloned(),
            Command::Apply { last, .. } => Some(last.clone()),
            Command::ExternalFunc { .. } => None,
        }
    }

    /// Return the last log id included in a snapshot if this command installs a snapshot.
    ///
    /// The caller uses this to update `snapshot_progress.submitted()` in `IOState`,
    /// tracking the highest log id that has been submitted to be included in a persisted snapshot.
    ///
    /// Only `InstallFullSnapshot` returns the snapshot's last_log_id, as it's the only command
    /// that directly updates the persisted snapshot state.
    pub(crate) fn get_snapshot_progress(&self) -> Option<LogIdOf> {
        match self {
            Command::BuildSnapshot => None,
            Command::GetSnapshot { .. } => None,
            Command::InstallFullSnapshot { snapshot, .. } => snapshot.meta.last_log_id.clone(),
            Command::Apply { .. } => None,
            Command::ExternalFunc { .. } => None,
        }
    }
}

impl<SM> Debug for Command<SM>
where
    SM: RaftStateMachine,
{
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Command::BuildSnapshot => write!(f, "BuildSnapshot"),
            Command::GetSnapshot { .. } => write!(f, "GetSnapshot"),
            Command::InstallFullSnapshot {
                log_io_id: io_id,
                snapshot,
            } => {
                write!(f, "InstallFullSnapshot: meta: {:?}, io_id: {:?}", snapshot.meta, io_id)
            }
            Command::Apply { first, last, .. } => write!(f, "Apply: [{},{}]", first, last),
            Command::ExternalFunc { .. } => write!(f, "ExternalFunc"),
        }
    }
}

impl<SM> fmt::Display for Command<SM>
where
    SM: RaftStateMachine,
{
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Command::BuildSnapshot => write!(f, "BuildSnapshot"),
            Command::GetSnapshot { .. } => write!(f, "GetSnapshot"),
            Command::InstallFullSnapshot {
                log_io_id: io_id,
                snapshot,
            } => {
                write!(f, "InstallFullSnapshot: meta: {}, io_id: {}", snapshot.meta, io_id)
            }
            Command::Apply { first, last, .. } => write!(f, "Apply: [{},{}]", first, last),
            Command::ExternalFunc { .. } => write!(f, "ExternalFunc"),
        }
    }
}

// `PartialEq` is only used for testing
impl<SM> PartialEq for Command<SM>
where
    SM: RaftStateMachine,
{
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Command::BuildSnapshot, Command::BuildSnapshot) => true,
            (Command::GetSnapshot { .. }, Command::GetSnapshot { .. }) => true,
            (
                Command::InstallFullSnapshot {
                    log_io_id: io1,
                    snapshot: s1,
                },
                Command::InstallFullSnapshot {
                    log_io_id: io2,
                    snapshot: s2,
                },
            ) => s1.meta == s2.meta && io1 == io2,
            (
                Command::Apply { first, last, .. },
                Command::Apply {
                    first: first2,
                    last: last2,
                    ..
                },
            ) => first == first2 && last == last2,
            (Command::ExternalFunc { .. }, Command::ExternalFunc { .. }) => false,
            _ => false,
        }
    }
}

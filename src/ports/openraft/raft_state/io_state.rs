//! Port of openraft `openraft/src/raft_state/io_state.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::error::Error;
use std::fmt;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::validit::Validate;
use crate::ports::openraft::shims::validit::less_equal;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::io_state::io_progress::IOProgress;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::raft_state::io_state::monotonic::MonotonicIncrease;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::VoteOf;
use vstd::prelude::*;

verus! {

pub(crate) mod io_id;
pub(crate) mod io_progress;
pub(crate) mod log_io_id;
pub(crate) mod monotonic;

/// Tracks the state of completed I/O operations: log flushing, applying to state machine, and
/// snapshot building.
///
/// These states update only when I/O completes and may lag behind
/// [`RaftState`](`crate::ports::openraft::RaftState`).
///
/// ## Progress Tracking
///
/// The log ids that are tracked include:
///
/// ```text
/// | log ids
/// | *------+-------+------+----+---+---+---+-------+------------------>
/// |        |       |      |    |   |   |   |       `---> log.accepted
/// |        |       |      |    |   |   |   `-----------> log.submitted
/// |        |       |      |    |   `-------------------> log.flushed
/// |        |       |      |    |       |
/// |        |       |      |    |       `---------------> apply.accepted
/// |        |       |      |    `-----------------------> apply.submitted
/// |        |       |      `----------------------------> apply.flushed
/// |        |       |
/// |        |       `-----------------------------------> snapshot
/// |        `-------------------------------------------> purged
/// ```
///
/// Each progress tracks three stages:
/// - **accepted**: Operation accepted but not yet submitted to I/O
/// - **submitted**: Submitted to I/O subsystem but not yet completed
/// - **flushed**: Successfully completed and persisted
///
/// **Note**: `apply.accepted` does not require `log.flushed`. A log only needs to be submitted
/// (not flushed) to be applied, since `RaftLogStorage` can read submitted entries.
///
/// For comprehensive details, see: [Log I/O Progress](crate::ports::openraft::docs::data::log_io_progress).
///
/// Invariants:
///
/// ```text
///                                RaftLogStorage
/// .----------------------------------------------------------------------------.
/// | purged ≤ -.                             flushed ≤ -+- submitted ≤ accepted |
/// '-----------|----------------------------------------|-----------------------'
///             |                                        |
///             |                        .- committed ≤ -'
///             |                        |
///           .-|------------------------|-.
///           | '- snapshot ≤ applied ≤ -' |
///           '----------------------------'
///                  RaftStateMachine
/// ```
#[derive(Debug, Clone)]
#[derive(PartialEq, Eq)]
pub struct IOState
{
    /// Whether it is building a snapshot
    pub building_snapshot: bool,

    /// Tracks log I/O progress to local storage (vote + log entries).
    ///
    /// Uses `IOProgress<IOId>` to track both non-committed vote I/O and log I/O.
    /// See: [`IOId`](crate::ports::openraft::docs::data::io_id)
    pub log_progress: IOProgress<IOId>,

    /// Tracks applying committed logs to state machine.
    ///
    /// - `accepted`: The committed log id, safe to apply
    /// - `submitted`: Sent to state machine task to apply
    /// - `flushed`: Already applied to state machine
    ///
    /// Uses `IOProgress<LogId>` since only committed logs are applied.
    pub apply_progress: IOProgress<LogIdOf>,

    /// Tracks snapshot persistence progress.
    ///
    /// - `accepted`: Snapshot covering this log id should exist
    /// - `submitted`: Snapshot submitted to persist
    /// - `flushed`: Snapshot successfully persisted
    ///
    /// Tracks both locally built snapshots and snapshots installed from the leader.
    pub snapshot: IOProgress<LogIdOf>,

    /// The highest log id committed by the cluster (replicated to a quorum).
    ///
    /// This tracks the cluster-level commit, which may differ from the local committed log id
    /// (safe to apply to state machine) when a commit notification arrives before the append RPC
    /// that writes the committed entry.
    ///
    /// **Type**: `LogIOId = (CommittedLeaderId, LogId)`
    ///
    /// Storing the leader's vote with the committed log ID provides:
    /// - **Self-documentation**: Explicitly records which leader sent this commit notification
    /// - **Update safety**: Forces callers to provide the leader's vote, preventing accidental
    ///   updates
    /// - **Implementation flexibility**: While OpenRaft enforces vote-first synchronization (making
    ///   the vote in `cluster_committed` equal to `log_progress.accepted()` vote), storing it
    ///   separately allows for alternative synchronization approaches in theory
    ///
    /// **For detailed explanation** with timeline examples, see:
    /// [Cluster-Committed vs Local Committed](crate::ports::openraft::docs::protocol::commit)
    ///
    /// ## Update Conditions
    ///
    /// This value is updated in two scenarios:
    ///
    /// 1. **Leader**: When a log entry is replicated to and confirmed by a quorum, the leader
    ///    updates this value immediately, even if the entry hasn't been submitted to local storage.
    ///
    /// 2. **Follower**: The follower must first accept the leader's vote before accepting the
    ///    committed log id (vote-first protocol). Upon receiving the leader's committed log id, the
    ///    follower updates this value, then computes its local committed using
    ///    [`calculate_local_committed()`](Self::calculate_local_committed).
    pub cluster_committed: MonotonicIncrease<LogIOId>,

    /// Last log id purged from storage.
    ///
    /// Unlike `RaftState::last_purged_log_id()` (which is the queued purge target),
    /// this reflects the actually purged log id.
    pub purged: Option<LogIdOf>,
}

const LOG_PROGRESS_NAME: &'static str = "LogIO";
const APPLY_PROGRESS_NAME: &'static str = "Apply";
const SNAPSHOT_PROGRESS_NAME: &'static str = "Snapshot";

impl Default for IOState
{
    fn default() -> Self {
        Self {
            building_snapshot: false,
            log_progress: new_progress(None, crate::ports::openraft::shims::verus_glue::text("xx"), LOG_PROGRESS_NAME),
            apply_progress: new_progress(None, crate::ports::openraft::shims::verus_glue::text("xx"), APPLY_PROGRESS_NAME),
            snapshot: new_progress(None, crate::ports::openraft::shims::verus_glue::text("xx"), SNAPSHOT_PROGRESS_NAME),
            cluster_committed: MonotonicIncrease::default(),
            purged: None,
        }
    }
}

#[verifier::external]
impl Validate for IOState
{
    fn validate(&self) -> Result<(), Box<dyn Error>> {
        self.log_progress.validate()?;
        self.apply_progress.validate()?;

        // Disable this check, because IOId.log_id is None when a Vote request is just accepted(updated to
        // non-None when appendEntries are received):
        //
        // less_equal!(
        //     self.apply_progress.submitted(),
        //     self.log_progress.submitted().and_then(|x| x.last_log_id())
        // );

        self.snapshot.validate()?;
        // Snapshot must be included in applied.
        less_equal!(self.snapshot.submitted(), self.apply_progress.submitted());

        less_equal!(&self.purged, &self.snapshot.flushed().cloned());
        Ok(())
    }
}

impl IOState
{
    /// Creates a new `IOState` with initial values.
    pub(crate) fn new(
        id: &str,
        vote: &VoteOf,
        applied: Option<LogIdOf>,
        snapshot: Option<LogIdOf>,
        purged: Option<LogIdOf>,
    ) -> Self {
        Self {
            building_snapshot: false,
            log_progress: new_progress(Some(IOId::new(vote)), crate::ports::openraft::shims::verus_glue::text(id), LOG_PROGRESS_NAME),
            apply_progress: new_progress(applied, crate::ports::openraft::shims::verus_glue::text(id), APPLY_PROGRESS_NAME),
            snapshot: new_progress(snapshot, crate::ports::openraft::shims::verus_glue::text(id), SNAPSHOT_PROGRESS_NAME),
            cluster_committed: MonotonicIncrease::default(),
            purged,
        }
    }

    pub(crate) fn applied(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.apply_progress.flushed == Some(*x), None => self.apply_progress.flushed is None },
    {
        self.apply_progress.flushed()
    }

    pub(crate) fn snapshot(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.snapshot.flushed == Some(*x), None => self.snapshot.flushed is None },
    {
        self.snapshot.flushed()
    }

    pub(crate) fn set_building_snapshot(&mut self, building: bool)
        ensures self.building_snapshot == building, self.log_progress == old(self).log_progress, self.apply_progress == old(self).apply_progress, self.snapshot == old(self).snapshot, self.cluster_committed == old(self).cluster_committed, self.purged == old(self).purged,
    {
        self.building_snapshot = building;
    }

    pub(crate) fn building_snapshot(&self) -> (r: bool)
        ensures r == self.building_snapshot,
    {
        self.building_snapshot
    }

    pub(crate) fn update_purged(&mut self, log_id: Option<LogIdOf>)
        ensures self.purged == log_id, self.log_progress == old(self).log_progress, self.apply_progress == old(self).apply_progress, self.snapshot == old(self).snapshot, self.cluster_committed == old(self).cluster_committed, self.building_snapshot == old(self).building_snapshot,
    {
        self.purged = log_id;
    }

    pub(crate) fn purged(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.purged == Some(*x), None => self.purged is None },
    {
        self.purged.as_ref()
    }

    /// Calculates the local committed log id that is safe to apply to the state machine.
    ///
    /// Returns `min(cluster_committed.log_id, log_progress.accepted().log_id)` when the safety
    /// condition `accepted_vote >= cluster_committed_vote` holds.
    ///
    /// With the vote-first synchronization protocol, `accepted_vote` is always equal to
    /// `cluster_committed_vote` because the vote is synchronized before any commit notification.
    /// The safety check still exists in the code but always passes, serving as a defensive
    /// assertion.
    ///
    /// **For detailed explanation** with timeline examples, see:
    /// [Cluster-Committed vs Local Committed](crate::ports::openraft::docs::protocol::commit)
    pub(crate) fn calculate_local_committed(&mut self) -> (r: Option<LogIdOf>)
        ensures *self == *old(self), r == crate::ports::openraft::coupling::fcommit::local_commit_spec(self.cluster_committed.value, self.log_progress.accepted),   // [O4-4]
    {
        let local_committed = self.do_calculate_local_committed();

        crate::ports::openraft::shims::tracing::debug!(
            "{}, cluster_committed: {}, accepted: {}, local_committed: {}",
            func_name!(),
            self.cluster_committed.value().display(),
            self.log_progress.accepted().display(),
            local_committed.display()
        );

        local_committed
    }

    pub(crate) fn do_calculate_local_committed(&mut self) -> (r: Option<LogIdOf>)
        ensures *self == *old(self), r == crate::ports::openraft::coupling::fcommit::local_commit_spec(self.cluster_committed.value, self.log_progress.accepted),   // [O4-4]
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id(); }   // [O4-4] `min`'s order
        let cluster_committed = self.cluster_committed.value()?.clone();
        let accepted = self.log_progress.accepted()?.clone();

        let cluster_committed_vote = cluster_committed.to_committed_vote();
        let accepted_vote = accepted.to_committed_vote()?;

        // If accepted_vote is smaller than the cluster_committed_vote,
        // There may be inflight RPC that might truncate a committed log entry(and then re-append it).
        // Thus, the state machine may not be able to read a log entry even it is smaller than the committed
        // log id.
        //
        // A committed log id will always be seen by future leader.
        // Thus, once accepted_vote is greater than the cluster_committed_vote, all enqueued IO won't
        // truncate any log entries smaller than the committed, thus it is safe to apply them to the
        // state machine.
        if accepted_vote >= cluster_committed_vote {
            std::cmp::min(
                accepted.last_log_id().cloned(),
                cluster_committed.last_log_id().cloned(),
            )
        } else {
            None
        }
    }
}

/// Creates a new `IOProgress` wrapped in `Valid`.
///
/// All three stages (accepted, submitted, flushed) are initialized to `initial_value`.
fn new_progress<T>(initial_value: Option<T>, id: String, name: &'static str) -> IOProgress<T>
where T: PartialOrd + fmt::Debug + fmt::Display + Clone {
    (IOProgress::new_synchronized(initial_value, id, name))
}

} // verus!

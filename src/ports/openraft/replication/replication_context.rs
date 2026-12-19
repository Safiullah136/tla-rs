//! Port of openraft `openraft/src/replication/replication_context.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::fmt;
use std::sync::Arc;

use crate::ports::openraft::Config;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::StorageError;
use crate::ports::openraft::async_runtime::MpscSender;
use crate::ports::openraft::core::SharedReplicateBatch;
use crate::ports::openraft::core::notification::Notification;
use crate::ports::openraft::progress::inflight_id::InflightId;
use crate::ports::openraft::progress::stream_id::StreamId;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::replication::response::Progress;
use crate::ports::openraft::replication::response::ReplicationResult;
use crate::ports::openraft::type_config::alias::CommittedVoteOf;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::MpscSenderOf;
use crate::ports::openraft::type_config::alias::WatchReceiverOf;
use crate::ports::openraft::vote::raft_vote::RaftVote;
use vstd::prelude::*;

verus! {

/// Shared context for replication tasks.
///
/// Contains the common state needed by both log replication (`ReplicationCore`)
/// and snapshot transmission (`SnapshotTransmitter`) tasks, including node identifiers,
/// session information, configuration, and the notification channel back to `RaftCore`.
#[derive(Clone)]
pub struct ReplicationContext
{
    /// This node id
    #[allow(dead_code)]
    pub id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,

    /// The ID of the target Raft node which replication events are to be sent to.
    pub target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,

    /// The leader this replication works for
    pub leader_vote: CommittedVoteOf,

    /// Identifies which session this replication belongs to.
    pub stream_id: StreamId,

    /// The Raft's runtime config.
    pub config: Arc<Config>,

    /// A channel for sending events to the RaftCore.
    #[allow(clippy::type_complexity)]
    pub tx_notify: MpscSenderOf<Notification>,

    /// Watch channel receiver for cancellation signal.
    ///
    /// When the sender is dropped, this signals that replication should stop.
    pub cancel_rx: WatchReceiverOf<()>,

    /// Shared histogram for recording replication batch sizes.
    pub replicate_batch: SharedReplicateBatch,
}

impl ReplicationContext
{
    /// Whether the leader this replication works for has been superseded.
    ///
    /// A replication task is bound to the leader that spawned it. Once local IO is accepted under
    /// a different leader, anything this task still sends would carry a stale vote, so the caller
    /// must stop rather than finish what it started.
    pub(crate) fn leader_changed(&self, accepted_io: &IOId) -> (r: bool)
        ensures !r ==> accepted_io.io_vote_parts().0 == self.leader_vote.leader_id,   // [fix, F-O1] the check passed: the accepted io is this leader's
    {
        let current_leader = accepted_io.leader_id();
        let belonging_leader = self.leader_vote.leader_id();

        if current_leader == belonging_leader {
            return false;
        }

        crate::ports::openraft::shims::tracing::info!(
            "{}: Leader changed from {} to {}, quit replication",
            self,
            belonging_leader,
            current_leader
        );
        true
    }

    /// Report a storage failure to [`RaftCore`].
    ///
    /// [`RaftCore`]: crate::ports::openraft::core::RaftCore
    #[verifier::external_body]   // [O4-8] host: a notification to the core over its channel
    pub(crate) async fn notify_storage_error(&self, error: StorageError) {
        self.tx_notify.send(Notification::StorageError { error }).await.ok();
    }

    /// Report that the target answered a request sent at `sending_time`.
    ///
    /// Any successful exchange with the target also proves the leader is still reachable, so this
    /// doubles as a heartbeat acknowledgement.
    #[verifier::external_body]   // [O4-8] host: a notification to the core over its channel
    pub(crate) async fn notify_heartbeat_progress(&self, sending_time: InstantOf) {
        self.tx_notify
            .send(Notification::HeartbeatProgress {
                stream_id: self.stream_id,
                target: self.target.clone(),
                sending_time,
            })
            .await
            .ok();
    }

    /// Report the outcome of the payload identified by `inflight_id`.
    ///
    /// `inflight_id` is `None` when nothing was sent that [`RaftCore`] is waiting on, such as a
    /// bare committed-index update.
    ///
    /// [`RaftCore`]: crate::ports::openraft::core::RaftCore
    #[verifier::external_body]   // [O4-8] host: a notification to the core over its channel
    pub(crate) async fn notify_progress(
        &self,
        result: Result<ReplicationResult, String>,
        inflight_id: Option<InflightId>,
    ) {
        self.tx_notify
            .send(Notification::ReplicationProgress {
                stream_id: self.stream_id,
                progress: Progress {
                    target: self.target.clone(),
                    result,
                },
                inflight_id,
            })
            .await
            .ok();
    }
}

#[verifier::external]
impl fmt::Display for ReplicationContext
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{id: {}, target: {}, {}}}", self.id, self.target, self.stream_id)
    }
}

#[verifier::external]
impl fmt::Debug for ReplicationContext
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ReplicationContext")
            .field("id", &self.id)
            .field("target", &self.target)
            .field("session_id", &self.stream_id)
            .field("config", &self.config)
            .finish_non_exhaustive()
    }
}

} // verus!

"""Hand-written expansions of the proc-macro derives that scripts/port_seed_openraft.py drops
(TO2). Each entry is appended verbatim to the seeded file it names, after the file's body, so that
re-seeding reproduces the port exactly. The text mirrors what the derive would have generated:
`thiserror::Error` (a `Display` impl from the `#[error("..")]` format string, or delegation for
`#[error(transparent)]`; a `From` impl per `#[from]` field; an `Error` impl), `derive_more::Display`
(from `#[display("..")]`) and `derive_more::From` (one `From` per variant). The format strings are
copied from the attributes, cited by file and line. Counted in the ledger as "proc-macro expansion
appended".
"""

HEADER = "\n// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see\n// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.\n"

EXPANSIONS = {
    ("openraft", "errors/conflicting_log_id.rs"): HEADER + """
impl<C: RaftTypeConfig> std::fmt::Display for ConflictingLogId<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // conflicting_log_id.rs:10
        write!(f, "conflicting log-id: local={:?} should be: {:?}", self.local, self.expect)
    }
}

impl<C: RaftTypeConfig> std::error::Error for ConflictingLogId<C> {}
""",
    ("openraft", "errors/membership_error.rs"): HEADER + """
impl<NID> std::fmt::Display for MembershipError<NID>
where NID: NodeId
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::EmptyMembership(e) => std::fmt::Display::fmt(e, f),
            Self::NodeNotFound(e) => std::fmt::Display::fmt(e, f),
        }
    }
}

impl<NID> std::error::Error for MembershipError<NID> where NID: NodeId {}

impl<NID> From<EmptyMembership> for MembershipError<NID>
where NID: NodeId
{
    fn from(e: EmptyMembership) -> Self {
        Self::EmptyMembership(e)
    }
}

impl<NID> From<NodeNotFound<NID>> for MembershipError<NID>
where NID: NodeId
{
    fn from(e: NodeNotFound<NID>) -> Self {
        Self::NodeNotFound(e)
    }
}
""",
    ("openraft", "errors/node_metadata_changed.rs"): HEADER + """
impl<NID> std::fmt::Display for NodeMetadataChanged<NID>
where NID: NodeId
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // node_metadata_changed.rs:17
        write!(f, "proposed membership changes the metadata of existing node {}", self.node_id)
    }
}

impl<NID> std::error::Error for NodeMetadataChanged<NID> where NID: NodeId {}
""",
    ("openraft", "errors/node_not_found.rs"): HEADER + """
impl<NID> std::fmt::Display for NodeNotFound<NID>
where NID: NodeId
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // node_not_found.rs:10
        write!(f, "Node {} not found when: ({})", self.node_id, self.operation)
    }
}

impl<NID> std::error::Error for NodeNotFound<NID> where NID: NodeId {}
""",
    ("openraft", "errors/operation.rs"): HEADER + """
impl std::error::Error for Operation {}
""",
    ("openraft", "errors/reject_append_entries.rs"): HEADER + """
impl<C: RaftTypeConfig> std::fmt::Display for RejectAppendEntries<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            // reject_append_entries.rs:10
            Self::RejectVote(e) => write!(f, "reject AppendEntries by a greater vote: {}", e),
            // reject_append_entries.rs:13
            Self::ConflictingLogId(e) => write!(f, "reject AppendEntries due to conflicting log id: {}", e),
        }
    }
}

impl<C: RaftTypeConfig> std::error::Error for RejectAppendEntries<C> {}
""",
    ("openraft", "errors/reject_vote.rs"): HEADER + """
impl<C: RaftTypeConfig> std::fmt::Display for RejectVote<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // reject_vote.rs:7
        write!(f, "reject vote: local vote {} is >= the received vote", self.higher)
    }
}

impl<C: RaftTypeConfig> std::error::Error for RejectVote<C> {}
""",
    ("openraft", "errors/storage_error.rs"): HEADER + """
impl<C> std::error::Error for StorageError<C> where C: RaftTypeConfig {}
""",
    ("openraft", "errors/unsupported_membership_transition.rs"): HEADER + """
impl<NID> std::fmt::Display for UnsupportedMembershipTransition<NID>
where NID: NodeId
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // unsupported_membership_transition.rs:60
        write!(f, "unsupported membership transition: from voters {:?} to voters {:?}", self.previous, self.proposed)
    }
}

impl<NID> std::error::Error for UnsupportedMembershipTransition<NID> where NID: NodeId {}
""",
    ("openraft", "errors/leader_changed.rs"): HEADER + """
impl<C> std::error::Error for LeaderChanged<C> where C: RaftTypeConfig {}
""",
    ("openraft", "errors/linearizable_read_error.rs"): HEADER + """
impl<C> std::fmt::Display for LinearizableReadError<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ForwardToLeader(e) => std::fmt::Display::fmt(e, f),
            Self::QuorumNotEnough(e) => std::fmt::Display::fmt(e, f),
        }
    }
}

impl<C> std::error::Error for LinearizableReadError<C> where C: RaftTypeConfig {}

impl<C> From<ForwardToLeader<C>> for LinearizableReadError<C>
where C: RaftTypeConfig
{
    fn from(e: ForwardToLeader<C>) -> Self {
        Self::ForwardToLeader(e)
    }
}

impl<C> From<QuorumNotEnough<C>> for LinearizableReadError<C>
where C: RaftTypeConfig
{
    fn from(e: QuorumNotEnough<C>) -> Self {
        Self::QuorumNotEnough(e)
    }
}
""",
    ("openraft", "errors/precondition_failed.rs"): HEADER + """
impl<C> std::fmt::Display for PreconditionFailed<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            // precondition_failed.rs:23
            Self::CommittedLeaderIdMismatch { expected, actual } => {
                write!(f, "committed leader id mismatch: expected: {}, actual: {}", expected, actual.display())
            }
            // precondition_failed.rs:32
            Self::LastLogIdMismatch { expected, actual } => {
                write!(f, "last log id mismatch: expected: {}, actual: {}", expected.display(), actual.display())
            }
            // precondition_failed.rs:42
            Self::LastMembershipLogIdMismatch { expected, actual } => write!(
                f,
                "last membership log id mismatch: expected: {}, actual: {}",
                expected.display(),
                actual.display()
            ),
        }
    }
}

impl<C> std::error::Error for PreconditionFailed<C> where C: RaftTypeConfig {}
""",
    ("openraft", "errors/uncommitted_leader_log.rs"): HEADER + """
impl<CLID> std::fmt::Display for UncommittedLeaderLog<CLID>
where CLID: RaftCommittedLeaderId
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // uncommitted_leader_log.rs:52-56
        write!(
            f,
            "single-step membership change is blocked: the leader must first commit a new log of its current term, \\
             but its blank log {} is not committed; cluster committed: {}",
            self.leader_log_id,
            self.committed.display()
        )
    }
}

impl<CLID> std::error::Error for UncommittedLeaderLog<CLID> where CLID: RaftCommittedLeaderId {}
""",
    ("openraft", "raft/message/transfer_leader.rs"): HEADER + """
impl<C> fmt::Display for TransferLeaderError<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            // transfer_leader.rs:74
            Self::VoteChanged { expected, actual } => write!(
                f,
                "transfer leader rejected because vote changed; expected: {:?}, actual: {:?}",
                expected, actual
            ),
            // transfer_leader.rs:83
            Self::LogNotFlushed { expected, actual } => write!(
                f,
                "transfer leader rejected because log is not flushed; expected: {:?}, actual: {:?}",
                expected, actual
            ),
        }
    }
}

impl<C> std::error::Error for TransferLeaderError<C> where C: RaftTypeConfig {}
""",
    ("openraft", "raft/message/install_snapshot.rs"): HEADER + """
impl<C: RaftTypeConfig> std::fmt::Display for SnapshotResponse<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // install_snapshot.rs:66
        write!(f, "SnapshotResponse{{vote:{}}}", self.vote)
    }
}
""",
    ("openraft", "storage/v2/raft_log_reader.rs"): HEADER + """
impl<C> std::fmt::Display for LeaderBoundedStreamError<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::LeaderChanged(e) => std::fmt::Display::fmt(e, f),
            Self::IoError(e) => std::fmt::Display::fmt(e, f),
        }
    }
}

impl<C> std::error::Error for LeaderBoundedStreamError<C> where C: RaftTypeConfig {}

impl<C> From<LeaderChanged<C>> for LeaderBoundedStreamError<C>
where C: RaftTypeConfig
{
    fn from(e: LeaderChanged<C>) -> Self {
        Self::LeaderChanged(e)
    }
}

impl<C> From<io::Error> for LeaderBoundedStreamError<C>
where C: RaftTypeConfig
{
    fn from(e: io::Error) -> Self {
        Self::IoError(e)
    }
}
""",
    ("openraft", "vote/leader_id/leader_id_std.rs"): HEADER + """
impl<Term> std::fmt::Display for CommittedLeaderId<Term>
where Term: RaftTerm
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // leader_id_std.rs:196
        write!(f, "{}", self.term)
    }
}
""",
    ("openraft", "engine/command.rs"): HEADER + """
impl<C> From<ValueSender<C, VoteResponse<C>>> for Respond<C>
where C: RaftTypeConfig
{
    fn from(v: ValueSender<C, VoteResponse<C>>) -> Self {
        Respond::Vote(v)
    }
}

impl<C> From<ValueSender<C, StreamAppendResult<C>>> for Respond<C>
where C: RaftTypeConfig
{
    // [O2] trusted with vstd's `From` contract assumed: the trait-conflict checker cannot name this
    // bound for a spec stub (the alias is a `Result`)
    #[verifier::external_body]
    fn from(v: ValueSender<C, StreamAppendResult<C>>) -> Self {
        Respond::AppendEntries(v)
    }
}

impl<C> From<ValueSender<C, SnapshotResponse<C>>> for Respond<C>
where C: RaftTypeConfig
{
    fn from(v: ValueSender<C, SnapshotResponse<C>>) -> Self {
        Respond::InstallFullSnapshot(v)
    }
}

impl<C> From<ValueSender<C, Result<(), InitializeError<C>>>> for Respond<C>
where C: RaftTypeConfig
{
    fn from(v: ValueSender<C, Result<(), InitializeError<C>>>) -> Self {
        Respond::Initialize(v)
    }
}
""",
}

EXPANSIONS[("openraft", "errors/fatal.rs")] = HEADER + """
impl<C> std::fmt::Display for Fatal<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::StorageError(e) => std::fmt::Display::fmt(e, f),
            // fatal.rs:12
            Self::Panicked => write!(f, "panicked"),
            // fatal.rs:14
            Self::Stopped => write!(f, "raft stopped"),
        }
    }
}

impl<C> std::error::Error for Fatal<C> where C: RaftTypeConfig {}

impl<C> From<StorageError<C>> for Fatal<C>
where C: RaftTypeConfig
{
    fn from(e: StorageError<C>) -> Self {
        Self::StorageError(e)
    }
}
"""

# TO1 lifts: protocol decisions extracted by name from a host file into a port-own carrier.
LIFTS = {
    ("openraft", "core/raft_core.rs"): {
        "dest": "core/protocol.rs",
        "header": """//! [O1b] The protocol decisions of openraft `core/raft_core.rs` (pinned:
//! third_party/openraft.lock), lifted into a port-own carrier (TO1). `RaftCore`
//! is the async runtime: the event loop, the command executor, replication and
//! storage I/O. Among its methods, the ones below take protocol decisions
//! (follower commit adoption, election timing, read admission, membership-change
//! admission, vote matching, local I/O progress, the state-machine results) and
//! must be inside the verified region. They are extracted verbatim by
//! scripts/port_seed_openraft.py (item names and the preamble in
//! scripts/port_openraft_expansions.py `LIFTS`; each item's original line range
//! is printed by the seed run and recorded in docs/ghost-log/openraft/port-audit.md).
//! The carrier `CoreProtocol` holds exactly the `RaftCore` fields the lifted
//! methods touch; the runtime's remaining fields (channels, replication handles,
//! the network factory, storage) are the host's (boundary rows K3-K5).

""",
        "preamble": """use std::fmt;
use std::fmt::Debug;
use std::sync::Arc;
use std::time::Duration;

use crate::ports::openraft::ChangeMembers;
use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::async_runtime::OneshotSender;
use crate::ports::openraft::batch::Batch;
use crate::ports::openraft::config::Config;
use crate::ports::openraft::config::RuntimeConfig;
use crate::ports::openraft::core::ClientResponderQueue;
use crate::ports::openraft::core::PendingRead;
use crate::ports::openraft::core::PendingReadDeadlineNotifier;
use crate::ports::openraft::core::PendingReadQueue;
use crate::ports::openraft::core::ServerState;
use crate::ports::openraft::core::notification::Notification;
use crate::ports::openraft::core::raft_msg::AppendEntriesTx;
use crate::ports::openraft::core::raft_msg::ClientReadTx;
use crate::ports::openraft::core::raft_msg::membership_payloads::MembershipPayloads;
use crate::ports::openraft::core::sm;
use crate::ports::openraft::core::stage::Stage;
use crate::ports::openraft::display_ext::DisplayInstantExt;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::engine::handler::leader_handler::LeaderHandler;
use crate::ports::openraft::engine::leader_log_ids::LeaderLogIds;
use crate::ports::openraft::entry::RaftPayload;
use crate::ports::openraft::errors::ClientWriteError;
use crate::ports::openraft::errors::Fatal;
use crate::ports::openraft::errors::ForwardReason;
use crate::ports::openraft::errors::ForwardToLeader;
use crate::ports::openraft::errors::LinearizableReadError;
use crate::ports::openraft::errors::PreconditionFailed;
use crate::ports::openraft::errors::UncommittedLeaderLog;
use crate::ports::openraft::impls::ProgressResponder;
use crate::ports::openraft::proposer::Leader;
use crate::ports::openraft::proposer::LeaderQuorumSet;
use crate::ports::openraft::raft::AppendEntriesRequest;
use crate::ports::openraft::raft::ClientWriteResult;
use crate::ports::openraft::raft::LogSegment;
use crate::ports::openraft::raft::Precondition;
use crate::ports::openraft::raft::linearizable_read::Linearizer;
use crate::ports::openraft::raft::linearizable_read::LinearizerOption;
use crate::ports::openraft::raft::responder::Responder;
use crate::ports::openraft::raft::responder::core_responder::CoreResponder;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::raft_state::io_state::io_id::IOId;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::metrics::HostMetricsRecorder;
use crate::ports::openraft::shims::metrics::RuntimeStats;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::TypeConfigExt;
use crate::ports::openraft::type_config::alias::BatchOf;
use crate::ports::openraft::type_config::alias::ChangeMembershipErrorOf;
use crate::ports::openraft::type_config::alias::CommittedLeaderIdOf;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::MembershipStateOf;
use crate::ports::openraft::type_config::alias::PayloadOf;
use crate::ports::openraft::vote::RaftVote;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;

/// The `RaftCore` fields the lifted methods touch (`core/raft_core.rs:189-285`, same names and types).
pub(crate) struct CoreProtocol<C, SM>
where
    C: RaftTypeConfig,
    SM: RaftStateMachine<C>,
{
    pub(crate) id: C::NodeId,
    pub(crate) config: Arc<Config>,
    pub(crate) runtime_config: Arc<RuntimeConfig>,
    pub(crate) engine: Engine<C, SM>,
    pub(crate) client_responders: ClientResponderQueue<CoreResponder<C>>,
    pub(crate) pending_reads: PendingReadQueue<C>,
    pub(crate) pending_read_deadline_notifier: PendingReadDeadlineNotifier<C>,
    pub(crate) runtime_stats: RuntimeStats<C>,
    pub(crate) metrics_recorder: Option<HostMetricsRecorder>,
}

// The free items below and the methods of the `impl` are verbatim from `core/raft_core.rs`.
""",
        "impl_header": """impl<C, SM> CoreProtocol<C, SM>
where
    C: RaftTypeConfig,
    SM: RaftStateMachine<C>,
{""",
        "items": [
            ("free", "pub(crate) struct ApplyResult<C: RaftTypeConfig> {"),
            ("free", "impl<C: RaftTypeConfig> Debug for ApplyResult<C> {"),
            ("free", "impl<C: RaftTypeConfig> fmt::Display for ApplyResult<C> {"),
            ("free", "fn apply_membership_to_payload<C>("),
            ("method", "ensure_preconditions_satisfied"),
            ("method", "handle_get_linearizer"),
            ("method", "change_membership"),
            ("method", "append_membership"),
            ("method", "ensure_leader_log_committed"),
            ("method", "ensure_leader_handler"),
            ("method", "ensure_writable_leader_handler"),
            ("method", "write_entries"),
            ("method", "send_heartbeat"),
            ("method", "process_pending_reads"),
            ("method", "fail_pending_reads"),
            ("method", "reschedule_pending_read_check"),
            ("method", "handle_append_entries_request"),
            ("method", "handle_notification"),
            ("method", "handle_local_io"),
            ("method", "handle_state_machine_result"),
            ("method", "handle_tick"),
            ("method", "handle_tick_election"),
            ("method", "does_vote_match"),
        ],
    },
    # [O4-8] the replication stream's request builder (coupling.md §2.12)
    ("openraft", "replication/stream_state.rs"): {
        "dest": "replication/stream_protocol.rs",
        "header": """//! [O4-8] The request builder of openraft `replication/stream_state.rs` (pinned: third_party/openraft.lock),
//! lifted into a port-own carrier (as `core/protocol.rs`, TO1). `StreamState::next_request` reads the published
//! submitted id, the entries, the published accepted io and the published commit, each at an `await` or a channel
//! borrow, so the core may run between any two reads; it is extracted verbatim by scripts/port_seed_openraft.py
//! (`LIFTS` in scripts/port_openraft_expansions.py) with `update_sent`. The carrier `StreamProtocol` holds the
//! `StreamState` fields they touch; the log reader and the backoff consumer stay the host's, behind the host
//! helpers below, whose contracts are host rows (coupling.md §2.12, §10).

""",
        "preamble": """use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::StorageError;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::errors::ReplicationClosed;
use crate::ports::openraft::log_id_range::LogIdRange;
use crate::ports::openraft::progress::inflight_id::InflightId;
use crate::ports::openraft::raft::AppendEntriesRequest;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::replication::event_watcher::EventWatcher;
use crate::ports::openraft::replication::payload::Payload;
use crate::ports::openraft::replication::replication_context::ReplicationContext;
use crate::ports::openraft::type_config::alias::EntryOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::LogIdOptionExt;

/// The `StreamState` fields the lifted methods touch (`replication/stream_state.rs:33-56`, same names and types; the
/// log reader and the backoff consumer are the host's).
pub(crate) struct StreamProtocol {
    pub(crate) replication_context: ReplicationContext,
    pub(crate) event_watcher: EventWatcher,
    pub(crate) payload: Option<Payload>,
    pub(crate) inflight_id: Option<InflightId>,
}

impl StreamProtocol {
    /// [O4-8] Host: `StreamState::get_log_id_range` (waits on the published submitted id; TO5: called, not awaited).
    #[verifier::external_body]
    fn get_log_id_range(&mut self) -> Option<LogIdRange>
        ensures self.replication_context == old(self).replication_context,
    {
        unimplemented!("host: replication/stream_state.rs get_log_id_range")
    }

    /// [O4-8] Host: `StreamState::read_log_entries` (reads the entries from the log store).
    #[verifier::external_body]
    fn read_log_entries(&mut self, log_id_range: LogIdRange) -> (r: Result<(Vec<EntryOf>, LogIdRange), StorageError>)
        // [K row 53] the log store returns the requested range's entries in order, from right after `prev`
        ensures self.replication_context == old(self).replication_context,
            match r {
            Ok((es, rng)) => rng.prev == log_id_range.prev
                && (es.len() > 0 ==> <EntryOf as RaftEntry>::log_id_spec(&es@[0]).index == <Option<LogIdOf> as LogIdOptionExt>::next_index_spec(&log_id_range.prev)),
            Err(_) => true,
        },
    {
        unimplemented!("host: replication/stream_state.rs read_log_entries")
    }

    /// [O4-8] Host: `StreamState::backoff_if_enabled`.
    #[verifier::external_body]
    fn backoff_if_enabled(&mut self)
        ensures self.replication_context == old(self).replication_context,
    {
        unimplemented!("host: replication/stream_state.rs backoff_if_enabled")
    }
}

// The methods of the `impl` below are verbatim from `replication/stream_state.rs`.
""",
        "impl_header": """impl StreamProtocol {""",
        "items": [
            ("method", "next_request"),
            ("method", "update_sent"),
        ],
    },
}

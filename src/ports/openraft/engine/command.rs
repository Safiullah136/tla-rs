//! Port of openraft `openraft/src/engine/command.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::fmt;
use std::fmt::Debug;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::display_more::DisplayResultExt;
use crate::ports::openraft::shims::display_more::DisplaySliceExt;

use crate::ports::openraft::OptionalSend;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::async_runtime::OneshotSender;
use crate::ports::openraft::core::sm;
use crate::ports::openraft::engine::CommandKind;
use crate::ports::openraft::engine::CommandName;
use crate::ports::openraft::engine::replication_progress::TargetProgress;
use crate::ports::openraft::errors::InitializeError;
use crate::ports::openraft::progress::inflight_id::InflightId;
use crate::ports::openraft::raft::SnapshotResponse;
use crate::ports::openraft::raft::VoteRequest;
use crate::ports::openraft::raft::VoteResponse;
use crate::ports::openraft::raft::message::TransferLeaderRequest;
use crate::ports::openraft::raft::stream_append::StreamAppendResult;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::IOState;
use crate::ports::openraft::replication::ReplicationSessionId;
use crate::ports::openraft::replication::replicate::Replicate;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::alias::BatchOf;
use crate::ports::openraft::type_config::alias::CommittedVoteOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::OneshotSenderOf;
use crate::ports::openraft::type_config::alias::VoteOf;
use vstd::prelude::*;

verus! {

/// Commands to send to `RaftRuntime` to execute, to update the application state.
pub enum Command
{
    /// No actual IO is submitted but need to update io progress.
    ///
    /// For example, when Leader-1 appends log Log-2, then Leader-2 appends log Log-2 again,
    /// the second append does not need to submit to the log store,
    /// but it needs to update the IO progress from `Leader-1,Log-2` to `Leader-2,Log-2`.
    UpdateIOProgress {
        /// This command is not submitted to [`RaftLogStorage`],
        /// thus it cannot be queued in the log store.
        /// Therefore, we need to specify the condition to wait for to run it.
        /// Usually the condition is when the previous log is flushed to disk.
        ///
        /// [`RaftLogStorage`]: crate::ports::openraft::storage::RaftLogStorage
        when: Option<Condition>,
        io_id: IOId,
    },

    /// Append a `range` of entries.
    AppendEntries {
        /// The vote of the leader that submits the entries to write.
        ///
        /// The leader could be a local leader that appends entries to the local log store
        /// or a remote leader that replicates entries to this follower.
        ///
        /// The leader id is used to generate a monotonic increasing IO id, such as [`LogIOId`].
        /// Where [`LogIOId`] is `(leader_id, log_id)`.
        ///
        /// [`LogIOId`]: crate::ports::openraft::raft_state::io_state::io_id::IOId
        committed_vote: CommittedVoteOf,

        entries: BatchOf<<C as crate::ports::openraft::RaftTypeConfig>::Entry>,
    },

    /// Replicate the committed log id to other nodes
    ReplicateCommitted { committed: Option<LogIdOf> },

    /// Broadcast heartbeat to all other nodes.
    BroadcastHeartbeat {
        session_id: ReplicationSessionId,
        bypass_min_interval: bool,
    },

    /// Save the committed log id `upto` to [`RaftLogStorage`].
    ///
    /// Upon startup, the saved committed log ids will be re-applied to the state machine to restore
    /// the latest state.
    ///
    /// Apply log entries from `already_applied`, exclusive up to `upto`, inclusive.
    ///
    /// To `commit` logs, [`RaftLogStorage::save_committed()`] is called. And then committed logs
    /// will be applied to the state machine by calling [`RaftStateMachine::apply()`].
    ///
    /// And if it is a leader, send the applied result to the client that proposed the entry once
    /// Apply is done.
    ///
    ///
    /// [`RaftLogStorage`]: crate::ports::openraft::storage::RaftLogStorage
    /// [`RaftLogStorage::save_committed()`]: crate::ports::openraft::storage::RaftLogStorage::save_committed
    /// [`RaftStateMachine::apply()`]: crate::ports::openraft::storage::RaftStateMachine::apply
    SaveCommittedAndApply {
        already_applied: Option<LogIdOf>,
        upto: LogIdOf,
    },

    /// Replicate log entries to a target.
    Replicate { target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, req: Replicate },

    /// Replicate snapshot to a target.
    ReplicateSnapshot {
        leader_vote: CommittedVoteOf,
        target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,
        inflight_id: InflightId,
    },

    /// Broadcast transfer Leader message to all other nodes.
    BroadcastTransferLeader { req: TransferLeaderRequest },

    /// Close replication streams and heartbeat streams.
    CloseReplicationStreams,

    /// Fail all pending linearizable reads after losing leadership.
    FailPendingReads,

    /// Membership config changed, need to update replication streams.
    /// The Runtime has to close all old replications and start new ones.
    /// Because a replication stream should only report state for one membership config.
    /// When membership config changes, the membership log id stored in ReplicationCore has to be
    /// updated.
    RebuildReplicationStreams {
        leader_vote: CommittedVoteOf,

        /// Targets to replicate to.
        targets: Vec<TargetProgress>,

        /// Whether close old replication before spawn new ones.
        ///
        /// If vote changes, old should be closed;
        /// If only membership changes, old should be kept.
        close_old_streams: bool,
    },

    /// Save vote to storage
    SaveVote { vote: VoteOf },

    /// Send vote to all other members
    SendVote { vote_req: VoteRequest },

    /// Send a Pre-Vote request to all other members.
    ///
    /// Unlike [`SendVote`](Command::SendVote), this does not persist a vote or bump the term; it
    /// only probes whether a quorum would grant a vote at the hypothetical next term.
    SendPreVote { vote_req: VoteRequest },

    /// Purge log from the beginning to `upto`, inclusive.
    PurgeLog { upto: LogIdOf },

    /// Delete logs that have conflicted with the leader from a follower/learner after log id
    /// `after`, exclusive.
    TruncateLog { after: Option<LogIdOf> },

    /// A command sent to state machine worker [`sm::worker::Worker`].
    ///
    /// The runtime(`RaftCore`) will just forward this command to [`sm::worker::Worker`].
    /// The response will be sent back in a `RaftMsg::StateMachine` message to `RaftCore`.
    StateMachine { command: sm::Command },

    /// Send result to caller
    Respond {
        when: Option<Condition>,
        resp: Respond,
    },
}

#[verifier::external]
impl Debug for Command
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

#[verifier::external]
impl fmt::Display for Command
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Command::UpdateIOProgress { when, io_id } => {
                write!(f, "UpdateIOProgress: when: {}, io_id: {}", when.display(), io_id)
            }
            Command::AppendEntries {
                committed_vote: vote,
                entries,
            } => {
                write!(
                    f,
                    "AppendEntries: vote: {}, entries: {}",
                    vote,
                    entries.as_slice().display()
                )
            }
            Command::ReplicateCommitted { committed } => {
                write!(f, "ReplicateCommitted: {}", committed.display())
            }
            Command::BroadcastHeartbeat {
                session_id,
                bypass_min_interval,
            } => {
                write!(
                    f,
                    "BroadcastHeartbeat: session_id:{}, bypass_min_interval:{}",
                    session_id, bypass_min_interval
                )
            }
            Command::SaveCommittedAndApply {
                already_applied: already_committed,
                upto,
            } => write!(f, "SaveCommittedAndApply: ({}, {}]", already_committed.display(), upto),
            Command::Replicate { target, req } => {
                write!(f, "Replicate: target={}, req: {}", target, req)
            }
            Command::ReplicateSnapshot {
                leader_vote,
                target,
                inflight_id,
            } => {
                write!(
                    f,
                    "ReplicateSnapshot: leader_vote: {}, target={}, inflight_id: {}",
                    leader_vote, target, inflight_id
                )
            }
            Command::BroadcastTransferLeader { req } => write!(f, "TransferLeader: {}", req),
            Command::CloseReplicationStreams => write!(f, "CloseReplicationStreams"),
            Command::FailPendingReads => write!(f, "FailPendingReads"),
            Command::RebuildReplicationStreams {
                leader_vote,
                targets,
                close_old_streams,
            } => {
                write!(
                    f,
                    "RebuildReplicationStreams: leader_vote: {}, targets: {}; close_old: {}",
                    leader_vote,
                    targets.display_n(10),
                    close_old_streams
                )
            }
            Command::SaveVote { vote } => write!(f, "SaveVote: {}", vote),
            Command::SendVote { vote_req } => write!(f, "SendVote: {}", vote_req),
            Command::SendPreVote { vote_req } => write!(f, "SendPreVote: {}", vote_req),
            Command::PurgeLog { upto } => write!(f, "PurgeLog: upto: {}", upto),
            Command::TruncateLog { after } => write!(f, "TruncateLog: since: {}", after.display()),
            Command::StateMachine { command } => write!(f, "StateMachine: command: {}", command),
            Command::Respond { when, resp } => write!(f, "Respond: when: {}, resp: {}", when.display(), resp),
        }
    }
}

impl From<sm::Command> for Command
{
    fn from(cmd: sm::Command) -> Self {
        Self::StateMachine { command: cmd }
    }
}

/// For unit testing
impl PartialEq for Command
where
    <C as crate::ports::openraft::RaftTypeConfig>::Entry: PartialEq,
    BatchOf<<C as crate::ports::openraft::RaftTypeConfig>::Entry>: PartialEq,
{
    #[rustfmt::skip]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Command::UpdateIOProgress { when, io_id },        Command::UpdateIOProgress { when: wb, io_id: ab }, )                  => when == wb && io_id == ab,
            (Command::AppendEntries { committed_vote: vote, entries },    Command::AppendEntries { committed_vote: vb, entries: b }, )               => vote == vb && entries == b,
            (Command::ReplicateCommitted { committed },        Command::ReplicateCommitted { committed: b }, )                       =>  committed == b,
            (Command::BroadcastHeartbeat { session_id, bypass_min_interval },       Command::BroadcastHeartbeat { session_id: sb, bypass_min_interval: ib }, ) => session_id == sb && bypass_min_interval == ib,
            (Command::SaveCommittedAndApply { already_applied: already_committed, upto, },      Command::SaveCommittedAndApply { already_applied: b_committed, upto: b_upto, }, )  => already_committed == b_committed && upto == b_upto,
            (Command::Replicate { target, req },               Command::Replicate { target: b_target, req: other_req, }, )           => target == b_target && req == other_req,
            (Command::BroadcastTransferLeader { req },         Command::BroadcastTransferLeader { req: b, }, )                       => req == b,
            (Command::RebuildReplicationStreams { leader_vote, targets, close_old_streams },   Command::RebuildReplicationStreams { leader_vote: lb, targets: b, close_old_streams: cb }, ) => leader_vote == lb && targets == b && close_old_streams == cb,
            (Command::SaveVote { vote },                       Command::SaveVote { vote: b })                                        => vote == b,
            (Command::SendVote { vote_req },                   Command::SendVote { vote_req: b }, )                                  => vote_req == b,
            (Command::SendPreVote { vote_req },                Command::SendPreVote { vote_req: b }, )                               => vote_req == b,
            (Command::PurgeLog { upto },                       Command::PurgeLog { upto: b })                                        => upto == b,
            (Command::TruncateLog { after },                   Command::TruncateLog { after: b }, )                                  => after == b,
            (Command::Respond { when, resp: send },            Command::Respond { when: b_when, resp: b })                           => send == b && when == b_when,
            (Command::StateMachine { command },                Command::StateMachine { command: b })                                 => command == b,
            (Command::CloseReplicationStreams,                 Command::CloseReplicationStreams)                                     => true,
            (Command::FailPendingReads,                        Command::FailPendingReads)                                            => true,
            (Command::ReplicateSnapshot { leader_vote, target, inflight_id }, Command::ReplicateSnapshot { leader_vote: lb, target: tb, inflight_id: ib }) => leader_vote == lb && target == tb && inflight_id == ib,

            // Two different commands are never equal. These arms are spelled out per variant
            // instead of one `_ => false`, so that a newly added variant leaves the match
            // non-exhaustive and fails to compile until it gets a comparison arm above. A
            // catch-all would instead make the new variant silently unequal to itself.
            (Command::UpdateIOProgress { .. },          _) => false,
            (Command::AppendEntries { .. },             _) => false,
            (Command::ReplicateCommitted { .. },        _) => false,
            (Command::BroadcastHeartbeat { .. },        _) => false,
            (Command::SaveCommittedAndApply { .. },     _) => false,
            (Command::Replicate { .. },                 _) => false,
            (Command::ReplicateSnapshot { .. },         _) => false,
            (Command::BroadcastTransferLeader { .. },   _) => false,
            (Command::CloseReplicationStreams,          _) => false,
            (Command::FailPendingReads,                 _) => false,
            (Command::RebuildReplicationStreams { .. }, _) => false,
            (Command::SaveVote { .. },                  _) => false,
            (Command::SendVote { .. },                  _) => false,
            (Command::SendPreVote { .. },               _) => false,
            (Command::PurgeLog { .. },                  _) => false,
            (Command::TruncateLog { .. },               _) => false,
            (Command::StateMachine { .. },              _) => false,
            (Command::Respond { .. },                   _) => false,
        }
    }
}

impl Command
{
    #[allow(dead_code)]
    #[rustfmt::skip]
    pub(crate) fn name(&self) -> CommandName {
        match self {
            Command::UpdateIOProgress { .. }          => CommandName::UpdateIOProgress,
            Command::AppendEntries { .. }             => CommandName::AppendEntries,
            Command::ReplicateCommitted { .. }        => CommandName::ReplicateCommitted,
            Command::BroadcastHeartbeat { .. }        => CommandName::BroadcastHeartbeat,
            Command::SaveCommittedAndApply { .. }     => CommandName::SaveCommittedAndApply,
            Command::Replicate { .. }                 => CommandName::Replicate,
            Command::ReplicateSnapshot { .. }         => CommandName::ReplicateSnapshot,
            Command::BroadcastTransferLeader { .. }   => CommandName::BroadcastTransferLeader,
            Command::CloseReplicationStreams          => CommandName::CloseReplicationStreams,
            Command::FailPendingReads                 => CommandName::FailPendingReads,
            Command::RebuildReplicationStreams { .. } => CommandName::RebuildReplicationStreams,
            Command::SaveVote { .. }                  => CommandName::SaveVote,
            Command::SendVote { .. }                  => CommandName::SendVote,
            Command::SendPreVote { .. }               => CommandName::SendPreVote,
            Command::PurgeLog { .. }                  => CommandName::PurgeLog,
            Command::TruncateLog { .. }               => CommandName::TruncateLog,
            Command::StateMachine { command }          => CommandName::StateMachine(command.name()),
            Command::Respond { .. }                   => CommandName::Respond,
        }
    }

    #[allow(dead_code)]
    #[rustfmt::skip]
    pub(crate) fn kind(&self) -> CommandKind {
        match self {
            Command::CloseReplicationStreams          => CommandKind::Main,
            Command::FailPendingReads                 => CommandKind::Main,
            Command::RebuildReplicationStreams { .. } => CommandKind::Main,
            Command::Respond { .. }                   => CommandKind::Respond,
            // Apply is firstly handled by RaftCore, then forwarded to state machine worker.
            // TODO: Apply also write `committed` to log-store, which should be run in CommandKind::Log

            Command::UpdateIOProgress { .. }          => CommandKind::Log,
            Command::AppendEntries { .. }             => CommandKind::Log,
            Command::SaveVote { .. }                  => CommandKind::Log,
            Command::TruncateLog { .. }               => CommandKind::Log,

            Command::PurgeLog { .. }                  => CommandKind::Log,

            Command::ReplicateCommitted { .. }        => CommandKind::Network,
            Command::BroadcastHeartbeat { .. }        => CommandKind::Network,
            Command::Replicate { .. }                 => CommandKind::Network,
            Command::ReplicateSnapshot { .. }         => CommandKind::Network,
            Command::BroadcastTransferLeader { .. }   => CommandKind::Network,
            Command::SendVote { .. }                  => CommandKind::Network,
            Command::SendPreVote { .. }               => CommandKind::Network,

            Command::SaveCommittedAndApply { .. }     => CommandKind::StateMachine,
            Command::StateMachine { .. }              => CommandKind::StateMachine,
        }
    }

    /// Return the condition the command waits for if any.
    #[rustfmt::skip]
    pub(crate) fn condition(&self) -> Option<Condition> {
        match self {
            Command::CloseReplicationStreams          => None,
            Command::FailPendingReads                 => None,
            Command::RebuildReplicationStreams { .. } => None,
            Command::Respond { when, .. }             => when.clone(),

            Command::UpdateIOProgress { when, .. }    => when.clone(),
            Command::AppendEntries { .. }             => None,
            Command::SaveVote { .. }                  => None,
            Command::TruncateLog { .. }               => None,

            Command::PurgeLog { upto }                => Some(Condition::Snapshot { log_id: upto.clone() }),

            Command::ReplicateCommitted { .. }        => None,
            Command::BroadcastHeartbeat { .. }        => None,
            Command::Replicate { .. }                 => None,
            Command::ReplicateSnapshot { .. }         => None,
            Command::BroadcastTransferLeader { .. }   => None,
            Command::SendVote { .. }                  => None,
            Command::SendPreVote { .. }               => None,

            Command::SaveCommittedAndApply { .. }                     => None,
            Command::StateMachine { .. }              => None,
        }
    }
}

/// A condition to wait for before executing a command or sending a respond.
#[derive(Debug, Clone)]
#[derive(PartialEq, Eq)]
pub enum Condition
{
    /// Wait for log IO to be flushed to storage.
    ///
    /// A log IO is uniquely identified by `(leader_id, log_id)`, not just `log_id`,
    /// since the same log index can be written multiple times by different leaders.
    IOFlushed { io_id: IOId },

    /// Wait for log entry to be flushed to storage (without specific leader).
    #[allow(dead_code)]
    LogFlushed { log_id: LogIdOf },

    /// Wait for log entry to be applied to state machine.
    #[allow(dead_code)]
    Applied { log_id: LogIdOf },

    /// Wait for snapshot to be built that includes this log entry.
    Snapshot { log_id: LogIdOf },
}

#[verifier::external]
impl fmt::Display for Condition
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Condition::IOFlushed { io_id } => {
                write!(f, "IOFlushed >= {}", io_id)
            }
            Condition::LogFlushed { log_id } => {
                write!(f, "LogFlushed >= {}", log_id)
            }
            Condition::Applied { log_id } => write!(f, "Applied >= {}", log_id),
            Condition::Snapshot { log_id } => write!(f, "Snapshot >= {}", log_id),
        }
    }
}

impl Condition
{
    /// Check if the condition is satisfied by the current IO state.
    pub(crate) fn is_met(&self, io_state: &IOState) -> bool {
        match self {
            Condition::IOFlushed { io_id } => self.is_satisfied_by(io_id, io_state.log_progress.flushed()),
            Condition::LogFlushed { log_id } => self.is_satisfied_by(
                log_id,
                io_state.log_progress.flushed().and_then(|io_id| io_id.last_log_id()),
            ),
            Condition::Applied { log_id } => self.is_satisfied_by(log_id, io_state.apply_progress.flushed()),
            Condition::Snapshot { log_id } => self.is_satisfied_by(log_id, io_state.snapshot.flushed()),
        }
    }

    /// Check if actual value satisfies the expected threshold.
    fn is_satisfied_by<T>(&self, expected: &T, actual: Option<&T>) -> bool
    where T: PartialOrd + fmt::Display {
        let Some(actual) = actual else {
            crate::ports::openraft::shims::tracing::debug!("{} is not met: actual: None", self);
            return false;
        };

        if actual >= expected {
            crate::ports::openraft::shims::tracing::debug!("{} is met: actual: {}", self, actual);
            true
        } else {
            crate::ports::openraft::shims::tracing::debug!("{} is not met: actual: {}", self, actual);
            false
        }
    }
}

/// A command to send return value to the caller via a `oneshot::Sender`.
#[derive(Debug, PartialEq, Eq)]
pub enum Respond
{
    Vote(ValueSender<VoteResponse>),
    AppendEntries(ValueSender<StreamAppendResult>),
    InstallFullSnapshot(ValueSender<SnapshotResponse>),
    Initialize(ValueSender<Result<(), InitializeError>>),
}

#[verifier::external]
impl fmt::Display for Respond
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Respond::Vote(vs) => write!(f, "Vote {}", vs.value()),
            Respond::AppendEntries(vs) => match vs.value() {
                Ok(log_id) => write!(f, "AppendEntries Ok({})", log_id.display()),
                Err(e) => write!(f, "AppendEntries Err({})", e),
            },
            Respond::InstallFullSnapshot(vs) => write!(f, "InstallFullSnapshot {}", vs.value()),
            Respond::Initialize(vs) => write!(f, "Initialize {}", vs.value().as_ref().map(|_x| "()").display()),
        }
    }
}

/// [O10-13] The reply variant a value's `From` conversion produces, as a specification: `Respond::new` is generic
/// in the value, and a queued reply's binding (`Engine::resp_bound`) reads the variant.
pub trait RespondOf: Sized + Debug + PartialEq + Eq + OptionalSend {
    spec fn respond_of(v: ValueSender<Self>) -> Respond;
}

impl RespondOf for VoteResponse {
    open spec fn respond_of(v: ValueSender<Self>) -> Respond { Respond::Vote(v) }
}

impl RespondOf for StreamAppendResult {
    open spec fn respond_of(v: ValueSender<Self>) -> Respond { Respond::AppendEntries(v) }
}

impl RespondOf for SnapshotResponse {
    open spec fn respond_of(v: ValueSender<Self>) -> Respond { Respond::InstallFullSnapshot(v) }
}

impl RespondOf for Result<(), InitializeError> {
    open spec fn respond_of(v: ValueSender<Self>) -> Respond { Respond::Initialize(v) }
}

impl Respond
{
    // [O10-13] trusted: the `From` dispatch is the variant `RespondOf` names (the four `from`s below are the
    // constructors; the trait method itself has no specification a generic caller could read)
    #[verifier::external_body]
    pub(crate) fn new<T>(res: T, tx: OneshotSenderOf<T>) -> (r: Self)
    where
        T: Debug + PartialEq + Eq + OptionalSend + RespondOf,
        Self: From<ValueSender<T>>,
        ensures r == T::respond_of(ValueSender { value: res, tx }),
    {
        Respond::from(ValueSender::new(res, tx))
    }

    pub(crate) fn send(self) {
        match self {
            Respond::Vote(x) => x.send(),
            Respond::AppendEntries(x) => x.send(),
            Respond::InstallFullSnapshot(x) => x.send(),
            Respond::Initialize(x) => x.send(),
        }
    }
}

pub struct ValueSender<T>
where
    T: Debug + PartialEq + Eq + OptionalSend,
{
    pub value: T,
    pub tx: OneshotSenderOf<T>,
}

#[verifier::external]
impl<T> Debug for ValueSender<T>
where
    T: Debug + PartialEq + Eq + OptionalSend,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ValueSender").field("value", &self.value).finish()
    }
}

impl<T> PartialEq for ValueSender<T>
where
    T: Debug + PartialEq + Eq + OptionalSend,
{
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl<T> Eq for ValueSender<T>
where
    T: Debug + PartialEq + Eq + OptionalSend,
{
}

impl<T> ValueSender<T>
where
    T: Debug + PartialEq + Eq + OptionalSend,
{
    pub(crate) fn new(res: T, tx: OneshotSenderOf<T>) -> (r: Self)
        ensures r.value == res,   // [O10-10] the reply the host will send
    {
        Self { value: res, tx }
    }

    pub(crate) fn value(&self) -> &T {
        &self.value
    }

    pub(crate) fn send(self) {
        self.tx.send(self.value).ok();
    }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::convert::FromSpecImpl<sm::Command> for Command
{
    open spec fn obeys_from_spec() -> bool { true }   // [O4] the conversion is the variant
    open spec fn from_spec(v: sm::Command) -> Self { Command::StateMachine { command: v } }
}

// [O2] equality spec deferred (O4): `obeys_eq_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::cmp::PartialEqSpecImpl<Command> for Command
where
    <C as crate::ports::openraft::RaftTypeConfig>::Entry: PartialEq,
    BatchOf<<C as crate::ports::openraft::RaftTypeConfig>::Entry>: PartialEq,
{
    open spec fn obeys_eq_spec() -> bool { false }
    open spec fn eq_spec(&self, other: &Command) -> bool { arbitrary() }
}

// [O2] equality spec deferred (O4): `obeys_eq_spec` is false, the exec result unconstrained in proofs
impl<T> vstd::std_specs::cmp::PartialEqSpecImpl<ValueSender<T>> for ValueSender<T>
where
    T: Debug + PartialEq + Eq + OptionalSend,
{
    open spec fn obeys_eq_spec() -> bool { false }
    open spec fn eq_spec(&self, other: &ValueSender<T>) -> bool { arbitrary() }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::convert::FromSpecImpl<ValueSender<VoteResponse>> for Respond
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: ValueSender<VoteResponse>) -> Self { arbitrary() }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::convert::FromSpecImpl<ValueSender<SnapshotResponse>> for Respond
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: ValueSender<SnapshotResponse>) -> Self { arbitrary() }
}

// [O2] conversion spec deferred (O4): `obeys_from_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::convert::FromSpecImpl<ValueSender<Result<(), InitializeError>>> for Respond
{
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(v: ValueSender<Result<(), InitializeError>>) -> Self { arbitrary() }
}


// [O1 TO2] Hand-written expansion of the proc-macro derives the seed script dropped (see
// scripts/port_openraft_expansions.py); the format strings are those of the dropped attributes.

impl From<ValueSender<VoteResponse>> for Respond
{
    fn from(v: ValueSender<VoteResponse>) -> Self {
        Respond::Vote(v)
    }
}

impl From<ValueSender<StreamAppendResult>> for Respond
{
    // [O2] trusted with vstd's `From` contract assumed: the trait-conflict checker cannot name this
    // bound for a spec stub (the alias is a `Result`)
    #[verifier::external_body]
    fn from(v: ValueSender<StreamAppendResult>) -> Self {
        Respond::AppendEntries(v)
    }
}

impl From<ValueSender<SnapshotResponse>> for Respond
{
    fn from(v: ValueSender<SnapshotResponse>) -> Self {
        Respond::InstallFullSnapshot(v)
    }
}

impl From<ValueSender<Result<(), InitializeError>>> for Respond
{
    fn from(v: ValueSender<Result<(), InitializeError>>) -> Self {
        Respond::Initialize(v)
    }
}

} // verus!

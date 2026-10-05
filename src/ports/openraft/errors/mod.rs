//! [O1] Shim mod.rs for openraft `errors/` (port's own; TO1 slice). The
//! original `errors/mod.rs` (392 code lines) declares every error type of the
//! crate; the protocol tier reaches the ones below. The seeded submodules are
//! verbatim files; the items in this file are copied verbatim from the
//! original `errors/mod.rs` with the proc-macro attributes dropped
//! (`#[since]`, `thiserror::Error`, `#[error(..)]`, `#[from]`, `derive_more::TryInto`),
//! as the seed script does for whole files. Measured against the original by
//! hand in docs/ghost-log/openraft/port-audit.md (the item list and the line
//! ranges), since scripts/port_diff_openraft.sh only compares whole files.

mod conflicting_log_id;
mod error_source;
mod fatal;
mod leader_changed;
mod linearizable_read_error;
mod membership_error;
mod node_metadata_changed;
mod node_not_found;
mod operation;
mod precondition_failed;
mod reject_append_entries;
mod reject_vote;
pub(crate) mod storage_error;
mod storage_io_result;
mod uncommitted_leader_log;
mod unsupported_membership_transition;

use std::collections::BTreeSet;

pub use self::conflicting_log_id::ConflictingLogId;
pub use self::error_source::BacktraceDisplay;
pub use self::error_source::ErrorSource;
pub use self::fatal::Fatal;
pub use self::leader_changed::LeaderChanged;
pub use self::linearizable_read_error::LinearizableReadError;
pub use self::membership_error::MembershipError;
pub use self::node_metadata_changed::NodeMetadataChanged;
pub use self::node_not_found::NodeNotFound;
pub use self::operation::Operation;
pub use self::precondition_failed::PreconditionFailed;
pub(crate) use self::reject_append_entries::RejectAppendEntries;
pub use self::reject_vote::RejectVote;
pub(crate) use self::storage_io_result::StorageIOResult;
pub use self::uncommitted_leader_log::UncommittedLeaderLog;
pub use self::unsupported_membership_transition::UnsupportedMembershipTransition;
use crate::ports::openraft::LogId;
use crate::ports::openraft::Membership;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::node::NodeId;
use crate::ports::openraft::try_as_ref::TryAsRef;
use crate::ports::openraft::type_config::alias::CommittedLeaderIdOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::VoteOf;
use crate::ports::openraft::vote::RaftCommittedLeaderId;

// errors/mod.rs:96-135
#[derive(Debug, Clone)]
#[derive(PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum ClientWriteError<C>
where C: RaftTypeConfig
{
    ForwardToLeader(ForwardToLeader<C>),

    LogEntryDiscarded(ForwardToLeader<C>),

    ChangeMembershipError(ChangeMembershipError<CommittedLeaderIdOf<C>, C::NodeId>),

    PreconditionFailed(PreconditionFailed<C>),
}

impl<C> TryAsRef<ForwardToLeader<C>> for ClientWriteError<C>
where C: RaftTypeConfig
{
    fn try_as_ref(&self) -> Option<&ForwardToLeader<C>> {
        match self {
            Self::ForwardToLeader(f) | Self::LogEntryDiscarded(f) => Some(f),
            _ => None,
        }
    }
}

// errors/mod.rs:140-184
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum ChangeMembershipError<CLID, NID>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
{
    InProgress(InProgress<CLID>),

    EmptyMembership(EmptyMembership),

    LearnerNotFound(LearnerNotFound<NID>),

    UnsupportedMembershipTransition(UnsupportedMembershipTransition<NID>),

    UncommittedLeaderLog(UncommittedLeaderLog<CLID>),

    NodeMetadataChanged(NodeMetadataChanged<NID>),
}

// errors/mod.rs:186-198
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum InitializeError<C>
where C: RaftTypeConfig
{
    NotAllowed(NotAllowed<C>),

    NotInMembers(NotInMembers<C>),
}

// errors/mod.rs:400-475
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize))]
pub enum ForwardReason {
    #[default]
    NotLeader,

    LeadershipTransfer,

    LeaseExpired,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct ForwardToLeader<C>
where C: RaftTypeConfig
{
    pub leader_id: Option<C::NodeId>,
    pub leader_node: Option<C::Node>,
    #[cfg_attr(feature = "serde", serde(default))]
    pub reason: ForwardReason,
}

impl<C> ForwardToLeader<C>
where C: RaftTypeConfig
{
    pub const fn empty() -> Self {
        Self {
            leader_id: None,
            leader_node: None,
            reason: ForwardReason::NotLeader,
        }
    }

    pub fn new(leader_id: C::NodeId, node: C::Node) -> Self {
        Self {
            leader_id: Some(leader_id),
            leader_node: Some(node),
            reason: ForwardReason::NotLeader,
        }
    }

    #[must_use]
    pub const fn with_reason(mut self, reason: ForwardReason) -> Self {
        self.reason = reason;
        self
    }
}

// errors/mod.rs:505-583
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct QuorumNotEnough<C: RaftTypeConfig> {
    pub cluster: String,
    pub got: BTreeSet<C::NodeId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct InProgress<CLID>
where CLID: RaftCommittedLeaderId
{
    pub committed: Option<LogId<CLID>>,
    pub membership_log_id: Option<LogId<CLID>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct LearnerNotFound<NID>
where NID: NodeId
{
    pub node_id: NID,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct NotAllowed<C: RaftTypeConfig> {
    pub last_log_id: Option<LogIdOf<C>>,
    pub vote: VoteOf<C>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct NotInMembers<C>
where C: RaftTypeConfig
{
    pub node_id: C::NodeId,
    pub membership: Membership<C::NodeId, C::Node>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize))]
pub struct EmptyMembership {}

#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize))]
pub enum Infallible {}

// [O1 TO2] Hand-written expansion of the proc-macro derives dropped from the items above (thiserror's
// `Display` / `Error` / `From`); the format strings are those of the dropped `#[error(..)]` attributes,
// cited by line of the original errors/mod.rs.

impl<C> std::fmt::Display for ClientWriteError<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ForwardToLeader(e) => std::fmt::Display::fmt(e, f),
            // errors/mod.rs:114
            Self::LogEntryDiscarded(e) => write!(
                f,
                "log entry discarded on leader change; commit status unknown; application must deduplicate retries; {}",
                e
            ),
            Self::ChangeMembershipError(e) => std::fmt::Display::fmt(e, f),
            Self::PreconditionFailed(e) => std::fmt::Display::fmt(e, f),
        }
    }
}

impl<C> std::error::Error for ClientWriteError<C> where C: RaftTypeConfig {}

impl<C> From<ForwardToLeader<C>> for ClientWriteError<C>
where C: RaftTypeConfig
{
    fn from(e: ForwardToLeader<C>) -> Self {
        Self::ForwardToLeader(e)
    }
}

impl<C> From<ChangeMembershipError<CommittedLeaderIdOf<C>, C::NodeId>> for ClientWriteError<C>
where C: RaftTypeConfig
{
    fn from(e: ChangeMembershipError<CommittedLeaderIdOf<C>, C::NodeId>) -> Self {
        Self::ChangeMembershipError(e)
    }
}

impl<C> From<PreconditionFailed<C>> for ClientWriteError<C>
where C: RaftTypeConfig
{
    fn from(e: PreconditionFailed<C>) -> Self {
        Self::PreconditionFailed(e)
    }
}

impl<CLID, NID> std::fmt::Display for ChangeMembershipError<CLID, NID>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InProgress(e) => std::fmt::Display::fmt(e, f),
            Self::EmptyMembership(e) => std::fmt::Display::fmt(e, f),
            Self::LearnerNotFound(e) => std::fmt::Display::fmt(e, f),
            Self::UnsupportedMembershipTransition(e) => std::fmt::Display::fmt(e, f),
            Self::UncommittedLeaderLog(e) => std::fmt::Display::fmt(e, f),
            Self::NodeMetadataChanged(e) => std::fmt::Display::fmt(e, f),
        }
    }
}

impl<CLID, NID> std::error::Error for ChangeMembershipError<CLID, NID>
where
    CLID: RaftCommittedLeaderId,
    NID: NodeId,
{
}

macro_rules! change_membership_error_from {
    ($variant:ident, $ty:ty) => {
        impl<CLID, NID> From<$ty> for ChangeMembershipError<CLID, NID>
        where
            CLID: RaftCommittedLeaderId,
            NID: NodeId,
        {
            fn from(e: $ty) -> Self {
                Self::$variant(e)
            }
        }
    };
}
change_membership_error_from!(InProgress, InProgress<CLID>);
change_membership_error_from!(EmptyMembership, EmptyMembership);
change_membership_error_from!(LearnerNotFound, LearnerNotFound<NID>);
change_membership_error_from!(UnsupportedMembershipTransition, UnsupportedMembershipTransition<NID>);
change_membership_error_from!(UncommittedLeaderLog, UncommittedLeaderLog<CLID>);
change_membership_error_from!(NodeMetadataChanged, NodeMetadataChanged<NID>);

impl<C> std::fmt::Display for InitializeError<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotAllowed(e) => std::fmt::Display::fmt(e, f),
            Self::NotInMembers(e) => std::fmt::Display::fmt(e, f),
        }
    }
}

impl<C> std::error::Error for InitializeError<C> where C: RaftTypeConfig {}

impl<C> From<NotAllowed<C>> for InitializeError<C>
where C: RaftTypeConfig
{
    fn from(e: NotAllowed<C>) -> Self {
        Self::NotAllowed(e)
    }
}

impl<C> From<NotInMembers<C>> for InitializeError<C>
where C: RaftTypeConfig
{
    fn from(e: NotInMembers<C>) -> Self {
        Self::NotInMembers(e)
    }
}

impl<C> std::fmt::Display for ForwardToLeader<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // errors/mod.rs:429
        write!(f, "has to forward request to: {:?}, {:?}", self.leader_id, self.leader_node)
    }
}

impl<C> std::error::Error for ForwardToLeader<C> where C: RaftTypeConfig {}

impl<C: RaftTypeConfig> std::fmt::Display for QuorumNotEnough<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // errors/mod.rs:507
        write!(f, "not enough for a quorum, cluster: {}, got: {:?}", self.cluster, self.got)
    }
}

impl<C: RaftTypeConfig> std::error::Error for QuorumNotEnough<C> {}

impl<CLID> std::fmt::Display for InProgress<CLID>
where CLID: RaftCommittedLeaderId
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // errors/mod.rs:519-521
        write!(
            f,
            "the cluster is already undergoing a configuration change at log {:?}, last committed membership log id: {:?}",
            self.membership_log_id, self.committed
        )
    }
}

impl<CLID> std::error::Error for InProgress<CLID> where CLID: RaftCommittedLeaderId {}

impl<NID> std::fmt::Display for LearnerNotFound<NID>
where NID: NodeId
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // errors/mod.rs:535
        write!(f, "Learner {} not found: add it as learner before adding it as a voter", self.node_id)
    }
}

impl<NID> std::error::Error for LearnerNotFound<NID> where NID: NodeId {}

impl<C: RaftTypeConfig> std::fmt::Display for NotAllowed<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // errors/mod.rs:546
        write!(
            f,
            "not allowed to initialize due to current raft state: last_log_id: {:?} vote: {}",
            self.last_log_id, self.vote
        )
    }
}

impl<C: RaftTypeConfig> std::error::Error for NotAllowed<C> {}

impl<C> std::fmt::Display for NotInMembers<C>
where C: RaftTypeConfig
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // errors/mod.rs:557
        write!(f, "node {} has to be a member. membership:{:?}", self.node_id, self.membership)
    }
}

impl<C> std::error::Error for NotInMembers<C> where C: RaftTypeConfig {}

impl std::fmt::Display for EmptyMembership {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // errors/mod.rs:570
        write!(f, "new membership cannot be empty")
    }
}

impl std::error::Error for EmptyMembership {}

impl std::fmt::Display for Infallible {
    fn fmt(&self, _f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        // errors/mod.rs:576
        match *self {}
    }
}

impl std::error::Error for Infallible {}

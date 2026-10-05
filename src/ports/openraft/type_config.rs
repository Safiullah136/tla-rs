//! Port of openraft `openraft/src/type_config.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! Define the configuration of types used by the Raft, such as [`NodeId`], log [`Entry`], etc.
//!
//! [`NodeId`]: `RaftTypeConfig::NodeId`
//! [`Entry`]: `RaftTypeConfig::Entry`

use crate::ports::openraft::type_config_impl::C;
pub mod async_runtime;
pub(crate) mod util;

use std::fmt::Debug;

pub use async_runtime::AsyncRuntime;
pub use async_runtime::OneshotSender;
pub use util::TypeConfigExt;

use crate::ports::openraft::AppData;
use crate::ports::openraft::AppDataResponse;
use crate::ports::openraft::Node;
use crate::ports::openraft::NodeId;
use crate::ports::openraft::OptionalSend;
use crate::ports::openraft::OptionalSync;
use crate::ports::openraft::batch::Batch;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::entry::RaftPayload;
use crate::ports::openraft::errors::ErrorSource;
use crate::ports::openraft::raft::responder::Responder;
use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::RaftTerm;
use crate::ports::openraft::vote::raft_vote::RaftVote;

/// Type configuration for customizing Raft components.
///
/// `RaftTypeConfig` defines all pluggable types used by Raft, including application data types,
/// node identifiers, async runtime, and internal data structures. Applications implement this
/// trait (typically via the [`declare_raft_types!`] macro) to configure Raft for their needs.
///
/// # Examples
///
/// ## Minimal Configuration
///
/// Use defaults for all types except application data:
///
/// ```ignore
/// openraft::declare_raft_types!(
///     pub MyTypeConfig:
///         D = String,
///         R = String,
/// );
/// ```
///
/// ## Full Configuration
///
/// Specify all types explicitly:
///
/// ```ignore
/// openraft::declare_raft_types!(
///     pub MyTypeConfig:
///         D                = ClientRequest,
///         R                = ClientResponse,
///         NodeId           = u64,
///         Node             = openraft::impls::BasicNode,
///         Term             = u64,
///         LeaderId         = openraft::impls::leader_id_adv::LeaderId<Self::Term, Self::NodeId>,
///         Vote             = openraft::impls::Vote<Self::LeaderId>,
///         Payload          = openraft::EntryPayload<Self::D, Self::NodeId, Self::Node>,
///         Entry            = openraft::impls::Entry<
///             <Self::LeaderId as openraft::vote::RaftLeaderId>::Committed,
///             Self::Payload,
///         >,
///         Responder<T>     = openraft::impls::OneshotResponder<Self, T>,
///         AsyncRuntime     = openraft::impls::TokioRuntime,
/// );
/// ```
///
/// Then use your config with Raft:
///
/// ```ignore
/// type MyRaft = Raft<MyTypeConfig, MyStateMachine>;
/// let raft = MyRaft::new(id, config, network, log_store, state_machine).await?;
/// ```
///
/// # See Also
///
/// - [`declare_raft_types!`] macro for easy type configuration
/// - Each associated type's documentation for requirements and defaults
///
/// [`Raft`]: crate::ports::openraft::Raft
/// [`declare_raft_types!`]: crate::ports::openraft::declare_raft_types
pub trait RaftTypeConfig:
    Sized + OptionalSend + OptionalSync + Debug + Clone + Copy + Default + Eq + PartialEq + Ord + PartialOrd + 'static
{
    /// Application-specific request data passed to the state machine.
    type D: AppData;

    /// Application-specific response data returned by the state machine.
    type R: AppDataResponse;

    /// A Raft node's ID.
    type NodeId: NodeId;

    /// Raft application level node data
    type Node: Node;

    /// Type representing a Raft term number.
    ///
    /// A term is a logical clock in Raft that is used to detect obsolete information,
    /// such as old leaders. It must be totally ordered and monotonically increasing.
    ///
    /// Common implementations are provided for standard integer types like `u64`, `i64`, etc.
    ///
    /// See: [`RaftTerm`] for the required methods.
    type Term: RaftTerm;

    /// A Leader identifier in a cluster.
    type LeaderId: RaftLeaderId<Term = Self::Term, NodeId = Self::NodeId>;

    /// Raft vote type.
    ///
    /// It represents a candidate's vote or a leader's vote that has been granted by a quorum.
    type Vote: RaftVote<LeaderId = Self::LeaderId>;

    /// Raft log entry payload.
    type Payload: RaftPayload<D = Self::D, NodeId = Self::NodeId, Node = Self::Node>;

    /// Raft log entry with the configured payload.
    type Entry: RaftEntry<CommittedLeaderId = <Self::LeaderId as RaftLeaderId>::Committed, Payload = Self::Payload>;

    /// Asynchronous runtime type.
    type AsyncRuntime: AsyncRuntime;

    /// Responder type for sending client write responses asynchronously.
    ///
    /// Responders send results back to the caller of [`Raft::client_write`] or to
    /// application-defined channels. The generic parameter `T` is the type of result
    /// being sent (e.g., [`ClientWriteResult`](crate::ports::openraft::raft::ClientWriteResult) for client write
    /// operations).
    ///
    /// Applications create responders (typically using oneshot channels) and pass them
    /// to Raft APIs that need to send asynchronous responses.
    ///
    /// [`Raft::client_write`]: `crate::ports::openraft::raft::Raft::client_write`
    type Responder<T>: Responder<T>
    where T: OptionalSend + 'static;

    type Batch<T>: Batch<T>
    where T: OptionalSend + 'static;

    /// Error wrapper type for storage and network errors.
    ///
    /// This type is used to wrap underlying errors in storage and network operations.
    /// The default implementation uses [`crate::ports::openraft::shims::anyerror::AnyError`].
    ///
    /// Custom implementations can provide:
    /// - Enhanced diagnostic capabilities
    /// - In-place error storage (no heap allocation)
    /// - Robustness against out-of-memory conditions
    ///
    /// See [`ErrorSource`] for the required methods.
    type ErrorSource: ErrorSource;
}

#[allow(dead_code)]
#[allow(missing_docs)]
/// Type alias for types used in `RaftTypeConfig`.
///
/// Aliases are enabled by the feature flag [`type-alias`].
///
/// [`type-alias`]: crate::ports::openraft::docs::feature_flags#feature-flag-type-alias
pub mod alias {
    use crate::ports::openraft::type_config_impl::C;

    use crate::ports::openraft::EntryPayload;
    use crate::ports::openraft::LogId;
    use crate::ports::openraft::RaftTypeConfig;
    use crate::ports::openraft::async_runtime::Mpsc;
    use crate::ports::openraft::async_runtime::Oneshot;
    use crate::ports::openraft::async_runtime::watch;
    use crate::ports::openraft::raft::message::ClientWriteResult;
    use crate::ports::openraft::storage::RaftStateMachine;
    use crate::ports::openraft::type_config::AsyncRuntime;
    use crate::ports::openraft::vote::RaftLeaderId;

    pub type DOf = <C as RaftTypeConfig>::D;
    pub type ROf = <C as RaftTypeConfig>::R;
    pub type AppDataOf = <C as RaftTypeConfig>::D;
    pub type AppResponseOf = <C as RaftTypeConfig>::R;
    pub type NodeIdOf = <C as RaftTypeConfig>::NodeId;
    pub type NodeOf = <C as RaftTypeConfig>::Node;
    pub type TermOf = <C as RaftTypeConfig>::Term;
    pub type LeaderIdOf = <C as RaftTypeConfig>::LeaderId;
    pub type VoteOf = <C as RaftTypeConfig>::Vote;
    pub type PayloadOf = <C as RaftTypeConfig>::Payload;
    pub type EntryOf = <C as RaftTypeConfig>::Entry;
    pub type SnapshotDataOf<SM> = <SM as RaftStateMachine>::SnapshotData;
    pub type AsyncRuntimeOf = <C as RaftTypeConfig>::AsyncRuntime;
    pub type ResponderOf<T> = <C as RaftTypeConfig>::Responder<T>;
    pub type BatchOf<T> = <C as RaftTypeConfig>::Batch<T>;
    pub type ErrorSourceOf = <C as RaftTypeConfig>::ErrorSource;
    pub type WriteResponderOf = ResponderOf<ClientWriteResult>;

    type Rt = AsyncRuntimeOf;

    pub type JoinErrorOf = <Rt as AsyncRuntime>::JoinError;
    pub type JoinHandleOf<T> = <Rt as AsyncRuntime>::JoinHandle<T>;
    pub type SleepOf = <Rt as AsyncRuntime>::Sleep;
    pub type InstantOf = <Rt as AsyncRuntime>::Instant;
    pub type TimeoutErrorOf = <Rt as AsyncRuntime>::TimeoutError;
    pub type TimeoutOf<R, F> = <Rt as AsyncRuntime>::Timeout<R, F>;

    pub type OneshotOf = <Rt as AsyncRuntime>::Oneshot;
    pub type OneshotSenderOf<T> = <OneshotOf as Oneshot>::Sender<T>;
    pub type OneshotReceiverErrorOf = <OneshotOf as Oneshot>::ReceiverError;
    pub type OneshotReceiverOf<T> = <OneshotOf as Oneshot>::Receiver<T>;

    pub type MpscOf = <Rt as AsyncRuntime>::Mpsc;

    // MPSC bounded
    type MpscB = MpscOf;

    pub type MpscSenderOf<T> = <MpscB as Mpsc>::Sender<T>;
    pub type MpscReceiverOf<T> = <MpscB as Mpsc>::Receiver<T>;
    pub type MpscWeakSenderOf<T> = <MpscB as Mpsc>::WeakSender<T>;

    pub type WatchOf = <Rt as AsyncRuntime>::Watch;
    pub type WatchSenderOf<T> = <WatchOf as watch::Watch>::Sender<T>;
    pub type WatchReceiverOf<T> = <WatchOf as watch::Watch>::Receiver<T>;

    pub type MutexOf<T> = <Rt as AsyncRuntime>::Mutex<T>;

    // Usually used types
    pub type LogIdOf = LogId<CommittedLeaderIdOf>;
    pub type CommittedLeaderIdOf = <LeaderIdOf as RaftLeaderId>::Committed;
    pub(crate) type RefLogIdOf<'a> = crate::ports::openraft::log_id::ref_log_id::RefLogId<'a, CommittedLeaderIdOf>;
    pub type EntryPayloadOf = EntryPayload<DOf, NodeIdOf, NodeOf>;
    pub type DefaultEntryOf = crate::ports::openraft::Entry<CommittedLeaderIdOf, PayloadOf>;
    pub type StoredMembershipOf = crate::ports::openraft::StoredMembership<CommittedLeaderIdOf, NodeIdOf, NodeOf>;
    pub type SnapshotSignatureOf = crate::ports::openraft::storage::SnapshotSignature<CommittedLeaderIdOf>;
    pub type SnapshotMetaOf = crate::ports::openraft::storage::SnapshotMeta<CommittedLeaderIdOf, NodeIdOf, NodeOf>;
    pub type SnapshotOf<SD> = crate::ports::openraft::storage::Snapshot<CommittedLeaderIdOf, NodeIdOf, NodeOf, SD>;
    pub type SmSnapshotOf<SM> = SnapshotOf<SnapshotDataOf<SM>>;
    pub type MembershipStateOf = crate::ports::openraft::MembershipState<CommittedLeaderIdOf, NodeIdOf, NodeOf>;
    pub type ChangeMembershipErrorOf = crate::ports::openraft::errors::ChangeMembershipError<CommittedLeaderIdOf, NodeIdOf>;
    pub type InProgressOf = crate::ports::openraft::errors::InProgress<CommittedLeaderIdOf>;
    pub type SerdeInstantOf = crate::ports::openraft::metrics::SerdeInstant<InstantOf>;

    // Projections from a LeaderId type (LID: RaftLeaderId)
    pub(crate) type LeaderTerm<LID> = <LID as RaftLeaderId>::Term;
    pub(crate) type LeaderNodeId<LID> = <LID as RaftLeaderId>::NodeId;
    pub(crate) type LeaderCommitted<LID> = <LID as RaftLeaderId>::Committed;

    // Internal vote types parameterized by C
    pub(crate) type CommittedVoteOf = crate::ports::openraft::vote::committed::CommittedVote<LeaderIdOf>;
    pub(crate) type UncommittedVoteOf = crate::ports::openraft::vote::non_committed::UncommittedVote<LeaderIdOf>;

    pub type LogIdListOf = crate::ports::openraft::engine::log_id_list::LogIdList<CommittedLeaderIdOf>;
}

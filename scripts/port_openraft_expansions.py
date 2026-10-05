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

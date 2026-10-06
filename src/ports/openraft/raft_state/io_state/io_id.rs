//! Port of openraft `openraft/src/raft_state/io_state/io_id.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::cmp::Ordering;
use std::fmt;

use crate::ports::openraft::ErrorSubject;
use crate::ports::openraft::ErrorVerb;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::Vote;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::type_config::alias::CommittedLeaderIdOf;
use crate::ports::openraft::type_config::alias::CommittedVoteOf;
use crate::ports::openraft::type_config::alias::LeaderIdOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::UncommittedVoteOf;
use crate::ports::openraft::type_config::alias::VoteOf;
use crate::ports::openraft::vote::RaftVote;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use crate::ports::openraft::vote::ref_vote::RefVote;
use vstd::prelude::*;

verus! {

/// Uniquely identifies a monotonic increasing I/O operation to [`RaftLogStorage`].
///
/// Includes only IOs that make progress: [`save_vote()`] and [`append()`].
/// Operations like [`purge()`] and [`truncate_after()`] are excluded as they remove logs.
///
/// For details on when to use `IOId` vs [`LogIOId`], see: [`IOId`
/// documentation](crate::ports::openraft::docs::data::io_id).
///
/// [`RaftLogStorage`]: `crate::ports::openraft::storage::RaftLogStorage`
/// [`save_vote()`]: `crate::ports::openraft::storage::RaftLogStorage::save_vote()`
/// [`append()`]: `crate::ports::openraft::storage::RaftLogStorage::append()`
/// [`truncate_after()`]: `crate::ports::openraft::storage::RaftLogStorage::truncate_after()`
/// [`purge()`]: `crate::ports::openraft::storage::RaftLogStorage::purge()`
/// [`LogIOId`]: crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId
#[derive(Debug, Clone)]
#[derive(PartialEq, Eq)]
pub(crate) enum IOId
{
    /// Saving a non-committed vote, this kind of IO is not related to any log entries.
    Vote(UncommittedVoteOf),

    /// Saving log entries by a Leader, which is identified by a committed vote.
    Log(LogIOId),
}

#[verifier::external]
impl fmt::Display for IOId
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Vote(vote) => write!(f, "({})", vote),
            Self::Log(log_id) => write!(f, "({})", log_id),
        }
    }
}

/// Implement `PartialOrd` for `IOId`
///
/// Compare the `vote` first, if votes are equal, compare the `last_log_id`.
impl PartialOrd for IOId
{
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        let res = self.as_ref_vote().partial_cmp(&other.as_ref_vote())?;
        match res {
            Ordering::Less => Some(Ordering::Less),
            Ordering::Greater => Some(Ordering::Greater),
            Ordering::Equal => self.last_log_id().partial_cmp(&other.last_log_id()),
        }
    }
}

impl IOId
{
    pub(crate) fn new(vote: &VoteOf) -> Self {
        if vote.is_committed() {
            Self::new_log_io(vote.to_committed(), None)
        } else {
            Self::new_vote_io(vote.to_non_committed())
        }
    }

    pub(crate) fn new_vote_io(vote: UncommittedVoteOf) -> Self {
        Self::Vote(vote)
    }

    pub(crate) fn new_log_io(committed_vote: CommittedVoteOf, last_log_id: Option<LogIdOf>) -> Self {
        Self::Log(LogIOId::new(committed_vote, last_log_id))
    }

    /// Returns the vote for application-facing APIs.
    ///
    /// Uses the trait type `VoteOf<C>` which may be user-defined.
    /// For existing metrics and application state APIs.
    #[allow(clippy::wrong_self_convention)]
    // The above lint is disabled because in future Vote may not be `Copy`
    pub(crate) fn to_app_vote(&self) -> VoteOf {
        match self {
            Self::Vote(non_committed_vote) => non_committed_vote.clone().into_vote(),
            Self::Log(log_io_id) => log_io_id.committed_vote.clone().into_vote(),
        }
    }

    /// Unpack into internal vote and last log id for progress tracking.
    ///
    /// Returns the concrete `Vote<C::LeaderId>` type (not trait `VoteOf<C>`) because
    /// progress tracking requires `PartialOrd`, which user-defined `VoteOf<C>`
    /// may not implement.
    pub(crate) fn to_vote_and_log_id(&self) -> (Vote<<C as crate::ports::openraft::RaftTypeConfig>::LeaderId>, Option<LogIdOf>) {
        match self {
            Self::Vote(non_committed_vote) => (non_committed_vote.clone().into_internal_vote(), None),
            Self::Log(log_io_id) => (
                log_io_id.committed_vote.clone().into_internal_vote(),
                log_io_id.log_id.clone(),
            ),
        }
    }

    pub(crate) fn as_ref_vote(&self) -> RefVote<'_, <C as crate::ports::openraft::RaftTypeConfig>::LeaderId> {
        match self {
            Self::Vote(non_committed_vote) => non_committed_vote.as_ref_vote(),
            Self::Log(log_io_id) => log_io_id.committed_vote.as_ref_vote(),
        }
    }

    pub(crate) fn leader_id(&self) -> &LeaderIdOf {
        match self {
            Self::Vote(uncommitted_vote) => uncommitted_vote.leader_id(),
            Self::Log(log_io_id) => log_io_id.leader_id(),
        }
    }

    /// Return the CommittedVote that represent a leader, if it contains.
    pub(crate) fn to_committed_vote(&self) -> Option<CommittedVoteOf> {
        match self {
            Self::Vote(_) => None,
            Self::Log(log_io_id) => Some(log_io_id.to_committed_vote()),
        }
    }

    /// Return the `CommittedLeaderId` if the io progress is submitted by a committed(established)
    /// leader.
    #[allow(dead_code)]
    pub(crate) fn committed_leader_id(&self) -> Option<CommittedLeaderIdOf> {
        match self {
            Self::Vote(_) => None,
            Self::Log(log_io_id) => Some(log_io_id.committed_vote.committed_leader_id()),
        }
    }

    pub(crate) fn last_log_id(&self) -> Option<&LogIdOf> {
        match self {
            Self::Vote(_) => None,
            Self::Log(log_io_id) => log_io_id.log_id.as_ref(),
        }
    }

    /// Return the `subject` of this io operation, such as `Log` or `Vote`.
    #[verifier::external]
    pub(crate) fn subject(&self) -> ErrorSubject {
        match self {
            Self::Vote(_vote) => ErrorSubject::Vote,
            Self::Log(log_io_id) => {
                if let Some(log_id) = &log_io_id.log_id {
                    ErrorSubject::Log(log_id.clone())
                } else {
                    ErrorSubject::Logs
                }
            }
        }
    }

    /// Return the `verb` of this io operation, such as `Write` or `Read`.
    #[verifier::external]
    pub(crate) fn verb(&self) -> ErrorVerb {
        ErrorVerb::Write
    }
}

// [O2] order spec deferred (O4): `obeys_partial_cmp_spec` is false, the exec result unconstrained in proofs
impl vstd::std_specs::cmp::PartialOrdSpecImpl<IOId> for IOId
{
    open spec fn obeys_partial_cmp_spec() -> bool { false }
    open spec fn partial_cmp_spec(&self, other: &IOId) -> Option<Ordering> { arbitrary() }
}

} // verus!

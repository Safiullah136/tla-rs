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
#[derive(Debug, Clone, Copy)]
#[derive(PartialEq, Eq)]
pub enum IOId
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
    pub(crate) fn new(vote: &VoteOf) -> (r: Self)
        ensures r == IOId::of_vote_spec(*vote),
    {
        if vote.is_committed() {
            Self::new_log_io(vote.to_committed(), None)
        } else {
            Self::new_vote_io(vote.to_non_committed())
        }
    }

    pub(crate) fn new_vote_io(vote: UncommittedVoteOf) -> (r: Self)
        ensures r == IOId::Vote(vote),
    {
        Self::Vote(vote)
    }

    pub(crate) fn new_log_io(committed_vote: CommittedVoteOf, last_log_id: Option<LogIdOf>) -> (r: Self)
        ensures r == IOId::Log(LogIOId { committed_vote, log_id: last_log_id }),
    {
        Self::Log(LogIOId::new(committed_vote, last_log_id))
    }

    /// Returns the vote for application-facing APIs.
    ///
    /// Uses the trait type `VoteOf<C>` which may be user-defined.
    /// For existing metrics and application state APIs.
    #[allow(clippy::wrong_self_convention)]
    // The above lint is disabled because in future Vote may not be `Copy`
    pub(crate) fn to_app_vote(&self) -> (r: VoteOf)
        ensures r.leader_id == self.io_vote_parts().0, r.committed == self.io_vote_parts().1,
    {
        match self {
            Self::Vote(non_committed_vote) => non_committed_vote.clone().into_internal_vote(),
            Self::Log(log_io_id) => log_io_id.committed_vote.clone().into_internal_vote(),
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

    pub(crate) fn as_ref_vote(&self) -> (r: RefVote<'_, <C as crate::ports::openraft::RaftTypeConfig>::LeaderId>)
        ensures *r.leader_id == self.io_vote_parts().0, r.committed == self.io_vote_parts().1,
    {
        match self {
            Self::Vote(non_committed_vote) => non_committed_vote.as_ref_vote(),
            Self::Log(log_io_id) => log_io_id.committed_vote.as_ref_vote(),
        }
    }

    pub(crate) fn leader_id(&self) -> (r: &LeaderIdOf)
        ensures *r == self.io_vote_parts().0,   // [fix, F-O1]
    {
        match self {
            Self::Vote(uncommitted_vote) => uncommitted_vote.leader_id(),
            Self::Log(log_io_id) => log_io_id.leader_id(),
        }
    }

    /// Return the CommittedVote that represent a leader, if it contains.
    pub(crate) fn to_committed_vote(&self) -> (r: Option<CommittedVoteOf>)
        ensures r == (match *self { IOId::Vote(_) => None, IOId::Log(l) => Some(l.committed_vote) }),   // [O4-4]
    {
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

    pub(crate) fn last_log_id(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.last_log_id_spec() == Some(*x), None => self.last_log_id_spec() is None },
    {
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

// [O3] `IOId`'s order (hand-written `partial_cmp`): the vote order on the io's vote (a vote io is
// uncommitted, a log io committed), then the log position; verified.
impl IOId
{
    pub open spec fn io_vote_parts(&self) -> (LeaderIdOf, bool) {
        match self {
            IOId::Vote(v) => (v.leader_id, false),
            IOId::Log(l) => (l.committed_vote.leader_id, true),
        }
    }

    pub open spec fn last_log_id_spec(&self) -> Option<LogIdOf> {
        match self {
            IOId::Vote(_) => None,
            IOId::Log(l) => l.log_id,
        }
    }

    /// [O3] `IOId::new(vote)` in specifications: a vote io for an uncommitted vote, a log io (no position) for a committed one
    pub open spec fn of_vote_spec(v: VoteOf) -> IOId {
        if v.committed {
            IOId::Log(LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: None })
        } else {
            IOId::Vote(crate::ports::openraft::vote::non_committed::UncommittedVote { leader_id: v.leader_id })
        }
    }
}

impl vstd::std_specs::cmp::PartialOrdSpecImpl<IOId> for IOId
{
    open spec fn obeys_partial_cmp_spec() -> bool { <LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() }
    open spec fn partial_cmp_spec(&self, other: &IOId) -> Option<core::cmp::Ordering> {
        let (a, ac) = self.io_vote_parts();
        let (b, bc) = other.io_vote_parts();
        match crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, b, bc) {
            Some(core::cmp::Ordering::Less) => Some(core::cmp::Ordering::Less),
            Some(core::cmp::Ordering::Greater) => Some(core::cmp::Ordering::Greater),
            Some(core::cmp::Ordering::Equal) => <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.last_log_id_spec(), &other.last_log_id_spec()),
            None => None,
        }
    }
}

} // verus!

//! Port of openraft `openraft/src/entry/entry.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;


use crate::ports::openraft::Membership;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::entry::RaftPayload;
use crate::ports::openraft::log_id::LogId;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

/// A Raft log entry.
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub struct Entry<CLID, P>
where
    CLID: RaftCommittedLeaderId,
    P: RaftPayload,
{
    /// The log ID uniquely identifying this entry.
    pub log_id: LogId<CLID>,

    /// This entry's payload.
    pub payload: P,
}

impl<CLID, P> Clone for Entry<CLID, P>
where
    CLID: RaftCommittedLeaderId,
    P: RaftPayload + Clone,
{
    fn clone(&self) -> Self {
        Self {
            log_id: self.log_id.clone(),
            payload: self.payload.clone(),
        }
    }
}

#[verifier::external]
impl<CLID, P> fmt::Debug for Entry<CLID, P>
where
    CLID: RaftCommittedLeaderId,
    P: RaftPayload,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Entry").field("log_id", &self.log_id).field("payload", &self.payload).finish()
    }
}

impl<CLID, P> PartialEq for Entry<CLID, P>
where
    CLID: RaftCommittedLeaderId,
    P: RaftPayload + PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.log_id == other.log_id && self.payload == other.payload
    }
}

impl<CLID, P> AsRef<Entry<CLID, P>> for Entry<CLID, P>
where
    CLID: RaftCommittedLeaderId,
    P: RaftPayload,
{
    fn as_ref(&self) -> &Entry<CLID, P> {
        self
    }
}

#[verifier::external]
impl<CLID, P> fmt::Display for Entry<CLID, P>
where
    CLID: RaftCommittedLeaderId,
    P: RaftPayload,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.log_id, self.payload)
    }
}

impl<CLID, P> RaftEntry for Entry<CLID, P>
where
    CLID: RaftCommittedLeaderId,
    P: RaftPayload,
{
    type CommittedLeaderId = CLID;
    type Payload = P;

    open spec fn log_id_spec(&self) -> LogId<CLID> { self.log_id }

    open spec fn payload_spec(&self) -> P { self.payload }

    fn new(log_id: LogId<CLID>, payload: P) -> (r: Self)
        ensures r.log_id_spec() == log_id,
            r.payload_spec() == payload,   // [OCH-5]
            r.has_membership_spec() == payload.has_membership_spec(), r.membership_spec() == payload.membership_spec(),   // [O8-3]
    {
        Self { log_id, payload }
    }

    fn log_id_parts(&self) -> (r: (&CLID, u64))
        ensures *r.0 == self.log_id_spec().leader_id, r.1 == self.log_id_spec().index,
    {
        (&self.log_id.leader_id, self.log_id.index)
    }

    fn set_log_id(&mut self, new: LogId<CLID>) {
        self.log_id = new;
    }

    open spec fn has_membership_spec(&self) -> bool { self.payload.has_membership_spec() }   // [O8-3]

    open spec fn membership_spec(&self) -> Membership<P::NodeId, P::Node> { self.payload.membership_spec() }

    fn get_membership(&self) -> Option<Membership<P::NodeId, P::Node>> {
        self.payload.get_membership()
    }
}

// [O2] equality spec deferred (O4): `obeys_eq_spec` is false, the exec result unconstrained in proofs
impl<CLID, P> vstd::std_specs::cmp::PartialEqSpecImpl<Entry<CLID, P>> for Entry<CLID, P>
where
    CLID: RaftCommittedLeaderId,
    P: RaftPayload + PartialEq,
{
    open spec fn obeys_eq_spec() -> bool { false }
    open spec fn eq_spec(&self, other: &Entry<CLID, P>) -> bool { arbitrary() }
}

} // verus!

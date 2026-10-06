//! Port of openraft `openraft/src/core/raft_msg/membership_payloads.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use crate::ports::openraft::Membership;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::async_runtime::OneshotSender;
use crate::ports::openraft::entry::RaftPayload;
use crate::ports::openraft::type_config::alias::OneshotSenderOf;
use vstd::prelude::*;

verus! {

/// The base payloads a membership change offers for the entry `RaftCore` computes.
///
/// A change proposes one entry, and `RaftCore` decides the shape of its membership. The caller
/// therefore cannot know in advance which entry its payload lands on, so it hands over one
/// payload per shape and lets `RaftCore` select.
pub(crate) enum MembershipPayloads
{
    /// The change cannot compute a joint membership, so one payload covers its only entry.
    ///
    /// Adding a learner and flattening a joint membership both leave the voter sets alone.
    Uniform(<C as crate::ports::openraft::RaftTypeConfig>::Payload),

    /// The change may compute a joint or a uniform membership.
    ///
    /// `RaftCore` selects the payload of the computed shape and sends the other one back through
    /// `unused_tx`. A joint membership therefore returns `uniform`, which the caller spends on
    /// the entry that flattens that joint membership.
    JointOrUniform {
        joint: <C as crate::ports::openraft::RaftTypeConfig>::Payload,
        uniform: <C as crate::ports::openraft::RaftTypeConfig>::Payload,
        unused_tx: OneshotSenderOf<<C as crate::ports::openraft::RaftTypeConfig>::Payload>,
    },
}

impl MembershipPayloads
{
    /// Bind `membership` into the payload that matches its shape, and return that payload.
    pub(crate) fn select(self, membership: Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>) -> <C as crate::ports::openraft::RaftTypeConfig>::Payload {
        let payload = match self {
            Self::Uniform(uniform) => uniform,
            Self::JointOrUniform {
                joint,
                uniform,
                unused_tx,
            } => {
                let (selected, unused) = if membership.is_joint() {
                    (joint, uniform)
                } else {
                    (uniform, joint)
                };

                // The caller owns the payload this entry does not spend. It needs the uniform
                // one back to write the entry that flattens a joint membership.
                let _ = unused_tx.send(unused);
                selected
            }
        };

        payload.with_membership(membership)
    }
}

} // verus!

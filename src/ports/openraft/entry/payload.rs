//! Port of openraft `openraft/src/entry/payload.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! Entry payload types for log entries.

use std::fmt;
use std::fmt::Formatter;


use crate::ports::openraft::AppData;
use crate::ports::openraft::Membership;
use crate::ports::openraft::node::Node;
use crate::ports::openraft::node::NodeId;
use vstd::prelude::*;

verus! {

/// Log entry payload variants.
#[derive(PartialEq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
pub enum EntryPayload<D, NID, N>
where
    D: AppData,
    NID: NodeId,
    N: Node,
{
    /// An empty payload committed by a new cluster leader.
    Blank,

    /// Normal application data.
    Normal(D),

    /// A change-membership log entry.
    Membership(Membership<NID, N>),
}

impl<D, NID, N> Clone for EntryPayload<D, NID, N>
where
    D: AppData + Clone,
    NID: NodeId,
    N: Node,
{
    fn clone(&self) -> Self {
        match self {
            EntryPayload::Blank => EntryPayload::Blank,
            EntryPayload::Normal(n) => EntryPayload::Normal(n.clone()),
            EntryPayload::Membership(m) => EntryPayload::Membership(m.clone()),
        }
    }
}

#[verifier::external]
impl<D, NID, N> fmt::Debug for EntryPayload<D, NID, N>
where
    D: AppData,
    NID: NodeId,
    N: Node,
{
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            EntryPayload::Blank => write!(f, "blank")?,
            EntryPayload::Normal(app_data) => write!(f, "normal:{:?}", app_data)?,
            EntryPayload::Membership(c) => {
                write!(f, "membership:{:?}", c)?;
            }
        }

        Ok(())
    }
}

#[verifier::external]
impl<D, NID, N> fmt::Display for EntryPayload<D, NID, N>
where
    D: AppData,
    NID: NodeId,
    N: Node,
{
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            EntryPayload::Blank => write!(f, "blank")?,
            EntryPayload::Normal(app_data) => write!(f, "normal:{}", app_data)?,
            EntryPayload::Membership(c) => {
                write!(f, "membership:{}", c)?;
            }
        }

        Ok(())
    }
}

impl<D, NID, N> EntryPayload<D, NID, N>
where
    D: AppData,
    NID: NodeId,
    N: Node,
{
    pub fn type_str(&self) -> &'static str {
        match self {
            EntryPayload::Blank => "Blank",
            EntryPayload::Normal(_) => "Normal",
            EntryPayload::Membership(_) => "Membership",
        }
    }
}

impl<AppData, NID, N> crate::ports::openraft::entry::raft_payload::RaftPayload for EntryPayload<AppData, NID, N>
where
    AppData: crate::ports::openraft::AppData,
    NID: NodeId,
    N: Node,
{
    type D = AppData;
    type NodeId = NID;
    type Node = N;

    open spec fn blank_spec() -> Self { EntryPayload::Blank }   // [O4]

    fn blank() -> (r: Self)
        ensures r == Self::blank_spec(),   // [O4] the impl repeats the trait's ensures (a struct-literal tail)
    {
        EntryPayload::Blank
    }

    fn with_normal(self, data: AppData) -> Self {
        EntryPayload::Normal(data)
    }

    fn with_membership(self, membership: Membership<NID, N>) -> (r: Self)
        ensures r.has_membership_spec(), r.membership_spec() == membership,   // [O8-3] the impl repeats the trait's ensures
    {
        EntryPayload::Membership(membership)
    }

    open spec fn has_membership_spec(&self) -> bool { self is Membership }   // [O8-3]

    open spec fn membership_spec(&self) -> Membership<NID, N> { self->Membership_0 }

    fn get_membership(&self) -> (r: Option<Membership<NID, N>>)
        ensures r is Some == self is Membership,
    {
        if let EntryPayload::Membership(m) = self {
            Some(m.clone())
        } else {
            None
        }
    }
}

#[cfg(test)]
#[verifier::external]
mod tests {
    use std::collections::BTreeSet;

    use crate::ports::openraft::entry::RaftPayload;
    use crate::ports::openraft::entry::payload::EntryPayload;

    #[test]
    fn test_constructors() {
        let actual = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::blank();
        assert_eq!(actual, EntryPayload::Blank);

        let actual = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::normal(3);
        assert_eq!(actual, EntryPayload::Normal(3));

        let membership = crate::ports::openraft::Membership::new_with_defaults(vec![BTreeSet::from([1, 2])], vec![]);
        let actual = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::membership(membership.clone());
        assert_eq!(actual, EntryPayload::Membership(membership));
    }

    #[test]
    fn test_with_membership_replaces_normal() {
        let membership = crate::ports::openraft::Membership::new_with_defaults(vec![BTreeSet::from([1, 2])], vec![]);
        let payload = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::Normal(3);

        let actual = payload.with_membership(membership.clone());

        let expected = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::Membership(membership);
        assert_eq!(actual, expected);
    }

    #[test]
    fn test_with_normal_replaces_membership() {
        let membership = crate::ports::openraft::Membership::new_with_defaults(vec![BTreeSet::from([1, 2])], vec![]);
        let payload = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::Membership(membership);

        let actual = payload.with_normal(3);

        let expected = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::Normal(3);
        assert_eq!(actual, expected);
    }

    #[test]
    #[verifier::external_body]
    fn test_debug() {
        let blank = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::Blank;
        assert_eq!(format!("{:?}", blank), "blank");

        let normal = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::Normal(3);
        assert_eq!(format!("{:?}", normal), "normal:3");

        let membership = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::Membership(crate::ports::openraft::Membership::new_with_defaults(
            vec![BTreeSet::from([1, 2])],
            vec![]));
        assert_eq!(
            format!("{:?}", membership),
            "membership:Membership { configs: [{1, 2}], nodes: {1: EmptyNode, 2: EmptyNode} }"
        );
    }

    #[test]
    #[verifier::external_body]
    fn test_display() {
        let blank = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::Blank;
        assert_eq!(format!("{}", blank), "blank");

        let normal = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::Normal(3);
        assert_eq!(format!("{}", normal), "normal:3");

        let membership = EntryPayload::<u64, u64, crate::ports::openraft::EmptyNode>::Membership(crate::ports::openraft::Membership::new_with_defaults(
            vec![BTreeSet::from([1, 2])],
            vec![]));
        assert_eq!(
            format!("{}", membership),
            "membership:{voters:[{1:EmptyNode,2:EmptyNode}], learners:[]}"
        );
    }
}

} // verus!

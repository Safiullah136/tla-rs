//! Port of openraft `openraft/src/membership/membership_impl_quorum_set.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::collections::BTreeSet;

use crate::ports::openraft::Membership;
use crate::ports::openraft::node::Node;
use crate::ports::openraft::node::NodeId;
use crate::ports::openraft::quorum::QuorumSet;
use vstd::prelude::*;

verus! {

impl<NID, N> QuorumSet for Membership<NID, N>
where
    NID: NodeId,
    N: Node,
{
    type Id = NID;

    /// [O4-Q] A joint quorum over the membership's configs.
    open spec fn is_quorum_spec(&self, ids: Set<NID>) -> bool { forall|i: int| 0 <= i < self.configs.len() ==> (#[trigger] self.configs[i]).is_quorum_spec(ids) }

    proof fn lemma_quorum_monotone(&self, a: Set<NID>, b: Set<NID>) {
        assert forall|i: int| 0 <= i < self.configs.len() implies (#[trigger] self.configs[i]).is_quorum_spec(b) by { self.configs[i].lemma_quorum_monotone(a, b); }
    }

    #[verifier::external_body]   // [O4-Q, trusted] asks every config over a cloned generic iterator
    #[verifier::loop_isolation(false)]
    fn is_quorum<'a, I>(&self, ids: I) -> bool
    where I: Iterator<Item = &'a NID> + Clone {
        for config in self.configs.iter() {
            if !config.is_quorum(ids.clone()) {
                return false;
            }
        }
        true
    }

    #[verifier::loop_isolation(false)]
    fn ids(&self) -> BTreeSet<NID> {
        let mut ids = BTreeSet::new();
        for config in self.configs.iter() {
            let config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(config);
            for id in config_snap.iter() {
                ids.insert(id.clone());
            }
        }
        ids
    }
}

#[cfg(test)]
#[verifier::external]
mod tests {
    use crate::ports::openraft::shims::maplit::btreemap;
    use crate::ports::openraft::shims::maplit::btreeset;

    use crate::ports::openraft::Membership;
    use crate::ports::openraft::quorum::QuorumSet;

    // `Membership` is the joint of its `configs`. `is_quorum`/`ids` read only `configs`,
    // so `nodes` is left empty in the quorum-set tests below.

    #[test]
    fn test_membership_is_quorum() -> anyhow::Result<()> {
        // Single config: simple majority.
        {
            let m12345 = Membership::<u64, crate::ports::openraft::EmptyNode> {
                configs: vec![btreeset! {1,2,3,4,5}],
                nodes: btreemap! {},
            };

            assert!(!m12345.is_quorum([0].iter()));
            assert!(!m12345.is_quorum([0, 1, 2].iter()));
            assert!(!m12345.is_quorum([6, 7, 8].iter()));
            assert!(m12345.is_quorum([1, 2, 3].iter()));
            assert!(m12345.is_quorum([3, 4, 5].iter()));
            assert!(m12345.is_quorum([1, 3, 4, 5].iter()));
        }

        // Joint config: must be a majority in every config.
        {
            let m12345_678 = Membership::<u64, crate::ports::openraft::EmptyNode> {
                configs: vec![btreeset! {1,2,3,4,5}, btreeset! {6,7,8}],
                nodes: btreemap! {},
            };

            assert!(!m12345_678.is_quorum([0].iter()));
            assert!(!m12345_678.is_quorum([0, 1, 2].iter()));
            assert!(!m12345_678.is_quorum([6, 7, 8].iter()));
            assert!(!m12345_678.is_quorum([1, 2, 3].iter()));
            assert!(m12345_678.is_quorum([1, 2, 3, 6, 7].iter()));
            assert!(m12345_678.is_quorum([1, 2, 3, 4, 7, 8].iter()));
        }

        Ok(())
    }

    #[test]
    fn test_membership_ids() -> anyhow::Result<()> {
        let m12345_678 = Membership::<u64, crate::ports::openraft::EmptyNode> {
            configs: vec![btreeset! {1,2,3,4,5}, btreeset! {4,5,6,7,8}],
            nodes: btreemap! {},
        };

        assert_eq!(btreeset! {1,2,3,4,5,6,7,8}, m12345_678.ids().into_iter().collect());

        Ok(())
    }
}

} // verus!

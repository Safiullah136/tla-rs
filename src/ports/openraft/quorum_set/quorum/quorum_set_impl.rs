//! Port of quorum-set 0.2.0 `src/quorum/quorum_set_impl.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::collections::BTreeSet;

use crate::ports::openraft::quorum_set::quorum::quorum_set::QuorumSet;
use vstd::prelude::*;

verus! {

/// Majority quorum implementation for a flat voter set.
///
/// A candidate set is accepted when it contains more than half of the IDs in
/// this [`BTreeSet`]. An empty [`BTreeSet`] accepts no candidate set, unlike
/// an empty joint config ([`Vec<BTreeSet>`]), which accepts every candidate
/// set.
impl<ID> QuorumSet for BTreeSet<ID>
where ID: Ord + Clone
{
    type Id = ID;
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::loop_isolation(false)]
    fn is_quorum<'a, I>(&self, ids: I) -> bool
    where
        ID: 'a,
        I: Iterator<Item = &'a ID> + Clone,
    {
        // [O2, T3] `count` counts the matched voters (the original counted twice and compared with the
        // size; `2c > n` is `c > n / 2`), overflow-free with its loop invariant
        let mut count: usize = 0;
        let limit = self.len();
        let self_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(self);
        for k in 0..self_snap.len()
            invariant count <= k,
        {
            let id = &self_snap[k];
            let mut found = false;
            let mut candidates = ids.clone();
            loop {
                match candidates.next() {
                    Some(candidate) => {
                        if candidate == id {
                            found = true;
                            break;
                        }
                    }
                    None => break,
                }
            }
            if found {
                count += 1;
                if count > limit / 2 {
                    return true;
                }
            }
        }
        false
    }

    fn ids(&self) -> BTreeSet<ID> {
        self.clone()
    }
}

/// Joint quorum implementation for multiple flat voter sets.
///
/// A candidate set is accepted only when it is a majority quorum in every
/// member config. [`QuorumSet::ids`] returns the deduplicated union of all
/// config IDs. An empty [`Vec`] accepts every candidate set: with no member
/// config, the requirement is vacuously satisfied.
impl<ID> QuorumSet for Vec<BTreeSet<ID>>
where ID: Ord + Clone
{
    type Id = ID;
    #[verifier::loop_isolation(false)]
    fn is_quorum<'a, I>(&self, ids: I) -> bool
    where
        ID: 'a,
        I: Iterator<Item = &'a ID> + Clone,
    {
        for config in self {
            if !config.is_quorum(ids.clone()) {
                return false;
            }
        }
        true
    }

    #[verifier::loop_isolation(false)]
    fn ids(&self) -> BTreeSet<ID> {
        let mut ids = BTreeSet::new();
        for config in self.iter() {
            let config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(config);
            for id in config_snap.iter() {
                ids.insert(id.clone());
            }
        }
        ids
    }
}

} // verus!

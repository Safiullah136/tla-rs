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
    fn is_quorum<'a, I>(&self, ids: I) -> bool
    where
        ID: 'a,
        I: Iterator<Item = &'a ID> + Clone,
    {
        let mut count = 0;
        let limit = self.len();
        for id in self.iter() {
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
                count += 2;
                if count > limit {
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

    fn ids(&self) -> BTreeSet<ID> {
        let mut ids = BTreeSet::new();
        for config in self.iter() {
            for id in config.iter() {
                ids.insert(id.clone());
            }
        }
        ids
    }
}

} // verus!

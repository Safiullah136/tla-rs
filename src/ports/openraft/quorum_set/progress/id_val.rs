//! Port of quorum-set 0.2.0 `src/progress/id_val.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;

use crate::ports::openraft::quorum_set::progress::VecProgressEntry;
use vstd::prelude::*;

verus! {

/// An ID and its associated value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IdVal<ID, Val> {
    /// Node ID.
    pub id: ID,

    /// Associated progress value.
    pub val: Val,
}

#[verifier::external]
impl<ID, Val> fmt::Display for IdVal<ID, Val>
where
    ID: fmt::Display,
    Val: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.id, self.val)
    }
}

impl<ID, Val> IdVal<ID, Val> {
    /// Create an [`IdVal`] with the provided ID and value.
    pub fn new(id: ID, val: Val) -> Self {
        Self { id, val }
    }
}

impl<ID, Val> IdVal<ID, Val>
where Val: Default
{
    /// Create an [`IdVal`] with the provided ID and `Val::default()`.
    pub fn new_default(id: ID) -> Self {
        Self::new(id, Default::default())
    }
}

impl<ID, Val> VecProgressEntry for IdVal<ID, Val>
where
    ID: PartialEq,
    Val: Clone + Default + Ord,
{
    type Id = ID;
    type Progress = Val;

    open spec fn id_spec(&self) -> ID { self.id }

    open spec fn progress_spec(&self) -> Val { self.val }

    fn id(&self) -> (r: &Self::Id)
        ensures *r == self.id_spec(),
    {
        &self.id
    }

    fn progress(&self) -> (r: &Self::Progress)
        ensures *r == self.progress_spec(),
    {
        &self.val
    }

    fn progress_mut(&mut self) -> &mut Self::Progress {
        &mut self.val
    }

    fn set_progress(&mut self, progress: Self::Progress)
        ensures self.progress_spec() == progress, self.id_spec() == old(self).id_spec(),
    {
        self.val = progress;
    }
}

#[cfg(test)]
mod tests {
    use super::IdVal;
    use crate::ports::openraft::quorum_set::progress::VecProgressEntry;

    #[test]
    fn test_new_and_new_default() {
        crate::ports::openraft::shims::verus_glue::assert_eq!(
            IdVal {
                id: 3u64,
                val: 7u64
            },
            IdVal::new(3, 7)
        );
        crate::ports::openraft::shims::verus_glue::assert_eq!(IdVal::new(2u64, 0u64), IdVal::new_default(2));
    }

    #[test]
    fn test_display() {
        crate::ports::openraft::shims::verus_glue::assert_eq!("3: 7", IdVal::new(3u64, 7u64).to_string());
    }

    #[test]
    fn test_vec_progress_entry_accessors() {
        let mut id_val = IdVal::new(3u64, 7u64);

        crate::ports::openraft::shims::verus_glue::assert_eq!(&3, id_val.id());
        crate::ports::openraft::shims::verus_glue::assert_eq!(&7, id_val.progress());

        *id_val.progress_mut() = 9;
        crate::ports::openraft::shims::verus_glue::assert_eq!(IdVal::new(3, 9), id_val);
    }
}

} // verus!

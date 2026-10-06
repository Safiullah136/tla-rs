//! Port of quorum-set 0.2.0 `src/progress/vec_progress_entry.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

#[cfg(doc)]
use crate::ports::openraft::quorum_set::VecProgress;
use vstd::prelude::*;

verus! {

/// Entry stored in [`VecProgress`].
///
/// [`VecProgress`] only uses the ID and progress value. Other entry fields are
/// application-owned state.
pub trait VecProgressEntry {
    /// ID type of the entry.
    type Id: PartialEq;

    /// Ordered progress value type.
    type Progress: Clone + Default + Ord;

    /// Return the ID this entry belongs to.
    /// [O3] The entry's parts in specifications
    spec fn id_spec(&self) -> Self::Id;

    spec fn progress_spec(&self) -> Self::Progress;

    fn id(&self) -> (r: &Self::Id)
        ensures *r == <Self as VecProgressEntry>::id_spec(self);

    /// Return the progress value used to calculate quorum acceptance.
    fn progress(&self) -> (r: &Self::Progress)
        ensures *r == <Self as VecProgressEntry>::progress_spec(self);

    /// Return the mutable progress value.
    fn progress_mut(&mut self) -> &mut Self::Progress;

    /// [O2, T3] Set the progress value (the closure-free form of `*progress_mut() = v`).
    fn set_progress(&mut self, progress: Self::Progress)
        ensures <Self as VecProgressEntry>::progress_spec(self) == progress, <Self as VecProgressEntry>::id_spec(self) == <Self as VecProgressEntry>::id_spec(old(self));

    /// Return the ID and progress value as references.
    fn id_progress(&self) -> (&Self::Id, &Self::Progress) {
        (self.id(), self.progress())
    }

    /// Return cloned ID and progress value.
    fn id_progress_owned(&self) -> (Self::Id, Self::Progress)
    where Self::Id: Clone {
        let (id, progress) = self.id_progress();
        (id.clone(), progress.clone())
    }
}

/// Entry with application-owned data stored beside progress.
pub trait VecProgressEntryData: VecProgressEntry {
    /// Application-owned data stored beside progress.
    type Data;

    /// Return the application-owned data.
    fn data(&self) -> &Self::Data;

    /// Return mutable application-owned data.
    fn data_mut(&mut self) -> &mut Self::Data;
}

impl<ID, Progress> VecProgressEntry for (ID, Progress)
where
    ID: PartialEq,
    Progress: Clone + Default + Ord,
{
    type Id = ID;
    type Progress = Progress;

    open spec fn id_spec(&self) -> ID { self.0 }

    open spec fn progress_spec(&self) -> Progress { self.1 }

    fn id(&self) -> (r: &Self::Id)
        ensures *r == self.id_spec(),
    {
        &self.0
    }

    fn progress(&self) -> (r: &Self::Progress)
        ensures *r == self.progress_spec(),
    {
        &self.1
    }

    fn progress_mut(&mut self) -> &mut Self::Progress {
        &mut self.1
    }

    fn set_progress(&mut self, progress: Self::Progress)
        ensures self.progress_spec() == progress, self.id_spec() == old(self).id_spec(),
    {
        self.1 = progress;
    }
}

#[cfg(test)]
mod tests {
    use super::VecProgressEntry;

    #[test]
    fn test_tuple_entry() {
        let mut entry = (3u64, 7u64);

        crate::ports::openraft::shims::verus_glue::assert_eq!(&3, entry.id());
        crate::ports::openraft::shims::verus_glue::assert_eq!(&7, entry.progress());
        crate::ports::openraft::shims::verus_glue::assert_eq!((&3, &7), entry.id_progress());
        crate::ports::openraft::shims::verus_glue::assert_eq!((3, 7), entry.id_progress_owned());

        *entry.progress_mut() = 9;
        crate::ports::openraft::shims::verus_glue::assert_eq!((3, 9), entry);
    }
}

} // verus!

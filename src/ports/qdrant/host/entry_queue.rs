//! [QD5c] lib/storage/src/content_manager/consensus/entry_queue.rs at the pin: the range of committed entries still
//! to apply. Port changes are marked `[port, QT-Hn]` (port-audit.md, QD5c). Not ported (the driver does not call them):
//! `get_last_applied`, `set_from_snapshot`, `len`, `is_empty`.
#![allow(unused_imports)]
use vstd::prelude::*;

verus! {

pub type EntryId = u64;

#[derive(Debug, Clone, Copy, Default)] // [port, QT-H11] serde's derives dropped
pub struct EntryApplyProgressQueue(pub Option<(EntryId, EntryId)>); // [port, QT-H5] the field public (the specs read it)

impl EntryApplyProgressQueue {
    pub fn new(first: EntryId, last: EntryId) -> Self {
        Self(Some((first, last)))
    }

    /// [QD5c] `current`'s result.
    pub open spec fn spec_current(self) -> Option<EntryId> {
        match self.0 {
            Some((current_index, last_index)) => if current_index > last_index { None } else { Some(current_index) },
            None => None,
        }
    }

    /// Return oldest un-applied entry id if any
    pub fn current(&self) -> (r: Option<EntryId>)
        ensures r == self.spec_current(),
    {
        match self.0 {
            Some((current_index, last_index)) => {
                if current_index > last_index {
                    None
                } else {
                    Some(current_index)
                }
            }
            None => None,
        }
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn applied(&mut self)
        requires old(self).0 is Some ==> old(self).0.unwrap().0 < u64::MAX, // [QD5c] an entry index below the largest
        ensures
            final(self).0 == match old(self).0 {
                Some((current_index, last_index)) => Some(((current_index + 1) as u64, last_index)),
                None => None,
            },
    {
        // [port, QT-H12] `if let Some((current_index, _)) = &mut self.0 { *current_index += 1; }`: a match that
        // rebuilds the pair (no mutable borrow into the tuple)
        match self.0 {
            Some((current_index, last_index)) => {
                self.0 = Some((current_index + 1, last_index));
            }
            None => {}
        }
    }
}

} // verus!

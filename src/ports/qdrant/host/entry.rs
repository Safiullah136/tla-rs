//! [QD5b] lib/storage/src/content_manager/consensus_manager.rs at the pin: `apply_normal_entry`, a committed normal
//! entry applied and its waiting clients answered. Port changes are marked `[port, QT-Hn]` (port-audit.md, QD5b).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::ConsensusOperations;
use crate::ports::raftrs::eraftpb::Entry as RaftEntry;

verus! {

/// [port, QT-H8] `ConsensusOperations::try_from(&RaftEntry)` (`serde_cbor::from_slice` of the entry's data) and the
/// `?` conversion of its error (`From<serde_cbor::Error> for StorageError`, a service error). Trusted: serde_cbor.
#[verifier::external_body]
pub fn operation_of_entry(entry: &RaftEntry) -> (r: StorageResult<ConsensusOperations>)
    ensures
        r is Ok ==> spec_entry_op(entry.data@) == Some(r.unwrap()),
        r is Err ==> spec_entry_op(entry.data@) is None && r->Err_0 is ServiceError,
{
    unimplemented!("serde_cbor stays with the host")
}

impl<C: CollectionContainer> ConsensusManager<C> {
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_normal_entry(&mut self, entry: &RaftEntry) -> (r: Result<bool, StorageError>) // [port, QT-H1] `&self`
        ensures
            final(self).toc.spec_node_context() == old(self).toc.spec_node_context(),
            responded_one(*old(self), *final(self), entry.data@, r), // [QD5b] P4
    {
        let operation: ConsensusOperations = operation_of_entry(entry)?; // [port, QT-H8] `entry.try_into()?`

        if matches!(
            operation,
            ConsensusOperations::AddPeer { .. } | ConsensusOperations::RemovePeer(_)
        ) {
            return Err(StorageError::service_error(
                "Peer changes must be committed as configuration entries",
            ));
        }

        let result = self.apply_with_state_machine(&operation);
        let ghost applied = *self;
        self.notify_operation(&operation, result.clone());
        proof {
            assert(self.storage() == applied.storage());
            assert(self.host_inv() == applied.host_inv());
        }
        result
    }
}

} // verus!

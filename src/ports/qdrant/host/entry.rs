//! [QD5b] lib/storage/src/content_manager/consensus_manager.rs at the pin: `apply_normal_entry`, a committed normal
//! entry applied and its waiting clients answered. Port changes are marked `[port, QT-Hn]` (port-audit.md, QD5b).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::support_specs::clone_result;
use crate::ports::qdrant::ops::ConsensusOperations;
use crate::ports::raftrs::eraftpb::Entry as RaftEntry;
use crate::protocol::Qdrant::model as qm;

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
            old(self).node_inv() ==> final(self).node_inv(), // [QD5c] StateMatch, LogRefines, IOMatch
    {
        let ghost m0 = *self;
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
        self.notify_operation(&operation, clone_result(&result)); // [port, QS9] `result.clone()`
        // [QD5c] the operation's segment
        let ghost seg = Seg { op: operation, label: reading(m0, operation, result) };
        self.log = Ghost(NodeLog { history: self.log@.history.push(seg), ..self.log@ });
        proof {
            assert(self.storage() == applied.storage());
            assert(self.host_inv() == applied.host_inv());
            if m0.node_inv() {
                let h0 = m0.log@.history;
                let h1 = self.log@.history;
                let v0 = m0.log@.view0;
                assert(h1.drop_last() =~= h0);
                assert(h1.take(h0.len() as int) =~= h0);
                assert forall|i: int| 0 <= i < h1.len() && known(h1.take(i)) && (#[trigger] h1[i]).label is Step
                    implies qm::step(run(v0, h1.take(i)), h1[i].label->Step_0) is Some by {
                    if i < h0.len() {
                        assert(h1.take(i) =~= h0.take(i));
                        assert(h1[i] == h0[i]);
                    }
                }
                assert forall|i: int| 0 <= i < h1.len() implies self.responses@[i].0 == (#[trigger] h1[i]).op
                    && reads(h1[i].label, self.responses@[i].1) by {
                    if i < h0.len() { assert(h1[i] == h0[i]); }
                }
                if known(h1) {
                    assert forall|i: int| 0 <= i < h0.len() implies !(#[trigger] h0[i].label is Unknown) by {
                        assert(h1[i] == h0[i]);
                    }
                    assert(!(h1[h0.len() as int].label is Unknown));
                }
            }
        }
        result
    }
}

} // verus!

//! [A4] The bridge from the port's invariant to the composition theorem's
//! per-node certificate. Kept out of `raftrs/mod.rs` (declared from
//! `ports/mod.rs`) so that the bench harness, which maps the port's module
//! tree but not `refinement_proof/`, does not pull the distributed model in.

use vstd::prelude::*;
use crate::ports::raftrs::coupling::{rank, idx_view};
use crate::ports::raftrs::Raft;
use crate::ports::raftrs::storage::Storage;
use crate::protocol::Raft::ghost_log_compose::{cluster_c, node_cert};

verus! {

impl<T: Storage> Raft<T> {
    /// At any handler boundary the node's ghost log is a certificate for
    /// `theorem_compose`: the cluster size is the voter count and this
    /// node's server index is its rank among the voters (the canonical
    /// bijection every node computes from the same configuration).
    pub proof fn lemma_node_cert(&self)
        requires self.inv(),
        ensures
            self.c@ == cluster_c(self.universe().len() as int, idx_view(self.universe(), self.universe()), rank(self.universe(), self.r.id)),
            node_cert(self.log@, self.universe().len() as int, idx_view(self.universe(), self.universe()), rank(self.universe(), self.r.id)),
    {
    }
}

} // verus!

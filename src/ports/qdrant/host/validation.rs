//! [QD5a] lib/storage/src/content_manager/consensus_manager/validation.rs at the pin: the debug-build comparison of the
//! cached state with storage. [port, QT-H6] trusted, its result unconstrained: it reads storage and changes nothing,
//! and the driver only marks the cache for reloading on a report.
#![allow(unused_imports, unused_variables)]
use vstd::prelude::*;

use super::*;
use crate::ports::qdrant::csm::ClusterState;
use crate::ports::qdrant::ops::ConsensusOperations;

verus! {

#[verifier::external_body]
pub fn compare( // [port, QT-H5] `pub(super)`
    expected: &ClusterState,
    toc: &impl CollectionContainer,
    persistent: &Persistent,
    operations: &[ConsensusOperations],
) -> Option<String> {
    None
}

} // verus!

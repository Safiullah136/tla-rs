//! [DL1] delta-rs `kernel/models/actions.rs:207-231`: the two `ProtocolExt` methods the commit path calls.
use std::collections::HashSet;
use crate::ports::deltars::kernel::{Protocol, TableFeature};
use vstd::prelude::*;

verus! {

/// delta-rs `kernel/models/actions.rs:207-209`: the two methods the commit path calls.
pub(crate) trait ProtocolExt {
    fn reader_features_set(&self) -> Option<HashSet<TableFeature>>;
    fn writer_features_set(&self) -> Option<HashSet<TableFeature>>;
}

/// delta-rs `kernel/models/actions.rs:222-231`; the `map(..).collect()` chain is a loop (T3).
impl ProtocolExt for Protocol {
    fn reader_features_set(&self) -> Option<HashSet<TableFeature>> {
        match self.reader_features() {
            Some(features) => Some(feature_set(features)),
            None => None,
        }
    }

    fn writer_features_set(&self) -> Option<HashSet<TableFeature>> {
        match self.writer_features() {
            Some(features) => Some(feature_set(features)),
            None => None,
        }
    }
}

/// `features.iter().cloned().collect()` (T3).
pub fn feature_set(features: &[TableFeature]) -> HashSet<TableFeature> {
    let mut out: HashSet<TableFeature> = HashSet::new();
    for f in features.iter() {
        out.insert(f.clone());
    }
    out
}

} // verus!

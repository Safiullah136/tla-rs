//! TiKV `src/storage/txn/sched_pool.rs`, the one function the prewrite action calls (T9-subset): whether a
//! cluster feature is enabled. Upstream reads a thread-local copy of PD's feature gate (the cluster version);
//! here it is a process-wide switch, a **host parameter** (default: off, as TiKV's `FeatureGate::default()`;
//! `LAST_CHANGE_TS` only adds a hint to lock records). Listed in surface/trusted.txt when the file enters `verus!`.
use std::sync::atomic::{AtomicBool, Ordering};
use vstd::prelude::*;

use crate::ports::tikv::shims::pd_client::Feature;
use crate::ports::tikv::surface::host_types::features_enabled;

static FEATURES_ENABLED: AtomicBool = AtomicBool::new(false);

verus! {
/// [T-slice] A host parameter (`gate.md` H1): the switch's value, `features_enabled()`.
#[verifier::external_body]
pub fn tls_can_enable(_feature: Feature) -> (r: bool)
    ensures r == features_enabled()
{
    FEATURES_ENABLED.load(Ordering::Relaxed)
}
} // verus!

/// The harness's switch (upstream: `set_tls_feature_gate`).
pub fn set_features_enabled(on: bool) {
    FEATURES_ENABLED.store(on, Ordering::Relaxed)
}

/// [T1b, T9-subset] `tls_collect_keyread_histogram_vec`: a metric (a no-op here).
pub fn tls_collect_keyread_histogram_vec(_cmd: &str, _count: f64) {}

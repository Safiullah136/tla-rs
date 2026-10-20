//! TiKV `src/storage/txn/sched_pool.rs`, the one function the prewrite action calls (T9-subset): whether a
//! cluster feature is enabled. Upstream reads a thread-local copy of PD's feature gate (the cluster version);
//! here it is a process-wide switch, a **host parameter** (default: off, as TiKV's `FeatureGate::default()`;
//! `LAST_CHANGE_TS` only adds a hint to lock records). Listed in surface/trusted.txt when the file enters `verus!`.
use std::sync::atomic::{AtomicBool, Ordering};

use crate::ports::tikv::shims::pd_client::Feature;

static FEATURES_ENABLED: AtomicBool = AtomicBool::new(false);

pub fn tls_can_enable(_feature: Feature) -> bool {
    FEATURES_ENABLED.load(Ordering::Relaxed)
}

/// The harness's switch (upstream: `set_tls_feature_gate`).
pub fn set_features_enabled(on: bool) {
    FEATURES_ENABLED.store(on, Ordering::Relaxed)
}

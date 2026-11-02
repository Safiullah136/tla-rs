//! Shim for `pd_client` (T9-import): the error type an mvcc error wraps (never constructed in the gate), and
//! the cluster-feature record of the feature gate (`Feature::require`, verbatim from `feature_gate.rs`).
#[derive(Debug)]
pub struct Error(pub String);
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "pd: {}", self.0) }
}
impl std::error::Error for Error {}

const fn ver_to_val(major: u64, minor: u64, patch: u64) -> u64 {
    major << 32 | minor << 16 | patch
}

#[derive(Copy, Clone)]
pub struct Feature {
    ver: u64,
}

impl Feature {
    pub const fn require(major: u64, minor: u64, patch: u64) -> Feature {
        Feature {
            ver: ver_to_val(major, minor, patch),
        }
    }
}

/// [T2-3] The cluster feature gate the scheduler's struct names (never read here: `tls_can_enable` is the port's switch).
#[derive(Default, Clone)]
pub struct FeatureGate;

impl FeatureGate {
    /// [PL-8] Whether the cluster runs a version with the feature: the port's cluster is v8.5 throughout, so every feature
    /// the scheduler asks this gate for (`IN_MEMORY_PESSIMISTIC_LOCK`, 6.0.0) is enabled.
    pub fn can_enable(&self, _feature: Feature) -> bool { true }
}

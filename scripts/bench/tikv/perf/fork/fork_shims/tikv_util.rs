//! [TiKV perf fork] `tikv_util` and the port's single-call helpers on its `Instant`.
pub use ::tikv_util::*;

/// The port's `Instant::saturating_elapsed_nanos` / `saturating_nanos_since` (shims/tikv_util/mod.rs: one call each
/// where upstream chains `saturating_elapsed().as_nanos() as u64`; the verifier has no `Duration`).
pub trait InstantNanos {
    fn saturating_elapsed_nanos(&self) -> u64;
    fn saturating_nanos_since(&self, earlier: ::tikv_util::time::Instant) -> u64;
}
impl InstantNanos for ::tikv_util::time::Instant {
    fn saturating_elapsed_nanos(&self) -> u64 { self.saturating_elapsed().as_nanos() as u64 }
    fn saturating_nanos_since(&self, earlier: ::tikv_util::time::Instant) -> u64 {
        self.saturating_duration_since(earlier).as_nanos() as u64
    }
}

//! [TiKV perf fork] `engine_traits` and the port's `NoMetrics` (shims/engine_traits.rs).
pub use ::engine_traits::*;

/// A metrics collector that counts nothing (the port's; upstream passes the engine's own collector).
pub struct NoMetrics;
impl ::engine_traits::IterMetricsCollector for NoMetrics {
    fn internal_delete_skipped_count(&self) -> u64 { 0 }
    fn internal_key_skipped_count(&self) -> u64 { 0 }
}

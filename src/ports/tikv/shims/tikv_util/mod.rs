//! Shim for `tikv_util` (T9-import). `codec/` and `keybuilder.rs` are the pinned sources carried verbatim
//! (the codec is trusted, roadmap §0; seeded by `scripts/port_seed_tikv.py`); the rest are the small
//! items the ported code names: `Either`, the heap-size accounting, the clock, the panic mark and the
//! critical-error counter (no-ops here).
pub mod codec;
pub mod keybuilder;
pub mod memory;
pub mod deadline;   // seeded verbatim
pub mod lru;        // seeded verbatim

use vstd::prelude::*;

verus! { // [T-slice] `Either` carries the lock-or-shared-locks value through the verified readers
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum Either<L, R> { Left(L), Right(R) }

impl<L, R> Either<L, R> {
    pub fn as_ref(&self) -> (r: Either<&L, &R>)
        ensures match self { Either::Left(l) => r == Either::<&L, &R>::Left(l), Either::Right(x) => r == Either::<&L, &R>::Right(x) }
    { match self { Either::Left(l) => Either::Left(l), Either::Right(r) => Either::Right(r) } }
    #[verifier::external]
    pub fn as_mut(&mut self) -> Either<&mut L, &mut R> { match self { Either::Left(l) => Either::Left(l), Either::Right(r) => Either::Right(r) } }
    pub fn left(self) -> (r: Option<L>)
        ensures r == match self { Either::Left(l) => Some(l), Either::Right(_) => None::<L> }
    { match self { Either::Left(l) => Some(l), _ => None } }
    pub fn right(self) -> (r: Option<R>)
        ensures r == match self { Either::Right(x) => Some(x), Either::Left(_) => None::<R> }
    { match self { Either::Right(r) => Some(r), _ => None } }
    pub fn is_left(&self) -> (r: bool) ensures r == (self is Left) { matches!(self, Either::Left(_)) }
    pub fn is_right(&self) -> (r: bool) ensures r == (self is Right) { matches!(self, Either::Right(_)) }
}
} // verus!

pub mod time {
    pub use std::time::Duration;
    /// A monotonic clock reading (std's; TiKV's coarse clock is the same clock here).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub struct Instant(std::time::Instant);
    impl Instant {
        pub fn now() -> Instant { Instant(std::time::Instant::now()) }
        pub fn now_coarse() -> Instant { Instant(std::time::Instant::now()) }
        pub fn saturating_elapsed(&self) -> Duration { self.0.elapsed() }
        pub fn saturating_elapsed_secs(&self) -> f64 { self.0.elapsed().as_secs_f64() }
        /// [T2-3b] `saturating_elapsed().as_nanos() as u64`, as one call (the verifier has no `Duration`)
        pub fn saturating_elapsed_nanos(&self) -> u64 { self.0.elapsed().as_nanos() as u64 }
        /// [T2-3b] `saturating_duration_since(earlier).as_nanos() as u64`, as one call
        pub fn saturating_nanos_since(&self, earlier: Instant) -> u64 { self.0.saturating_duration_since(earlier.0).as_nanos() as u64 }
        pub fn duration_since(&self, earlier: Instant) -> Duration { self.0.duration_since(earlier.0) }
        pub fn saturating_duration_since(&self, earlier: Instant) -> Duration { self.0.saturating_duration_since(earlier.0) }
    }
    impl std::ops::Add<Duration> for Instant { type Output = Instant; fn add(self, d: Duration) -> Instant { Instant(self.0 + d) } }
    impl std::ops::Sub<Instant> for Instant { type Output = Duration; fn sub(self, o: Instant) -> Duration { self.0 - o.0 } }
}

pub mod metrics {
    /// The critical-error counter vector: a no-op here (metrics are not part of the port).
    pub struct CounterVec;
    pub struct Counter;
    impl CounterVec { pub fn with_label_values(&self, _labels: &[&str]) -> Counter { Counter } }
    impl Counter { pub fn inc(&self) {} }
    pub static CRITICAL_ERROR: CounterVec = CounterVec;
}

static PANIC_WHEN_UNEXPECTED_KEY_OR_DATA: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static PANIC_MARK: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn panic_when_unexpected_key_or_data() -> bool { PANIC_WHEN_UNEXPECTED_KEY_OR_DATA.load(std::sync::atomic::Ordering::SeqCst) }
pub fn set_panic_when_unexpected_key_or_data(flag: bool) { PANIC_WHEN_UNEXPECTED_KEY_OR_DATA.store(flag, std::sync::atomic::Ordering::SeqCst) }
pub fn set_panic_mark() { PANIC_MARK.store(true, std::sync::atomic::Ordering::SeqCst) }
pub fn panic_mark_is_on() -> bool { PANIC_MARK.load(std::sync::atomic::Ordering::SeqCst) }

/// [T2-3] `quota_limiter::QuotaLimiter`: the per-request CPU/IO quota the scheduler's struct names (the host's steps
/// consume it; never read here).
pub mod quota_limiter {
    #[derive(Default)]
    pub struct QuotaLimiter;
}

/// [T2-3] `timer::GLOBAL_TIMER_HANDLE`: a delay future. It completes when polled at or after its instant and is
/// pending otherwise (no wake-up is registered: the pool shim polls its queued futures when the host says so).
pub mod timer {
    use std::future::Future;
    use std::pin::Pin;
    use std::task::{Context, Poll};
    pub struct TimerHandle;
    pub struct Delay { at: std::time::Instant }
    impl TimerHandle {
        pub fn delay(&self, at: std::time::Instant) -> Delay { Delay { at } }
    }
    impl Future for Delay {
        type Output = Result<(), ()>;
        fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Self::Output> {
            if std::time::Instant::now() >= self.at { Poll::Ready(Ok(())) } else { Poll::Pending }
        }
    }
    pub static GLOBAL_TIMER_HANDLE: TimerHandle = TimerHandle;
}

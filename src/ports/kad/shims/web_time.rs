//! `web_time`: on native targets `web_time::Instant` is `std::time::Instant`. [K2] Here it is a newtype
//! around it, so that its order can be specified for the verifier: an instant is a point `ticks(i)` on a
//! line, and `==` / `<` / `>=` compare those points. The bodies are std's; the specification is trusted
//! (KG3: the clock is monotonic and instants compare as points in time).
use vstd::prelude::*;
use vstd::std_specs::cmp::{PartialEqSpecImpl, PartialOrdSpecImpl};
pub use std::time::{Duration, SystemTime};

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStdInstant(std::time::Instant);

#[verifier::external_body]
#[derive(Clone, Copy, Debug, Hash)]
pub struct Instant(std::time::Instant);

/// The instant as a point in time (abstract units).
pub uninterp spec fn ticks(i: Instant) -> int;

impl PartialEqSpecImpl for Instant {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Instant) -> bool { ticks(*self) == ticks(*other) }
}
impl PartialEq for Instant {
    #[verifier::external_body]
    fn eq(&self, other: &Instant) -> (r: bool) { self.0 == other.0 }
}
impl Eq for Instant {}
impl PartialOrdSpecImpl for Instant {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Instant) -> Option<std::cmp::Ordering> {
        Some(if ticks(*self) < ticks(*other) { std::cmp::Ordering::Less }
            else if ticks(*self) == ticks(*other) { std::cmp::Ordering::Equal }
            else { std::cmp::Ordering::Greater })
    }
}
impl PartialOrd for Instant {
    #[verifier::external_body]
    fn partial_cmp(&self, other: &Instant) -> (r: Option<std::cmp::Ordering>) { self.0.partial_cmp(&other.0) }
}

impl Instant {
    #[verifier::external_body]
    pub fn now() -> Instant { Instant(std::time::Instant::now()) }
}

} // verus!

impl Ord for Instant {
    fn cmp(&self, other: &Instant) -> std::cmp::Ordering { self.0.cmp(&other.0) }
}
impl Instant {
    pub fn checked_add(&self, d: Duration) -> Option<Instant> { self.0.checked_add(d).map(Instant) }
    pub fn checked_sub(&self, d: Duration) -> Option<Instant> { self.0.checked_sub(d).map(Instant) }
    pub fn duration_since(&self, earlier: Instant) -> Duration { self.0.duration_since(earlier.0) }
    pub fn saturating_duration_since(&self, earlier: Instant) -> Duration { self.0.saturating_duration_since(earlier.0) }
    pub fn checked_duration_since(&self, earlier: Instant) -> Option<Duration> { self.0.checked_duration_since(earlier.0) }
    pub fn elapsed(&self) -> Duration { self.0.elapsed() }
}
impl std::ops::Add<Duration> for Instant {
    type Output = Instant;
    fn add(self, d: Duration) -> Instant { Instant(self.0 + d) }
}
impl std::ops::Sub<Duration> for Instant {
    type Output = Instant;
    fn sub(self, d: Duration) -> Instant { Instant(self.0 - d) }
}
impl std::ops::Sub<Instant> for Instant {
    type Output = Duration;
    fn sub(self, other: Instant) -> Duration { self.0 - other.0 }
}
impl std::ops::AddAssign<Duration> for Instant {
    fn add_assign(&mut self, d: Duration) { self.0 += d }
}

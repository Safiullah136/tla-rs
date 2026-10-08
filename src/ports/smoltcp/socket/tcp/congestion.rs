//! Port of smoltcp `src/socket/tcp/congestion.rs` (pinned: third_party/smoltcp.lock).
//! Seeded by scripts/port_seed_smoltcp.py (import re-anchoring, feature resolution,
//! test module not carried); every further edit is logged in
//! docs/ghost-log/smoltcp/port-audit.md. Measure with scripts/port_diff_smoltcp.sh.

use crate::ports::smoltcp::time::Instant;

use super::RttEstimator;

pub(super) mod no_control;

pub(super) mod cubic;

pub(super) mod reno;

use vstd::prelude::*;

// [port, N2] The module is inside `verus!`. The controller trait gains a specification method `inv`
// (each controller's own invariant) and contracts; [port, NT2] `AnyController` dispatches by `match`
// instead of handing out trait objects.
verus! {

#[allow(unused_variables)]
pub trait Controller { // [port, NT5] `pub(super)` widened: Verus rejects default bodies more public than their trait
    /// [N2] The controller's invariant.
    spec fn inv(&self) -> bool;

    /// Returns the number of bytes that can be sent.
    fn window(&self) -> usize
        requires self.inv();

    /// Set the remote window size.
    fn set_remote_window(&mut self, remote_window: usize)
        requires old(self).inv(),
        ensures self.inv(),
    {}

    fn on_ack(&mut self, now: Instant, len: usize, in_flight: usize, rtt: &RttEstimator)
        requires old(self).inv(),
        ensures self.inv(),
    {}

    /// Fired on each duplicate ack received, after `on_loss` has been called.
    fn on_dup_ack(&mut self, now: Instant, len: usize, in_flight: usize)
        requires old(self).inv(),
        ensures self.inv(),
    {}

    /// Fired on a retransmission timeout.
    fn on_rto(&mut self, now: Instant, in_flight: usize)
        requires old(self).inv(),
        ensures self.inv(),
    {}

    /// Fired after an inferred loss via three duplicate acks.
    fn on_loss(&mut self, now: Instant, in_flight: usize)
        requires old(self).inv(),
        ensures self.inv(),
    {}

    fn pre_transmit(&mut self, now: Instant)
        requires old(self).inv(),
        ensures self.inv(),
    {}

    fn post_transmit(&mut self, now: Instant, len: usize)
        requires old(self).inv(),
        ensures self.inv(),
    {}

    /// Set the maximum segment size.
    fn set_mss(&mut self, mss: usize)
        // [N2] the socket passes the peer's MSS, never 0 and at most `u16::MAX`
        requires old(self).inv(), 0 < mss <= u16::MAX,
        ensures self.inv(),
    {}
}

#[derive(Debug)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum AnyController { // [port, NT5] `pub(super)` widened so that its invariant can be an open specification
    None(no_control::NoControl),

    Reno(reno::Reno),

    Cubic(cubic::Cubic),
}

impl AnyController {
    /// Create a new congestion controller.
    /// `AnyController::new()` selects the best congestion controller based on the features.
    ///
    /// - If `socket-tcp-cubic` feature is enabled, it will use `Cubic`.
    /// - If `socket-tcp-reno` feature is enabled, it will use `Reno`.
    /// - If both `socket-tcp-cubic` and `socket-tcp-reno` features are enabled, it will use `Cubic`.
    ///    - `Cubic` is more efficient regarding throughput.
    ///    - `Reno` is more conservative and is suitable for low-power devices.
    /// - If no congestion controller is available, it will use `NoControl`.
    ///
    /// Users can also select a congestion controller manually by [`super::Socket::set_congestion_control()`]
    /// method at run-time.
    #[allow(unreachable_code)]
    #[inline]
    pub fn new() -> (r: Self)
        ensures r.inv(), // [N2]
    {
        {
            return AnyController::Cubic(cubic::Cubic::new());
        }

        {
            return AnyController::Reno(reno::Reno::new());
        }

        AnyController::None(no_control::NoControl)
    }

    #[inline]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn inner_mut(&mut self) -> (r: &mut Self) // [port, NT2] was `-> &mut dyn Controller`, a match handing out each variant
        ensures *r == *old(self), *final(self) == *final(r),
    {
        self
    }

    #[inline]
    pub fn inner(&self) -> (r: &Self) // [port, NT2] was `-> &dyn Controller`
        ensures *r == *self,
    {
        self
    }
}

// [port, NT2] What `&dyn Controller` dispatched: one method per controller method, by `match`.
impl AnyController {
    pub open spec fn inv(&self) -> bool {
        match self {
            AnyController::None(c) => c.inv(),
            AnyController::Reno(c) => c.inv(),
            AnyController::Cubic(c) => c.inv(),
        }
    }

    pub fn window(&self) -> usize
        requires self.inv(),
    {
        match self {
            AnyController::None(c) => c.window(),
            AnyController::Reno(c) => c.window(),
            AnyController::Cubic(c) => c.window(),
        }
    }

    pub fn set_remote_window(&mut self, remote_window: usize)
        requires old(self).inv(),
        ensures self.inv(),
    {
        match self {
            AnyController::None(c) => c.set_remote_window(remote_window),
            AnyController::Reno(c) => c.set_remote_window(remote_window),
            AnyController::Cubic(c) => c.set_remote_window(remote_window),
        }
    }

    pub fn on_ack(&mut self, now: Instant, len: usize, in_flight: usize, rtt: &RttEstimator)
        requires old(self).inv(),
        ensures self.inv(),
    {
        match self {
            AnyController::None(c) => c.on_ack(now, len, in_flight, rtt),
            AnyController::Reno(c) => c.on_ack(now, len, in_flight, rtt),
            AnyController::Cubic(c) => c.on_ack(now, len, in_flight, rtt),
        }
    }

    pub fn on_dup_ack(&mut self, now: Instant, len: usize, in_flight: usize)
        requires old(self).inv(),
        ensures self.inv(),
    {
        match self {
            AnyController::None(c) => c.on_dup_ack(now, len, in_flight),
            AnyController::Reno(c) => c.on_dup_ack(now, len, in_flight),
            AnyController::Cubic(c) => c.on_dup_ack(now, len, in_flight),
        }
    }

    pub fn on_rto(&mut self, now: Instant, in_flight: usize)
        requires old(self).inv(),
        ensures self.inv(),
    {
        match self {
            AnyController::None(c) => c.on_rto(now, in_flight),
            AnyController::Reno(c) => c.on_rto(now, in_flight),
            AnyController::Cubic(c) => c.on_rto(now, in_flight),
        }
    }

    pub fn on_loss(&mut self, now: Instant, in_flight: usize)
        requires old(self).inv(),
        ensures self.inv(),
    {
        match self {
            AnyController::None(c) => c.on_loss(now, in_flight),
            AnyController::Reno(c) => c.on_loss(now, in_flight),
            AnyController::Cubic(c) => c.on_loss(now, in_flight),
        }
    }

    pub fn pre_transmit(&mut self, now: Instant)
        requires old(self).inv(),
        ensures self.inv(),
    {
        match self {
            AnyController::None(c) => c.pre_transmit(now),
            AnyController::Reno(c) => c.pre_transmit(now),
            AnyController::Cubic(c) => c.pre_transmit(now),
        }
    }

    pub fn post_transmit(&mut self, now: Instant, len: usize)
        requires old(self).inv(),
        ensures self.inv(),
    {
        match self {
            AnyController::None(c) => c.post_transmit(now, len),
            AnyController::Reno(c) => c.post_transmit(now, len),
            AnyController::Cubic(c) => c.post_transmit(now, len),
        }
    }

    pub fn set_mss(&mut self, mss: usize)
        requires old(self).inv(), 0 < mss <= u16::MAX,
        ensures self.inv(),
    {
        match self {
            AnyController::None(c) => c.set_mss(mss),
            AnyController::Reno(c) => c.set_mss(mss),
            AnyController::Cubic(c) => c.set_mss(mss),
        }
    }
}

} // verus!

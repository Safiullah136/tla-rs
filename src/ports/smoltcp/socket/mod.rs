//! [N1] The port's own `socket` module: the slice of smoltcp `src/socket/mod.rs` the TCP socket
//! reaches. `PollAt` is verbatim (socket/mod.rs:36-46). `Context` stands for the interface
//! (`iface::InterfaceInner`, which smoltcp re-exports as `socket::Context`): the TCP socket reads
//! the clock, the MTU, the random number generator and the interface's addresses through it, and
//! nothing else. Those are environment inputs of the proof (roadmap §4, NG-host, NG-clock, NG-rand).

use crate::ports::smoltcp::rand::Rand;
use crate::ports::smoltcp::time::Instant;
use crate::ports::smoltcp::wire::IpAddress;

pub mod tcp;

use vstd::prelude::*;

// [N2] inside `verus!`. `Context` is the host's: its accessors state what they return, and the two
// that search the interface's address list are trusted (their bodies use iterator adaptors).
verus! {

/// Gives an indication on the next time the socket should be polled.
#[derive(Debug, PartialOrd, Ord, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub(crate) enum PollAt {
    /// The socket needs to be polled immediately.
    Now,
    /// The socket needs to be polled at given [Instant][struct.Instant].
    Time(Instant),
    /// The socket does not need to be polled unless there are external changes.
    Ingress,
}

/// The interface as the TCP socket sees it (the methods are those of `InterfaceInner` the socket
/// calls, iface/interface/mod.rs:831-875, with the same signatures).
#[derive(Debug)]
pub struct Context {
    pub now: Instant,
    pub ip_mtu: usize,
    pub max_transmission_unit: usize,
    pub rand: Rand,
    pub ip_addrs: Vec<IpAddress>,
}

impl Context {
    pub fn new(now: Instant, ip_mtu: usize, seed: u64, ip_addrs: Vec<IpAddress>) -> (r: Context)
        ensures r.now == now, r.ip_mtu == ip_mtu, r.max_transmission_unit == ip_mtu,
    {
        Context { now, ip_mtu, max_transmission_unit: ip_mtu, rand: Rand::new(seed), ip_addrs }
    }

    pub(crate) fn now(&self) -> (r: Instant)
        ensures r == self.now,
    {
        self.now
    }

    pub(crate) fn max_transmission_unit(&self) -> (r: usize)
        ensures r == self.max_transmission_unit,
    {
        self.max_transmission_unit
    }

    pub(crate) fn ip_mtu(&self) -> (r: usize)
        ensures r == self.ip_mtu,
    {
        self.ip_mtu
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub(crate) fn rand(&mut self) -> (r: &mut Rand)
        ensures final(self).now == old(self).now, final(self).ip_mtu == old(self).ip_mtu, // [N2]
            final(self).max_transmission_unit == old(self).max_transmission_unit,
    {
        &mut self.rand
    }

    #[verifier::external_body]
    pub(crate) fn has_ip_addr<T: Into<IpAddress>>(&self, addr: T) -> bool {
        let addr = addr.into();
        self.ip_addrs.iter().any(|a| *a == addr)
    }

    /// The first configured address of the destination's version (iface: the source address
    /// selection of RFC 6724 reduces to this when the interface has one address per version).
    #[verifier::external_body]
    pub(crate) fn get_source_address(&self, dst_addr: &IpAddress) -> (r: Option<IpAddress>)
        ensures r matches Some(a) ==> a.spec_version() == dst_addr.spec_version(),
    {
        self.ip_addrs.iter().copied().find(|a| a.version() == dst_addr.version())
    }
}

} // verus!

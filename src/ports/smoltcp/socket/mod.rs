//! [N1] The port's own `socket` module: the slice of smoltcp `src/socket/mod.rs` the TCP socket
//! reaches. `PollAt` is verbatim (socket/mod.rs:36-46). `Context` stands for the interface
//! (`iface::InterfaceInner`, which smoltcp re-exports as `socket::Context`): the TCP socket reads
//! the clock, the MTU, the random number generator and the interface's addresses through it, and
//! nothing else. Those are environment inputs of the proof (roadmap §4, NG-host, NG-clock, NG-rand).

use crate::ports::smoltcp::rand::Rand;
use crate::ports::smoltcp::time::Instant;
use crate::ports::smoltcp::wire::IpAddress;
use crate::ports::smoltcp::wire::{IpRepr, TcpControl, TcpRepr, TcpSeqNumber}; // [N10-3] the wire record
use crate::ports::smoltcp::wire::tcp::TcpTimestampRepr;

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

/// [N10-3] A TCP segment as the interface puts it on the wire: the IP header, the TCP header's fields
/// and the payload's bytes. A spec value: what the socket's I/O records keep of a packet that crossed (`TcpIo`).
pub struct WireSeg {
    pub ip: IpRepr,
    pub src_port: u16,
    pub dst_port: u16,
    pub control: TcpControl,
    pub seq_number: TcpSeqNumber,
    pub ack_number: Option<TcpSeqNumber>,
    pub window_len: u16,
    pub window_scale: Option<u8>,
    pub max_seg_size: Option<u16>,
    pub sack_permitted: bool,
    pub sack_ranges: [Option<(u32, u32)>; 3],
    pub timestamp: Option<TcpTimestampRepr>,
    pub payload: Seq<u8>,
}

/// [A24] One packet that crossed a socket's boundary, as its I/O records keep it (`tcp::SocketGhost`'s `sent` and
/// `recvd`, `protocol/ghost_log_io.rs`): the packet as it crossed, and the segment the socket read it as at that
/// moment (`out_seg_w` going out, `in_seg` coming in). The reading depends on the socket's state then (SND.UNA,
/// RCV.NXT, the ISNs, the window scale), so it is kept with the packet: the run model's packets are segments.
pub struct TcpIo {
    pub wire: WireSeg,
    pub seg: crate::protocol::Tcp::types::Segment,
}

/// [N10-3] The wire record of a packet: the pair `emit` is handed, or `process` is handed or returns.
pub open spec fn wire_of(ip: IpRepr, r: TcpRepr) -> WireSeg {
    WireSeg {
        ip,
        src_port: r.src_port,
        dst_port: r.dst_port,
        control: r.control,
        seq_number: r.seq_number,
        ack_number: r.ack_number,
        window_len: r.window_len,
        window_scale: r.window_scale,
        max_seg_size: r.max_seg_size,
        sack_permitted: r.sack_permitted,
        sack_ranges: r.sack_ranges,
        timestamp: r.timestamp,
        payload: r.payload@,
    }
}

/// The interface as the TCP socket sees it (the methods are those of `InterfaceInner` the socket
/// calls, iface/interface/mod.rs:831-875, with the same signatures). [A24] The ghost record `wire` of what
/// the interface's `emit` put on the wire is gone: the socket keeps its own I/O records, which the
/// interface cannot reach (smoltcp/coupling.md §13). (`Debug` is written out below, as it was.)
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

// [N10-3] What `#[derive(Debug)]` gave, written out when the context had a ghost field (A24: no longer); kept as it
// was, it prints the same.
impl core::fmt::Debug for Context {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Context")
            .field("now", &self.now)
            .field("ip_mtu", &self.ip_mtu)
            .field("max_transmission_unit", &self.max_transmission_unit)
            .field("rand", &self.rand)
            .field("ip_addrs", &self.ip_addrs)
            .finish()
    }
}

//! The original crate's environment for `bench_common.rs`: compiled inside an unmodified smoltcp
//! checkout as a child module of `socket::tcp` (see run.sh). `Context` is the interface's inner
//! state; the interface is built on a device that only reports its capabilities (MTU), since the
//! benchmark moves segments between sockets itself.
pub(crate) use super::super::{Socket, SocketBuffer, State};
pub(crate) use crate::iface::Context;
pub use crate::wire::{IpAddress, IpCidr, IpProtocol, IpRepr, TcpControl, TcpRepr, TcpSeqNumber, TcpTimestampRepr};
pub use crate::time::{Duration, Instant};
use crate::iface::{Config, Interface};
use crate::phy::{self, DeviceCapabilities, Medium};
use crate::wire::HardwareAddress;

pub const SIDE: &str = "original";

struct Dev(usize);
struct Tok;
impl phy::RxToken for Tok {
    fn consume<R, F>(self, f: F) -> R where F: FnOnce(&[u8]) -> R { f(&[]) }
}
impl phy::TxToken for Tok {
    fn consume<R, F>(self, len: usize, f: F) -> R where F: FnOnce(&mut [u8]) -> R { let mut b = vec![0u8; len]; f(&mut b) }
}
impl phy::Device for Dev {
    type RxToken<'a> = Tok;
    type TxToken<'a> = Tok;
    fn receive(&mut self, _t: Instant) -> Option<(Tok, Tok)> { None }
    fn transmit(&mut self, _t: Instant) -> Option<Tok> { None }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut c = DeviceCapabilities::default();
        c.medium = Medium::Ip;
        c.max_transmission_unit = self.0;
        c
    }
}

pub(crate) fn cx(mtu: usize) -> Context {
    let mut dev = Dev(mtu);
    let mut iface = Interface::new(Config::new(HardwareAddress::Ip), &mut dev, Instant::ZERO);
    iface.update_ip_addrs(|a| {
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 24)).unwrap();
        a.push(IpCidr::new(IpAddress::v4(10, 0, 0, 2), 24)).unwrap();
    });
    iface.inner
}

/// The clock stays at zero on both sides: the original's `InterfaceInner` sets it only in
/// `Interface::poll` (or in its test build). No timer fires in these workloads either way.
pub(crate) fn set_now(_cx: &mut Context, _t: Instant) {}

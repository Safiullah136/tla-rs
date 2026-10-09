//! The port's environment for `bench_common.rs`.
pub use crate::ports::smoltcp::socket::tcp::{Socket, SocketBuffer, State};
pub use crate::ports::smoltcp::socket::Context;
pub use crate::ports::smoltcp::wire::{IpAddress, IpProtocol, IpRepr, TcpControl, TcpRepr, TcpSeqNumber, TcpTimestampRepr};
pub use crate::ports::smoltcp::time::{Duration, Instant};

pub const SIDE: &str = "port";

pub fn cx(mtu: usize) -> Context {
    Context::new(Instant::from_millis(0), mtu, 0x1234_5678, vec![IpAddress::v4(10, 0, 0, 1), IpAddress::v4(10, 0, 0, 2)])
}

/// The clock stays at zero, as on the original side (see env_orig.rs).
pub fn set_now(_cx: &mut Context, _t: Instant) {}

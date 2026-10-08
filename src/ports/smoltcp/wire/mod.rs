//! [N1] The port's own `wire` module: the slice of smoltcp `src/wire/mod.rs` the TCP socket reaches.
//! `field` is verbatim (wire/mod.rs:73-76); `tcp` is the ported `wire/tcp.rs` without its codec
//! (NG-codec); the IP-layer names are the shims' (`shims::ip`), re-exported under smoltcp's names.

mod field {
    pub type Field = ::core::ops::Range<usize>;
    pub type Rest = ::core::ops::RangeFrom<usize>;
}

pub mod tcp;

pub use self::tcp::{
    Control as TcpControl, HEADER_LEN as TCP_HEADER_LEN, Repr as TcpRepr,
    SeqNumber as TcpSeqNumber, TcpTimestampGenerator, TcpTimestampRepr,
};

pub use crate::ports::smoltcp::shims::ip::{
    Address as IpAddress, Endpoint as IpEndpoint, IPV4_HEADER_LEN, IPV6_HEADER_LEN, Ipv4Address,
    Ipv6Address, ListenEndpoint as IpListenEndpoint, Protocol as IpProtocol, Repr as IpRepr,
    Version as IpVersion,
};

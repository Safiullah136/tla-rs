//! [N1] The port's shims: what the ported TCP socket reaches outside itself, as the smallest
//! faithful surface (roadmap §4, the host boundary).
//!
//! - `config`: the one build-time constant the assembler reads (smoltcp's generated `config.rs`,
//!   default value).
//! - `managed`: `managed::ManagedSlice` 0.8, the storage type of `RingBuffer`, with the impls the
//!   ring buffer uses.
//! - `phy`: `PacketMeta` as compiled without the `packetmeta-id` and `segmentation-offload` features
//!   (both off): an empty struct.
//! - `ip`: the IP layer's addresses, endpoints and header representation, with the methods and
//!   conversions the socket calls. Addresses are `core::net` addresses, as in smoltcp.

pub mod config {
    /// smoltcp's default (`gen_config.py`: `assembler-max-segment-count` = 4).
    pub const ASSEMBLER_MAX_SEGMENT_COUNT: usize = 4;
}

pub mod managed {
    use core::ops::{Deref, DerefMut};

    /// `managed::ManagedSlice` (managed 0.8, with `alloc`): borrowed or owned storage.
    #[derive(Debug)]
    pub enum ManagedSlice<'a, T: 'a> {
        Borrowed(&'a mut [T]),
        Owned(Vec<T>),
    }

    impl<'a, T: 'a> From<&'a mut [T]> for ManagedSlice<'a, T> {
        fn from(value: &'a mut [T]) -> Self {
            ManagedSlice::Borrowed(value)
        }
    }

    impl<'a, T: 'a> From<Vec<T>> for ManagedSlice<'a, T> {
        fn from(value: Vec<T>) -> Self {
            ManagedSlice::Owned(value)
        }
    }

    impl<'a, T: 'a> Deref for ManagedSlice<'a, T> {
        type Target = [T];
        fn deref(&self) -> &[T] {
            match self {
                ManagedSlice::Borrowed(value) => value,
                ManagedSlice::Owned(value) => value,
            }
        }
    }

    impl<'a, T: 'a> DerefMut for ManagedSlice<'a, T> {
        fn deref_mut(&mut self) -> &mut [T] {
            match self {
                ManagedSlice::Borrowed(value) => value,
                ManagedSlice::Owned(value) => value,
            }
        }
    }
}

pub mod phy {
    /// `phy::PacketMeta` without `packetmeta-id` and `segmentation-offload`.
    #[derive(Debug, PartialEq, Eq, Hash, Clone, Copy, Default)]
    pub struct PacketMeta {}
}

pub mod ip {
    use core::fmt;

    pub type Ipv4Address = core::net::Ipv4Addr;
    pub type Ipv6Address = core::net::Ipv6Addr;

    pub const IPV4_HEADER_LEN: usize = 20;
    pub const IPV6_HEADER_LEN: usize = 40;

    /// `wire::IpVersion`.
    #[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
    pub enum Version {
        Ipv4,
        Ipv6,
    }

    /// `wire::IpProtocol`, reduced to the value the socket uses.
    #[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Hash)]
    pub enum Protocol {
        Tcp,
    }

    /// `wire::IpAddress`.
    #[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
    pub enum Address {
        Ipv4(Ipv4Address),
        Ipv6(Ipv6Address),
    }

    impl Address {
        pub const fn v4(a0: u8, a1: u8, a2: u8, a3: u8) -> Address {
            Address::Ipv4(Ipv4Address::new(a0, a1, a2, a3))
        }

        pub const fn version(&self) -> Version {
            match self {
                Address::Ipv4(_) => Version::Ipv4,
                Address::Ipv6(_) => Version::Ipv6,
            }
        }

        pub const fn is_unspecified(&self) -> bool {
            match self {
                Address::Ipv4(addr) => addr.is_unspecified(),
                Address::Ipv6(addr) => addr.is_unspecified(),
            }
        }
    }

    impl From<Ipv4Address> for Address {
        fn from(addr: Ipv4Address) -> Self {
            Address::Ipv4(addr)
        }
    }

    impl From<Ipv6Address> for Address {
        fn from(addr: Ipv6Address) -> Self {
            Address::Ipv6(addr)
        }
    }

    impl fmt::Display for Address {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            match self {
                Address::Ipv4(addr) => write!(f, "{addr}"),
                Address::Ipv6(addr) => write!(f, "{addr}"),
            }
        }
    }

    /// `wire::IpEndpoint`.
    #[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
    pub struct Endpoint {
        pub addr: Address,
        pub port: u16,
    }

    impl Endpoint {
        pub const fn new(addr: Address, port: u16) -> Endpoint {
            Endpoint { addr, port }
        }
    }

    impl<T: Into<Address>> From<(T, u16)> for Endpoint {
        fn from((addr, port): (T, u16)) -> Endpoint {
            Endpoint { addr: addr.into(), port }
        }
    }

    impl fmt::Display for Endpoint {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            write!(f, "{}:{}", self.addr, self.port)
        }
    }

    /// `wire::IpListenEndpoint`.
    #[derive(Debug, Hash, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Default)]
    pub struct ListenEndpoint {
        pub addr: Option<Address>,
        pub port: u16,
    }

    impl ListenEndpoint {
        pub const fn is_specified(&self) -> bool {
            self.addr.is_some() && self.port != 0
        }
    }

    impl From<u16> for ListenEndpoint {
        fn from(port: u16) -> ListenEndpoint {
            ListenEndpoint { addr: None, port }
        }
    }

    impl From<Endpoint> for ListenEndpoint {
        fn from(endpoint: Endpoint) -> ListenEndpoint {
            ListenEndpoint { addr: Some(endpoint.addr), port: endpoint.port }
        }
    }

    impl<T: Into<Address>> From<(T, u16)> for ListenEndpoint {
        fn from((addr, port): (T, u16)) -> ListenEndpoint {
            ListenEndpoint { addr: Some(addr.into()), port }
        }
    }

    impl fmt::Display for ListenEndpoint {
        fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
            if let Some(addr) = self.addr {
                write!(f, "{}:{}", addr, self.port)
            } else {
                write!(f, "*:{}", self.port)
            }
        }
    }

    /// `wire::IpRepr`, reduced to what the socket reads and writes: the addresses, the version, the
    /// header length, the payload length and the hop limit.
    #[derive(Debug, PartialEq, Eq, Clone, Copy)]
    pub struct Repr {
        pub src_addr: Address,
        pub dst_addr: Address,
        pub next_header: Protocol,
        pub payload_len: usize,
        pub hop_limit: u8,
    }

    impl Repr {
        pub fn new(src_addr: Address, dst_addr: Address, next_header: Protocol, payload_len: usize,
            hop_limit: u8) -> Repr
        {
            Repr { src_addr, dst_addr, next_header, payload_len, hop_limit }
        }

        pub const fn version(&self) -> Version {
            self.src_addr.version()
        }

        pub const fn src_addr(&self) -> Address {
            self.src_addr
        }

        pub const fn dst_addr(&self) -> Address {
            self.dst_addr
        }

        pub const fn header_len(&self) -> usize {
            match self.version() {
                Version::Ipv4 => IPV4_HEADER_LEN,
                Version::Ipv6 => IPV6_HEADER_LEN,
            }
        }

        pub fn set_payload_len(&mut self, length: usize) {
            self.payload_len = length;
        }
    }
}

pub mod panic {
    use vstd::prelude::*;

    verus! {

    /// [N2] Every panic of the port ends here; `requires false` makes reaching it a proof failure.
    #[verifier::external_body]
    pub fn abort(msg: &str) -> !
        requires false,
    {
        // `std::` explicitly: mod.rs shadows `panic!` for the whole port.
        std::panic!("smoltcp fatal: {}", msg)
    }

    } // verus!
}

/// [N2, T7] std functions the port calls that vstd leaves unspecified, with their documented
/// meaning. The code is unchanged; only these specifications are trusted.
pub mod std_specs {
    use vstd::prelude::*;

    verus! {

    pub assume_specification[ i64::unsigned_abs ](x: i64) -> (r: u64)
        ensures r == (if x >= 0 { x as int } else { -x }),
    ;

    } // verus!
}

//! [K5 fork] the real crate (the port's shim stood in for it; its specifications are ghost and erased here), and the
//! two forwards the port calls (T9-call).
pub use ::libp2p_swarm::*;
pub use ::libp2p_swarm::behaviour::{ExternalAddresses, ListenAddresses};

/// [K3, T9-call] `addrs.iter().cloned().collect()`: the node's external addresses, as a vector.
pub fn external_addrs_k3(addrs: &ExternalAddresses) -> Vec<::libp2p_core::Multiaddr> {
    addrs.iter().cloned().collect()
}

/// [K3-5, T9-call] `listen.iter().chain(external.iter()).cloned().collect::<Vec<_>>()`.
pub fn listen_external_addrs_k3(listen: &ListenAddresses, external: &ExternalAddresses) -> Vec<::libp2p_core::Multiaddr> {
    listen.iter().chain(external.iter()).cloned().collect::<Vec<_>>()
}

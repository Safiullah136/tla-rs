//! [K0] The abstract Kademlia node spec, its distributed model and their safety proofs
//! (docs/ghost-log/libp2p/roadmap.md §3). Written from the Kademlia paper (Maymounkov and Mazières,
//! 2002) and the libp2p Kademlia DHT specification (`libp2p/specs` `kad-dht`, `89582889`), before
//! any port of the unmodified rust-libp2p code (roadmap §6).
pub mod types;
pub mod node;
pub mod dist;
pub mod lifetime;
pub mod binding;
pub mod routing;
pub mod lookup_defs;
pub mod lookup;
pub mod global;
pub mod ghost_log;
pub mod ghost_log_bridge; // [A14 T1] the node log as an instance of the common core, by translation
pub mod node_inv;
pub mod compose;
pub mod paths;

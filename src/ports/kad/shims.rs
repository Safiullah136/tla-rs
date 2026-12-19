//! [K1] Shims for the external crates rust-libp2p's kad crate links (docs/ghost-log/libp2p/port-audit.md §3).
//!
//! The port lives inside a crate that links no external crates. Each module below stands in for one
//! crate with the smallest surface the ported sources touch, so that every call site stays verbatim.
//! Two kinds of shim:
//! - **faithful**: the same algorithm as the crate (`sha2`'s SHA-256, `fnv`'s FNV-1a, `uint`'s 256-bit
//!   arithmetic, `web_time`'s `Instant`, `smallvec` as a `Vec`, `either`), so that code running inside
//!   this crate computes what the original computes;
//! - **signature only**: the asynchronous machinery and the codec (`futures` streams and channels,
//!   `futures_bounded`, `asynchronous_codec`, `prost`, `prost_codec`, the swarm's connection plumbing),
//!   which the protocol core does not run inside this crate; their bodies panic if reached. In the K5
//!   fork the port is compiled against the real crates instead (roadmap KG2, KG6, KG7).
#![allow(dead_code, unused_variables, unused_imports, non_camel_case_types, non_upper_case_globals)]

pub mod tracing;
pub mod thiserror;
pub mod serde;
pub mod uint;
pub mod sha2;
pub mod bytes;
pub mod smallvec;
pub mod fnv;
pub mod either;
pub mod web_time;
pub mod rand;
pub mod futures;
pub mod futures_timer;
pub mod futures_bounded;
pub mod asynchronous_codec;
pub mod prost;
pub mod prost_codec;
pub mod libp2p_identity;
pub mod libp2p_core;
pub mod libp2p_swarm;
pub mod std_specs;

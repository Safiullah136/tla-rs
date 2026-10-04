//! Executable Kademlia ghost-log ports and conditional distributed composition.
//! Source target: immutable 4c083786 plus the pinned private correctness patch.
//! This is not an unconditional whole-DHT or transport/application proof.
//! See docs/ghost-log/case-studies/survey/libp2p-kad.md for the exact boundary.
pub mod model;
pub mod ghost_log;
pub mod closest;
pub mod fixed;
pub mod disjoint;
pub mod correlation;
pub mod phases;
pub mod routing;
pub mod records;
pub mod composition_lookup;
pub mod responses;
pub mod composition_progress;
pub mod composition_storage;

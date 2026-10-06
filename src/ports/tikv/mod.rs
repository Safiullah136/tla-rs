//! Classic optimistic TiKV 2PC, decoded source port and independent-model coupling.
//! The codec/engine, timestamp/client and host scheduling contracts are explicit;
//! this module does not certify RocksDB, Raft, full GC lifecycle or mixed modes.
// Keep the same modern contracts in the standalone proof and legacy parent crate.
#![verifier::deprecated_postcondition_mut_ref_style(false)]

pub mod storage;
pub mod types;
pub mod reader;
pub mod gc;
pub mod prewrite;
pub mod decision;
pub mod commands;
pub mod ghost_log;
pub mod representation;
pub mod coupling;
pub mod read_coupling;
pub mod gc_coupling;
pub mod abort_coupling;
pub mod framing;
pub mod certificate;
pub mod batch_coupling;
pub mod prepare_image;
pub mod abort_image;
pub mod decision_batch;
pub mod resolve_batch;
pub mod certified;
pub mod client;
pub mod receipt;

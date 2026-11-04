//! [port, T9-import] Stand-ins for the external crates the ported TiKV code links (`kvproto`,
//! `tikv_util`, `engine_traits`, ...): the items the ported files use, with the contracts the proof takes
//! on faith listed in `../surface/trusted.txt`. Two crates are carried verbatim rather than stubbed:
//! tidb's `codec` and `farmhash` (seeded by `scripts/port_seed_tikv.py`, see its FILES).

#[macro_use]
mod macros;

pub mod kvproto;
pub mod tikv_util;
pub mod collections;
pub mod bitflags;
pub mod byteorder;
pub mod error_code;
pub mod thiserror;
pub mod codec;
pub mod engine_traits;
pub mod raftstore;
pub mod concurrency_manager;
pub mod tidb_query_datatype;
pub mod pd_client;
pub mod engine_rocks;
pub mod slog;
pub mod log_wrappers;
pub mod resource_metering;
pub mod farmhash;
pub mod static_assertions;
pub mod crossbeam;
pub mod parking_lot;
pub mod tracker;
pub mod protobuf;
pub mod fxhash;
pub mod futures_executor;
// [T2-3] the scheduler's imports
pub mod causal_ts;
pub mod resource_control;
pub mod tokio;
pub mod futures;
pub mod smallvec;

/// `std::intrinsics::{likely, unlikely}` without the `core_intrinsics` feature: hints only (T9-import).
#[inline(always)]
pub fn unlikely(b: bool) -> bool { b }
#[inline(always)]
pub fn likely(b: bool) -> bool { b }

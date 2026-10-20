//! [T0] The TiKV transaction-layer port (docs/ghost-log/tikv/roadmap.md). The verbatim port of
//! `src/storage/txn/{actions,commands}`, `mvcc` and `txn/latch.rs` of the pinned TiKV
//! (`third_party/tikv.lock`, v8.5.8) lands here from T1a on; T0 opens the module with its audit surface
//! only, so that the manifest, the index and the CI checks exist before the first ported line.

pub mod surface;

//! [T0/T1a] The TiKV transaction-layer port (docs/ghost-log/tikv/roadmap.md). The verbatim port of
//! the pinned TiKV's `components/txn_types` and `src/storage/mvcc` (T1a), seeded by
//! `scripts/port_seed_tikv.py` (import re-anchoring, the thiserror derives expanded, the unported modules'
//! declarations dropped; every further edit in `docs/ghost-log/tikv/port-audit.md`). The external
//! crates the source crates link are behind `shims/` (T9-import; the two codecs and `farmhash` are the
//! pinned sources carried verbatim, the rest hand-written stand-ins); the storage interface
//! (`Snapshot`, `Cursor`, `Statistics`: TiKV's `src/storage/kv`, the host trait of roadmap §3.6 (b)) is
//! `storage/kv/`. `surface/` is the audit surface (roadmap §4).

// [port, T9-import] the external crates the ported code links, as shims (docs/ghost-log/tikv/port-audit.md §3);
// first, so that the macros the ported code invokes unqualified (`box_err!`, `fail_point!`, slog's) are in scope
#[macro_use]
pub(crate) mod shims;
pub mod surface;
pub mod txn_types;
pub mod storage;
pub mod server;   // [T9-subset] one callback type
pub mod client;   // [C] the client side's model (docs/ghost-log/tikv/client-model.md)

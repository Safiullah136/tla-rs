//! [T0] The audit surface of the TiKV port (roadmap §4), in the shape of the four refactored cases
//! (`../../raftrs/surface/mod.rs`): `views.rs` (the applied MVCC state as the spec's per-key fields),
//! `scope.rs` (the gate on the request, the rely rows, the evidence premises), `couple.rs` (`inv`),
//! `bindings.rs` (the certificate shape, `reply_ok`, the window contract), `trusted.txt` (what the verifier
//! takes on faith, checked by `scripts/trusted_manifest_lint.py --port src/ports/tikv`). Empty until T1a:
//! the spec side (`src/protocol/TiKV/{ghost_log,compose}.rs`) is indexed already
//! (`docs/ghost-log/tikv/audit-surface.md`).

/// [T-slice] the codec contract (trusted)
pub mod codec;
/// [T-slice] the applied MVCC state as a view; the cursor's order functions
pub mod views;
/// [T-slice] the host types the verified signatures name, opaque
pub mod host_types;
/// [T-slice] the Couple: the view as the node projection; the write buffer as a change of the view; the commit
/// certificate
pub mod couple;
/// [T-slice] a command's chain as the node log's segments (the candidate change Δ of roadmap §3.2)
pub mod segments;

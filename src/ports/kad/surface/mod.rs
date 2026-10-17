//! [A16 2026-10-17] The audit surface of the kad node port: where the definitions a reviewer reads
//! live, and the trusted manifest. Unlike raft-rs's, the directory does not hold every file: the port's
//! views (`../view.rs`), the wire bindings and the handler boundary's trusted contract
//! (`../transport.rs`), and the application-event bindings (`../outputs.rs`) were dedicated,
//! port-owned files before A16 and keep their paths (they are imported from most of the port); the
//! invariant `inv` and the node view read the behaviour's private fields and stay in `behaviour.rs`.
//! Here: `couple.rs`, the clauses of `inv` that are predicates over the pool, the table and the store;
//! `trusted.txt`, every contract the verifier takes on faith in `src/ports/kad`, with its reason. The
//! generated index of every item, with its category and where it is:
//! `docs/ghost-log/libp2p/audit-surface.md` (`scripts/locality/audit_surface.py`).

pub mod couple;

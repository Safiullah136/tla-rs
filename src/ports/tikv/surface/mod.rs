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
/// [SM] StateMatch in the one format: the view, the ties, the code's and the replay's own clauses (`coupled`), and
/// their equality with the Couple
pub mod state_match;
/// [T-slice] a command's chain as the node log's segments (the candidate change Δ of roadmap §3.2)
pub mod segments;
/// [T-slice] the store contract: the `Engine` host trait (history + view; snapshot, effect, completion, receipt)
pub mod store;
/// [T-slice] the drivers: the interleavings of roadmap §5 as verified runs on the store contract
pub mod drivers;
/// [T-slice] the store's run composed with the environment's: the evidence of the slice's labels from the run's state
pub mod compose_bridge;
/// [T1c] The rollback of one key: outcomes, batches, certificates (`actions/cleanup.rs`, `actions/check_txn_status.rs`).
pub mod abort;
/// [T2-3d] the readiness of a gated command of any kind, kept across the other commands' effects
pub mod ready;
/// [T2-3d] the effect of a gated command of any kind at a later view (the host's effect step)
pub mod effects;
/// [1PC-3b] A one-phase write's history: virtual async locks, the store's decision, the commits.
pub mod onepc;
pub mod onepc_fb; // [1PC-3c] the one-phase fallback
pub mod onepc_host; // [1PC-4c] the one-phase chain for the concurrent host
/// [T4d-3b] A pessimistic transaction's async prewrite chain as the node log's segments.
pub mod pess_async;
pub mod onepc_pess; // [T4d-5c] a pessimistic transaction's one-phase history
pub mod onepc_pfb; // [T4d-5d] a pessimistic transaction's one-phase fallback
pub mod onepc_pess_host; // [T4d-5e] a pessimistic transaction's one-phase command in the hosts
pub mod heartbeat; // [HB-3] the heartbeat on the store (a stutter)
pub mod replies; // [CS-3] a commit's success reply at the primary: the commit at its timestamp
pub mod resumed; // [PL-6c] the resumed acquire (lock waiting): its chain as segments
pub mod run_model; // [TIO-5b] the run model: the nodes' runs, and the run theorem's premise from what the stores record
pub mod msg_run; // [DS-M6a] the run theorem on the specification's messages: req_ok from the network's premise and the client's send guard (can_send)
pub mod asks; // [DS-W3] the requests a command asks for (cmd_asks), and the receive record per request at an effect (segs_ask), per log builder
pub mod wide_run; // [DS-W2] the run theorem for every store action, on the run records (request-level receive record, reply record, the client's send guard)
pub mod mem_table; // [PL-8c] the in-memory lock table lost: a pessimistic rollback per lost lock


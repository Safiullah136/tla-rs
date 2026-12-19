//! [Q0] The abstract QUIC stream-layer spec and its safety proofs (docs/ghost-log/quinn/roadmap.md §3).
//! Written from RFC 9000 §2–4 before any port of quinn-proto's code; no clause is taken from an implementation.
pub mod types;
pub mod sums;
pub mod bytes; // [Q4] store, mark and the offsets below a bound
pub mod endpoint;
pub mod safety;
pub mod dist; // [Q4] two endpoints and the network, for P6
pub mod delivery; // [Q4] P6
pub mod compose; // [Q4c] composition and the run theorem
pub mod ghost_log; // [Q3-1] the endpoint's ghost log (docs/ghost-log/quinn/coupling.md §1)

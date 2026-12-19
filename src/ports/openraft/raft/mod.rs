//! [O1] Shim mod.rs for openraft `raft/` (port's own; TO1 slice): the `Raft<C>` API
//! handle is host code; the message types and the linearizable-read types the
//! tier and the lifted decisions use are seeded verbatim. `ReadPolicy` is copied
//! verbatim from `raft/mod.rs:255-280` (doc comments and `#[since]` dropped).
pub mod linearizable_read;
pub mod message;
pub mod responder;
pub mod stream_append;

pub use message::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReadPolicy {
    /// Uses leader lease to avoid network round-trips for read operations.
    ///
    /// With `LeaseRead`, the leader can serve reads locally without contacting followers
    /// as long as it believes its leadership lease is still valid. This provides better
    /// performance compared to `ReadIndex` but assumes clock drift between nodes is negligible.
    /// It returns an error immediately when the lease is stale.
    ///
    /// Note: This offers slightly weaker consistency guarantees than `ReadIndex` in exchange
    /// for lower latency.
    LeaseRead,

    /// Implements the ReadIndex protocol to ensure linearizable reads.
    ///
    /// With `ReadIndex`, the leader confirms its leadership status by contacting a quorum
    /// of followers before serving read requests. This ensures strong consistency but incurs
    /// the cost of network communication for each read operation.
    ///
    /// This is the safer option that provides the strongest consistency guarantees.
    ReadIndex,
}

// [O1 TO2] Hand-written expansion of the dropped `derive_more::Display` (a unit-variant enum displays
// its variant name).
impl std::fmt::Display for ReadPolicy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::LeaseRead => write!(f, "LeaseRead"),
            Self::ReadIndex => write!(f, "ReadIndex"),
        }
    }
}

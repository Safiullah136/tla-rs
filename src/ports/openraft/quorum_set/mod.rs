//! [O1] Port of the quorum-set 0.2.0 crate root (`src/lib.rs`, pinned in
//! third_party/openraft.lock), minus the `tree` module openraft does not use.
//! The module bodies are seeded verbatim by scripts/port_seed_openraft.py.
pub use progress::DisplayVecProgress;
pub use progress::IdVal;
pub use progress::VecProgress;
pub use progress::VecProgressEntry;
pub use progress::VecProgressEntryData;
pub use quorum::QuorumBridge;
pub use quorum::QuorumIntersection;
pub use quorum::QuorumSet;
pub use quorum::verify_intersection;

mod progress;
mod quorum;

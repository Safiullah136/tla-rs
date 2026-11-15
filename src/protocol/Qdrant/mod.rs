//! [QD1-3] Qdrant's cluster-metadata model and its properties (docs/ghost-log/qdrant/roadmap.md §3, spec.md). Ours:
//! Qdrant has no upstream spec. src/ports/qdrant refines it (QD3).
pub mod types;
pub mod model;
pub mod safety; // P2
pub mod p2; // [QD4-1] P2 proved
pub mod actions; // storage actions, P1, the plan's refinement of the model

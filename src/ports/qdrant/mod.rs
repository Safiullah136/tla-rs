//! [QD1-4] The Qdrant `ConsensusStateMachine` port (docs/ghost-log/qdrant/roadmap.md, port-audit.md).
pub mod deps; // the types the core reads from other crates (copied or opaque)
pub mod support_specs; // trusted support: std behaviour, library helpers, key model
pub mod csm; // lib/storage/src/content_manager/consensus_state_machine

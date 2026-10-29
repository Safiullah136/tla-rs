//! [A15] The contract framework's toy append service, as an instance of the
//! ghost-log core (`protocol::ghost_log_core`). The service batches writes,
//! replies to queries, acknowledges, compacts its data into a summary, installs
//! it durably, stages private work, crashes and recovers; every operation keeps
//! one coupling invariant, and every action closes its own segment on the log.
//! Physical transmissions and the storage and crash events are marks.
//!
//! The original lives in `experiments/ghost-log/contract-example` with its own
//! copy of the framework; this is the same service on the shared core, in the
//! reading without exchange (`docs/ghost-log/theory/contract-framework.md` §6.2).

pub mod image;
pub mod model;
pub mod server;
pub mod path;

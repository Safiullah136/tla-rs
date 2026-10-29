//! [O1] Shim mod.rs for openraft `impls/` (port's own; TO1 slice). The original
//! re-exports the default implementations (runtimes, responders, leader-id
//! modes); the tier's non-test code reaches one of them (`impls/mod.rs:44`).
pub use crate::ports::openraft::raft::responder::impls::ProgressResponder;

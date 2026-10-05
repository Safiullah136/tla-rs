//! [O1] Shim mod.rs for openraft `raft/linearizable_read/` (port's own): only
//! `ReadLogId` is reached by the tier at O1; the read queue is lifted in TO1.
mod read_log_id;

pub use read_log_id::ReadLogId;

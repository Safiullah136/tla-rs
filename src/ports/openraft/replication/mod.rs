//! [O1] Shim mod.rs for openraft `replication/` (port's own): the replication
//! task is host code (boundary row K5); the three type files the tier names are
//! seeded verbatim.
pub(crate) mod event_watcher;   // [O4-8]
pub(crate) mod inflight_append;   // [fix, F-O3]
pub(crate) mod inflight_append_queue;   // [fix, F-O3] the acknowledgement's crediting, verified
pub(crate) mod payload;
pub(crate) mod replicate;
pub(crate) mod replication_context;   // [O4-8]
pub(crate) mod replication_session_id;
pub(crate) mod response;
pub(crate) mod stream_protocol;   // [O4-8] the lifted request builder

pub(crate) use payload::Payload;
pub(crate) use replication_session_id::ReplicationSessionId;
pub(crate) use response::Progress;

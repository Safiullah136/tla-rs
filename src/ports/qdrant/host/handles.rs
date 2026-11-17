//! [A21-6, QD11] The node's event log behind an interface (docs/ghost-log/raftrs/roadmap.md §3 A21): a guarded
//! resource of the common library (`guarded_resource!`, protocol/ghost_log_handle.rs). This module holds nothing
//! else, so that the handle's fields are private to its operations. Since QD11 it is the node's one log: the
//! model-level history and the agreement log are readings of it (qdrant/roadmap.md §12).
//!
//! The rule: the start (the compared part) and the peer's index are constants, and the sequence only grows. It is
//! never rolled back. That the log's readings are legal (`node_inv`, `events_inv`, `agree_inv`) are the node's
//! invariants, shown by the steps: they read storage, which the handle does not hold.

use vstd::prelude::*;
use super::events::EventLog;

verus! {

pub open spec fn event_log_ok(v: EventLog) -> bool { true }

/// An allowed change of the event log: the same start, more events.
pub open spec fn event_log_step(pre: EventLog, post: EventLog, env: ()) -> bool {
    &&& post.h0 == pre.h0
    &&& post.me == pre.me
    &&& pre.ev.is_prefix_of(post.ev)
}

/// No rollback: only the current value.
pub open spec fn event_log_before(at: EventLog, cur: EventLog) -> bool { at == cur }

} // verus!

crate::protocol::ghost_log_handle::guarded_resource!(EventLogH, EventLogPoint, EventLog, (), event_log_ok, event_log_step, event_log_before);

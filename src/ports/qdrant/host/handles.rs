//! [A21-6] The node's history and its event log behind an interface (docs/ghost-log/raftrs/roadmap.md §3 A21):
//! two guarded resources of the common library (`guarded_resource!`, protocol/ghost_log_handle.rs). This module
//! holds nothing else, so that the handles' fields are private to their operations.
//!
//! The rule of both: the start (the view of storage, the compared part) is a constant, and the sequence only
//! grows. Neither is ever rolled back (a service error leaves the operation's segment open; nothing is taken
//! back). That the history refines (`log_refines`) and the event log groups (`events_inv`) are the node's
//! invariants, shown by the steps: they read storage, which the handles do not hold.

use vstd::prelude::*;
use super::NodeLog;
use super::events::EventLog;

verus! {

pub open spec fn node_log_ok(v: NodeLog) -> bool { true }

/// An allowed change of the node's history: the same start, a longer history.
pub open spec fn node_log_step(pre: NodeLog, post: NodeLog, env: ()) -> bool {
    &&& post.view0 == pre.view0
    &&& pre.history.is_prefix_of(post.history)
}

/// No rollback: only the current value.
pub open spec fn node_log_before(at: NodeLog, cur: NodeLog) -> bool { at == cur }

pub open spec fn event_log_ok(v: EventLog) -> bool { true }

/// An allowed change of the event log: the same start, more events.
pub open spec fn event_log_step(pre: EventLog, post: EventLog, env: ()) -> bool {
    &&& post.h0 == pre.h0
    &&& pre.ev.is_prefix_of(post.ev)
}

/// No rollback: only the current value.
pub open spec fn event_log_before(at: EventLog, cur: EventLog) -> bool { at == cur }

} // verus!

crate::protocol::ghost_log_handle::guarded_resource!(NodeLogH, NodeLogPoint, NodeLog, (), node_log_ok, node_log_step, node_log_before);
crate::protocol::ghost_log_handle::guarded_resource!(EventLogH, EventLogPoint, EventLog, (), event_log_ok, event_log_step, event_log_before);

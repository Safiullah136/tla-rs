//! [A21-2] The ticket history behind an interface (docs/ghost-log/raftrs/roadmap.md §3 A21,
//! docs/ghost-log/openraft/roadmap.md §0.8): `TlHandle`, a guarded resource of the common library
//! (`guarded_resource!`, protocol/ghost_log_handle.rs). This module holds nothing else, so that the handle's
//! field is private to its operations.
//!
//! The rule. A value is a well-formed ticket history for some constants (`tl_ok`: the ledger, the open tickets,
//! their groups, positions and dependencies). A change keeps `tl_ok` for the node's constants and only grows
//! what the history holds: the sequential view and the certified log are extended, a recorded message stays
//! recorded, an owed message stays owed or is recorded, and an out position stays out. A rollback undoes
//! settling only: the same view, with no more certified than now.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::{LConstants, LRaftMessage};
use crate::ports::openraft::coupling::tickets::{TLog, tl_ok, view, cert, raw_recorded};
use crate::ports::openraft::coupling::gstate::tl_bounds_kept;
use crate::ports::openraft::coupling::kept::outs_stay;

verus! {

/// What a ticket history is, on its own.
pub open spec fn tl_rule_ok(v: TLog) -> bool {
    exists|c: LConstants| #[trigger] tl_ok(v, c)
}

/// An allowed change of the ticket history, for the node's constants `c`.
pub open spec fn tl_rule_step(pre: TLog, post: TLog, c: LConstants) -> bool {
    &&& tl_ok(pre, c)
    &&& tl_ok(post, c)
    &&& view(pre).is_prefix_of(view(post))
    &&& cert(pre).is_prefix_of(cert(post))
    &&& forall|m: LRaftMessage| #[trigger] raw_recorded(pre, m) ==> raw_recorded(post, m)
    &&& tl_bounds_kept(pre, post)
    &&& outs_stay(pre, post)
}

/// A point a rollback may return to from `cur`.
pub open spec fn tl_rule_before(at: TLog, cur: TLog) -> bool {
    &&& view(at) == view(cur)
    &&& cert(at).is_prefix_of(cert(cur))
}

} // verus!

crate::protocol::ghost_log_handle::guarded_resource!(TlHandle, TlPoint, TLog, LConstants, tl_rule_ok, tl_rule_step, tl_rule_before);

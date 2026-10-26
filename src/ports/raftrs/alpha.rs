//! [port, A3] The abstraction vocabulary shared by the port's contracts and
//! the ghost-log coupling: how a concrete raft-rs log entry is read as the
//! spec's `LLogEntry`. Port-owned file (audit §4.0), no raft-rs counterpart.
//! [A16] The definitions live in `surface/views.rs` and `surface/scope.rs` (re-exported
//! below); this file keeps the lemmas about them.
//!
//! [A9] A configuration entry (EntryConfChange / EntryConfChangeV2) is read
//! through the codec: inside the gate it carries one AddNode / RemoveNode of
//! a node of the static universe, viewed as the spec's AddVoter / RemoveVoter
//! of that node's rank. Anything else a conf-typed entry may carry (a joint
//! change, a learner, a node outside the universe, undecodable bytes) is
//! outside the gate: the view reads it as a command (NoChange), raft-rs
//! treats it as a configuration entry, and the two meet only at the apply
//! and proposal preconditions (`gated_entry`), which such an entry cannot
//! satisfy.

use vstd::prelude::*;
use crate::ports::raftrs::eraftpb::{Entry, EntryType, ConfChange, ConfChangeV2, ConfChangeSingle, ConfChangeType, ConfChangeTransition};
use crate::ports::raftrs::surface::views::{rank, idx_view};
// [A16] The vocabulary itself moved to the audit surface; the names stay reachable here.
pub use crate::ports::raftrs::surface::views::{value_view, spec_cc_v1, spec_cc_v2, axiom_spec_cc_v2_empty, is_conf_type, CcView, cc_v2_view, cc_v1_view, payload_cc, simple_shape, leave_shape, enter_shape, auto_leave_of, last_change, removed_in, ids_of, adds_of, removes_of, learners_of, singles_in, change_view, entry_value_view, log_entry_of, entry_value, entry_change, entry_view, ents_view};
pub use crate::ports::raftrs::surface::scope::{gated_singles, gated_cc, gated_shape, simple_conf_payload, gated_conf_payload, gated_cc_view, gated_entry};
use crate::protocol::Raft::types::{LLogEntry, LConfChange};

verus! {

/// [A9-2] The three gated shapes exclude one another.
pub proof fn lemma_gated_shapes_exclusive(v: CcView)
    ensures
        simple_shape(v) ==> !leave_shape(v) && !enter_shape(v),
        leave_shape(v) ==> !enter_shape(v),
{
}

/// [A9-2] A node's last change lies in the batch, and the adds and removes are
/// disjoint subsets of the nodes named.
pub proof fn lemma_last_change_in(ccs: Seq<ConfChangeSingle>, id: u64)
    ensures last_change(ccs, id) is Some ==> ids_of(ccs).contains(id),
    decreases ccs.len(),
{
    if ccs.len() > 0 {
        if ccs.last().node_id == id {
            assert(ccs.map_values(|c: ConfChangeSingle| c.node_id)[ccs.len() - 1] == id);
        } else {
            lemma_last_change_in(ccs.drop_last(), id);
            if last_change(ccs, id) is Some {
                let m = ccs.drop_last().map_values(|c: ConfChangeSingle| c.node_id);
                let k = choose|k: int| 0 <= k < m.len() && #[trigger] m[k] == id;
                assert(ccs.map_values(|c: ConfChangeSingle| c.node_id)[k] == id);
            }
        }
    }
}

pub proof fn lemma_adds_removes_disjoint(ccs: Seq<ConfChangeSingle>)
    ensures
        adds_of(ccs).disjoint(removes_of(ccs)),
        adds_of(ccs).subset_of(ids_of(ccs)), removes_of(ccs).subset_of(ids_of(ccs)),
        learners_of(ccs).subset_of(removes_of(ccs)),
        ids_of(ccs).finite(),
{
}

/// [A9-2] The nodes a batch inside the gate names lie in the universe.
pub proof fn lemma_ids_of_in(u: Set<u64>, ccs: Seq<ConfChangeSingle>)
    requires singles_in(u, ccs),
    ensures ids_of(ccs).subset_of(u),
{
    let m = ccs.map_values(|c: ConfChangeSingle| c.node_id);
    assert forall|id: u64| #[trigger] ids_of(ccs).contains(id) implies u.contains(id) by {
        let k = choose|k: int| 0 <= k < m.len() && #[trigger] m[k] == id;
        assert(ccs[k].node_id == id);
    }
}

/// A command reads as NoChange; a gated configuration entry does not.
pub proof fn lemma_change_view(u: Set<u64>, ty: EntryType, data: Seq<u8>)
    ensures
        !is_conf_type(ty) ==> change_view(u, ty, data) is NoChange,
        (is_conf_type(ty) && gated_entry(u, ty, data)) ==> !(change_view(u, ty, data) is NoChange),
{
}

} // verus!

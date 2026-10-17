//! [A16] The scope of the raft-rs theorem: which executions it covers. The gate itself
//! (`gate`: `gate_base` on the configuration and the node's state, `gate_role` on the
//! role) and the wire message types the spec models (`modeled_msg_type`) are generated
//! from `gate_schema.json` into `scope_gen.rs`, and read as the table
//! `docs/ghost-log/raftrs/gate.md`. This file holds the shape of a configuration change
//! inside the gate (`gated_cc`, `gated_cc_view`) and of a gated `ConfState`.
//! Spec functions only. Port-owned. The index: `docs/ghost-log/raftrs/audit-surface.md`.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, replay, log_inv, fully_closed, wf as log_wf, routed, seg_state, seg_trigger, group_trigger, log_grows, dangling_opener, is_opener, last_boundary};
use crate::protocol::ghost_log_outputs as core;
use crate::protocol::ghost_log_outputs::Witness;
use crate::ports::raftrs::eraftpb::{Message, MessageType, ConfState, Snapshot, Entry, EntryType, ConfChange, ConfChangeV2, ConfChangeSingle, ConfChangeType, ConfChangeTransition};
use crate::ports::raftrs::raft::{Raft, StateRole, INVALID_INDEX, INVALID_ID};
use crate::ports::raftrs::storage::Storage;
use crate::ports::raftrs::read_only::ReadState;
use crate::ports::raftrs::ProgressState;
use super::views::*;
use super::couple::*;
use super::bindings::*;
pub use super::scope_gen::modeled_msg_type; // [A16] generated from gate_schema.json, with `gate`

verus! {

/// [A9-2] The singles of a joint entry inside the gate: changes of non-zero
/// nodes (raft-rs skips node 0; any of the three kinds, learners included).
pub open spec fn gated_singles(ccs: Seq<ConfChangeSingle>) -> bool {
    forall|k: int| 0 <= k < ccs.len() ==> (#[trigger] ccs[k]).node_id != 0
}

/// A gated change: a simple change of a node of the universe, an entry into a
/// joint configuration naming nodes of the universe, or a leave (the caller's
/// contract: the universe is ghost, see `Raft::propose_in_universe`).
pub open spec fn gated_cc(u: Set<u64>, v: CcView) -> bool {
    ||| simple_shape(v) && u.contains(v.changes[0].node_id)
    ||| leave_shape(v)
    ||| enter_shape(v) && singles_in(u, v.changes)
}

/// [A9-2] A gated change's shape alone (what the boundary decides; the universe
/// membership of the nodes it names is the caller's).
pub open spec fn gated_shape(v: CcView) -> bool {
    simple_shape(v) || leave_shape(v) || enter_shape(v)
}

/// A conf-typed payload that decodes to a simple change.
pub open spec fn simple_conf_payload(ty: EntryType, data: Seq<u8>) -> bool {
    payload_cc(ty, data) is Some && simple_shape(payload_cc(ty, data).unwrap())
}

/// [A9-2] A conf-typed payload that decodes to a change of a gated shape.
pub open spec fn gated_conf_payload(ty: EntryType, data: Seq<u8>) -> bool {
    payload_cc(ty, data) is Some && gated_shape(payload_cc(ty, data).unwrap())
}

/// The spec's change a gated change reads as: a voter added or removed, a joint
/// entry with its adds and removes as server indices, or a leave.
pub open spec fn gated_cc_view(u: Set<u64>, v: CcView) -> LConfChange {
    if simple_shape(v) {
        if v.changes[0].change_type == ConfChangeType::AddNode {
            LConfChange::AddVoter { node: rank(u, v.changes[0].node_id) }
        } else {
            LConfChange::RemoveVoter { node: rank(u, v.changes[0].node_id) }
        }
    } else if leave_shape(v) {
        LConfChange::LeaveJoint
    } else {
        LConfChange::EnterJoint { adds: idx_view(u, adds_of(v.changes)), removes: idx_view(u, removes_of(v.changes)) }
    }
}

/// [A9] The entry is inside the gate: a command, or a gated change.
pub open spec fn gated_entry(u: Set<u64>, ty: EntryType, data: Seq<u8>) -> bool {
    is_conf_type(ty) ==> (payload_cc(ty, data) is Some && gated_cc(u, payload_cc(ty, data).unwrap()))
}

/// [A10] The shape of a `ConfState` a gated tracker produces (`conf_shape_ok`, as
/// raft-rs's `to_conf_state` writes it): there is a voter, learners are no voters,
/// staged learners are outgoing voters only and not yet learners, and a stable
/// configuration stages nothing and leaves nothing automatically.
pub open spec fn cs_shape_ok(cs: ConfState) -> bool {
    let inc = cs.voters@.to_set();
    let out = cs.voters_outgoing@.to_set();
    let l = cs.learners@.to_set();
    let ln = cs.learners_next@.to_set();
    &&& inc.len() > 0
    &&& l.disjoint(inc) && l.disjoint(out)
    &&& ln.subset_of(out) && ln.disjoint(inc) && ln.disjoint(l)
    &&& out == Set::<u64>::empty() ==> ln == Set::<u64>::empty() && !cs.auto_leave
}

} // verus!

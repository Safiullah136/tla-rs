//! [port, A3] The abstraction vocabulary shared by the port's contracts and
//! the ghost-log coupling: how a concrete raft-rs log entry is read as the
//! spec's `LLogEntry`. Port-owned file (audit §4.0), no raft-rs counterpart.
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
use crate::ports::raftrs::coupling::rank;
use crate::protocol::Raft::types::{LLogEntry, LConfChange};

verus! {

/// The spec's command value of a payload. Left uninterpreted: the
/// refinement only needs one fixed reading of the bytes, used consistently
/// on both ends (a leader's `ClientRequest { value }` and every follower's
/// copy of the entry read the same bytes). The stage-2 harness restricts
/// payloads to 8-byte little-endian u64s; nothing here depends on that.
pub uninterp spec fn value_view(data: Seq<u8>) -> int;

/// [A9] What the codec (`PbMessageExt::merge_from_bytes`, a fixed layout)
/// reads a payload as: `None` when it rejects the bytes. Left uninterpreted;
/// the exec parsers `parse_conf_change_v1` / `parse_conf_change_v2` are tied
/// to it (ledger: codec contract).
pub uninterp spec fn spec_cc_v1(data: Seq<u8>) -> Option<ConfChange>;
pub uninterp spec fn spec_cc_v2(data: Seq<u8>) -> Option<ConfChangeV2>;

pub open spec fn is_conf_type(ty: EntryType) -> bool {
    ty == EntryType::EntryConfChange || ty == EntryType::EntryConfChangeV2
}

/// A decoded change, whichever wire version carried it (`ConfChange::into_v2`).
pub struct CcView {
    pub transition: ConfChangeTransition,
    pub changes: Seq<ConfChangeSingle>,
}

pub open spec fn cc_v2_view(cc: ConfChangeV2) -> CcView {
    CcView { transition: cc.transition, changes: cc.changes@ }
}

pub open spec fn cc_v1_view(cc: ConfChange) -> CcView {
    CcView { transition: ConfChangeTransition::Auto, changes: seq![ConfChangeSingle { change_type: cc.change_type, node_id: cc.node_id }] }
}

/// The change a conf-typed payload decodes to (`None`: a command, or bytes
/// the codec rejects).
pub open spec fn payload_cc(ty: EntryType, data: Seq<u8>) -> Option<CcView> {
    if ty == EntryType::EntryConfChange {
        match spec_cc_v1(data) { Some(cc) => Some(cc_v1_view(cc)), None => None }
    } else if ty == EntryType::EntryConfChangeV2 {
        match spec_cc_v2(data) { Some(cc) => Some(cc_v2_view(cc)), None => None }
    } else {
        None
    }
}

/// A simple, single-voter change's shape (decidable at the boundary): one
/// AddNode / RemoveNode (raft-rs `Changer::simple`; `enter_joint()` is None
/// for it) of a non-zero node (raft-rs skips node 0).
pub open spec fn simple_shape(v: CcView) -> bool {
    &&& v.transition == ConfChangeTransition::Auto
    &&& v.changes.len() == 1
    &&& v.changes[0].node_id != 0
    &&& v.changes[0].change_type == ConfChangeType::AddNode || v.changes[0].change_type == ConfChangeType::RemoveNode
}

/// A gated change: a simple change of a node of the universe (the caller's
/// contract: the universe is ghost, see `Raft::propose_in_universe`).
pub open spec fn gated_cc(u: Set<u64>, v: CcView) -> bool {
    &&& simple_shape(v)
    &&& u.contains(v.changes[0].node_id)
}

/// A conf-typed payload that decodes to a simple change.
pub open spec fn simple_conf_payload(ty: EntryType, data: Seq<u8>) -> bool {
    payload_cc(ty, data) is Some && simple_shape(payload_cc(ty, data).unwrap())
}

pub open spec fn gated_cc_view(u: Set<u64>, v: CcView) -> LConfChange {
    if v.changes[0].change_type == ConfChangeType::AddNode {
        LConfChange::AddVoter { node: rank(u, v.changes[0].node_id) }
    } else {
        LConfChange::RemoveVoter { node: rank(u, v.changes[0].node_id) }
    }
}

/// [A9] The membership change an entry (its type and payload) carries.
pub open spec fn change_view(u: Set<u64>, ty: EntryType, data: Seq<u8>) -> LConfChange {
    match payload_cc(ty, data) {
        Some(v) => if gated_cc(u, v) { gated_cc_view(u, v) } else { LConfChange::NoChange },
        None => LConfChange::NoChange,
    }
}

/// [A9] The entry is inside the gate: a command, or a gated change.
pub open spec fn gated_entry(u: Set<u64>, ty: EntryType, data: Seq<u8>) -> bool {
    is_conf_type(ty) ==> (payload_cc(ty, data) is Some && gated_cc(u, payload_cc(ty, data).unwrap()))
}

/// [A9] The spec's command value of an entry: a configuration entry carries
/// no command (the spec's `LProposeConfChange` writes value 0).
pub open spec fn entry_value_view(ty: EntryType, data: Seq<u8>) -> int {
    if is_conf_type(ty) { 0int } else { value_view(data) }
}

/// A log position as the spec sees it.
pub open spec fn log_entry_of(u: Set<u64>, term: int, ty: EntryType, data: Seq<u8>) -> LLogEntry {
    LLogEntry { term: term, value: entry_value_view(ty, data), change: change_view(u, ty, data) }
}

pub open spec fn entry_value(e: Entry) -> int { entry_value_view(e.entry_type, e.data@) }
pub open spec fn entry_change(u: Set<u64>, e: Entry) -> LConfChange { change_view(u, e.entry_type, e.data@) }

/// A concrete entry as the spec sees it: its term, the value of its bytes,
/// and the change it carries.
pub open spec fn entry_view(u: Set<u64>, e: Entry) -> LLogEntry {
    log_entry_of(u, e.term as int, e.entry_type, e.data@)
}

/// A run of concrete entries as a spec log fragment.
pub open spec fn ents_view(u: Set<u64>, ents: Seq<Entry>) -> Seq<LLogEntry> {
    ents.map_values(|e: Entry| entry_view(u, e))
}

/// A command reads as NoChange; a gated configuration entry does not.
pub proof fn lemma_change_view(u: Set<u64>, ty: EntryType, data: Seq<u8>)
    ensures
        !is_conf_type(ty) ==> change_view(u, ty, data) is NoChange,
        (is_conf_type(ty) && gated_entry(u, ty, data)) ==> !(change_view(u, ty, data) is NoChange),
{
}

} // verus!

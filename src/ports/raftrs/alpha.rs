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
use crate::ports::raftrs::coupling::{rank, idx_view};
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

/// [A9-2] An empty payload decodes to the default message (protobuf: no field
/// set): the Auto transition with no changes, which is `commit_apply`'s automatic
/// leave. [port, T7] A fact about the codec, stated as an axiom.
#[verifier::external_body]
pub proof fn axiom_spec_cc_v2_empty()
    ensures
        spec_cc_v2(Seq::<u8>::empty()) is Some,
        spec_cc_v2(Seq::<u8>::empty()).unwrap().transition == ConfChangeTransition::Auto,
        spec_cc_v2(Seq::<u8>::empty()).unwrap().changes@.len() == 0,
{
}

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

/// A simple change's shape (decidable at the boundary): one AddNode /
/// RemoveNode / AddLearnerNode (raft-rs `Changer::simple`; `enter_joint()` is
/// None for it) of a non-zero node (raft-rs skips node 0). [A9-2] A learner
/// change reads as a demotion (`gated_cc_view`).
pub open spec fn simple_shape(v: CcView) -> bool {
    &&& v.transition == ConfChangeTransition::Auto
    &&& v.changes.len() == 1
    &&& v.changes[0].node_id != 0
}

/// [A9-2] A leave of a joint configuration: an empty V2 change with the Auto
/// transition (raft-rs `ConfChangeV2::leave_joint`; `commit_apply`'s
/// automatic leave is one).
pub open spec fn leave_shape(v: CcView) -> bool {
    &&& v.transition == ConfChangeTransition::Auto
    &&& v.changes.len() == 0
}

/// [A9-2] The singles of a joint entry inside the gate: changes of non-zero
/// nodes (raft-rs skips node 0; any of the three kinds, learners included).
pub open spec fn gated_singles(ccs: Seq<ConfChangeSingle>) -> bool {
    forall|k: int| 0 <= k < ccs.len() ==> (#[trigger] ccs[k]).node_id != 0
}

/// [A9-2] An entry into a joint configuration (raft-rs `ConfChangeV2::enter_joint`
/// is Some: an explicit or implicit transition, or more than one change) of at
/// least one voter change. A transition with no changes at all is outside the
/// gate (raft-rs admits it as a leave while joint and then refuses to apply it).
pub open spec fn enter_shape(v: CcView) -> bool {
    &&& v.transition != ConfChangeTransition::Auto || v.changes.len() > 1
    &&& v.changes.len() >= 1
    &&& gated_singles(v.changes)
}

/// [A9-2] Whether raft-rs leaves the joint configuration by itself once the entry
/// is applied (`enter_joint()`'s payload: every transition but Explicit).
pub open spec fn auto_leave_of(v: CcView) -> bool {
    v.transition != ConfChangeTransition::Explicit
}

/// [A9-2] The kind a node's last change in a batch gives it: raft-rs applies the
/// singles in order, so the last one decides (`IncrChangeMap::contains`).
pub open spec fn last_change(ccs: Seq<ConfChangeSingle>, id: u64) -> Option<ConfChangeType>
    decreases ccs.len(),
{
    if ccs.len() == 0 {
        None
    } else if ccs.last().node_id == id {
        Some(ccs.last().change_type)
    } else {
        last_change(ccs.drop_last(), id)
    }
}

/// [A13 F1] Whether a batch removes the node somewhere (`RemoveNode`, at any
/// position): a tracked node removed and then added again gets a fresh progress.
pub open spec fn removed_in(ccs: Seq<ConfChangeSingle>, id: u64) -> bool {
    exists|k: int| 0 <= k < ccs.len() && (#[trigger] ccs[k]).node_id == id
        && ccs[k].change_type == ConfChangeType::RemoveNode
}

/// [A9-2] The nodes a batch names.
pub open spec fn ids_of(ccs: Seq<ConfChangeSingle>) -> Set<u64> {
    ccs.map_values(|c: ConfChangeSingle| c.node_id).to_set()
}

/// [A9-2] The nodes a batch makes voters (their last change is AddNode) and the
/// ones it takes out of the voters (RemoveNode, or AddLearnerNode: a learner
/// takes part in no quorum, so the spec reads a demotion as a removal from the
/// voters); disjoint by construction. `learners_of`: the nodes whose last change
/// makes them learners (what the port's own configuration records; the spec has
/// no learner state).
pub open spec fn adds_of(ccs: Seq<ConfChangeSingle>) -> Set<u64> {
    ids_of(ccs).filter(|id: u64| last_change(ccs, id) == Some(ConfChangeType::AddNode))
}

pub open spec fn removes_of(ccs: Seq<ConfChangeSingle>) -> Set<u64> {
    ids_of(ccs).filter(|id: u64| last_change(ccs, id) == Some(ConfChangeType::RemoveNode)
        || last_change(ccs, id) == Some(ConfChangeType::AddLearnerNode))
}

pub open spec fn learners_of(ccs: Seq<ConfChangeSingle>) -> Set<u64> {
    ids_of(ccs).filter(|id: u64| last_change(ccs, id) == Some(ConfChangeType::AddLearnerNode))
}

/// [A9-2] The nodes a batch names are nodes of the universe.
pub open spec fn singles_in(u: Set<u64>, ccs: Seq<ConfChangeSingle>) -> bool {
    forall|k: int| 0 <= k < ccs.len() ==> u.contains((#[trigger] ccs[k]).node_id)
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

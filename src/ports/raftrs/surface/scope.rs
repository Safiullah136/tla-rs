//! [A16] The scope of the raft-rs theorem: which executions it covers. The
//! first-submission gate (`gate`: `gate_base` on the configuration and the node's
//! state, `gate_role` on the role), the wire message types the spec models
//! (`modeled_msg_type`), and the shape of a configuration change inside the gate
//! (`gated_cc`, `gated_cc_view`). What is outside is listed, with the B-row that
//! explains it, in `docs/ghost-log/raftrs/roadmap.md` ("Explicitly left outside the gate").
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

/// The wire message types the spec models. Everything else is either local
/// (MsgHup / MsgBeat / MsgPropose / MsgUnreachable, never on the wire) or
/// outside the first-submission gate (`gated_msg_type_spec`).
pub open spec fn modeled_msg_type(t: MessageType) -> bool {
    ||| t == MessageType::MsgRequestVote
    ||| t == MessageType::MsgRequestVoteResponse
    ||| t == MessageType::MsgAppend
    ||| t == MessageType::MsgAppendResponse
    ||| t == MessageType::MsgHeartbeat
    ||| t == MessageType::MsgHeartbeatResponse
    // [A7] pre-vote: the request and the refusal read as the CommitInfo they
    // carry (spec LShareCommit); a grant carries nothing (`msg_view_count` 0)
    ||| t == MessageType::MsgRequestPreVote
    ||| t == MessageType::MsgRequestPreVoteResponse
    // [A8] a read answer (spec ReadIndexResp); the probe and the echo ride the
    // heartbeat and its response as their second component (`msg_view_at`)
    ||| t == MessageType::MsgReadIndexResp
    // [A10] a snapshot (spec Snapshot: LSendSnapshot / LInstallSnapshot)
    ||| t == MessageType::MsgSnapshot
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

impl<T: Storage> Raft<T> {
    /// The role-dependent part of the gate, broken while an inner mutator
    /// (reset, become_*) is half way through a role change.
    pub open spec fn gate_role(&self) -> bool {
        // a candidate or leader holds its own vote (raft-rs votes for itself
        // when it campaigns; the vote only moves at a term change)
        &&& (self.r.state == StateRole::Candidate || self.r.state == StateRole::Leader) ==> self.r.vote == self.r.id
        // [0b-0] a candidate or leader is past term 0 (it incremented the term to campaign);
        // what keeps the leader's `maybe_commit` term match inside the log
        &&& (self.r.state == StateRole::Candidate || self.r.state == StateRole::Leader) ==> self.r.term >= 1
        // a leader's progress table stays inside its (append-only) log
        // ([A10] and a snapshot it sent is a committed position: `prepare_send_snapshot` sends the store's)
        &&& self.r.state == StateRole::Leader ==> forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) ==>
                self.prs.progress@[id].matched <= self.r.raft_log.spec_last_index()
                && self.prs.progress@[id].next_idx <= self.r.raft_log.spec_last_index() + 1
                && self.prs.progress@[id].pending_snapshot <= self.r.raft_log.spec_last_index()
        // [A9] a leader's configuration entries sit at or below `pending_conf_index`
        // (raft-rs sets it to the last index on election, to the entry's index on a
        // proposal): what makes "no pending change" mean "every one applied"
        &&& self.r.state == StateRole::Leader ==> log_conf_free(self.log_view(), self.r.pending_conf_index as int, self.r.raft_log.spec_last_index())
        // [A9] a (pre-)candidate found no committed configuration entry waiting to be
        // applied (raft-rs `hup`'s scan; `maybe_commit_by_vote` re-scans or steps down):
        // the election guard `timeout_ok` (the spec's `committed_confs_applied`) when the
        // campaign's segment closes. [A10] Stated from the applied configuration's index
        // (not the applied cursor): a snapshot's configuration counts as applied.
        &&& (self.r.state == StateRole::Candidate || self.r.state == StateRole::PreCandidate) ==>
                log_conf_free(self.log_view(), self.conf_g(), self.r.raft_log.committed as int)
        // [A9 B35] a leader is a voter of its configuration: it has not applied its own
        // removal (raft-rs keeps such a leader in office without a progress of its own and
        // aborts on the next commit or persist: `maybe_commit`, `on_persist_entries`;
        // findings.md 5 and 6). What the host promises through `apply_pre`.
        &&& self.r.state == StateRole::Leader ==> self.r.promotable
    }

    /// The first-submission gate as state: what `RawNode::new_gated` checks
    /// or copies from a gated `Config`, and what no in-gate step changes.
    pub open spec fn gate(&self) -> bool {
        &&& self.gate_base()
        &&& self.gate_role()
    }

    pub open spec fn gate_base(&self) -> bool {
        &&& self.r.id != 0
        // [A10] no `uncompacted` clause any more: compaction and snapshots are inside
        // the gate (the log view is total through the store's entry history and a
        // pending snapshot's prefix; `RaftLog::wf` keeps the dummy position known)
        // [0b-0] the store serves committed reads synchronously (raft-rs aborts otherwise)
        &&& self.r.raft_log.store.synchronous()
        &&& self.r.raft_log.spec_last_index() >= 0
        &&& self.r.pending_request_snapshot == INVALID_INDEX
        &&& !self.r.batch_append
        // [A9-2] the configuration's shape (raft-rs `check_invariants`): a progress exactly
        // for the tracked nodes (the voters of both halves and the learners), learners are
        // no voters, staged learners are voters of the outgoing half, and an automatic
        // leave is pending only in a joint configuration
        &&& self.prs.conf_shape_ok()
        &&& self.prs.conf.learners@.subset_of(self.universe())
        &&& self.prs.progress@.dom().subset_of(self.universe())
        // [A9] the configuration is never empty (raft-rs refuses to remove the last
        // voter: `apply_pre`); this node itself may have left it (a removed node
        // keeps running until its host stops it)
        &&& self.voters().len() > 0
        // [A9] recorded votes name nodes of the universe (a voter that voted may
        // have left the configuration since; the tally counts voters only)
        &&& self.prs.votes@.dom().subset_of(self.universe())
        // [A9] the voters stay inside the static universe (a change adding an
        // id outside it is outside the gate); node 0 is no node (raft-rs's
        // "no vote" / "no node"); the log view ranks in this universe
        &&& self.voters().subset_of(self.universe())
        &&& self.prs.conf.voters.outgoing_view().subset_of(self.universe())   // [A9-2]
        &&& self.all_voters().subset_of(self.universe())
        &&& self.universe().contains(self.r.id)   // this node is a node of the initial configuration
        &&& !self.universe().contains(INVALID_ID)
        &&& self.r.raft_log.universe@ == self.universe()
        // [A9] the applied configuration index (`conf_g`, the spec's
        // `conf_index`): a committed position; every configuration entry up to
        // `applied` has been applied (the host applies them in log order,
        // `apply_conf_change`, before it advances `applied`: `apply_ok`); until
        // the first one is, the configuration is the initial one
        &&& 0 <= self.conf_g() <= self.r.raft_log.committed
        &&& self.r.raft_log.applied <= self.r.raft_log.committed // (raft-rs's `applied_to` contract)
        // [A10] up to the applied cursor, or up to the snapshot the log was last restored
        // from (its configuration came with it): `conf_applied_floor`
        &&& log_conf_free(self.log_view(), self.conf_g(), self.conf_applied_floor())
        &&& (self.conf_g() == 0 ==> self.voters() == self.universe() && self.prs.conf.voters.outgoing_view() == Set::<u64>::empty())   // [A9-2] and stable
        // no progress asks for a snapshot (`request_snapshot` is gated); [A10] the `Snapshot`
        // progress state is inside (a leader's pending snapshot position is bounded in `gate_role`)
        &&& forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) ==>
                self.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
        // [A8] the read bookkeeping names voters and answers by quorum
        &&& self.reads_ok()
        // [A12 B48] a non-zero limit (committed entries handed out for application beyond the
        // persisted position) is a leader's, raft-rs's scope (its demotion resets it), with no
        // snapshot pending: what keeps a pending snapshot ahead of every entry handed out
        &&& self.r.raft_log.max_apply_unpersisted_log_limit > 0 ==>
                (self.r.state == StateRole::Leader && self.r.raft_log.unstable.snapshot is None)
        // [A10] the persisted position sits below the unstable window (raft-rs's invariant)
        &&& self.r.raft_log.persisted < self.r.raft_log.unstable.offset
        // [A10 B42] the store's persisted hard state is one this node handed out
        &&& self.r.store_hs_core_ok()
        // [A10] a pending snapshot is one the boundary admitted
        &&& self.r.raft_log.unstable.snapshot is Some ==> snapshot_ok(self.universe(), self.c@, self.r.raft_log.unstable.snapshot.unwrap())
    }
}

} // verus!

//! [A16] The views of the raft-rs port: how the code's values read as the spec's. Every
//! comparison the refinement theorem makes goes through a definition here: a wire
//! `Message` as the spec's `LRaftMessage` (`msg_view`), a `Raft` as the spec's `LState`
//! (`state_view`), a raft id as a server index (`rank`), a log entry as an `LLogEntry`
//! (`log_entry_of`, the conf-change codec), the read queue as the spec's reads.
//! Spec functions only; the proofs about them live in `coupling.rs` and `alpha.rs`.
//! Port-owned, no raft-rs counterpart. The index: `docs/ghost-log/raftrs/audit-surface.md`.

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
use super::scope::*;
use super::couple::*;
use super::bindings::*;

verus! {

/// The spec's server index of a raft id: its rank in the (static) voter
/// set. The distributed model (refinement_proof/) indexes servers 0..N-1
/// with `my_id == index`; raft-rs ids are arbitrary non-zero u64s, and the
/// rank is the canonical bijection every node computes from the same
/// configuration (A4).
pub open spec fn rank(voters: Set<u64>, id: u64) -> int {
    voters.filter(|x: u64| x < id).len() as int
}

/// The raft id at a server index (the inverse of `rank` on the voters).
pub open spec fn unrank(voters: Set<u64>, i: int) -> u64 {
    choose|x: u64| #[trigger] voters.contains(x) && rank(voters, x) == i
}

/// A set of raft ids as a set of server indices.
pub open spec fn idx_view(voters: Set<u64>, s: Set<u64>) -> Set<int> {
    s.map(|x: u64| rank(voters, x))
}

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

/// [A9] The membership change an entry (its type and payload) carries.
pub open spec fn change_view(u: Set<u64>, ty: EntryType, data: Seq<u8>) -> LConfChange {
    match payload_cc(ty, data) {
        Some(v) => if gated_cc(u, v) { gated_cc_view(u, v) } else { LConfChange::NoChange },
        None => LConfChange::NoChange,
    }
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

/// The forward / reverse maps between raft ids and index-space keys.
pub open spec fn rank_key(voters: Set<u64>) -> spec_fn(u64) -> u64 {
    |x: u64| rank(voters, x) as u64
}

pub open spec fn unrank_key(voters: Set<u64>) -> spec_fn(u64) -> u64 {
    |k: u64| unrank(voters, k as int)
}

/// The commit position a vote-type message carries, as the spec's CommitInfo
/// (LShareCommit's packet): the sender's term (a pre-vote request asks for
/// `term + 1`, so its sender is at `term - 1`), its commit index and that
/// entry's term. Component 1 of a vote request or answer, component 0 (all
/// there is) of a pre-vote request or refusal.
pub open spec fn ci_view(m: Message) -> LRaftMessage {
    LRaftMessage::CommitInfo {
        term: if m.msg_type == MessageType::MsgRequestPreVote { m.term - 1 } else { m.term as int },
        commit: m.commit as int,
        commit_term: m.commit_term as int,
    }
}

/// A wire message as the spec sees it. A heartbeat is an AppendEntries with
/// no entry and prev 0/0 (LFollowerHeartbeat); a heartbeat response is a
/// successful AppendResponse reporting nothing (match 0). An append with an
/// entry carries that entry's own term and value (the spec's payload).
pub open spec fn msg_view(voters: Set<u64>, m: Message) -> LRaftMessage {
    if m.msg_type == MessageType::MsgRequestVote {
        LRaftMessage::RequestVote {
            term: m.term as int,
            candidate: rank(voters, m.from),
            last_log_index: m.index as int,
            last_log_term: m.log_term as int,
        }
    } else if m.msg_type == MessageType::MsgRequestVoteResponse {
        LRaftMessage::VoteResponse {
            term: m.term as int,
            granted: !m.reject,
            voter: rank(voters, m.from),
        }
    } else if m.msg_type == MessageType::MsgAppend {
        LRaftMessage::AppendEntries {
            term: m.term as int,
            leader: rank(voters, m.from),
            prev_index: m.index as int,
            prev_term: m.log_term as int,
            entry_term: if m.entries@.len() > 0 { m.entries@[0].term as int } else { 0int },
            value: if m.entries@.len() > 0 { entry_value(m.entries@[0]) } else { 0int },
            entry_change: if m.entries@.len() > 0 { entry_change(voters, m.entries@[0]) } else { LConfChange::NoChange },
            has_entry: m.entries@.len() > 0,
            leader_commit: m.commit as int,
            read_ctx: 0int,
        }
    } else if m.msg_type == MessageType::MsgHeartbeat {
        // [A8] a heartbeat carrying a read context is the probe of that read
        LRaftMessage::AppendEntries {
            term: m.term as int,
            leader: rank(voters, m.from),
            prev_index: 0int,
            prev_term: 0int,
            entry_term: 0int,
            value: 0int,
            entry_change: LConfChange::NoChange,
            has_entry: false,
            leader_commit: m.commit as int,
            read_ctx: if m.context@.len() > 0 { ctx_view(m.context@) } else { 0int },
        }
    } else if m.msg_type == MessageType::MsgAppendResponse {
        // a refusal's `index` is the rejected prev position (a hint for the
        // leader's backtrack), not a match claim: the spec's reject carries 0.
        // [A7] A success at index 0 claims nothing either (raft-rs's answer to a
        // stale leader under pre_vote / check_quorum, and its answer to an entry-less
        // append at prev 0): it reads as LRejectAppendEntries's refusal at 0.
        LRaftMessage::AppendResponse {
            term: m.term as int,
            success: !m.reject && m.index > 0,
            match_index: if m.reject { 0int } else { m.index as int },
            follower: rank(voters, m.from),
            read_ctx: 0int,
        }
    } else if m.msg_type == MessageType::MsgRequestPreVote || m.msg_type == MessageType::MsgRequestPreVoteResponse {
        // [A7] a pre-vote message is the commit position it carries (a grant
        // has no component at all: `msg_view_count`)
        ci_view(m)
    } else if m.msg_type == MessageType::MsgReadIndexResp {
        // [A8] a read answer: the read's context (its bytes, viewed injectively),
        // the read index, and the follower it goes to (the read's origin)
        LRaftMessage::ReadIndexResp {
            term: m.term as int,
            ctx: if m.entries@.len() > 0 { ctx_view(m.entries@[0].data@) } else { 0int },
            index: m.index as int,
            origin: rank(voters, m.to),
        }
    } else if m.msg_type == MessageType::MsgSnapshot {
        // [A10] a snapshot: its position and term, and (ghost) the log prefix it
        // stands for (a message without a snapshot reads as one at 0, which no
        // action accepts)
        if m.snapshot is Some {
            let s = m.snapshot.unwrap();
            LRaftMessage::Snapshot {
                term: m.term as int,
                index: s.spec_metadata().index as int,
                snap_term: s.spec_metadata().term as int,
                prefix: s.prefix@,
            }
        } else {
            LRaftMessage::Snapshot { term: m.term as int, index: 0int, snap_term: 0int, prefix: Seq::<LLogEntry>::empty() }
        }
    } else {
        // MsgHeartbeatResponse (and, vacuously, every unmodeled type)
        // [A8] a response carrying a read context is the echo of that read's probe
        LRaftMessage::AppendResponse {
            term: m.term as int,
            success: true,
            match_index: 0int,
            follower: rank(voters, m.from),
            read_ctx: if m.context@.len() > 0 { ctx_view(m.context@) } else { 0int },
        }
    }
}

/// [A8] V4: the i-th pending read of a `ReadOnly`, as the spec's record (see
/// `Raft::read_req_view`).
pub open spec fn read_req_view_of(ro: crate::ports::raftrs::read_only::ReadOnly, voters: Set<u64>, id: u64, i: int) -> LReadReq {
    let st = ro.status_at(i);
    LReadReq {
        ctx: ctx_view(ro.ctx_at(i)),
        read_index: st.index as int,
        has_origin: st.req.from != INVALID_ID && st.req.from != id,
        origin: rank(voters, st.req.from),
        acks: idx_view(voters, st.acks@),
    }
}

pub open spec fn reads_view_of(ro: crate::ports::raftrs::read_only::ReadOnly, voters: Set<u64>, id: u64) -> Seq<LReadReq> {
    Seq::new(ro.len() as nat, |i: int| read_req_view_of(ro, voters, id, i))
}

/// PreCandidate is outside the gate (`pre_vote` is off); `role_inv` pins
/// it away, the view's reading of it is immaterial.
pub open spec fn role_view(s: StateRole) -> LServerRole {
    match s {
        StateRole::Follower => LServerRole::Follower,
        StateRole::Candidate => LServerRole::Candidate,
        StateRole::Leader => LServerRole::Leader,
        // [A7] a pre-candidate has changed no modeled state: it reads as a Follower
        StateRole::PreCandidate => LServerRole::Follower,
    }
}

/// [A7-5 BR1] How many semantic messages a wire message bundles: an append
/// carrying k > 1 entries is k AppendEntries (one per entry, the spec's single
/// payload); a vote request or answer is the vote plus the CommitInfo it
/// carries; a granted pre-vote answer is nothing; everything else is one.
pub open spec fn msg_view_count(m: Message) -> int {
    if m.msg_type == MessageType::MsgAppend && m.entries@.len() > 1 {
        m.entries@.len() as int
    } else if m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestVoteResponse {
        2int
    } else if m.msg_type == MessageType::MsgRequestPreVoteResponse && !m.reject {
        0int
    } else {
        1int
    }
}

/// [A7-5 BR1] The i-th semantic message of a wire message (component 0 is
/// `msg_view`): component i of an append carries entry i at prev
/// `index + i`, whose term is entry i-1's; same term, leader and commit.
pub open spec fn msg_view_at(voters: Set<u64>, m: Message, i: int) -> LRaftMessage {
    if m.msg_type == MessageType::MsgAppend && 0 < i < m.entries@.len() {
        LRaftMessage::AppendEntries {
            term: m.term as int,
            leader: rank(voters, m.from),
            prev_index: m.index + i,
            prev_term: m.entries@[i - 1].term as int,
            entry_term: m.entries@[i].term as int,
            value: entry_value(m.entries@[i]),
            entry_change: entry_change(voters, m.entries@[i]),
            has_entry: true,
            leader_commit: m.commit as int,
            read_ctx: 0int,
        }
    } else if (m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestVoteResponse) && i == 1 {
        // the commit position a vote request or answer carries
        ci_view(m)
    } else {
        msg_view(voters, m)
    }
}

impl<T: Storage> Raft<T> {
    /// The current voters: the incoming half of the configuration (the spec's
    /// `config`; the gate admits no learners).
    pub open spec fn voters(&self) -> Set<u64> {
        self.prs.conf.voters.incoming_view()
    }

    /// [A9-2] The voters of both halves (the spec's `voters_of`): under the gate,
    /// exactly the nodes with a progress.
    pub open spec fn all_voters(&self) -> Set<u64> {
        self.prs.conf.voters.incoming_view().union(self.prs.conf.voters.outgoing_view())
    }

    /// [A9] The static universe of ids (see `Raft::universe`): the index
    /// space of the spec's servers. The current voters are a subset of it.
    pub open spec fn universe(&self) -> Set<u64> {
        self.universe@
    }

    /// [A14 H3] The spec log the ghost log replays: what `RaftLog::log_view_over` reads
    /// at the positions the node holds no entry of (compacted away). Under `coupled`
    /// the view over it is itself: what the node holds agrees with the replay.
    pub open spec fn base(&self) -> Seq<LLogEntry> { replay(self.log@).log }

    /// The log as the spec reads it: the node's window, store and pending snapshot
    /// over the replay's compacted part.
    pub open spec fn log_view(&self) -> Seq<LLogEntry> { self.r.raft_log.log_view_over(self.base()) }

    /// alpha: the node as the spec's per-server state. `has_voted` is
    /// `vote != INVALID_ID` (raft-rs encodes "no vote" as id 0, which the
    /// gate keeps out of the id space: `config_in_gate_spec`); the
    /// candidate / leader bookkeeping is read from the ghost shadows.
    pub open spec fn state_view(&self) -> LState {
        LState {
            current_term: self.r.term as int,
            role: role_view(self.r.state),
            has_voted: self.r.vote != 0,
            voted_for: if self.r.vote == 0 { 0int } else { rank(self.universe(), self.r.vote) },
            log: self.log_view(),
            commit_index: self.r.raft_log.committed as int,
            votes_granted: self.votes_g(),
            match_index: self.match_g(),
            next_index: self.next_g(),
            pending_reads: self.reads_view(),
            served_ctxs: self.served_g(),
            config: self.config_view(),
            outgoing: self.outgoing_view(),
            conf_index: self.conf_g(),
        }
    }

    /// [A9-2] The outgoing half of a joint configuration, as server indices
    /// (empty in a stable configuration).
    pub open spec fn outgoing_view(&self) -> Set<int> {
        idx_view(self.universe(), self.prs.conf.voters.outgoing_view())
    }

    /// [A9] V5: the applied configuration as server indices -- the current
    /// voters' ranks in the static universe.
    pub open spec fn config_view(&self) -> Set<int> {
        idx_view(self.universe(), self.voters())
    }

    /// [A8] V4: the i-th pending read of the leader's `ReadOnly`, as the
    /// spec's record: its context (viewed), the commit index it was queued
    /// with, the follower that forwarded it (none for a local read), and its
    /// acknowledgers (as server indices).
    pub open spec fn read_req_view(&self, i: int) -> LReadReq {
        read_req_view_of(self.r.read_only, self.universe(), self.r.id, i)
    }

    /// [A8] V4: the leader's read queue, in order. A function of the three
    /// fields it reads (not a closure over `self`), so that two states that
    /// agree on them have equal views by congruence.
    pub open spec fn reads_view(&self) -> Seq<LReadReq> {
        reads_view_of(self.r.read_only, self.universe(), self.r.id)
    }

    /// V1: the votes the tracker has recorded as granted (as server indices).
    pub open spec fn votes_view(&self) -> Set<int> {
        idx_view(self.universe(), self.prs.votes@.dom().filter(|id: u64| self.prs.votes@[id]))
    }

    /// V2: the followers' matched positions, without this node's own entry
    /// and without the zeros a fresh leader starts from (the spec's
    /// `match_index` starts empty and only ever records acknowledged
    /// positions, which are >= 1).
    pub open spec fn match_view(&self) -> Map<u64, u64> {
        Map::new(
            self.match_ids().map_by(rank_key(self.universe()), unrank_key(self.universe())),
            |k: u64| self.prs.progress@[unrank(self.universe(), k as int)].matched,
        )
    }

    /// The raft ids the match view records.
    pub open spec fn match_ids(&self) -> Set<u64> {
        self.prs.progress@.dom().filter(|id: u64| id != self.r.id && self.prs.progress@[id].matched > 0)
    }
}

} // verus!

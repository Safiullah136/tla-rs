//! [port, A3] The ghost-log coupling of the raft-rs port. Port-owned file
//! (audit section 4.0), no raft-rs counterpart.
//!
//! What lives here:
//! - the views: how a wire `Message` reads as the spec's `LRaftMessage`
//!   (pre-audit section 2.1) and how a `Raft` reads as the spec's `LState`
//!   (`state_view`, pre-audit section 1: V1 votes / V2 match / V3 next are
//!   ghost fields of `Raft`, frozen by role);
//! - the handler-boundary invariant `inv`: the ghost log replays to the
//!   state view (`coupled`), the closed prefix refines the spec (`log_inv`),
//!   the log is fully closed and well formed, the ghost constants agree with
//!   the configuration (`c_bound`), the first-submission gate holds
//!   (`gate`), and every message queued for the wire is a copy of a `Send`
//!   in the log (`wire_ok`, emission rule E1);
//! - the ghost-only operations (open_recv / open_tick / ghost_set /
//!   ghost_send / close_seg): instrumentation's own additions next to the
//!   port's statements, never replacing them (the instrumentation
//!   principle of implementation/Raft/ghost_log_exp.rs);
//! - the base case: a fresh node (`RawNode::new_gated`) replays the empty
//!   log to its own view, i.e. LInit.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{
    Entry as GEntry, ActionLabel, LogField, LogValue, replay, apply_set, init_state, log_inv,
    fully_closed, wf as log_wf, seg_state, seg_sends, seg_trigger, action_holds, label_compatible,
    lemma_seg_open, lemma_seg_set, lemma_seg_send, lemma_seg_close, lemma_empty_log_refines,
};
use crate::ports::raftrs::eraftpb::{Message, MessageType};
use crate::ports::raftrs::alpha::value_view;
use crate::ports::raftrs::raft::{Raft, StateRole, INVALID_INDEX};
use crate::ports::raftrs::storage::Storage;

verus! {

// ---------------------------------------------------------------
// Message view (pre-audit section 2.1)
// ---------------------------------------------------------------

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
}

/// A wire message as the spec sees it. A heartbeat is an AppendEntries with
/// no entry and prev 0/0 (LFollowerHeartbeat); a heartbeat response is a
/// successful AppendResponse reporting nothing (match 0). An append with an
/// entry carries that entry's own term and value (the spec's payload).
pub open spec fn msg_view(m: Message) -> LRaftMessage {
    if m.msg_type == MessageType::MsgRequestVote {
        LRaftMessage::RequestVote {
            term: m.term as int,
            candidate: m.from as int,
            last_log_index: m.index as int,
            last_log_term: m.log_term as int,
            commit: m.commit as int,
            commit_term: m.commit_term as int,
        }
    } else if m.msg_type == MessageType::MsgRequestVoteResponse {
        LRaftMessage::VoteResponse {
            term: m.term as int,
            granted: !m.reject,
            voter: m.from as int,
            commit: m.commit as int,
            commit_term: m.commit_term as int,
        }
    } else if m.msg_type == MessageType::MsgAppend {
        LRaftMessage::AppendEntries {
            term: m.term as int,
            leader: m.from as int,
            prev_index: m.index as int,
            prev_term: m.log_term as int,
            entry_term: if m.entries@.len() > 0 { m.entries@[0].term as int } else { 0int },
            value: if m.entries@.len() > 0 { value_view(m.entries@[0].data@) } else { 0int },
            has_entry: m.entries@.len() > 0,
            leader_commit: m.commit as int,
        }
    } else if m.msg_type == MessageType::MsgHeartbeat {
        LRaftMessage::AppendEntries {
            term: m.term as int,
            leader: m.from as int,
            prev_index: 0int,
            prev_term: 0int,
            entry_term: 0int,
            value: 0int,
            has_entry: false,
            leader_commit: m.commit as int,
        }
    } else if m.msg_type == MessageType::MsgAppendResponse {
        LRaftMessage::AppendResponse {
            term: m.term as int,
            success: !m.reject,
            match_index: m.index as int,
            follower: m.from as int,
        }
    } else {
        // MsgHeartbeatResponse (and, vacuously, every unmodeled type)
        LRaftMessage::AppendResponse {
            term: m.term as int,
            success: true,
            match_index: 0int,
            follower: m.from as int,
        }
    }
}

// ---------------------------------------------------------------
// State view (pre-audit section 1)
// ---------------------------------------------------------------

/// PreCandidate is outside the gate (`pre_vote` is off); `role_inv` pins
/// it away, the view's reading of it is immaterial.
pub open spec fn role_view(s: StateRole) -> LServerRole {
    match s {
        StateRole::Follower => LServerRole::Follower,
        StateRole::Candidate => LServerRole::Candidate,
        StateRole::Leader => LServerRole::Leader,
        StateRole::PreCandidate => LServerRole::Candidate,
    }
}

/// A set of node ids as the spec's `Set<int>`.
pub open spec fn ids_view(s: Set<u64>) -> Set<int> {
    s.map(|x: u64| x as int)
}

/// The exec fields the ghost operations leave alone: everything but `log`.
pub open spec fn ghost_frame<T: Storage>(pre: &Raft<T>, post: &Raft<T>) -> bool {
    &&& post.r == pre.r
    &&& post.prs == pre.prs
    &&& post.msgs == pre.msgs
    &&& post.c == pre.c
    &&& post.votes_g == pre.votes_g
    &&& post.match_g == pre.match_g
    &&& post.next_g == pre.next_g
}

impl<T: Storage> Raft<T> {
    /// The current voters (the gate keeps the configuration simple: no
    /// outgoing half, no learners).
    pub open spec fn voters(&self) -> Set<u64> {
        self.prs.conf.voters.incoming_view()
    }

    /// alpha: the node as the spec's per-server state. `has_voted` is
    /// `vote != INVALID_ID` (raft-rs encodes "no vote" as id 0, which the
    /// gate keeps out of the id space: `config_in_gate_spec`); the
    /// candidate / leader bookkeeping is read from the ghost shadows.
    pub open spec fn state_view(&self) -> LState {
        LState {
            current_term: self.r.term as int,
            role: role_view(self.r.state),
            has_voted: self.r.vote != 0,
            voted_for: self.r.vote as int,
            log: self.r.raft_log.log_view(),
            commit_index: self.r.raft_log.committed as int,
            votes_granted: self.votes_g@,
            match_index: self.match_g@,
            next_index: self.next_g@,
        }
    }

    /// Coupling: the ghost log replays to the state view.
    pub open spec fn coupled(&self) -> bool {
        replay(self.log@) == self.state_view()
    }

    /// The ghost constants agree with the configuration: this node's id,
    /// the voter set, and the majority threshold (`util::majority`).
    pub open spec fn c_bound(&self) -> bool {
        &&& self.c@.my_id == self.r.id as int
        &&& self.c@.servers == ids_view(self.voters())
        &&& self.c@.quorum_size == (self.voters().len() / 2 + 1) as int
    }

    /// V1: the votes the tracker has recorded as granted.
    pub open spec fn votes_view(&self) -> Set<int> {
        ids_view(self.prs.votes@.dom().filter(|id: u64| self.prs.votes@[id]))
    }

    /// V2: the followers' matched positions, without this node's own entry
    /// and without the zeros a fresh leader starts from (the spec's
    /// `match_index` starts empty and only ever records acknowledged
    /// positions, which are >= 1).
    pub open spec fn match_view(&self) -> Map<u64, u64> {
        Map::new(
            self.prs.progress@.dom().filter(|id: u64| id != self.r.id && self.prs.progress@[id].matched > 0),
            |id: u64| self.prs.progress@[id].matched,
        )
    }

    /// The ghost shadows agree with the tracker in the role that reads them
    /// (pre-audit V1/V2): a candidate's votes and a leader's match table.
    /// In the other roles the shadows are frozen at what the spec's own
    /// transitions left (`reset` sets votes to {} or {self}, match to {}).
    pub open spec fn role_inv(&self) -> bool {
        &&& self.r.state != StateRole::PreCandidate
        &&& self.r.state == StateRole::Candidate ==> self.votes_g@ == self.votes_view()
        &&& self.r.state == StateRole::Leader ==> self.match_g@ == self.match_view()
    }

    /// The first-submission gate as state: what `RawNode::new_gated` checks
    /// or copies from a gated `Config`, and what no in-gate step changes.
    pub open spec fn gate(&self) -> bool {
        &&& self.r.raft_log.uncompacted()
        &&& self.r.pending_request_snapshot == INVALID_INDEX
        &&& self.r.lead_transferee is None
        &&& !self.r.pre_vote
        &&& !self.r.check_quorum
        &&& self.r.max_msg_size == 0
        &&& !self.r.skip_bcast_commit
        &&& !self.r.batch_append
        &&& self.r.disable_proposal_forwarding
        &&& self.prs.conf.voters.outgoing_view() == Set::<u64>::empty()
        &&& self.prs.conf.learners@ == Set::<u64>::empty()
        &&& self.prs.conf.learners_next@ == Set::<u64>::empty()
        &&& !self.prs.conf.auto_leave
        &&& self.prs.progress@.dom() == self.voters()
        &&& self.prs.votes@.dom().subset_of(self.voters())
    }

    /// Emission rule E1: every message queued for the wire is this node's,
    /// of a modeled type, and a copy of a `Send` recorded in the ghost log.
    pub open spec fn wire_ok(&self) -> bool {
        forall|i: int| 0 <= i < self.msgs@.len() ==> {
            let m = #[trigger] self.msgs@[i];
            &&& modeled_msg_type(m.msg_type)
            &&& m.from == self.r.id
            &&& exists|k: int| 0 <= k < self.log@.len() && self.log@[k] == GEntry::Send(msg_view(m))
        }
    }

    /// The handler-boundary invariant. Deliberately broken mid-action
    /// (an open segment); re-established at every `close_seg`.
    pub open spec fn inv(&self) -> bool {
        &&& self.wf()
        &&& self.gate()
        &&& self.c_bound()
        &&& self.coupled()
        &&& self.role_inv()
        &&& self.wire_ok()
        &&& log_inv(self.log@, self.c@)
        &&& fully_closed(self.log@)
        &&& log_wf(self.log@)
    }

    // -----------------------------------------------------------
    // Ghost-only operations
    // -----------------------------------------------------------

    /// Opens a message-triggered group with the received message's view.
    pub fn open_recv(&mut self, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).inv(),
        ensures
            self.log@ == old(self).log@.push(GEntry::Recv(m)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == replay(old(self).log@),
            seg_sends(self.log@) == Seq::<LRaftMessage>::empty(),
            seg_trigger(self.log@) == Option::Some(GEntry::Recv(m)),
            self.coupled(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Recv(m)));
        proof { lemma_seg_open(l, GEntry::Recv(m), self.c@); }
    }

    /// Opens a spontaneous group (timer, client input, leader-driven push).
    pub fn open_tick(&mut self)
        requires
            old(self).inv(),
        ensures
            self.log@ == old(self).log@.push(GEntry::Tick),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == replay(old(self).log@),
            seg_sends(self.log@) == Seq::<LRaftMessage>::empty(),
            seg_trigger(self.log@) == Option::Some(GEntry::Tick),
            self.coupled(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Tick));
        proof { lemma_seg_open(l, GEntry::Tick, self.c@); }
    }

    /// Records one write to protocol state. Appended right after the
    /// port's own write; the caller re-establishes `coupled`.
    pub fn ghost_set(&mut self, Ghost(f): Ghost<LogField>, Ghost(v): Ghost<LogValue>)
        requires
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
        ensures
            self.log@ == old(self).log@.push(GEntry::Set(f, v)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == apply_set(replay(old(self).log@), f, v),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Set(f, v)));
        proof { lemma_seg_set(l, f, v, self.c@); }
    }

    /// Records a semantic send. The wire copy (`msgs.push`) is the port's
    /// own statement; `wire_ok` binds it to this entry.
    pub fn ghost_send(&mut self, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
        ensures
            self.log@ == old(self).log@.push(GEntry::Send(m)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@).push(m),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.coupled(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Send(m)));
        proof { lemma_seg_send(l, m, self.c@); }
    }

    /// Closes the open segment as one atomic action.
    pub fn close_seg(&mut self, Ghost(label): Ghost<ActionLabel>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
            action_holds(label, seg_state(old(self).log@), replay(old(self).log@),
                         old(self).c@, seg_sends(old(self).log@)),
            label_compatible(label, seg_trigger(old(self).log@)),
        ensures
            self.log@ == old(self).log@.push(GEntry::Close(label)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            fully_closed(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.coupled(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        proof { lemma_seg_close(l, label, self.c@); }
        self.log = Ghost(self.log@.push(GEntry::Close(label)));
    }

    // -----------------------------------------------------------
    // Base case: LInit
    // -----------------------------------------------------------

    /// A fresh node with an empty ghost log is coupled: the empty log
    /// replays to `init_state`, which is the view of a term-0 follower
    /// with an empty log, no vote, commit 0 and empty shadows.
    pub proof fn lemma_init_coupled(&self)
        requires
            self.log@ == Seq::<GEntry>::empty(),
            self.r.term == 0,
            self.r.vote == 0,
            self.r.state == StateRole::Follower,
            self.r.raft_log.spec_last_index() == 0,
            self.r.raft_log.committed == 0,
            self.votes_g@ == Set::<int>::empty(),
            self.match_g@ == Map::<u64, u64>::empty(),
            self.next_g@ == Map::<u64, u64>::empty(),
        ensures
            self.coupled(),
            log_inv(self.log@, self.c@),
            fully_closed(self.log@),
            log_wf(self.log@),
    {
        assert(self.r.raft_log.log_view() =~= Seq::<LLogEntry>::empty());
        assert(replay(self.log@) == init_state());
        assert(self.state_view() == init_state());
        lemma_empty_log_refines(self.c@);
    }
}

} // verus!

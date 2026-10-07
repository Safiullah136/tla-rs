//! [O4] The state view `α`, the shadow log's agreement with the log ids, the invariant, and the base
//! case (coupling.md §2, §3).

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::LLoadConfig;
use crate::protocol::RaftOR::ghost_log::{
    Entry, LogField, LogValue, ActionLabel, replay, init_state, fully_closed, seg_state, seg_sends,
    last_boundary, seg_dsts_ok, lemma_empty_log_refines, lemma_routed_empty, lemma_no_send_entries,
};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::gstate::{GhostState, recorded, lemma_recorded_prefix, last_term};
use crate::ports::openraft::engine::EngineOutput;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::raft::message::{VoteRequest, VoteResponse};
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::engine::LogIdList;
use crate::ports::openraft::proposer::{LeaderState, CandidateState};
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use crate::ports::openraft::log_id::LogId;

verus! {

// ---------------------------------------------------------------
// The log ids at an index (O3 left `at_spec` open)
// ---------------------------------------------------------------

impl<CLID: RaftCommittedLeaderId> LogIdList<CLID> {
    /// The last index the list holds (0 when it holds none: index 0 is the initialization entry, outside
    /// the view).
    pub open spec fn last_index_view(&self) -> int {
        match self.last_spec() { Some(l) => l.index as int, None => 0 }
    }

    /// The index is held: not purged below the purged id (the purged id itself is known).
    pub open spec fn holds_index(&self, i: int) -> bool {
        &&& i <= self.last_index_view()
        &&& match self.purged { Some(p) => p.index as int <= i, None => true }
    }

    /// The position of the key log id covering index `i`: the first key at or above it.
    pub open spec fn key_pos(&self, i: int) -> int {
        choose|k: int| #![trigger self.key_log_ids[k]]
            0 <= k < self.key_log_ids.len() && i <= self.key_log_ids[k].index as int
            && forall|j: int| #![trigger self.key_log_ids[j]] 0 <= j < k ==> (self.key_log_ids[j].index as int) < i
    }

    /// The leader id of the entry at a held index.
    pub open spec fn leader_at(&self, i: int) -> CLID {
        match self.purged {
            Some(p) if p.index as int == i => p.leader_id,
            _ => self.key_log_ids[self.key_pos(i)].leader_id,
        }
    }
}

impl<CLID: RaftCommittedLeaderId> LogIdList<CLID> {
    /// The key log ids' indices ascend (from the adjacent ascent `wf` states).
    pub proof fn lemma_keys_ascend(&self, i: int, j: int)
        requires self.wf(), 0 <= i < j < self.key_log_ids.len(),
        ensures self.key_log_ids[i].index < self.key_log_ids[j].index,
        decreases j - i,
    {
        reveal(LogIdList::wf);
        let jm = j - 1;
        assert(self.key_log_ids[jm].index < self.key_log_ids[j].index);
        if i < jm { self.lemma_keys_ascend(i, jm); }
    }

    /// The last log id is held, at its own leader.
    pub proof fn lemma_last_leader(&self)
        requires self.wf(), self.last_spec() is Some,
        ensures
            self.holds_index(self.last_index_view()),
            self.leader_at(self.last_index_view()) == self.last_spec().unwrap().leader_id,
    {
        reveal(LogIdList::wf);
        let n = self.key_log_ids.len();
        let i = self.last_index_view();
        if n > 0 {
            if n > 1 { self.lemma_keys_ascend(0, n - 1); }
            assert forall|j: int| 0 <= j < n - 1 implies (#[trigger] self.key_log_ids[j]).index < i by {
                self.lemma_keys_ascend(j, n - 1);
            }
            let k = self.key_pos(i);
            assert(0 <= n - 1 < n && i <= self.key_log_ids[n - 1].index as int
                && forall|j: int| #![trigger self.key_log_ids[j]] 0 <= j < n - 1 ==> (self.key_log_ids[j].index as int) < i);
            if k != n - 1 {
                assert(self.key_log_ids[k].index < i);
            }
        }
    }
}

// ---------------------------------------------------------------
// E1: the messages the Engine outputs (coupling.md §2.5)
// ---------------------------------------------------------------

/// A log id's index and spec term (index 0, the initialization entry, is outside the view: term 0).
pub open spec fn log_id_index(l: Option<LogIdOf>) -> int {
    match l { Some(x) => x.index as int, None => 0 }
}

pub open spec fn log_id_term(u: Set<u64>, l: Option<LogIdOf>) -> int {
    match l { Some(x) => if x.index > 0 { enc(u, x.leader_id.term, x.leader_id.node_id) } else { 0 }, None => 0 }
}

/// A log id as the network carries it: index 0 (the initialization entry) exactly at term 0 (only `initialize` writes
/// a term-0 entry), and its leader a node of the universe.
pub open spec fn log_id_wf(u: Set<u64>, l: Option<LogIdOf>) -> bool {
    match l { Some(x) => (x.index > 0 <==> x.leader_id.term > 0) && u.contains(x.leader_id.node_id), None => true }
}

/// A vote response as the spec's `VoteResponse` (the voter is the responder: openraft's reply names no sender).
pub open spec fn vote_resp_view(u: Set<u64>, resp: VoteResponse, voter: int) -> LRaftMessage {
    LRaftMessage::VoteResponse { term: enc(u, resp.vote.leader_id.term, resp.vote.leader_id.node_id), granted: resp.vote_granted, voter }
}

/// A vote request as the spec's `RequestVote`.
pub open spec fn vote_req_view(u: Set<u64>, req: VoteRequest) -> LRaftMessage {
    LRaftMessage::RequestVote {
        term: enc(u, req.vote.leader_id.term, req.vote.leader_id.node_id),
        candidate: rank(u, req.vote.leader_id.node_id),
        last_log_index: log_id_index(req.last_log_id),
        last_log_term: log_id_term(u, req.last_log_id),
    }
}

/// The commands that carry a spec message (E1's coverage grows step by step: O4-2 the vote request).
pub open spec fn is_msg_cmd(c: Command) -> bool {
    c is SendVote
}

/// A command's messages are recorded in the ghost log.
pub open spec fn cmd_ok(u: Set<u64>, log: Seq<Entry>, c: Command) -> bool {
    match c {
        Command::SendVote { vote_req } => recorded(log, vote_req_view(u, vote_req)),
        _ => true,
    }
}

/// A function that outputs no message: every message command in the queue was there before.
pub open spec fn out_frame(pre: EngineOutput, post: EngineOutput) -> bool {
    forall|i: int| #![trigger post.commands@[i]] 0 <= i < post.commands@.len() && is_msg_cmd(post.commands@[i]) ==>
        exists|j: int| #![trigger pre.commands@[j]] 0 <= j < pre.commands@.len() && pre.commands@[j] == post.commands@[i]
}

// ---------------------------------------------------------------
// The state view α
// ---------------------------------------------------------------

/// The role: a leader, a candidate, or else a follower (a pre-candidate is a follower: S1).
pub open spec fn role_view(leader: LeaderState, candidate: CandidateState) -> LServerRole {
    if leader is Some { LServerRole::Leader } else if candidate is Some { LServerRole::Candidate } else { LServerRole::Follower }
}

impl RaftState {
    pub open spec fn universe(&self) -> Set<u64> { self.gs.universe@ }

    /// The current term: the vote's leader id, encoded (§2.2).
    pub open spec fn term_view(&self) -> int {
        enc(self.universe(), self.vote.data.leader_id.term, self.vote.data.leader_id.node_id)
    }

    /// The local committed index (§2.4).
    pub open spec fn commit_view(&self) -> int {
        match self.io_state.apply_progress.accepted { Some(l) => l.index as int, None => 0 }
    }

    /// The gate on the shadow log: no entry carries a membership change (static voters; a membership payload
    /// reads as `NoChange`, §2.1), and the durable prefix lies within the log.
    pub open spec fn gate_log(&self) -> bool {
        &&& forall|p: int| #![trigger self.gs.log_g@[p]] 0 <= p < self.gs.log_g@.len() ==> self.gs.log_g@[p].change is NoChange
        &&& 0 <= self.gs.durable_g@ <= self.gs.log_g@.len()
        &&& forall|p: int| #![trigger self.gs.log_g@[p]] 0 <= p < self.gs.log_g@.len() ==> self.gs.log_g@[p].term >= 1
        &&& log_id_wf(self.universe(), self.log_ids.last_spec())
    }

    /// The grant record names the vote's node (§2.3): a grant, or a campaign, sets the vote to its candidate.
    pub open spec fn grant_ok(&self) -> bool {
        self.gs.voted_g@ ==> self.gs.voted_for_g@ == rank(self.universe(), self.vote.data.leader_id.node_id)
    }

    /// The shadow log agrees with the log ids: as long as the held prefix, and the term of every held
    /// entry is its leader id, encoded (§2.1). The purged prefix is kept in the shadow log (A10).
    pub open spec fn log_ids_agree(&self) -> bool {
        let g = self.gs.log_g@;
        let l = self.log_ids;
        &&& g.len() == l.last_index_view()
        &&& forall|p: int| #![trigger g[p]] 0 <= p < g.len() && l.holds_index(p + 1) ==>
                g[p].term == enc(self.universe(), l.leader_at(p + 1).term, l.leader_at(p + 1).node_id)
    }
}

/// α: the spec state read off the code's state and the ghost fields (§2).
pub open spec fn state_view(state: RaftState, leader: LeaderState, candidate: CandidateState) -> LState {
    let g = state.gs;
    LState {
        current_term: state.term_view(),
        role: role_view(leader, candidate),
        has_voted: g.voted_g@,
        voted_for: g.voted_for_g@,
        log: g.log_g@,
        commit_index: state.commit_view(),
        votes_granted: g.votes_g@,
        match_index: g.match_g@,
        next_index: g.next_g@,
        pending_reads: g.reads_g@,
        served_ctxs: g.served_g@,
        config: state.gc().init_config,
        outgoing: Set::<int>::empty(),
        conf_index: 0int,
        accepted: g.accepted_g@,
        durable_len: g.durable_g@,
        sent_len: g.sent_g@,
    }
}

// ---------------------------------------------------------------
// The invariant
// ---------------------------------------------------------------

impl Engine {
    /// The gate's static part and the constants (K1): a finite universe holding this node, every node a
    /// voter (static voters), the spec's ids the ranks.
    pub(crate) open spec fn universe_ok(&self) -> bool {
        let u = self.state.universe();
        let c = self.state.gc();
        &&& u.finite()
        &&& u.contains(self.config.id)
        &&& c.servers == Set::<int>::range(0, u.len() as int)
        &&& c.init_config == c.servers
        &&& c.my_id == rank(u, self.config.id)
        &&& u.contains(self.state.vote.data.leader_id.node_id)
    }

    pub(crate) open spec fn alpha(&self) -> LState {
        state_view(self.state, self.leader, self.candidate)
    }

    /// The ghost log replays to the view.
    pub(crate) open spec fn coupled(&self) -> bool {
        replay(self.state.glog()) == self.alpha()
    }

    /// E1: every message command in the output queue is recorded in the ghost log.
    pub(crate) open spec fn wire_ok(&self) -> bool {
        forall|i: int| #![trigger self.output.commands@[i]] 0 <= i < self.output.commands@.len() ==>
            cmd_ok(self.state.universe(), self.state.glog(), self.output.commands@[i])
    }

    /// Every entry point requires and ensures it (§3; conjuncts are added step by step: O4-2 ..).
    pub(crate) open spec fn inv(&self) -> bool {
        &&& self.wf()
        &&& self.universe_ok()
        &&& self.state.log_ok()
        &&& fully_closed(self.state.glog())
        &&& self.coupled()
        &&& self.state.log_ids_agree()
        &&& self.state.gate_log()
        &&& self.state.grant_ok()
        &&& self.wire_ok()
    }

    /// [K row 29] A vote request from the network is well formed: a candidate's (uncommitted) vote above term 0, from
    /// another node of the universe, with a well-formed last log id.
    pub(crate) open spec fn vote_req_ok(&self, req: VoteRequest) -> bool {
        let u = self.state.universe();
        &&& !req.vote.committed
        &&& req.vote.leader_id.term > 0
        &&& u.contains(req.vote.leader_id.node_id)
        &&& req.vote.leader_id.node_id != self.config.id
        &&& log_id_wf(u, req.last_log_id)
    }

    /// E1 survives a step that outputs no new message and only extends the ghost log.
    pub(crate) proof fn lemma_wire_ok_frame(pre: Engine, post: Engine)
        requires
            pre.wire_ok(),
            out_frame(pre.output, post.output),
            pre.state.glog().is_prefix_of(post.state.glog()),
            post.state.universe() == pre.state.universe(),
        ensures
            post.wire_ok(),
    {
        let u = pre.state.universe();
        assert forall|i: int| 0 <= i < post.output.commands@.len() implies
            cmd_ok(u, post.state.glog(), #[trigger] post.output.commands@[i]) by {
            let cm = post.output.commands@[i];
            if is_msg_cmd(cm) {
                let j = choose|j: int| #![trigger pre.output.commands@[j]] 0 <= j < pre.output.commands@.len() && pre.output.commands@[j] == cm;
                assert(cmd_ok(u, pre.state.glog(), pre.output.commands@[j]));
                match cm { Command::SendVote { vote_req } => { lemma_recorded_prefix(pre.state.glog(), post.state.glog(), vote_req_view(u, vote_req)); }, _ => {} }
            }
        }
    }

    /// A change of the ghost state alone keeps the code's invariant.
    pub(crate) proof fn lemma_wf_ghost_only(pre: &Engine, post: &Engine)
        requires
            pre.wf(),
            *post == (Engine { state: RaftState { gs: post.state.gs, ..pre.state }, ..*pre }),
        ensures
            post.wf(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf);
    }

    /// [O4-1] The base case (raft-rs `load_config`): a fresh node enters the model. The host calls it
    /// once, right after `Engine::new` on a fresh store (a K row: the fresh state), with the static node
    /// set; it closes one spontaneous segment `Tick, Set(Config), Close(LoadConfig)` on the empty log
    /// (LInit, then LLoadConfig), after which the node is coupled.
    pub(crate) fn ghost_init(&mut self, Ghost(u): Ghost<Set<u64>>)
        requires
            old(self).wf(),
            old(self).state.gs.fresh(),
            u.finite(),
            u.contains(old(self).config.id),
            // [K row] a fresh node: no role, the initial vote, no log, nothing committed or written
            old(self).leader is None,
            old(self).candidate is None,
            old(self).state.vote.data.leader_id.term == 0,
            old(self).state.vote.data.leader_id.node_id == old(self).config.id,
            old(self).state.log_ids.last_spec() is None,
            old(self).state.io_state.apply_progress.accepted is None,
            old(self).state.io_state.log_progress.accepted is None,
            old(self).output.commands@ == Seq::<Command>::empty(),
        ensures
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost id = self.config.id;
        let ghost servers = Set::<int>::range(0, u.len() as int);
        let ghost c = LConstants { servers, init_config: servers, my_id: rank(u, id) };
        self.state.gs.universe = Ghost(u);
        self.state.gs.c = Ghost(c);
        proof {
            lemma_empty_log_refines(c);
            lemma_routed_empty();
            assert(replay(Seq::<Entry>::empty()) == init_state());
            assert(fully_closed(Seq::<Entry>::empty())) by {
                crate::protocol::RaftOR::ghost_log::lemma_fully_closed_props(Seq::<Entry>::empty());
            }
        }
        self.state.open_tick();
        self.state.ghost_set(Ghost(LogField::Config), Ghost(LogValue::VIntSet(c.init_config)));
        proof {
            let l = self.state.glog();
            assert(seg_state(l) == init_state());
            assert(replay(l) == (LState { config: c.init_config, ..init_state() }));
            assert(seg_sends(l) == Seq::<LRaftMessage>::empty());
            assert(LLoadConfig(init_state(), replay(l), c, seg_sends(l)));
            assert(seg_dsts_ok(l, ActionLabel::LoadConfig)) by {
                lemma_no_send_entries(l, last_boundary(l), l.len() as int);
            }
        }
        self.state.close_seg(Ghost(ActionLabel::LoadConfig));
        proof {
            Engine::lemma_wf_ghost_only(old(self), self);
            assert(self.alpha() == replay(self.state.glog()));
        }
    }
}

} // verus!

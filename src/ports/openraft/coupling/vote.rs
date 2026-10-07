//! [O4-2] The vote path's coupling proofs (coupling.md §5 O4-2): the campaign (LFlush, LTimeout).

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{voters_of, conf_entry_at};
use crate::protocol::RaftOR::membership::{timeout_ok, committed_confs_applied, no_conf_entry_in};
use crate::protocol::RaftOR::ghost_log::{replay, fully_closed};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::gstate::{GhostState, timeout_post, request_vote_of, recorded, lemma_recorded_prefix, last_term};
use crate::ports::openraft::engine::{EngineOutput, Command};
use crate::ports::openraft::raft::message::VoteRequest;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::engine::Engine;

verus! {

impl Engine {
    /// The campaign's guards hold on the replayed state of a coupled node that is not leading: a follower or a
    /// candidate, the new ballot above the current one, a voter of the static configuration with no
    /// configuration entry anywhere (the gate).
    pub(crate) proof fn lemma_campaign_guards(&self, t_new: u64)
        requires
            self.inv(),
            self.leader is None,
            t_new as int == self.state.vote.data.leader_id.term as int + 1,
        ensures
            replay(self.state.glog()).role is Follower || replay(self.state.glog()).role is Candidate,
            replay(self.state.glog()).durable_len <= replay(self.state.glog()).log.len(),
            enc(self.state.universe(), t_new, self.config.id) > replay(self.state.glog()).current_term,
            timeout_ok(LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) }, self.state.gc()),
    {
        let u = self.state.universe();
        let s = replay(self.state.glog());
        let s1 = LState { durable_len: s.log.len() as int, ..s };
        let v = self.state.vote.data.leader_id;
        lemma_enc_order(u, v.term, v.node_id, t_new, self.config.id);
        lemma_rank_bounds(u, self.config.id);
        assert(voters_of(s1).contains(self.state.gc().my_id));
        assert(no_conf_entry_in(s1, s1.conf_index, s1.commit_index)) by {
            assert forall|i: int| s1.conf_index < i <= s1.commit_index && i <= s1.log.len() implies !#[trigger] conf_entry_at(s1, i) by {
                assert(self.state.gs.log_g@[i - 1].change is NoChange);
            }
        }
    }

    /// After the campaign's code and its recording, the node is coupled again.
    pub(crate) proof fn lemma_campaign_coupled(&self, post: Engine, t_new: u64, out_mid: EngineOutput, req: VoteRequest)
        requires
            self.inv(),
            self.leader is None,
            t_new as int == self.state.vote.data.leader_id.term as int + 1,
            post.wf(),
            post.config.id == self.config.id,
            post.leader is None,
            post.candidate is Some,
            post.state.vote.data.leader_id.term == t_new,
            post.state.vote.data.leader_id.node_id == self.config.id,
            post.state.log_ids == self.state.log_ids,
            post.state.io_state.apply_progress == self.state.io_state.apply_progress,
            post.state.log_ok(),
            fully_closed(post.state.glog()),
            post.state.gs == (GhostState {
                log: post.state.gs.log,
                voted_g: Ghost(true), voted_for_g: Ghost(self.state.gc().my_id), votes_g: Ghost(Set::<int>::empty().insert(self.state.gc().my_id)),
                reads_g: Ghost(Seq::<LReadReq>::empty()), served_g: Ghost(Set::<int>::empty()), sent_g: Ghost(0int), accepted_g: Ghost(0int),
                durable_g: Ghost(self.state.gs.log_g@.len() as int),
                ..self.state.gs
            }),
            replay(post.state.glog()) == timeout_post(
                LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) },
                self.state.gc(), enc(self.state.universe(), t_new, self.config.id)),
            // E1: the vote request pushed is the one recorded
            out_frame(self.output, out_mid),
            post.output.commands@ == out_mid.commands@.push(Command::SendVote { vote_req: req }),
            req.vote.leader_id == post.state.vote.data.leader_id,
            req.last_log_id == self.state.log_ids.last_spec(),
            self.state.glog().is_prefix_of(post.state.glog()),
            recorded(post.state.glog(), request_vote_of(
                LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) },
                self.state.gc(), enc(self.state.universe(), t_new, self.config.id))),
        ensures
            post.inv(),
    {
        assert(post.alpha() == replay(post.state.glog()));
        let u = self.state.universe();
        let c = self.state.gc();
        let s1 = LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) };
        // the request's view is the recorded one
        assert(self.state.log_ids.wf()) by { reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); }
        if self.state.log_ids.last_spec() is Some { self.state.log_ids.lemma_last_leader(); }
        let n = self.state.gs.log_g@.len();
        if n > 0 {
            assert(self.state.log_ids.holds_index(n as int));
            assert(self.state.gs.log_g@[n - 1].term == enc(u, self.state.log_ids.leader_at(n as int).term, self.state.log_ids.leader_at(n as int).node_id));
        }
        assert(vote_req_view(u, req) == request_vote_of(s1, c, enc(u, t_new, self.config.id)));
        assert forall|i: int| 0 <= i < post.output.commands@.len() implies
            cmd_ok(u, post.state.glog(), #[trigger] post.output.commands@[i]) by {
            let cm = post.output.commands@[i];
            if i < out_mid.commands@.len() {
                assert(cm == out_mid.commands@[i]);
                if is_msg_cmd(cm) {
                    let j = choose|j: int| #![trigger self.output.commands@[j]] 0 <= j < self.output.commands@.len() && self.output.commands@[j] == out_mid.commands@[i];
                    assert(cmd_ok(u, self.state.glog(), self.output.commands@[j]));
                    match cm { Command::SendVote { vote_req } => { lemma_recorded_prefix(self.state.glog(), post.state.glog(), vote_req_view(u, vote_req)); }, _ => {} }
                }
            }
        }
    }
}

} // verus!

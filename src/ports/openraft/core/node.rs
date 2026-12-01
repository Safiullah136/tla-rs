//! [OCH-8] `Node`: the OpenRaft port's node as a host holds it. Port-own (upstream has no such type: its runtime,
//! `RaftCore`, holds the Engine and the queues in the open; `docs/ghost-log/openraft/coupling.md` 2.23).
//!
//! `Node` wraps the carrier (`CoreProtocol`) in a private field. This module is the only one that can name the
//! field, so a host, even one compiled into this crate, as the differential harness is, reaches the node's state
//! (the Engine, its state and output, the responder and read queues) through the functions below and nothing
//! else. The carrier and the Engine keep their `pub` fields for the port's own contracts; what is closed is the
//! way from a host to them.
//!
//! Every function here forwards or is a few lines of its own. Each is one of seven kinds, named in its comment and listed, with its reason, in
//! `scripts/openraft_channel_lint.py`:
//! - `step`: a verified function of the port whose contract keeps the invariant. The contract is the callee's:
//!   this wrapper is outside the verified region and restates none of it, so a host owes the callee's
//!   preconditions as it did when it called the callee directly.
//! - `read`: the host is handed a value or a shared reference of the node's state. Nothing states it as a
//!   projection of the replay yet.
//! - `write`: a trusted pass-through. The host changes the node's state or takes something off one of its queues,
//!   with no contract.
//! - `query` (verified here): a value of the node's state, with a postcondition that states it against the replay
//!   of the ghost log under the invariant.
//! - `release` (verified here): replies leave the node. The function states IOMatch at the exit: what left is
//!   what the log holds, no earlier than its condition allows.
//! - `report` (verified here): the host tells the node something it did (an I/O submitted, a purge done, a lease
//!   ended). The function keeps the invariant, under the precondition it states.
//! - `config`: a configuration constant.

use std::sync::Arc;
use vstd::prelude::*;

use crate::ports::openraft::type_config_impl::C;
use crate::ports::openraft::ChangeMembers;
use crate::ports::openraft::Membership;
use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::config::Config;
use crate::ports::openraft::config::RuntimeConfig;
use crate::ports::openraft::core::ClientResponderQueue;
use crate::ports::openraft::core::PendingReadDeadlineNotifier;
use crate::ports::openraft::core::PendingReadQueue;
use crate::ports::openraft::core::notification::Notification;
use crate::ports::openraft::core::protocol::CoreProtocol;
use crate::ports::openraft::core::raft_msg::AppendEntriesTx;
use crate::ports::openraft::core::raft_msg::ClientReadTx;
use crate::ports::openraft::core::raft_msg::membership_payloads::MembershipPayloads;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::engine::EngineConfig;
use crate::ports::openraft::engine::Respond;
use crate::ports::openraft::errors::Fatal;
use crate::ports::openraft::impls::ProgressResponder;
use crate::ports::openraft::proposer::Leader;
use crate::ports::openraft::proposer::LeaderQuorumSet;
use crate::ports::openraft::raft::AppendEntriesRequest;
use crate::ports::openraft::raft::ClientWriteResult;
use crate::ports::openraft::raft::Precondition;
use crate::ports::openraft::raft::SnapshotResponse;
use crate::ports::openraft::raft::VoteRequest;
use crate::ports::openraft::raft::VoteResponse;
use crate::ports::openraft::raft::linearizable_read::LinearizerOption;
use crate::ports::openraft::raft::responder::core_responder::CoreResponder;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::raft_state::io_state::IOState;
use crate::ports::openraft::shims::metrics::RuntimeStats;
use crate::ports::openraft::type_config::alias::BatchOf;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::OneshotSenderOf;
use crate::ports::openraft::type_config::alias::PayloadOf;
use crate::ports::openraft::type_config::alias::SmSnapshotOf;
use crate::ports::openraft::type_config::alias::VoteOf;

type NodeIdOf = <C as RaftTypeConfig>::NodeId;
type NodeOf = <C as RaftTypeConfig>::Node;

verus! {

/// [OCH-8] The node a host holds: a carrier it cannot look into.
pub(crate) struct Node {
    inner: CoreProtocol,
}

} // verus!

impl Node {
    // ---------------------------------------------------------------
    // Construction
    // ---------------------------------------------------------------

    /// [config] A node from a state the host read from its storage (a fresh one, or a restart's: the restart's
    /// contract is on the state, K rows 41, 42, 54) and its configuration. The Engine and the queues are built here.
    pub(crate) fn new(id: NodeIdOf, config: Arc<Config>, state: RaftState, election_timeout_ms: u64) -> Node {
        let mut ec = EngineConfig::new(id, &config);
        ec.timer_config.election_timeout = std::time::Duration::from_millis(election_timeout_ms);
        let engine = Engine::new(state, ec);
        Node {
            inner: CoreProtocol {
                id,
                runtime_config: Arc::new(RuntimeConfig::new(&config)),
                engine,
                client_responders: ClientResponderQueue::new(),
                pending_reads: PendingReadQueue::default(),
                pending_read_deadline_notifier: PendingReadDeadlineNotifier::new(),
                runtime_stats: RuntimeStats::default(),
                metrics_recorder: None,
                heartbeat_handle: crate::ports::openraft::core::heartbeat::HeartbeatWorkersHandle::new_host(),
                config,
            },
        }
    }

    // ---------------------------------------------------------------
    // Steps: verified functions of the port (their contracts are the callees')
    // ---------------------------------------------------------------

    /// [step] `CoreProtocol::handle_append_entries_request`.
    pub(crate) fn handle_append_entries_request(&mut self, req: AppendEntriesRequest, tx: AppendEntriesTx) {
        self.inner.handle_append_entries_request(req, tx, vstd::prelude::Ghost::assume_new())
    }

    /// [step] `CoreProtocol::handle_notification`.
    pub(crate) fn handle_notification(&mut self, notify: Notification) -> Result<(), Fatal> {
        self.inner.handle_notification(notify)
    }

    /// [step] `CoreProtocol::write_entries`.
    pub(crate) fn write_entries(&mut self, payloads: BatchOf<PayloadOf>, responders: BatchOf<Option<CoreResponder>>) -> bool {
        self.inner.write_entries(payloads, responders).is_some()
    }

    /// [step] `CoreProtocol::send_heartbeat`.
    pub(crate) fn send_heartbeat(&mut self, emitter: &str) -> bool {
        self.inner.send_heartbeat(emitter)
    }

    /// [step] `CoreProtocol::handle_get_linearizer`.
    pub(crate) fn handle_get_linearizer(&mut self, linearizer_option: LinearizerOption, tx: ClientReadTx) {
        self.inner.handle_get_linearizer(linearizer_option, tx)
    }

    /// [step] `CoreProtocol::change_membership`.
    pub(crate) fn change_membership(&mut self, changes: ChangeMembers<NodeIdOf, NodeOf>, retain: bool, preconditions: BatchOf<Precondition>,
                                    payloads: MembershipPayloads, tx: ProgressResponder<ClientWriteResult>) {
        self.inner.change_membership(changes, retain, preconditions, payloads, tx)
    }

    /// [step] `CoreProtocol::append_membership`.
    pub(crate) fn append_membership(&mut self, payload: PayloadOf, preconditions: BatchOf<Precondition>, tx: ProgressResponder<ClientWriteResult>) {
        self.inner.append_membership(payload, preconditions, tx)
    }

    /// [step] `CoreProtocol::fail_pending_reads`.
    pub(crate) fn fail_pending_reads(&mut self) {
        self.inner.fail_pending_reads()
    }

    /// [step] `Engine::handle_install_full_snapshot`.
    pub(crate) fn handle_install_full_snapshot(&mut self, vote: VoteOf, snapshot: SmSnapshotOf, tx: OneshotSenderOf<SnapshotResponse>) {
        self.inner.engine.handle_install_full_snapshot(vote, snapshot, tx)
    }

    /// [step] `Engine::initialize`; `true` when the node was initialized.
    pub(crate) fn initialize(&mut self, membership: Membership<NodeIdOf, NodeOf>) -> bool {
        self.inner.engine.initialize(membership).is_ok()
    }

    /// [step] `Engine::startup`.
    pub(crate) fn startup(&mut self) {
        self.inner.engine.startup()
    }

    /// [step] `Engine::elect`.
    pub(crate) fn elect(&mut self) {
        self.inner.engine.elect()
    }

    /// [step] `Engine::pre_elect`.
    pub(crate) fn pre_elect(&mut self) {
        self.inner.engine.pre_elect()
    }

    /// [step] `Engine::elect_by_leadership_transfer`.
    pub(crate) fn elect_by_leadership_transfer(&mut self) {
        self.inner.engine.elect_by_leadership_transfer()
    }

    /// [step] `Engine::trigger_transfer_leader`.
    pub(crate) fn trigger_transfer_leader(&mut self, to: NodeIdOf) {
        self.inner.engine.trigger_transfer_leader(to)
    }

    /// [step] `SnapshotHandler::trigger_snapshot` on the node's state and output (upstream's `RaftCore` calls the
    /// handler itself).
    pub(crate) fn trigger_snapshot(&mut self) -> bool {
        crate::ports::openraft::engine::handler::snapshot_handler::SnapshotHandler::trigger_snapshot(&mut self.inner.engine.state, &mut self.inner.engine.output)
    }

    // ---------------------------------------------------------------
    // The command queue: what the Engine handed its runtime
    // ---------------------------------------------------------------

    /// [step] `EngineOutput::sched_commands`: the queue's own reordering before a pop.
    pub(crate) fn sched_commands(&mut self, config: &Config) {
        self.inner.engine.output.sched_commands(config)
    }

    /// [step] `EngineOutput::pop_command`: the next command for the runtime. What it carries was recorded when it
    /// was queued (`gsent`, `gstore`).
    pub(crate) fn pop_command(&mut self) -> Option<Command> {
        self.inner.engine.output.pop_command()
    }

    /// [step] `EngineOutput::postpone_command`: a command whose condition is not met goes back.
    pub(crate) fn postpone_command(&mut self, cmd: Command) -> Result<(), &'static str> {
        self.inner.engine.output.postpone_command(cmd)
    }

    /// [step] `Engine::next_progress_driven_command`: the apply command, as a query (coupling.md 2.18).
    pub(crate) fn next_progress_driven_command(&self) -> Option<Command> {
        self.inner.engine.next_progress_driven_command()
    }

    // ---------------------------------------------------------------
    // Reads: the node's state, handed to the host with no projection stated
    // ---------------------------------------------------------------

    /// [config] The node's id.
    pub(crate) fn id(&self) -> NodeIdOf {
        self.inner.id
    }

    /// [read] The leader state, if the node leads: its vote and its progress (heartbeats, metrics).
    pub(crate) fn leader_ref(&self) -> Option<&Leader<LeaderQuorumSet>> {
        self.inner.engine.leader_ref()
    }

    /// [read] The membership state (the effective and the committed configuration): the host's session id, the
    /// voters it sends to, a node's address.
    pub(crate) fn membership_ref(&self) -> &crate::ports::openraft::type_config::alias::MembershipStateOf {
        &self.inner.engine.state.membership_state
    }

    /// [read] The server state the node computed for itself (the host's metrics line).
    pub(crate) fn server_state(&self) -> crate::ports::openraft::ServerState {
        self.inner.engine.state.server_state
    }

    /// [read] The I/O progress: which queued commands and pending replies are due.
    pub(crate) fn io_state(&self) -> &IOState {
        self.inner.engine.state.io_state()
    }

    /// [read] The read queue's earliest deadline.
    pub(crate) fn earliest_read_deadline(&self) -> Option<InstantOf> {
        self.inner.pending_reads.earliest_deadline()
    }

    // ---------------------------------------------------------------
    // Configuration
    // ---------------------------------------------------------------

    /// [config] The node's configuration.
    pub(crate) fn config(&self) -> Arc<Config> {
        self.inner.config.clone()
    }

    // ---------------------------------------------------------------
    // Writes: trusted pass-throughs (no contract)
    // ---------------------------------------------------------------

    /// [write] The client responders up to the applied index leave the node, for the host to answer (the replies to
    /// clients cross outside the port, coupling.md 2.19).
    pub(crate) fn take_responders_upto(&mut self, index: u64) -> Vec<(u64, CoreResponder)> {
        self.inner.client_responders.drain_upto(index)
    }

    /// [write] As `take_responders_upto`, for the responders from an index on (a truncation fails them).
    pub(crate) fn take_responders_from(&mut self, index: u64) -> Vec<(u64, CoreResponder)> {
        self.inner.client_responders.drain_from(index).collect()
    }

}

verus! {

impl Node {
    /// The wrapped carrier, for specifications (no executable access).
    pub closed spec fn view(&self) -> CoreProtocol {
        self.inner
    }

    // ---------------------------------------------------------------
    // Queries: the node's state against the replay of its ghost log
    // ---------------------------------------------------------------

    /// [query] The node's vote. Under the invariant its leader id, encoded, is the replay's current term.
    pub(crate) fn vote_ref(&self) -> (r: &VoteOf)
        ensures
            *r == self@.engine.state.vote.data,
            self@.engine.inv() ==> crate::ports::openraft::coupling::rank::enc(self@.engine.state.universe(), r.leader_id.term, r.leader_id.node_id)
                == crate::protocol::RaftOR::ghost_log::replay(self@.engine.state.glog()).current_term,
    {
        self.inner.engine.state.vote_ref()
    }

    /// [query] Whether the node leads. Under the invariant: whether the replay's role is the leader's.
    pub(crate) fn is_leader(&self) -> (r: bool)
        ensures
            r == (self@.engine.leader is Some),
            self@.engine.inv() ==> r == (crate::protocol::RaftOR::ghost_log::replay(self@.engine.state.glog()).role is Leader),
    {
        self.inner.engine.leader.is_some()
    }

    /// [query] Whether the node is a candidate. Under the invariant, for a node that does not lead: whether the
    /// replay's role is the candidate's.
    pub(crate) fn is_candidate(&self) -> (r: bool)
        ensures
            r == (self@.engine.candidate is Some),
            (self@.engine.inv() && self@.engine.leader is None) ==> r == (crate::protocol::RaftOR::ghost_log::replay(self@.engine.state.glog()).role is Candidate),
    {
        self.inner.engine.candidate.is_some()
    }

    /// [query] The last log id. Under the invariant its index is the length of the replay's log (0 for none).
    pub(crate) fn last_log_id(&self) -> (r: Option<&LogIdOf>)
        ensures
            match r { Some(x) => self@.engine.state.log_ids.last_spec() == Some(*x), None => self@.engine.state.log_ids.last_spec() is None },
            self@.engine.inv() ==> crate::protocol::RaftOR::ghost_log::replay(self@.engine.state.glog()).log.len()
                == (match r { Some(x) => x.index as int, None => 0int }),
    {
        proof {
            if self.inner.engine.inv() {
                reveal(Engine::wf);
                reveal(RaftState::wf);
                assert(self.inner.engine.state.log_ids_agree(self.inner.engine.state.gview()));
            }
        }
        self.inner.engine.state.last_log_id()
    }

    /// [query] [OCH-14] The log id the node holds at an index (the purged id at the purged index). Under the
    /// invariant, with room in the log (`has_room`, every step's premise), at an index the log holds, its leader
    /// id, encoded, is the term of the replay's log there.
    pub(crate) fn log_id_at(&self, index: u64) -> (r: Option<LogIdOf>)
        ensures
            (self@.engine.inv() && self@.engine.state.has_room()) ==> r == self@.engine.state.log_ids.at_view(index as int),
            (self@.engine.inv() && self@.engine.state.has_room() && index >= 1 && self@.engine.state.log_ids.holds_index(index as int)) ==> (r matches Some(x)
                && index <= crate::protocol::RaftOR::ghost_log::replay(self@.engine.state.glog()).log.len()
                && crate::protocol::RaftOR::ghost_log::replay(self@.engine.state.glog()).log[index - 1].term == crate::ports::openraft::coupling::rank::enc(self@.engine.state.universe(), x.leader_id.term, x.leader_id.node_id)),
    {
        proof {
            crate::ports::openraft::coupling::quorum::lemma_clone_clid();
            if self.inner.engine.inv() {
                reveal(Engine::wf);
                reveal(RaftState::wf);
                reveal(crate::ports::openraft::engine::LogIdList::wf);
                let st = self.inner.engine.state;
                assert(st.log_ids_agree(st.gview()));
                if index >= 1 { crate::ports::openraft::coupling::view::lemma_at_view_holds(st.log_ids, index as int); }
                crate::ports::openraft::coupling::view::lemma_at_view_beyond(st.log_ids);
                crate::ports::openraft::coupling::view::lemma_at_view_last(st.log_ids);
                if st.has_room() {
                    assert(st.reader_ok());
                    if index >= 1 && st.log_ids.holds_index(index as int) {
                        assert(index as int <= st.log_ids.last_index_view());
                        assert(st.gview().log[index - 1].term == crate::ports::openraft::coupling::rank::enc(st.universe(), st.log_ids.leader_at(index as int).term, st.log_ids.leader_at(index as int).node_id));
                    }
                }
            }
        }
        self.inner.engine.state.get_log_id(index)
    }

    /// [query] [OCH-14] The local commit (the accepted apply point). Under the invariant its index is the replay's
    /// commit index (0 for none).
    pub(crate) fn committed(&self) -> (r: Option<&LogIdOf>)
        ensures
            match r { Some(x) => self@.engine.state.io_state.apply_progress.accepted == Some(*x), None => self@.engine.state.io_state.apply_progress.accepted is None },
            self@.engine.inv() ==> crate::protocol::RaftOR::ghost_log::replay(self@.engine.state.glog()).commit_index == (match r { Some(x) => x.index as int, None => 0int }),
    {
        proof {
            if self.inner.engine.inv() {
                reveal(Engine::wf);
                assert(crate::protocol::RaftOR::ghost_log::replay(self.inner.engine.state.glog()) == self.inner.engine.alpha());
            }
        }
        LogStateReader::committed(&self.inner.engine.state)
    }

    /// [query] [OCH-14] The cluster commit a leader told this node of (or this leader computed). Under the invariant,
    /// for a node that leads and a cluster commit of its own vote: it is not above the local commit.
    pub(crate) fn cluster_committed(&self) -> (r: Option<&LogIdOf>)
        ensures
            match r { Some(x) => self@.engine.state.cc_lid() == Some(*x), None => self@.engine.state.cc_lid() is None },
            (self@.engine.inv() && self@.engine.leader is Some) ==> match self@.engine.state.io_state.cluster_committed.value {
                Some(cc) => cc.committed_vote.leader_id == self@.engine.state.vote.data.leader_id
                    ==> !crate::ports::openraft::coupling::quorum::p_gt(cc.log_id, self@.engine.state.io_state.apply_progress.accepted),
                None => true,
            },
    {
        self.inner.engine.state.cluster_committed()
    }

    // ---------------------------------------------------------------
    // The vote request: the Engine's step and the queueing of its reply, as one verified step
    // ---------------------------------------------------------------

    /// [step] A vote request, and its reply queued under the condition "the vote is flushed" (upstream's
    /// `RaftCore::handle_vote_request`: the Engine's step, then the reply's command). Verified here: the Engine's
    /// invariant holds after the queueing, which asks that the queued reply be bound (its message in the raw
    /// history, or owed by a ticket on the vote's io): what the Engine's step ensures of the reply it returns.
    pub(crate) fn vote_request(&mut self, req: VoteRequest, tx: OneshotSenderOf<VoteResponse>)
        requires
            old(self)@.engine.inv(), old(self)@.engine.state.has_room(), old(self)@.engine.vote_req_ok(req),
        ensures
            self@.engine.inv(), self@.engine.state.has_room(),
            self@.engine.last_resp_bound(),
    {
        let resp = self.inner.engine.handle_vote_req(req);
        let ghost e1 = self.inner.engine;
        let condition = Some(crate::ports::openraft::engine::Condition::IOFlushed {
            io_id: IOId::new(self.inner.engine.state.vote_ref()),
        });
        self.inner.engine.output.push_returned_reply(Command::Respond {
            when: condition,
            resp: Respond::new(resp, tx),
        });
        proof {
            assert(self.inner.engine.last_resp_bound());
            Engine::lemma_inv_out_resp(e1, self.inner.engine);
        }
    }

    /// [step] A pre-vote request, and its reply queued with no condition (upstream's
    /// `RaftCore::handle_pre_vote_request`). Verified as `vote_request`.
    pub(crate) fn pre_vote_request(&mut self, req: VoteRequest, tx: OneshotSenderOf<VoteResponse>)
        requires
            old(self)@.engine.inv(), old(self)@.engine.state.has_room(),
        ensures
            self@.engine.inv(), self@.engine.state.has_room(),
            self@.engine.last_resp_bound(),
    {
        let resp = self.inner.engine.handle_pre_vote_req(req);
        let ghost e1 = self.inner.engine;
        self.inner.engine.output.push_returned_reply(Command::Respond {
            when: None,
            resp: Respond::new(resp, tx),
        });
        proof {
            assert(self.inner.engine.last_resp_bound());
            Engine::lemma_inv_out_resp(e1, self.inner.engine);
        }
    }

    // ---------------------------------------------------------------
    // Releases: replies leave the node (IOMatch at the exit)
    // ---------------------------------------------------------------

    /// [release] The deferred replies whose I/O condition is met leave the node, phase by phase as upstream's drain
    /// yields them (the log-io queue, the log-flush queue, the apply queue, the snapshot queue), for the host to send.
    /// Of the log-io queue, the one the invariant binds (the replies to AppendEntries and vote requests): a front
    /// part left, each reply with its io at or below the flushed cursor, and each reply's message is in the raw
    /// history of the ghost log (`Engine::taken_ok`; [OCH-12] with no condition on the state: quietness is the
    /// invariant's). The invariant is kept. Nothing is said of what leaves the other three queues.
    pub(crate) fn take_satisfied_responds(&mut self) -> (r: (Vec<Respond>, Vec<Respond>, Vec<Respond>, Vec<Respond>))
        requires old(self)@.engine.inv(),
        ensures
            self@.engine.inv(),
            self@.engine.state == old(self)@.engine.state,
            self@.engine.output.commands == old(self)@.engine.output.commands,
            self@.engine.output.gsent == old(self)@.engine.output.gsent,
            self@.engine.output.gstore == old(self)@.engine.output.gstore,
            old(self)@.engine.taken_ok(r.0@.len() as int),
            self@.engine.output.pending_responds.on_log_io@ == old(self)@.engine.output.pending_responds.on_log_io@.skip(r.0@.len() as int),
            forall|j: int| #![trigger r.0@[j]] 0 <= j < r.0@.len() ==> r.0@[j] == old(self)@.engine.output.pending_responds.on_log_io@[j].respond,
    {
        let ghost e0 = self.inner.engine;
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        let a = match self.inner.engine.state.io_state.log_progress.flushed() {
            Some(flushed) => crate::ports::openraft::engine::pending_responds::take_satisfied(&mut self.inner.engine.output.pending_responds.on_log_io, flushed),
            None => Vec::new(),
        };
        proof {   // the log-io queue is the old one without its first `a.len()` replies (none taken: the queue as it was)
            assert(self.inner.engine.output.pending_responds.on_log_io@ =~= e0.output.pending_responds.on_log_io@.skip(a@.len() as int));
        }
        let ghost q1 = self.inner.engine.output.pending_responds.on_log_io;
        let b = match self.inner.engine.state.io_state.log_progress.flushed() {
            Some(flushed) => match flushed.last_log_id() {
                Some(log_id) => crate::ports::openraft::engine::pending_responds::take_satisfied(&mut self.inner.engine.output.pending_responds.on_log_flush, log_id),
                None => Vec::new(),
            },
            None => Vec::new(),
        };
        let c = match self.inner.engine.state.io_state.apply_progress.flushed() {
            Some(applied) => crate::ports::openraft::engine::pending_responds::take_satisfied(&mut self.inner.engine.output.pending_responds.on_apply, applied),
            None => Vec::new(),
        };
        let d = match self.inner.engine.state.io_state.snapshot.flushed() {
            Some(snapshot) => crate::ports::openraft::engine::pending_responds::take_satisfied(&mut self.inner.engine.output.pending_responds.on_snapshot, snapshot),
            None => Vec::new(),
        };
        proof {
            let k = a@.len() as int;
            assert(self.inner.engine.output.pending_responds.on_log_io == q1);
            Engine::lemma_inv_pend_taken(e0, self.inner.engine, k);
            if k > 0 { e0.lemma_taken_ok(k); }
        }
        (a, b, c, d)
    }

    // ---------------------------------------------------------------
    // Reports: what the host tells the node it did (the invariant is kept)
    // ---------------------------------------------------------------

    /// [report] The host submitted the log I/O a storage command stands for: the log progress cursor moves to it.
    /// The host's part: it submits in order (the cursor does not go back).
    pub(crate) fn submit_log_io(&mut self, io_id: IOId)
        requires
            old(self)@.engine.inv(),
            crate::ports::openraft::shims::verus_glue::cursor_le::<IOId>(old(self)@.engine.state.io_state.log_progress.submitted, io_id),
        ensures
            self@.engine.inv(),
            self@.engine.state.glog() == old(self)@.engine.state.glog(),
            self@.engine.output == old(self)@.engine.output,
            self@.engine.state.io_state.log_progress.submitted == Some(io_id),
    {
        let ghost pre = self.inner.engine;
        self.inner.engine.state.io_state.log_progress.submit(io_id);
        proof { Engine::lemma_inv_io_flush(pre, self.inner.engine); }
    }

    /// [report] As `submit_log_io`, for the apply cursor.
    pub(crate) fn submit_apply(&mut self, log_id: LogIdOf)
        requires
            old(self)@.engine.inv(),
            crate::ports::openraft::shims::verus_glue::cursor_le::<LogIdOf>(old(self)@.engine.state.io_state.apply_progress.submitted, log_id),
        ensures
            self@.engine.inv(),
            self@.engine.state.glog() == old(self)@.engine.state.glog(),
            self@.engine.output == old(self)@.engine.output,
            self@.engine.state.io_state.apply_progress.submitted == Some(log_id),
    {
        let ghost pre = self.inner.engine;
        self.inner.engine.state.io_state.apply_progress.submit(log_id);
        proof { Engine::lemma_inv_io_flush(pre, self.inner.engine); }
    }

    /// [report] As `submit_log_io`, for the snapshot cursor.
    pub(crate) fn submit_snapshot(&mut self, log_id: LogIdOf)
        requires
            old(self)@.engine.inv(),
            crate::ports::openraft::shims::verus_glue::cursor_le::<LogIdOf>(old(self)@.engine.state.io_state.snapshot.submitted, log_id),
        ensures
            self@.engine.inv(),
            self@.engine.state.glog() == old(self)@.engine.state.glog(),
            self@.engine.output == old(self)@.engine.output,
            self@.engine.state.io_state.snapshot.submitted == Some(log_id),
    {
        let ghost pre = self.inner.engine;
        self.inner.engine.state.io_state.snapshot.submit(log_id);
        proof { Engine::lemma_inv_io_flush(pre, self.inner.engine); }
    }

    /// [report] The host purged its log up to `upto`: the purged id is recorded. The invariant does not read it.
    pub(crate) fn update_purged(&mut self, upto: LogIdOf)
        requires old(self)@.engine.inv(),
        ensures
            self@.engine.inv(),
            self@.engine.state.glog() == old(self)@.engine.state.glog(),
            self@.engine.output == old(self)@.engine.output,
            self@.engine.state.io_state.purged == Some(upto),
    {
        let ghost pre = self.inner.engine;
        self.inner.engine.state.io_state.update_purged(Some(upto));
        proof { Engine::lemma_inv_io_flush(pre, self.inner.engine); }
    }

    /// [report] The host ends the vote's lease (a leadership transfer asked for by the leader). The vote itself
    /// stays; the invariant does not read the lease.
    pub(crate) fn disable_vote_lease(&mut self)
        requires old(self)@.engine.inv(),
        ensures
            self@.engine.inv(),
            self@.engine.state.glog() == old(self)@.engine.state.glog(),
            self@.engine.output == old(self)@.engine.output,
            self@.engine.state.vote.data == old(self)@.engine.state.vote.data,
    {
        let ghost pre = self.inner.engine;
        self.inner.engine.state.vote.disable_lease();
        proof { Engine::lemma_inv_vote_lease(pre, self.inner.engine); }
    }
}

} // verus!

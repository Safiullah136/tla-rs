//! Port of openraft `openraft/src/engine/engine_output.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::collections::VecDeque;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::config::Config;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::Condition;
use crate::ports::openraft::engine::command_scheduler::CommandScheduler;
use crate::ports::openraft::engine::pending_responds::PendingResponds;
use crate::ports::openraft::engine::respond_command::PendingRespond;
use crate::ports::openraft::storage::RaftStateMachine;
use vstd::prelude::*;

verus! {

/// The entry of output from Engine to the runtime.
#[derive(Debug)]
pub struct EngineOutput
{
    /// Command queue that needs to be executed by `RaftRuntime`.
    pub commands: VecDeque<Command>,

    /// Pending responds waiting for IO conditions to be met before sending.
    pub pending_responds: PendingResponds,

    /// [port, A24] The send record (`protocol/ghost_log_io.rs`): every spec component the Engine has handed its
    /// runtime, with its destination and the physical message it belongs to (`coupling/wire.rs`). Ghost; extended only by this structure's wrappers
    /// (`scripts/io_boundary_lint.py`). The host's draining of `commands` leaves it.
    pub gsent: Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::openraft::coupling::wire::TIo>>,

    /// [port, A24] The receive record: every message the Engine (or its carrier) has been handed, as the spec
    /// components it reads it as, with their senders and the physical message (`coupling/recv.rs`, `wire.rs`). Ghost; extended only where a message is
    /// handed in (`scripts/io_boundary_lint.py`). Kept here, beside the send record, so that every frame of the
    /// output keeps it.
    pub grecvd: Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::openraft::coupling::wire::TIo>>,

    /// [port, OCH-1, A26's kinds] The storage record: every command for the log store or the state machine the Engine has
    /// handed its runtime (`coupling/view.rs` `store_cmd`), as queued, in order. Ghost; extended by `push_command` only
    /// (`scripts/io_boundary_lint.py`). The host's draining of `commands` leaves it.
    pub gstore: Tracked<crate::protocol::ghost_log_io::IoRec<Command>>,

    /// [port, OCH-6, A26's kinds] The request record: every payload a client's write handed the node
    /// (`CoreProtocol::write_entries`), in order. Ghost; extended by `take_requests` only
    /// (`scripts/io_boundary_lint.py`).
    pub greq: Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::openraft::type_config::alias::PayloadOf>>,
}

impl Default for EngineOutput
{
    fn default() -> Self {
        Self {
            commands: VecDeque::new(),
            pending_responds: PendingResponds::default(),
            gsent: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [port, A24]
            grecvd: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [port, A24]
            gstore: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [port, OCH-1]
            greq: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [port, OCH-6]
        }
    }
}

impl EngineOutput
{
    pub(crate) fn new(command_buffer_size: usize) -> Self {
        let pending_capacity = 1024;
        Self {
            commands: VecDeque::with_capacity(command_buffer_size),
            pending_responds: PendingResponds::new(pending_capacity),
            gsent: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [port, A24]
            grecvd: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [port, A24]
            gstore: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [port, OCH-1]
            greq: Tracked(crate::protocol::ghost_log_io::IoRec::new()), // [port, OCH-6]
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.commands.len()
    }

    /// Push a command to the queue.
    pub(crate) fn push_command(&mut self, cmd: Command)
        requires !crate::ports::openraft::coupling::view::net_cmd(cmd),   // [O14] a command that carries a message goes through `hand_out`
            !crate::ports::openraft::coupling::view::store_cmd(cmd),   // [OCH-2] a storage command goes through `hand_store`
        ensures self.commands@ == old(self).commands@.push(cmd), self.pending_responds == old(self).pending_responds,
            self.gstore == old(self).gstore, // [OCH-1] nothing for the storage
            self.greq == old(self).greq, // [OCH-6] nor a request
            crate::protocol::ghost_log_io::sent_same(old(self).gsent@@, self.gsent@@), self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24] nothing handed out
    {
        crate::ports::openraft::shims::tracing::debug!("push command: {:?}", cmd);
        self.commands.push_back(cmd)
    }

    /// [port-own, OCH-11] The queueing of a reply the Engine returned (the reply to a vote or pre-vote request: upstream's
    /// `RaftCore` builds the command and queues it). Its message was recorded, and joined the send record, when the
    /// request's step returned it; nothing joins a record here. The same body as `push_command`, which refuses a reply.
    pub(crate) fn push_returned_reply(&mut self, cmd: Command)
        requires cmd is Respond,
        ensures self.commands@ == old(self).commands@.push(cmd), self.pending_responds == old(self).pending_responds,
            self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, self.gstore == old(self).gstore, self.greq == old(self).greq,
    {
        crate::ports::openraft::shims::tracing::debug!("push command: {:?}", cmd);
        self.commands.push_back(cmd)
    }

    /// [port, OCH-6] The request interface: the payloads of a client's write cross here and join the request record.
    /// Nothing else of the output moves.
    pub(crate) fn take_requests(&mut self, Ghost(ps): Ghost<Seq<crate::ports::openraft::type_config::alias::PayloadOf>>)
        ensures crate::protocol::ghost_log_io::crossed(old(self).greq@@, self.greq@@, ps),
            *self == (EngineOutput { greq: self.greq, ..*old(self) }),
    {
        proof { self.greq.borrow_mut().cross(ps); } // [OCH-6]
    }

    /// [port, OCH-2] The storage interface: `push_command` for a command that goes to the log store or the state
    /// machine. The command must say what the node's state says (`store_cert`), and it joins the storage record
    /// (`gstore`): so no storage command enters the queue unrecorded, or at odds with the state it was computed from.
    pub(crate) fn hand_store(&mut self, state: &crate::ports::openraft::raft_state::RaftState, cmd: Command, Ghost(pre): Ghost<crate::ports::openraft::raft_state::RaftState>)
        requires crate::ports::openraft::coupling::view::store_cmd(cmd), crate::ports::openraft::coupling::view::store_cert(*state, cmd),
            cmd matches Command::TruncateLog { after } ==> crate::ports::openraft::coupling::view::trunc_cert(pre, *state, after),   // [OCH-3] `pre`: the state before the cut
        ensures self.commands@ == old(self).commands@.push(cmd), self.pending_responds == old(self).pending_responds,
            crate::protocol::ghost_log_io::crossed(old(self).gstore@@, self.gstore@@, seq![cmd]), // [OCH-1] the command joins the storage record
            crate::protocol::ghost_log_exec::grows(old(self).gstore@@, self.gstore@@), // [OCH-5] the form the output frame carries
            self.greq == old(self).greq, // [OCH-6]
            crate::protocol::ghost_log_io::sent_same(old(self).gsent@@, self.gsent@@), self.gsent == old(self).gsent, self.grecvd == old(self).grecvd,
    {
        crate::ports::openraft::shims::tracing::debug!("push command: {:?}", cmd);
        let ghost g0 = self.gstore@@;
        proof { self.gstore.borrow_mut().cross(seq![cmd]); } // [OCH-1]
        proof { crate::protocol::ghost_log_exec::lemma_grows_concat(g0, seq![cmd]); } // [OCH-5]
        self.commands.push_back(cmd)
    }

    /// [port, O14] The send interface: `push_command` for a command that carries a network message. The message
    /// (`m`, ghost) must be certified at the node's state: it is recorded in the view, in a group that was shown to
    /// be its action when it was opened. So no message enters the queue before its step's segment is certified.
    /// [A24] It is also the send wrapper for the queue: the command's message joins the send record, once for each
    /// destination `ds` the runtime will send it to (one for a reply; the nodes a vote request is broadcast to; none
    /// for a Pre-Vote request, which is not a message of the specification).
    pub(crate) fn hand_out(&mut self, state: &crate::ports::openraft::raft_state::RaftState, cmd: Command, Ghost(m): Ghost<crate::protocol::RaftOR::types::LRaftMessage>, Ghost(ds): Ghost<Seq<int>>)
        requires crate::ports::openraft::coupling::view::msg_cert(*state, cmd, m),
            // [A24] the destinations are the command's: every rank for a vote request, one for a reply (the log holds
            // its send to it, `sent_step`), none for a Pre-Vote request
            match cmd {
                Command::SendVote { .. } => ds == crate::ports::openraft::coupling::view::all_ranks(state.universe()),
                Command::Respond { .. } => ds.len() == 1,
                _ => ds.len() == 0,
            },
        ensures self.commands@ == old(self).commands@.push(cmd), self.pending_responds == old(self).pending_responds,
            crate::protocol::ghost_log_io::sent_gains(old(self).gsent@@, self.gsent@@, crate::ports::openraft::coupling::wire::tg(crate::ports::openraft::coupling::view::to_each(ds, m), crate::ports::openraft::coupling::wire::cmd_pmsg(cmd))), // [A24] the wrapper's contract
            crate::ports::openraft::coupling::wire::closed(state.universe(), state.gc().my_id, crate::ports::openraft::coupling::wire::tg(crate::ports::openraft::coupling::view::to_each(ds, m), crate::ports::openraft::coupling::wire::cmd_pmsg(cmd))),   // [A24, phase 2] every payload reading of the message, to each destination
            self.grecvd == old(self).grecvd, self.gstore == old(self).gstore, self.greq == old(self).greq,
    {
        crate::ports::openraft::shims::tracing::debug!("push command: {:?}", cmd);
        proof { self.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(crate::ports::openraft::coupling::view::to_each(ds, m), crate::ports::openraft::coupling::wire::cmd_pmsg(cmd))); crate::ports::openraft::coupling::wire::lemma_cmd_closed(*state, cmd, m, ds); } // [A24]
        self.commands.push_back(cmd)
    }

    pub(crate) fn prepend_command(&mut self, cmd: Command)
        requires !crate::ports::openraft::coupling::view::net_cmd(cmd),   // [O14]
            !crate::ports::openraft::coupling::view::store_cmd(cmd),   // [OCH-1] a storage command goes through `push_command`
        ensures self.commands@ == seq![cmd] + old(self).commands@, self.pending_responds == old(self).pending_responds, self.gstore == old(self).gstore, self.greq == old(self).greq,
            crate::protocol::ghost_log_io::sent_same(old(self).gsent@@, self.gsent@@), self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24] nothing handed out
    {
        crate::ports::openraft::shims::tracing::debug!("push front command: {:?}", cmd);
        self.commands.push_front(cmd)
    }

    /// Put the command to the head of the queue or to a separate pending queue.
    ///
    /// This will be used when the command is not ready to be executed.
    ///
    /// Returns Ok if the cmd is put to a pending queue, means it is not put back, and other
    /// commands in the main queue can still be processed.
    pub(crate) fn postpone_command(&mut self, cmd: Command) -> Result<(), &'static str>
        requires match cmd { Command::Respond { when, .. } => when is Some, _ => true },   // [B row] a Respond command is postponed only with a condition
        // [O10-13] the move the reply binding follows: a reply on a log io joins `on_log_io` with that io, the queue
        // is untouched; any other command goes back to the front
        ensures crate::protocol::ghost_log_io::sent_same(old(self).gsent@@, self.gsent@@), self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24] nothing handed out
            self.gstore == old(self).gstore, // [OCH-1] a command put back was recorded when it was queued
            self.greq == old(self).greq, // [OCH-6]
            match cmd {
            Command::Respond { when: Some(Condition::IOFlushed { io_id }), resp } =>
                self.pending_responds.on_log_io@ == old(self).pending_responds.on_log_io@.push(PendingRespond { wait_for: io_id, respond: resp }) && self.commands@ == old(self).commands@,
            Command::Respond { .. } => self.pending_responds.on_log_io@ == old(self).pending_responds.on_log_io@ && self.commands@ == old(self).commands@,
            _ => self.pending_responds == old(self).pending_responds && self.commands@ == seq![cmd] + old(self).commands@,
        },
    {
        crate::ports::openraft::shims::tracing::debug!("postpone command: {:?}", cmd);

        // For Respond command, put them to separate queue in order not to block other commands.
        // For other commands, put them back to the front of the command queue.
        match cmd {
            Command::Respond { when, resp } => {
                let pending_responds = &mut self.pending_responds;
                match when {
                    None => {
                        crate::ports::openraft::shims::verus_glue::unreachable!("Respond command to postpone must have a condition");
                    }
                    Some(Condition::IOFlushed { io_id }) => {
                        pending_responds.on_log_io.push_back(PendingRespond::new(io_id, resp));
                    }
                    Some(Condition::LogFlushed { log_id }) => {
                        pending_responds.on_log_flush.push_back(PendingRespond::new(log_id, resp));
                    }
                    Some(Condition::Applied { log_id }) => {
                        pending_responds.on_apply.push_back(PendingRespond::new(log_id, resp));
                    }
                    Some(Condition::Snapshot { log_id }) => {
                        pending_responds.on_snapshot.push_back(PendingRespond::new(log_id, resp));
                    }
                }
                Ok(())
            }

            _ => {
                self.commands.push_front(cmd);
                Err("Put back to the front of command queue")
            }
        }
    }

    /// Pop the first command to run from the queue.
    pub(crate) fn pop_command(&mut self) -> (r: Option<Command>)
        ensures self.pending_responds == old(self).pending_responds, crate::protocol::ghost_log_io::sent_same(old(self).gsent@@, self.gsent@@), self.gsent == old(self).gsent, self.grecvd == old(self).grecvd, // [A24] nothing handed out
            match r { Some(c) => old(self).commands@.len() > 0 && c == old(self).commands@[0] && self.commands@ == old(self).commands@.subrange(1, old(self).commands@.len() as int), None => self.commands@ == old(self).commands@ },
    {
        self.commands.pop_front()
    }

    /// Iterate all queued commands.
    #[verifier::external_body]
    pub(crate) fn iter_commands(&self) -> impl Iterator<Item = &Command> {
        self.commands.iter()
    }

    /// Take all queued commands and clear the queue.
    #[cfg(test)]
    #[verifier::external]
    pub(crate) fn take_commands(&mut self) -> Vec<Command> {
        self.commands.drain(..).collect()
    }

    /// Clear all queued commands.
    #[cfg(any(test, feature = "bench"))]
    #[verifier::external]
    pub(crate) fn clear_commands(&mut self) {
        self.commands.clear()
    }

    /// Reorganize commands for better I/O performance.
    ///
    /// Currently performs:
    /// - Merging consecutive `AppendEntries` commands from the same leader into one
    ///
    /// The batch size is limited by `config.max_in_batch_entries` to avoid high latency
    /// from writing very large batches to storage. A value of 0 means unlimited batching.
    pub(crate) fn sched_commands(&mut self, config: &Config) {
        let mut scheduler = CommandScheduler::new(config, self);
        scheduler.merge_front_append_entries();
    }
}

} // verus!

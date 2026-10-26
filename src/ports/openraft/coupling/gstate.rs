//! [O4] The ghost state of the openraft port and the ghost operations on it (coupling.md §1).
//!
//! The ghost state lives on `RaftState`, not on the Engine: since TO3 the handlers are associated
//! functions that receive the Engine's fields one by one (`config`, `state`, `output`, `leader`, ...),
//! and every handler that changes protocol state receives `state`. It is one field, `ghost`, so that
//! `RaftState`'s derived `Debug`/`PartialEq` (which `Ghost` does not implement) still apply: the
//! wrapper's are written by hand, outside `verus!` (ghost state is invisible to the code).
//!
//! The ghost operations are raft-rs A3's (`src/ports/raftrs/coupling.rs` `open_recv` .. `close_seg`),
//! stated over the log alone: `log_ok` (every closed segment refines, the log is well formed and
//! routed) is what they keep; the coupling with the code (`view.rs`) is the caller's.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{
    Entry, LogField, LogValue, ActionLabel, replay, apply_set, log_inv, wf as log_wf, fully_closed,
    seg_state, seg_sends, seg_trigger, last_boundary, action_holds, label_compatible, routed, seg_dsts_ok,
    lemma_seg_open, lemma_seg_set, lemma_seg_send, lemma_seg_close, lemma_routed_push_non_close,
    lemma_routed_push_close, lemma_fully_closed_props,
};
use crate::ports::openraft::raft_state::RaftState;
use crate::protocol::RaftOR::ghost_log::RaftOrP;
use crate::protocol::ghost_log_node::{LogNode, open_group, record_set, record_send, close_group};
use crate::protocol::RaftOR::raft::{LFlush, LTimeout};
use crate::protocol::RaftOR::membership::timeout_ok;
use crate::protocol::RaftOR::ghost_log::{lemma_no_send_entries};

verus! {

// [O10-9] a push that is no `Ready` mark keeps the certificates: every entry-by-entry operation below
broadcast use crate::ports::openraft::coupling::certs::lemma_certs_push_auto;

/// The ghost fields (coupling.md §1).
pub struct GhostState {
    /// the ghost log
    pub log: Ghost<Seq<Entry>>,
    /// the spec constants: `my_id = rank(id)`, the servers and the initial voters as ranks
    pub c: Ghost<LConstants>,
    /// the static node set (K1); `rank` over it is the index space
    pub universe: Ghost<Set<u64>>,
    /// the shadow log: the spec entries of indices 1.. that the node holds (§2.1)
    pub log_g: Ghost<Seq<LLogEntry>>,
    /// the spec's grant record: whether a vote was granted (or cast for itself) at the current term,
    /// and to whom (§2.3; the spec keeps `voted_for` when `has_voted` drops, so both are ghost)
    pub voted_g: Ghost<bool>,
    pub voted_for_g: Ghost<int>,
    /// the spec's per-role records, kept across role changes as the spec keeps them
    pub votes_g: Ghost<Set<int>>,
    pub match_g: Ghost<Map<u64, u64>>,
    pub next_g: Ghost<Map<u64, u64>>,
    /// S8's durable prefix and the sent prefix under the current leader id (ghost: a non-leader's log change is
    /// durable with its step in the spec, while the code flushes later; the certificates of O4-6 tie them)
    pub durable_g: Ghost<int>,
    pub sent_g: Ghost<int>,
    /// S6's accepted prefix (tied to the code's accepted log IO on the follower path, O4-4)
    pub accepted_g: Ghost<int>,
    /// S7's read queue and retired contexts
    pub reads_g: Ghost<Seq<LReadReq>>,
    pub served_g: Ghost<Set<int>>,
    /// [O4-7] the next fresh read context (S7's contexts are the counter's values)
    pub next_ctx_g: Ghost<int>,
    /// [O4-7] each read context's key: the instant its read was queued at (`min_quorum_acked_at`)
    pub rkeys_g: Ghost<Map<int, crate::ports::openraft::type_config::alias::InstantOf>>,
    /// [O10-9] the certificates' io numbering: the number the next accepted io gets, and the number of each io
    /// a `Ready` mark was recorded for (`marks.rs`)
    pub next_io_g: Ghost<u64>,
    pub io_num_g: Ghost<Map<crate::ports::openraft::raft_state::IOId, u64>>,
}

impl GhostState {
    /// A fresh node's ghost state: the empty log; the constants are set by `Engine::ghost_init`.
    pub fn new() -> (r: Self)
        ensures r.fresh(),
    {
        GhostState {
            log: Ghost(Seq::empty()),
            c: Ghost(arbitrary()),
            universe: Ghost(arbitrary()),
            log_g: Ghost(Seq::empty()),
            voted_g: Ghost(false),
            voted_for_g: Ghost(0),
            votes_g: Ghost(Set::empty()),
            match_g: Ghost(Map::empty()),
            next_g: Ghost(Map::empty()),
            durable_g: Ghost(0),
            sent_g: Ghost(0),
            accepted_g: Ghost(0),
            reads_g: Ghost(Seq::empty()),
            served_g: Ghost(Set::empty()),
            next_ctx_g: Ghost(1),
            rkeys_g: Ghost(Map::empty()),
            next_io_g: Ghost(1),
            io_num_g: Ghost(Map::empty()),
        }
    }

    pub open spec fn fresh(&self) -> bool {
        &&& self.log@ == Seq::<Entry>::empty()
        &&& self.log_g@ == Seq::<LLogEntry>::empty()
        &&& self.voted_g@ == false
        &&& self.voted_for_g@ == 0
        &&& self.votes_g@ == Set::<int>::empty()
        &&& self.match_g@ == Map::<u64, u64>::empty()
        &&& self.next_g@ == Map::<u64, u64>::empty()
        &&& self.durable_g@ == 0
        &&& self.sent_g@ == 0
        &&& self.accepted_g@ == 0
        &&& self.reads_g@ == Seq::<LReadReq>::empty()
        &&& self.served_g@ == Set::<int>::empty()
        &&& self.next_ctx_g@ >= 1   // [O4-7]
        &&& self.next_io_g@ == 1 && self.io_num_g@ == Map::<crate::ports::openraft::raft_state::IOId, u64>::empty()   // [O10-9]
    }
}

impl Clone for GhostState {
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        *self
    }
}

impl Copy for GhostState {}

/// [O10] The node the library's ghost operations act on: the log and the constants live in `gs`,
/// `push`/`set_log` touch the log alone (`log_frame`).
impl LogNode<RaftOrP> for RaftState {
    open spec fn log(&self) -> Seq<Entry> { self.gs.log@ }
    open spec fn consts(&self) -> LConstants { self.gs.c@ }
    open spec fn frame(pre: &Self, post: &Self) -> bool { post.log_frame(pre) }
    fn push(&mut self, Ghost(e): Ghost<Entry>) {
        let ghost l = self.gs.log@;
        self.gs.log = Ghost(l.push(e));
    }
    fn set_log(&mut self, Ghost(l): Ghost<Seq<Entry>>) {
        self.gs.log = Ghost(l);
    }
}

impl RaftState {
    pub open spec fn glog(&self) -> Seq<Entry> { self.gs.log@ }

    pub open spec fn gc(&self) -> LConstants { self.gs.c@ }

    /// The log layer's invariant: every closed segment refines, the log is well formed and routed, and
    /// [O10-9] every `Ready` mark carries a certificate (`certs.rs`).
    pub open spec fn log_ok(&self) -> bool {
        &&& log_inv(self.glog(), self.gc())
        &&& log_wf(self.glog())
        &&& routed(self.glog())
        &&& crate::ports::openraft::coupling::certs::certs_ok_of(self.gc(), self.glog())
    }

    /// Only the ghost log changed.
    pub open spec fn log_frame(&self, pre: &RaftState) -> bool {
        *self == (RaftState { gs: GhostState { log: self.gs.log, ..pre.gs }, ..*pre })
    }

    /// Opens a message-triggered group with the received message's view.
    pub fn open_recv(&mut self, Ghost(src): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
        ensures
            self.glog() == old(self).glog().push(Entry::Recv(src, m)),
            self.log_ok(),
            replay(self.glog()) == replay(old(self).glog()),
            seg_state(self.glog()) == replay(old(self).glog()),
            seg_sends(self.glog()) == Seq::<LRaftMessage>::empty(),
            seg_trigger(self.glog()) == Option::Some(Entry::Recv(src, m)),
            self.log_frame(old(self)),
    {
        open_group::<RaftOrP, RaftState>(self, Ghost(Entry::Recv(src, m)));
    }

    /// Opens a spontaneous group (timer, client input, leader-driven push).
    pub fn open_tick(&mut self)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
        ensures
            self.glog() == old(self).glog().push(Entry::Tick),
            self.log_ok(),
            replay(self.glog()) == replay(old(self).glog()),
            seg_state(self.glog()) == replay(old(self).glog()),
            seg_sends(self.glog()) == Seq::<LRaftMessage>::empty(),
            seg_trigger(self.glog()) == Option::Some(Entry::Tick),
            self.log_frame(old(self)),
    {
        open_group::<RaftOrP, RaftState>(self, Ghost(Entry::Tick));
    }

    /// Records one write to protocol state; the caller re-establishes the coupling.
    pub fn ghost_set(&mut self, Ghost(f): Ghost<LogField>, Ghost(v): Ghost<LogValue>)
        requires
            old(self).log_ok(),
        ensures
            self.glog() == old(self).glog().push(Entry::Set(f, v)),
            self.log_ok(),
            replay(self.glog()) == apply_set(replay(old(self).glog()), f, v),
            seg_state(self.glog()) == seg_state(old(self).glog()),
            seg_sends(self.glog()) == seg_sends(old(self).glog()),
            seg_trigger(self.glog()) == seg_trigger(old(self).glog()),
            last_boundary(self.glog()) == last_boundary(old(self).glog()),
            self.log_frame(old(self)),
    {
        record_set::<RaftOrP, RaftState>(self, Ghost(f), Ghost(v));
    }

    /// Records a semantic send (the code outputs the command that carries it; E1 binds the two).
    pub fn ghost_send(&mut self, Ghost(dst): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).log_ok(),
        ensures
            self.glog() == old(self).glog().push(Entry::Send(dst, m)),
            self.log_ok(),
            replay(self.glog()) == replay(old(self).glog()),
            seg_state(self.glog()) == seg_state(old(self).glog()),
            seg_sends(self.glog()) == seg_sends(old(self).glog()).push(m),
            seg_trigger(self.glog()) == seg_trigger(old(self).glog()),
            last_boundary(self.glog()) == last_boundary(old(self).glog()),
            self.log_frame(old(self)),
    {
        record_send::<RaftOrP, RaftState>(self, Ghost(dst), Ghost(m));
    }

    /// Closes the open segment as one atomic action.
    pub fn close_seg(&mut self, Ghost(label): Ghost<ActionLabel>)
        requires
            old(self).log_ok(),
            action_holds(label, seg_state(old(self).glog()), replay(old(self).glog()), old(self).gc(), seg_sends(old(self).glog())),
            label_compatible(label, seg_trigger(old(self).glog())),
            seg_dsts_ok(old(self).glog(), label),
        ensures
            self.glog() == old(self).glog().push(Entry::Close(label)),
            self.log_ok(),
            fully_closed(self.glog()),
            replay(self.glog()) == replay(old(self).glog()),
            self.log_frame(old(self)),
    {
        close_group::<RaftOrP, RaftState>(self, Ghost(label));
    }

    // -----------------------------------------------------------
    // Segment-level recording: one closed segment per call (the spec step happens at once; its writes are
    // the spec action's, not statement by statement), for the steps whose code is spread over several
    // handlers. The caller proves the coupling before and after.
    // -----------------------------------------------------------

    /// The other fields are unchanged and the ghost state is `g` with the given log.
    pub open spec fn gs_frame(&self, pre: &RaftState, g: GhostState) -> bool {
        &&& *self == (RaftState { gs: self.gs, ..*pre })
        &&& self.gs == (GhostState { log: self.gs.log, ..g })
    }

    /// [S8] LFlush to the whole log, if not durable yet: a closed `Tick, Set(DurableLen), Close(Flush)` segment,
    /// or nothing.
    pub fn ghost_flush_all(&mut self)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            replay(old(self).glog()).durable_len <= replay(old(self).glog()).log.len(),
        ensures
            self.log_ok(),
            fully_closed(self.glog()),
            replay(self.glog()) == (LState { durable_len: replay(old(self).glog()).log.len() as int, ..replay(old(self).glog()) }),
            self.gs_frame(old(self), GhostState { durable_g: Ghost(replay(old(self).glog()).log.len() as int), ..old(self).gs }),
            old(self).glog().is_prefix_of(self.glog()),
    {
        let ghost l = self.gs.log@;
        let ghost s = replay(l);
        let ghost n = s.log.len() as int;
        let ghost label = ActionLabel::Flush { new_len: n };
        let ghost l1 = l.push(Entry::Tick);
        let ghost l2 = l1.push(Entry::Set(LogField::DurableLen, LogValue::VInt(n)));
        let ghost l3 = l2.push(Entry::Close(label));
        proof {
            if s.durable_len < n {
                lemma_seg_open(l, Entry::Tick, self.gc());
                lemma_routed_push_non_close(l, Entry::Tick);
                lemma_seg_set(l1, LogField::DurableLen, LogValue::VInt(n), self.gc());
                lemma_routed_push_non_close(l1, Entry::Set(LogField::DurableLen, LogValue::VInt(n)));
                crate::protocol::RaftOR::ghost_log::lemma_last_boundary_push_non_close(l1, Entry::Set(LogField::DurableLen, LogValue::VInt(n)));
                assert(seg_sends(l2) == Seq::<LRaftMessage>::empty());
                assert(replay(l2) == (LState { durable_len: n, ..s }));
                assert(LFlush(seg_state(l2), replay(l2), self.gc(), n, seg_sends(l2)));
                assert(seg_dsts_ok(l2, label)) by { lemma_no_send_entries(l2, last_boundary(l2), l2.len() as int); }
                lemma_seg_close(l2, label, self.gc());
                lemma_fully_closed_props(l3);
                lemma_routed_push_close(l2, label);
            } else {
                assert(s == (LState { durable_len: n, ..s }));
            }
        }
        proof { assert(l.is_prefix_of(l3)) by { assert(l3.take(l.len() as int) =~= l); } assert(l.is_prefix_of(l)) by { assert(l.take(l.len() as int) =~= l); } }
        self.gs.log = Ghost(if s.durable_len < n { l3 } else { l });
        self.gs.durable_g = Ghost(n);
    }

    /// [LTimeout] The campaign at the spec term `t`: a closed segment `Tick, Set(..)×9, Send(RequestVote),
    /// Close(Timeout)`. The caller owes the action's guards on the replayed state.
    pub fn ghost_campaign(&mut self, Ghost(t): Ghost<int>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            replay(old(self).glog()).role is Follower || replay(old(self).glog()).role is Candidate,
            t > replay(old(self).glog()).current_term,
            replay(old(self).glog()).durable_len == replay(old(self).glog()).log.len(),
            timeout_ok(replay(old(self).glog()), old(self).gc()),
        ensures
            self.log_ok(),
            fully_closed(self.glog()),
            replay(self.glog()) == timeout_post(replay(old(self).glog()), old(self).gc(), t),
            self.gs_frame(old(self), GhostState {
                voted_g: Ghost(true), voted_for_g: Ghost(old(self).gc().my_id), votes_g: Ghost(Set::<int>::empty().insert(old(self).gc().my_id)),
                reads_g: Ghost(Seq::<LReadReq>::empty()), served_g: Ghost(Set::<int>::empty()), sent_g: Ghost(0int), accepted_g: Ghost(0int),
                ..old(self).gs
            }),
            old(self).glog().is_prefix_of(self.glog()),
            recorded(self.glog(), request_vote_of(replay(old(self).glog()), old(self).gc(), t)),
    {
        let ghost l0 = self.gs.log@;
        let ghost s = replay(self.gs.log@);
        let ghost c = self.gc();
        let ghost me = c.my_id;
        self.open_tick();
        self.ghost_set(Ghost(LogField::CurrentTerm), Ghost(LogValue::VInt(t)));
        self.ghost_set(Ghost(LogField::Role), Ghost(LogValue::VRole(LServerRole::Candidate)));
        self.ghost_set(Ghost(LogField::HasVoted), Ghost(LogValue::VBool(true)));
        self.ghost_set(Ghost(LogField::VotedFor), Ghost(LogValue::VInt(me)));
        self.ghost_set(Ghost(LogField::VotesGranted), Ghost(LogValue::VIntSet(Set::<int>::empty().insert(me))));
        self.ghost_set(Ghost(LogField::PendingReads), Ghost(LogValue::VReads(Seq::<LReadReq>::empty())));
        self.ghost_set(Ghost(LogField::ServedCtxs), Ghost(LogValue::VIntSet(Set::<int>::empty())));
        self.ghost_set(Ghost(LogField::Accepted), Ghost(LogValue::VInt(0)));
        self.ghost_set(Ghost(LogField::SentLen), Ghost(LogValue::VInt(0)));
        let ghost rv = request_vote_of(s, c, t);
        self.ghost_send(Ghost(0int), Ghost(rv));
        proof {
            let l = self.gs.log@;
            assert(replay(l) == timeout_post(s, c, t));
            assert(seg_state(l) == s);
            assert(seg_sends(l) =~= seq![rv]);
            assert(LTimeout(s, replay(l), c, replay(l).current_term, seg_sends(l)));
        }
        let ghost k = self.gs.log@.len() - 1;
        self.close_seg(Ghost(ActionLabel::Timeout));
        proof {
            let l = self.gs.log@;
            assert(l[k] == Entry::Send(0int, rv));
            assert(l0.is_prefix_of(l)) by { assert(l.take(l0.len() as int) =~= l0); }
        }
        self.gs.voted_g = Ghost(true);
        self.gs.voted_for_g = Ghost(me);
        self.gs.votes_g = Ghost(Set::<int>::empty().insert(me));
        self.gs.reads_g = Ghost(Seq::<LReadReq>::empty());
        self.gs.served_g = Ghost(Set::<int>::empty());
        self.gs.sent_g = Ghost(0int);
        self.gs.accepted_g = Ghost(0int);
    }
}

/// E1: a message is in the ghost log as a send.
pub open spec fn recorded(log: Seq<Entry>, m: LRaftMessage) -> bool {
    exists|k: int| #![trigger log[k]] 0 <= k < log.len() && log[k] is Send && log[k]->Send_1 == m
}

/// A recorded message stays recorded as the log grows.
pub proof fn lemma_recorded_prefix(l1: Seq<Entry>, l2: Seq<Entry>, m: LRaftMessage)
    requires recorded(l1, m), l1.is_prefix_of(l2),
    ensures recorded(l2, m),
{
    let k = choose|k: int| #![trigger l1[k]] 0 <= k < l1.len() && l1[k] is Send && l1[k]->Send_1 == m;
    assert(l2[k] == l1[k]);
}

/// The spec term of the last entry of a log (0 for the empty log).
pub open spec fn last_term(log: Seq<LLogEntry>) -> int {
    if log.len() == 0 { 0 } else { log[log.len() - 1].term }
}

/// LTimeout's request.
pub open spec fn request_vote_of(s: LState, c: LConstants, t: int) -> LRaftMessage {
    LRaftMessage::RequestVote { term: t, candidate: c.my_id, last_log_index: s.log.len() as int, last_log_term: last_term(s.log) }
}

/// LTimeout's post-state.
pub open spec fn timeout_post(s: LState, c: LConstants, t: int) -> LState {
    LState {
        current_term: t,
        role: LServerRole::Candidate,
        has_voted: true,
        voted_for: c.my_id,
        votes_granted: Set::<int>::empty().insert(c.my_id),
        pending_reads: Seq::<LReadReq>::empty(),
        served_ctxs: Set::<int>::empty(),
        accepted: 0int,
        sent_len: 0int,
        ..s
    }
}

} // verus!

// Ghost state is invisible to the code: it prints as a marker and never makes two states differ.
impl std::fmt::Debug for GhostState {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("GhostState")
    }
}

impl PartialEq for GhostState {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for GhostState {}

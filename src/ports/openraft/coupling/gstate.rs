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

verus! {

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
    /// S8's sent prefix under the current leader id
    pub sent_g: Ghost<int>,
    /// S7's read queue and retired contexts
    pub reads_g: Ghost<Seq<LReadReq>>,
    pub served_g: Ghost<Set<int>>,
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
            sent_g: Ghost(0),
            reads_g: Ghost(Seq::empty()),
            served_g: Ghost(Set::empty()),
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
        &&& self.sent_g@ == 0
        &&& self.reads_g@ == Seq::<LReadReq>::empty()
        &&& self.served_g@ == Set::<int>::empty()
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

impl RaftState {
    pub open spec fn glog(&self) -> Seq<Entry> { self.gs.log@ }

    pub open spec fn gc(&self) -> LConstants { self.gs.c@ }

    /// The log layer's invariant: every closed segment refines, the log is well formed and routed.
    pub open spec fn log_ok(&self) -> bool {
        &&& log_inv(self.glog(), self.gc())
        &&& log_wf(self.glog())
        &&& routed(self.glog())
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
        let ghost l = self.gs.log@;
        self.gs.log = Ghost(l.push(Entry::Recv(src, m)));
        proof {
            lemma_seg_open(l, Entry::Recv(src, m), self.gc());
            lemma_routed_push_non_close(l, Entry::Recv(src, m));
        }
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
        let ghost l = self.gs.log@;
        self.gs.log = Ghost(l.push(Entry::Tick));
        proof {
            lemma_seg_open(l, Entry::Tick, self.gc());
            lemma_routed_push_non_close(l, Entry::Tick);
        }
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
        let ghost l = self.gs.log@;
        self.gs.log = Ghost(l.push(Entry::Set(f, v)));
        proof {
            lemma_seg_set(l, f, v, self.gc());
            lemma_routed_push_non_close(l, Entry::Set(f, v));
            crate::protocol::RaftOR::ghost_log::lemma_last_boundary_push_non_close(l, Entry::Set(f, v));
        }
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
        let ghost l = self.gs.log@;
        self.gs.log = Ghost(l.push(Entry::Send(dst, m)));
        proof {
            lemma_seg_send(l, dst, m, self.gc());
            lemma_routed_push_non_close(l, Entry::Send(dst, m));
            crate::protocol::RaftOR::ghost_log::lemma_last_boundary_push_non_close(l, Entry::Send(dst, m));
        }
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
        let ghost l = self.gs.log@;
        proof { lemma_seg_close(l, label, self.gc()); }
        self.gs.log = Ghost(l.push(Entry::Close(label)));
        proof {
            lemma_fully_closed_props(self.glog());
            lemma_routed_push_close(l, label);
        }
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

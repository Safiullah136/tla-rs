//! [O4] The ghost state of the openraft port and the ghost operations on it (coupling.md §1).
//!
//! The ghost state lives on `RaftState`, not on the Engine: since TO3 the handlers are associated
//! functions that receive the Engine's fields one by one (`config`, `state`, `output`, `leader`, ...),
//! and every handler that changes protocol state receives `state`. It is one field, `ghost`, so that
//! `RaftState`'s derived `Debug`/`PartialEq` (which `Ghost` does not implement) still apply: the
//! wrapper's are written by hand, outside `verus!` (ghost state is invisible to the code).
//!
//! [O10] The log is a ticket history (`src/protocol/ghost_log_tickets.rs`): a sequence of records, an
//! effect or a `Close` naming the positions it certifies and its ticket, with the ledger `Book` routing
//! effects to tickets. What every proof reads is the *certified log* `glog()`: the certified groups laid
//! out as a sequential log (`cert_log`), which under the sequential discipline of O4 (every action
//! opened and closed within one call, `quiescent`) is exactly the log the proofs were written against:
//! `replay`, `recorded`, `segment` shapes, the read witnesses and the composition are unchanged. The
//! writers go through `record_segment_if` (one segment as one ticket) and `ticket_extend` (a suffix of
//! segments computed as a value, for the builders). The follower's append is the action that will
//! stay open across calls (O10-8); until then `log_ok` includes `quiescent`.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{
    Entry, LogField, LogValue, ActionLabel, RaftOrP, init_state, replay, log_inv, wf as log_wf, fully_closed, routed,
};
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::coupling::segment::{segment_ok, apply_sets, send_msgs, lemma_apply_sets_push, lemma_send_msgs_push, lemma_apply_sets_empty};
use crate::protocol::RaftOR::raft::{LFlush, LTimeout};
use crate::protocol::RaftOR::membership::timeout_ok;
use crate::protocol::ghost_log_tickets::{Book, empty_book, pending, raw_replay_from, lemma_log_refines_empty, lemma_book_empty};
use crate::protocol::ghost_log_tickets_bridge::{ticket_ok, cert_log, lemma_cert_log_ok, lemma_cert_log_no_marks, lemma_cert_log_disc, no_marks, opened, non_empty_segments, seq_disc};

verus! {

/// One record of the ticket history, at RaftOR.
pub type Rec = crate::protocol::ghost_log_tickets::Rec<RaftOrP>;

/// [O10] The ticketed log: the history and the ledger.
pub struct TLog {
    pub hist: Seq<Rec>,
    pub book: Book,
}

/// The ghost fields (coupling.md §1).
pub struct GhostState {
    /// [O10] the ghost log: a ticket history with its ledger
    pub log: Ghost<TLog>,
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
}

impl GhostState {
    /// A fresh node's ghost state: the empty history; the constants are set by `Engine::ghost_init`.
    pub fn new() -> (r: Self)
        ensures r.fresh(),
    {
        GhostState {
            log: Ghost(TLog { hist: Seq::empty(), book: empty_book() }),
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
        }
    }

    pub open spec fn fresh(&self) -> bool {
        &&& self.log@.hist == Seq::<Rec>::empty()
        &&& self.log@.book == empty_book()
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
    /// [O10] The ticket history and its ledger.
    pub open spec fn ghist(&self) -> Seq<Rec> { self.gs.log@.hist }
    pub open spec fn gbook(&self) -> Book { self.gs.log@.book }

    /// The certified log: the certified groups in ticket order, laid out as a sequential log. The
    /// log every proof reads.
    pub open spec fn glog(&self) -> Seq<Entry> { cert_log::<RaftOrP>(self.ghist()) }

    pub open spec fn gc(&self) -> LConstants { self.gs.c@ }

    /// Nothing pending: every recorded effect is certified.
    pub open spec fn quiescent(&self) -> bool { pending::<RaftOrP>(self.ghist()).len() == 0 }

    /// The log layer's invariant: the history refines (every certified group a legal action from
    /// the groups before it, the raw replay the certified state plus the pending effects), the ledger
    /// is well formed, every certified group opens with an opener, and (O4's discipline) nothing is
    /// pending.
    pub open spec fn log_ok(&self) -> bool {
        &&& ticket_ok::<RaftOrP>(init_state(), self.ghist(), self.gbook(), self.gc())
        &&& self.quiescent()
    }

    /// What `log_ok` says of the certified log: the sequential discipline, and the replay is the raw replay.
    pub proof fn lemma_log_ok_props(&self)
        requires self.log_ok(),
        ensures
            log_inv(self.glog(), self.gc()), log_wf(self.glog()), routed(self.glog()), fully_closed(self.glog()),
            seq_disc::<RaftOrP>(self.glog()),
            replay(self.glog()) == raw_replay_from::<RaftOrP>(init_state(), self.ghist()),
    {
        lemma_cert_log_ok::<RaftOrP>(init_state(), self.ghist(), self.gbook(), self.gc());
        lemma_cert_log_no_marks::<RaftOrP>(init_state(), self.ghist(), self.gbook(), self.gc());
        lemma_cert_log_disc::<RaftOrP>(init_state(), self.ghist(), self.gbook(), self.gc());
    }

    /// A fresh ghost state satisfies the log layer's invariant, for any constants.
    pub proof fn lemma_fresh_log_ok(&self)
        requires self.gs.fresh(),
        ensures self.log_ok(), self.glog() == Seq::<Entry>::empty(),
    {
        lemma_log_refines_empty::<RaftOrP>(init_state(), self.gc());
        lemma_book_empty::<RaftOrP>();
        assert(self.glog() =~= Seq::<Entry>::empty());
    }

    /// Only the ghost log changed.
    pub open spec fn log_frame(&self, pre: &RaftState) -> bool {
        *self == (RaftState { gs: GhostState { log: self.gs.log, ..pre.gs }, ..*pre })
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
        let ghost s = replay(self.glog());
        let ghost c = self.gc();
        let ghost n = s.log.len() as int;
        let ghost cond = s.durable_len < n;
        let ghost sets = seq![(LogField::DurableLen, LogValue::VInt(n))];
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::Flush { new_len: n };
        proof {
            if cond {
                assert(sets.drop_last() =~= Seq::<(LogField, LogValue)>::empty());
                lemma_apply_sets_empty(s);
                assert(apply_sets(s, sets) == LState { durable_len: n, ..s });
                assert(LFlush(s, apply_sets(s, sets), c, n, send_msgs(no_sends)));
                assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
            } else {
                assert(s == (LState { durable_len: n, ..s }));
            }
        }
        self.record_segment_if(Ghost(cond), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label));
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
        let ghost s = replay(self.glog());
        let ghost c = self.gc();
        let ghost me = c.my_id;
        let ghost rv = request_vote_of(s, c, t);
        let ghost sets: Seq<(LogField, LogValue)> = seq![
            (LogField::CurrentTerm, LogValue::VInt(t)),
            (LogField::Role, LogValue::VRole(LServerRole::Candidate)),
            (LogField::HasVoted, LogValue::VBool(true)),
            (LogField::VotedFor, LogValue::VInt(me)),
            (LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty().insert(me))),
            (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
            (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
            (LogField::Accepted, LogValue::VInt(0)),
            (LogField::SentLen, LogValue::VInt(0)),
        ];
        let ghost sends: Seq<(int, LRaftMessage)> = seq![(0int, rv)];
        proof {
            let q = sets;
            assert(q.take(9) =~= q);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 4);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 5);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 6);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 7);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 8);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 9);
            lemma_apply_sets_empty(s);
            let a1 = apply_sets(s, q.take(1));
            let a2 = apply_sets(s, q.take(2));
            let a3 = apply_sets(s, q.take(3));
            let a4 = apply_sets(s, q.take(4));
            let a5 = apply_sets(s, q.take(5));
            let a6 = apply_sets(s, q.take(6));
            let a7 = apply_sets(s, q.take(7));
            let a8 = apply_sets(s, q.take(8));
            let a9 = apply_sets(s, q.take(9));
            assert(a1 == LState { current_term: t, ..s });
            assert(a2 == LState { role: LServerRole::Candidate, ..a1 });
            assert(a3 == LState { has_voted: true, ..a2 });
            assert(a4 == LState { voted_for: me, ..a3 });
            assert(a5 == LState { votes_granted: Set::<int>::empty().insert(me), ..a4 });
            assert(a6 == LState { pending_reads: Seq::<LReadReq>::empty(), ..a5 });
            assert(a7 == LState { served_ctxs: Set::<int>::empty(), ..a6 });
            assert(a8 == LState { accepted: 0int, ..a7 });
            assert(a9 == LState { sent_len: 0int, ..a8 });
            assert(apply_sets(s, sets) == timeout_post(s, c, t));
            assert(sends.drop_last() =~= Seq::<(int, LRaftMessage)>::empty());
            assert(send_msgs(sends) =~= seq![rv]);
            assert(LTimeout(s, apply_sets(s, sets), c, t, send_msgs(sends)));
            assert(segment_ok(s, c, Entry::Tick, sets, sends, ActionLabel::Timeout));
        }
        self.record_segment_if(Ghost(true), Ghost(Entry::Tick), Ghost(sets), Ghost(sends), Ghost(ActionLabel::Timeout));
        proof { assert(sends[0].1 == rv); }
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

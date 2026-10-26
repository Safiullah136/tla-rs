//! [O10-9] The marks of an openraft node's ghost log (`certs.rs` says what they certify).
//!
//! A `Ready` mark is recorded at the end of every Engine step (where the invariant holds and the
//! log is closed), numbered by the io the Engine has accepted by then: the io's number is handed
//! out when the io is first seen at a step's end (`io_num_g`, `next_io_g`), so the numbers follow
//! the accept order and a step that accepts no io repeats the last number. The certificate at the
//! mark is the log as it stands, with the durable summary of its replayed state. A `Persisted(n)`
//! mark is recorded when `handle_local_io` reports io `n` flushed (an io the Engine never numbered,
//! which openraft reports under another id than the one it accepted, records nothing: the
//! certificates after it stay pending until a later flush). With openraft's linear io cursor
//! (flushed ≤ submitted ≤ accepted, over log and vote ios alike) the `Ready` marks a `Persisted`
//! covers are exactly the steps whose claims the disk backs: the durable certificate is the honest
//! restart point (`restart.rs`), what K row 41 assumed away.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LMark, replay, fully_closed, RaftOrP, lemma_routed_push_non_close};
use crate::protocol::ghost_log_node::record_mark;
use crate::ports::openraft::raft_state::{RaftState, IOId};
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::coupling::certs::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::type_config::alias::VoteOf;

verus! {

broadcast use crate::ports::openraft::coupling::certs::lemma_certs_push_auto;

impl RaftState {
    /// The number of the accepted io: 0 when none; the one recorded for it, or the next free one.
    pub open spec fn io_number(&self) -> u64 {
        match self.io_state.log_progress.accepted {
            None => 0,
            Some(io) => if self.gs.io_num_g@.dom().contains(io) { self.gs.io_num_g@[io] } else { self.gs.next_io_g@ },
        }
    }

    /// The accepted io has no number yet (it was accepted during this step).
    pub open spec fn io_fresh(&self) -> bool {
        self.io_state.log_progress.accepted is Some && !self.gs.io_num_g@.dom().contains(self.io_state.log_progress.accepted.unwrap())
    }

    /// Io `io` was numbered (a `Ready` mark names it).
    pub open spec fn io_known(&self, io: IOId) -> bool {
        self.gs.io_num_g@.dom().contains(io)
    }

    /// The certificate a `Ready` mark recorded now would carry.
    pub open spec fn cert_now(&self) -> Cert {
        Cert { log: self.glog(), view: replay(self.glog()), durable: durable_of(replay(self.glog())), number: self.io_number() }
    }

    /// Records a `Ready` mark at a step's end: the log as it stands is a certificate, numbered by the accepted io.
    pub fn ghost_mark_ready(&mut self)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            crate::ports::openraft::coupling::sends::sends_ok(old(self).glog(), old(self).gc()),
            view_conf_ok(replay(old(self).glog()), old(self).gc()),
        ensures
            self.log_ok(),
            fully_closed(self.glog()),
            self.glog() == old(self).glog().push(ready_mark_of(durable_of(replay(old(self).glog())), old(self).io_number())),
            replay(self.glog()) == replay(old(self).glog()),
            old(self).glog().is_prefix_of(self.glog()),
            last_ready_pos(self.glog()) == old(self).glog().len(),
            last_cert(self.glog()) == old(self).cert_now(),
            *self == (RaftState { gs: GhostState { log: self.gs.log, next_io_g: self.gs.next_io_g, io_num_g: self.gs.io_num_g, ..old(self).gs }, ..*old(self) }),
            self.gs.next_io_g@ == (if old(self).io_fresh() { (old(self).gs.next_io_g@ + 1) as u64 } else { old(self).gs.next_io_g@ }),
            self.gs.io_num_g@ == (if old(self).io_fresh() { old(self).gs.io_num_g@.insert(old(self).io_state.log_progress.accepted.unwrap(), old(self).gs.next_io_g@) } else { old(self).gs.io_num_g@ }),
    {
        let ghost l = self.gs.log@;
        let ghost c = self.gc();
        let ghost n = self.io_number();
        let ghost d = durable_of(replay(l));
        let ghost m = LMark::Ready { number: n, term: d.term, has_voted: d.has_voted, voted_for: d.voted_for, commit: d.commit };
        let ghost fresh = self.io_fresh();
        let ghost acc = self.io_state.log_progress.accepted;
        let ghost next = self.gs.next_io_g@;
        let ghost nums = self.gs.io_num_g@;
        record_mark::<RaftOrP, RaftState>(self, Ghost(m));
        proof {
            assert(Entry::Mark(m) == ready_mark_of(d, n));
            assert(cert_ok_of(Cert { log: l, view: replay(l), durable: d, number: n }, c));
            lemma_certs_push_ready(c, l, d, n);
            assert(l.is_prefix_of(l.push(Entry::Mark(m)))) by { assert(l.push(Entry::Mark(m)).take(l.len() as int) =~= l); }
        }
        self.gs.io_num_g = Ghost(if fresh { nums.insert(acc.unwrap(), next) } else { nums });
        self.gs.next_io_g = Ghost(if fresh { (next + 1) as u64 } else { next });
    }

    /// [O10-9] A restart's marks: `Ready(0)` with the certificate's summary, covered at once by `Persisted(0)`, so
    /// that the new incarnation's durable certificate is the one it resumes from (`restart.rs`).
    pub fn ghost_mark_restart(&mut self)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            crate::ports::openraft::coupling::sends::sends_ok(old(self).glog(), old(self).gc()),
            crate::protocol::RaftOR::raft::conf_loaded(replay(old(self).glog())) ==> view_conf_ok(replay(old(self).glog()), old(self).gc()),
        ensures
            self.log_ok(),
            fully_closed(self.glog()),
            self.glog() == old(self).glog().push(ready_mark_of(durable_of(replay(old(self).glog())), 0)).push(persisted_mark_of(0)),
            replay(self.glog()) == replay(old(self).glog()),
            old(self).glog().is_prefix_of(self.glog()),
            self.log_frame(old(self)),
    {
        let ghost l = self.gs.log@;
        let ghost c = self.gc();
        let ghost d = durable_of(replay(l));
        let ghost m = LMark::Ready { number: 0, term: d.term, has_voted: d.has_voted, voted_for: d.voted_for, commit: d.commit };
        record_mark::<RaftOrP, RaftState>(self, Ghost(m));
        proof {
            assert(Entry::Mark(m) == ready_mark_of(d, 0));
            assert(cert_ok_of(Cert { log: l, view: replay(l), durable: d, number: 0 }, c));
            lemma_certs_push_ready(c, l, d, 0);
        }
        let ghost l1 = self.gs.log@;
        let ghost m2 = LMark::Persisted(0);
        record_mark::<RaftOrP, RaftState>(self, Ghost(m2));
        proof {
            assert(Entry::Mark(m2) == persisted_mark_of(0));
            assert(self.glog() == l1.push(persisted_mark_of(0)));
            assert(l.is_prefix_of(self.glog())) by { assert(self.glog().take(l.len() as int) =~= l); }
        }
    }

    /// Records `Persisted(n)` when the host reports io `io`, numbered `n`, flushed; nothing for an io never numbered.
    pub fn ghost_mark_persisted(&mut self, Ghost(io): Ghost<IOId>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
        ensures
            self.log_ok(),
            fully_closed(self.glog()),
            self.glog() == (if old(self).io_known(io) { old(self).glog().push(persisted_mark_of(old(self).gs.io_num_g@[io])) } else { old(self).glog() }),
            replay(self.glog()) == replay(old(self).glog()),
            old(self).glog().is_prefix_of(self.glog()),
            self.log_frame(old(self)),
    {
        let ghost l = self.gs.log@;
        let ghost c = self.gc();
        let ghost known = self.io_known(io);
        let ghost mk = LMark::Persisted(self.gs.io_num_g@[io]);
        let ghost e = Entry::Mark(mk);
        proof {
            if known {
                crate::protocol::ghost_log_local::lemma_push_mark::<RaftOrP>(l, mk, c);
                lemma_routed_push_non_close(l, e);
                assert(l.is_prefix_of(l.push(e))) by { assert(l.push(e).take(l.len() as int) =~= l); }
            }
            assert(l.is_prefix_of(l)) by { assert(l.take(l.len() as int) =~= l); }
        }
        self.gs.log = Ghost(if known { l.push(e) } else { l });
    }
}

impl Engine {
    /// [O10-9] A mark keeps the invariant: the view, the code's state and the output are what they were; the log
    /// grew by entries that replay to nothing, and every clause over the log is monotone under such growth.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_inv_mark(pre: Engine, post: Engine)
        requires
            pre.inv(),
            post == (Engine { state: RaftState { gs: GhostState { log: post.state.gs.log, next_io_g: post.state.gs.next_io_g, io_num_g: post.state.gs.io_num_g, ..pre.state.gs }, ..pre.state }, ..pre }),
            post.state.log_ok(),
            fully_closed(post.state.glog()),
            replay(post.state.glog()) == replay(pre.state.glog()),
            pre.state.glog().is_prefix_of(post.state.glog()),
        ensures
            post.inv(),
    {
        Engine::lemma_wf_ghost_only(&pre, &post);
        assert(post.alpha() == pre.alpha());
        Engine::lemma_out_frame_refl(pre.output);
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::sends::lemma_sends_prefix(pre.state.glog(), post.state.glog(), pre.state.gc());
        assert(post.state.glog().len() >= 0);
    }

    /// [O10-9] A step's end: a `Ready` mark. The invariant, the code's state, the output and every recorded message
    /// survive it (what a caller's other postconditions need).
    pub(crate) fn mark_ready(&mut self)
        requires old(self).inv(),
        ensures
            self.inv(),
            *self == (Engine { state: RaftState { gs: GhostState { log: self.state.gs.log, next_io_g: self.state.gs.next_io_g, io_num_g: self.state.gs.io_num_g, ..old(self).state.gs }, ..old(self).state }, ..*old(self) }),
            old(self).state.glog().is_prefix_of(self.state.glog()),
            forall|m: LRaftMessage| #![trigger crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), m)]
                crate::ports::openraft::coupling::gstate::recorded(old(self).state.glog(), m) ==> crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), m),
    {
        let ghost pre = *self;
        proof { self.state.lemma_conf_of_log(); assert(replay(self.state.glog()) == self.alpha()); }   // the view's configuration is the log's
        self.state.ghost_mark_ready();
        proof {
            Engine::lemma_inv_mark(pre, *self);
            assert forall|m: LRaftMessage| #![trigger crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), m)]
                crate::ports::openraft::coupling::gstate::recorded(pre.state.glog(), m) implies crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), m) by {
                crate::ports::openraft::coupling::gstate::lemma_recorded_prefix(pre.state.glog(), self.state.glog(), m);
            }
        }
    }

    /// [O10-9] The same at `handle_append_entries`'s end, where the carrier's commit step is still owed.
    pub(crate) fn mark_ready_owed(&mut self, Ghost(v): Ghost<VoteOf>)
        requires old(self).inv_owed(v),
        ensures
            self.inv_owed(v),
            *self == (Engine { state: RaftState { gs: GhostState { log: self.state.gs.log, next_io_g: self.state.gs.next_io_g, io_num_g: self.state.gs.io_num_g, ..old(self).state.gs }, ..old(self).state }, ..*old(self) }),
            old(self).state.glog().is_prefix_of(self.state.glog()),
            forall|m: LRaftMessage| #![trigger crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), m)]
                crate::ports::openraft::coupling::gstate::recorded(old(self).state.glog(), m) ==> crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), m),
    {
        let ghost pre = *self;
        proof { self.state.lemma_conf_of_log(); assert(replay(self.state.glog()) == self.alpha()); }
        self.state.ghost_mark_ready();
        proof {
            Engine::lemma_inv_owed_mark(pre, *self, v);
            assert forall|m: LRaftMessage| #![trigger crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), m)]
                crate::ports::openraft::coupling::gstate::recorded(pre.state.glog(), m) implies crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), m) by {
                crate::ports::openraft::coupling::gstate::lemma_recorded_prefix(pre.state.glog(), self.state.glog(), m);
            }
        }
    }

    /// [O10-9] The same between `append_entries` and the carrier's owed commit step.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_inv_owed_mark(pre: Engine, post: Engine, v: VoteOf)
        requires
            pre.inv_owed(v),
            post == (Engine { state: RaftState { gs: GhostState { log: post.state.gs.log, next_io_g: post.state.gs.next_io_g, io_num_g: post.state.gs.io_num_g, ..pre.state.gs }, ..pre.state }, ..pre }),
            post.state.log_ok(),
            fully_closed(post.state.glog()),
            replay(post.state.glog()) == replay(pre.state.glog()),
            pre.state.glog().is_prefix_of(post.state.glog()),
        ensures
            post.inv_owed(v),
    {
        Engine::lemma_wf_ghost_only(&pre, &post);
        assert(post.alpha() == pre.alpha());
        Engine::lemma_out_frame_refl(pre.output);
        Engine::lemma_wire_ok_frame(pre, post);
        crate::ports::openraft::coupling::sends::lemma_sends_prefix(pre.state.glog(), post.state.glog(), pre.state.gc());
    }
}

} // verus!

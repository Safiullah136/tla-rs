//! Case B: the deferring implementation, instrumented with a ghost log.
//!
//! `deposit` takes the money AND prints the Intent on the spot (the ATM
//! says "processing your deposit" the moment it swallows the cash); a
//! later `flush` prints the Receipt. Why would a real system split like
//! this? Because effects often cannot happen where they are computed:
//! the caller owns part of the I/O (etcd-raft's `Ready`: the library
//! computes, the host performs), ordering demands it (WAL write before
//! send), or the handler's context forbids blocking I/O. The split is
//! the minimal dose of the one phenomenon this example is about: an
//! action crossing a call boundary -- with one of its OBSERVABLE outputs
//! already on the wire.
//!
//! That last part is what makes this implementation genuinely beyond
//! direct refinement (proved in `no_direct.rs`): between the calls the
//! emission history ends in a lone Intent, and NO spec state has such a
//! history (Intent and Receipt leave atomically in the spec), so no
//! honest abstraction function has anywhere to map the mid-state. The
//! ghost log carries the debt instead: the open segment holds the write
//! and the Intent without claiming any spec state contains them; only at
//! `Close` (in `flush`, Receipt out) is the segment audited against
//! `LDeposit`. The spec is never modified.
//!
//! Instrumentation discipline (same as the Raft specimen): ghost lines are
//! only ADDED next to the real statements; no implementation statement is
//! replaced or restructured.

use crate::examples::deposit::direct::{
    emission_view, lemma_emission_view_push, wire_view, WireMsg,
};
use crate::examples::deposit::log::*;
use crate::examples::deposit::spec::*;
use vstd::prelude::*;

verus! {

pub struct DeferredBank {
    pub balance: u64,
    /// Deferral state: the receipt still owed. Deliberately AT MOST ONE
    /// in flight: several pending deposits would be several interleaved
    /// open actions (the second one's balance write would land inside the
    /// first one's segment), which the single-open-segment log discipline
    /// does not cover -- that is the M-to-N case, deferred by the method.
    pub pending: Option<u64>,
    pub outbox: Vec<WireMsg>,
    /// The instrumentation: a ghost record of writes, sends, and closes.
    pub log: Ghost<Seq<Entry>>,
}

impl DeferredBank {
    /// The cross-call invariant. Coupling ties the concrete fields to
    /// `replay(log)`; the `pending` arm is the BOOKKEEPING OF THE DEBT:
    /// with a receipt owed, the open segment holds exactly the first part
    /// of an `LDeposit(v)` -- balance advanced by `v`, Intent out,
    /// Receipt not yet.
    pub open spec fn inv(self) -> bool {
        let l = self.log@;
        let s = replay(l);
        let s0 = replay(l.take(last_boundary(l)));
        &&& self.balance as int == s.balance          // coupling: balance
        &&& emission_view(self.outbox@) == s.sent     // coupling: outbox
        &&& log_inv(l)                                // closed segments refine
        &&& match self.pending {
            None => fully_closed(l),
            Some(v) => {
                &&& v > 0
                &&& s.balance == s0.balance + v
                &&& s.sent == s0.sent.push(BMsg::Intent { amount: v as int })
            },
        }
    }

    pub fn open_account() -> (b: DeferredBank)
        ensures
            b.inv(),
            b.pending is None,
            b.balance == 0,
    {
        let b = DeferredBank {
            balance: 0,
            pending: None,
            outbox: Vec::new(),
            log: Ghost(Seq::<Entry>::empty()),
        };
        proof {
            lemma_empty_log_inv();
            assert(emission_view(b.outbox@) =~= Seq::<BMsg>::empty());
        }
        b
    }

    /// First part of the action: the balance write and the Intent. The
    /// segment stays OPEN across the return -- that is the whole trick.
    pub fn deposit(&mut self, v: u64)
        requires
            old(self).inv(),
            old(self).pending is None,
            old(self).balance + v <= u64::MAX,
        ensures
            self.inv(),
            self.balance == old(self).balance + v,
            v > 0 ==> self.pending == Some(v),
            v == 0 ==> self.pending is None,
    {
        if v == 0 {
            return ;
        }
        let ghost l0 = self.log@;
        let ghost ob0 = self.outbox@;
        self.balance = self.balance + v;
        self.log = Ghost(self.log@.push(Entry::SetBalance(self.balance as int)));
        proof {
            lemma_log_inv_push_non_close(l0, Entry::SetBalance(self.balance as int));
            // Before this call the log was fully closed, so the segment
            // this push opens starts at replay(l0).
            assert(l0.take(last_boundary(l0)) =~= l0);
        }
        let ghost l1 = self.log@;
        self.outbox.push(WireMsg::Intent(v));
        self.log = Ghost(self.log@.push(Entry::Send(BMsg::Intent { amount: v as int })));
        proof {
            lemma_log_inv_push_non_close(l1, Entry::Send(BMsg::Intent { amount: v as int }));
            lemma_emission_view_push(ob0, WireMsg::Intent(v));
        }
        self.pending = Some(v);
    }

    /// Second part of the action: the Receipt goes out, and the segment
    /// closes. The close is where the code owes its one real proof: the
    /// open segment (start state, current state) is one `LDeposit(v)`.
    pub fn flush(&mut self)
        requires
            old(self).inv(),
        ensures
            self.inv(),
            self.pending is None,
            self.balance == old(self).balance,
            log_inv(self.log@),
            fully_closed(self.log@),
    {
        if let Some(v) = self.pending {
            let ghost l0 = self.log@;
            let ghost ob0 = self.outbox@;
            self.outbox.push(WireMsg::Receipt(v));
            self.log = Ghost(self.log@.push(Entry::Send(BMsg::Receipt { amount: v as int })));
            proof {
                lemma_log_inv_push_non_close(l0, Entry::Send(BMsg::Receipt { amount: v as int }));
                lemma_emission_view_push(ob0, WireMsg::Receipt(v));
            }
            let ghost l1 = self.log@;
            proof {
                // The debt is settled: guard (v > 0 from inv), the balance
                // advanced by v since the segment start (inv's pending
                // arm), Intent out earlier, Receipt just now.
                assert(LDeposit(
                    replay(l1.take(last_boundary(l1))),
                    replay(l1),
                    v as int,
                ));
                lemma_log_inv_push_close(l1, v as int);
            }
            self.log = Ghost(self.log@.push(Entry::Close(v as int)));
            self.pending = None;
        }
    }
}

/// End to end. Between the two calls part of an `LDeposit` is in flight
/// -- with the Intent already on the wire -- and the log is PROVABLY not
/// fully closed: the state no `ensures` could express, carried by the
/// open segment instead. After `flush`, the entry theorem turns the log
/// into the spec-level conclusion.
pub fn demo() {
    let mut b = DeferredBank::open_account();
    b.deposit(5);
    proof {
        // Mid-flight: balance moved, Receipt owed. If the log were fully
        // closed, the open segment would be empty and the balance could
        // not differ from the segment start -- contradiction with +5.
        assert(!fully_closed(b.log@)) by {
            if last_boundary(b.log@) == b.log@.len() as int {
                assert(b.log@.take(last_boundary(b.log@)) =~= b.log@);
            }
        }
    }
    b.flush();
    proof {
        theorem_log_refines(b.log@);
    }
    assert(reachable(replay(b.log@)));
    assert(b.balance == 5);
}

} // verus!

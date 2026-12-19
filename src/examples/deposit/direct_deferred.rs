//! Case B', the escape hatch and its exact limit: a deferred
//! implementation that direct refinement can still handle -- by changing
//! the abstraction function -- and the boundary where the trick dies.
//!
//! This variant defers EVERYTHING observable: `deposit` only takes the
//! money (an internal write) and records the debt; `flush` prints both
//! the Intent and the Receipt. The naive abstraction still strands
//! `deposit`'s return mid-step (the balance moved). But `abs` is ours to
//! choose, and INTERNAL state can be rewound: subtract the owed deposit,
//!
//! ```text
//! abs.balance = balance - (the amount in pending, if any)
//! ```
//!
//! and `deposit` maps to ZERO spec steps (the write is rewound away)
//! while `flush` performs exactly one `LDeposit`. Every return lands on a
//! step boundary again and direct refinement goes through -- no log.
//!
//! Why this works HERE and only here: rewinding is a LIE the abstraction
//! tells about the concrete state, and it is a harmless lie exactly as
//! long as nothing it rewinds has been observed. The balance is private:
//! pretending the write has not happened contradicts no one. An EMITTED
//! MESSAGE is not: once the Intent is on the wire, an abstraction that
//! pretends it is not certifies a false emission history. So the trick
//! has a sharp boundary:
//!
//! - internal writes may spread across calls freely (rewind them);
//! - the action's OBSERVABLE outputs must all leave in ONE call.
//!
//! `bank.rs` crosses that boundary (the Intent goes out in `deposit`,
//! the Receipt in `flush`), and `no_direct.rs` PROVES no honest
//! abstraction function exists for it. The ghost log handles it anyway:
//! the log's open segment is bookkeeping, not an abstraction -- it may
//! hold a lone Intent without claiming any spec state contains it.

use crate::examples::deposit::direct::{
    emission_view, lemma_emission_view_push, wire_view, WireMsg,
};
use crate::examples::deposit::log::{lemma_reachable_init, lemma_reachable_step, reachable};
use crate::examples::deposit::spec::*;
use vstd::prelude::*;

verus! {

pub open spec fn pending_amount(p: Option<u64>) -> int {
    match p {
        Some(v) => v as int,
        None => 0,
    }
}

/// Same concrete shape as `bank::DeferredBank`, minus the ghost log --
/// and minus the early Intent: all emissions happen in `flush`.
pub struct DeferredBankDirect {
    pub balance: u64,
    pub pending: Option<u64>,
    pub outbox: Vec<WireMsg>,
}

impl DeferredBankDirect {
    /// The rewind abstraction: pretend the owed deposit has not happened.
    /// Note `sent` is passed through UNTOUCHED -- emissions are
    /// observable, so no honest abstraction may edit them.
    pub open spec fn abs(self) -> BankState {
        BankState {
            balance: self.balance as int - pending_amount(self.pending),
            sent: emission_view(self.outbox@),
        }
    }

    /// The invariant direct refinement still needs: the recorded debt is
    /// a genuine one (positive, covered by the balance).
    pub open spec fn inv(self) -> bool {
        match self.pending {
            Some(v) => v > 0 && v <= self.balance,
            None => true,
        }
    }

    pub fn open_account() -> (b: DeferredBankDirect)
        ensures
            b.inv(),
            b.pending is None,
            b.balance == 0,
            b.abs() == init_state(),
    {
        let b = DeferredBankDirect { balance: 0, pending: None, outbox: Vec::new() };
        proof {
            assert(emission_view(b.outbox@) =~= Seq::<BMsg>::empty());
        }
        b
    }

    /// ZERO spec steps: the balance write happens, and the abstraction
    /// function rewinds it away, so the abstract view does not move.
    /// Nothing observable leaves this call -- that is what keeps the
    /// rewind honest.
    pub fn deposit(&mut self, v: u64)
        requires
            old(self).inv(),
            old(self).pending is None,
            old(self).balance + v <= u64::MAX,
        ensures
            self.inv(),
            self.abs() == old(self).abs(),
            v > 0 ==> self.pending == Some(v),
    {
        if v == 0 {
            return ;
        }
        self.balance = self.balance + v;
        self.pending = Some(v);
    }

    /// ONE spec step (or zero if nothing was owed): the rewound write and
    /// BOTH emissions become visible in the abstract view at once, here.
    pub fn flush(&mut self)
        requires
            old(self).inv(),
        ensures
            self.inv(),
            self.pending is None,
            match old(self).pending {
                Some(v) => LDeposit(old(self).abs(), self.abs(), v as int),
                None => self.abs() == old(self).abs(),
            },
    {
        if let Some(v) = self.pending {
            let ghost ob0 = self.outbox@;
            self.outbox.push(WireMsg::Intent(v));
            self.outbox.push(WireMsg::Receipt(v));
            self.pending = None;
            proof {
                lemma_emission_view_push(ob0, WireMsg::Intent(v));
                lemma_emission_view_push(ob0.push(WireMsg::Intent(v)), WireMsg::Receipt(v));
            }
        }
    }
}

/// Same end-to-end fact as `bank::demo`, reached without a log.
pub fn demo() {
    let mut b = DeferredBankDirect::open_account();
    b.deposit(5);
    // Mid-flight the abstract view is FROZEN at the pre-step state: the
    // rewind hides the half-done work instead of accounting for it.
    assert(b.abs() == init_state());
    let ghost s_before = b.abs();
    b.flush();
    proof {
        lemma_reachable_init();
        lemma_reachable_step(s_before, b.abs(), 5int);
    }
    assert(reachable(b.abs()));
}

} // verus!

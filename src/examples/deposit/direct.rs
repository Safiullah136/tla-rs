//! Case A: the eager implementation. All three effects -- the balance
//! write and BOTH emissions -- happen inside one call, so DIRECT
//! refinement works: the whole proof is one `ensures` line and no log,
//! no coupling, no segment machinery is needed.
//!
//! Contrast with `bank.rs`: there the same action is split across two
//! calls (`deposit` takes the money and prints the Intent, `flush` prints
//! the Receipt), and no `ensures` on either call can state the debt:
//!
//! - `ensures self.abs() == old(self).abs()` -- false, the balance and
//!   the emission history both changed;
//! - `ensures LDeposit(old(self).abs(), self.abs(), v as int)` -- false,
//!   the Receipt has not gone out yet;
//! - "ensures half a Deposit" -- the spec has no such predicate.
//!
//! A per-call contract relates the two points a single call brackets;
//! an action that crosses the call boundary falls outside its vocabulary.
//! (`direct_deferred.rs` shows the rewind-alpha escape and its exact
//! limit; `no_direct.rs` proves the limit.)

use crate::examples::deposit::spec::*;
use vstd::prelude::*;

verus! {

/// Concrete wire format both implementations share.
pub enum WireMsg {
    Intent(u64),
    Receipt(u64),
}

pub open spec fn wire_view(m: WireMsg) -> BMsg {
    match m {
        WireMsg::Intent(a) => BMsg::Intent { amount: a as int },
        WireMsg::Receipt(a) => BMsg::Receipt { amount: a as int },
    }
}

/// The spec-level view of a concrete outbox: the abstraction helper both
/// implementations share. Emissions are OBSERVABLE: an abstraction that
/// misreports them certifies nothing, so every honest `abs` goes through
/// this function unmodified.
pub open spec fn emission_view(outbox: Seq<WireMsg>) -> Seq<BMsg> {
    outbox.map_values(|m: WireMsg| wire_view(m))
}

pub proof fn lemma_emission_view_push(outbox: Seq<WireMsg>, m: WireMsg)
    ensures
        emission_view(outbox.push(m)) == emission_view(outbox).push(wire_view(m)),
{
    assert(emission_view(outbox.push(m)) =~= emission_view(outbox).push(wire_view(m)));
}

pub struct EagerBank {
    pub balance: u64,
    pub outbox: Vec<WireMsg>,
}

impl EagerBank {
    /// The abstraction function: concrete state to spec state, directly.
    pub open spec fn abs(self) -> BankState {
        BankState { balance: self.balance as int, sent: emission_view(self.outbox@) }
    }

    pub fn open_account() -> (b: EagerBank)
        ensures
            b.abs() == init_state(),
            b.balance == 0,
    {
        let b = EagerBank { balance: 0, outbox: Vec::new() };
        proof {
            assert(emission_view(b.outbox@) =~= Seq::<BMsg>::empty());
        }
        b
    }

    /// Direct refinement in one line: this call IS the atomic action, so
    /// `old(self)` / `self` bracket exactly one spec step.
    pub fn deposit(&mut self, v: u64)
        requires
            v > 0,
            old(self).balance + v <= u64::MAX,
        ensures
            LDeposit(old(self).abs(), self.abs(), v as int),
    {
        let ghost ob0 = self.outbox@;
        self.balance = self.balance + v;
        self.outbox.push(WireMsg::Intent(v));
        self.outbox.push(WireMsg::Receipt(v));
        proof {
            lemma_emission_view_push(ob0, WireMsg::Intent(v));
            lemma_emission_view_push(ob0.push(WireMsg::Intent(v)), WireMsg::Receipt(v));
        }
    }
}

} // verus!

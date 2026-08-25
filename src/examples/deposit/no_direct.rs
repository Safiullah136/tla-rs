//! The impossibility proof: for the split-emission implementation
//! (`bank.rs`), direct refinement is not merely awkward -- NO honest
//! abstraction function exists, and this file proves it.
//!
//! The argument. An abstraction function `abs` maps each concrete state
//! to a spec state, and per-call contracts force every return point's
//! image to lie on a spec behavior. Emissions are observable, so an
//! honest `abs` must report the emission history as it is (an abstraction
//! that edits what was already put on the wire certifies a false I/O
//! history -- rewinding is only legal for PRIVATE state, see
//! `direct_deferred.rs`). Now:
//!
//! - the spec emits Intent and Receipt ATOMICALLY, so on every behavior,
//!   every Intent is immediately followed by its Receipt -- no reachable
//!   spec state has an emission history ending in a lone Intent
//!   (`lemma_reachable_no_dangling_intent`);
//! - but between `deposit` and `flush` the implementation's real emission
//!   history DOES end in a lone Intent.
//!
//! Hence no spec state whatsoever is an honest image of that return point
//! (`theorem_mid_state_has_no_abstraction`) -- whatever `abs` one writes.
//! This is stronger than "the three candidate ensures are false": the
//! fourth candidate (choose a cleverer `abs`) is now closed off too.
//!
//! `demo_no_abstraction` pins both halves to the same program point: at
//! `deposit(5)`'s return, every faithful abstraction is off every spec
//! behavior -- and the ghost log certifies that very moment anyway,
//! because the log is bookkeeping, not an abstraction: its open segment
//! HOLDS the lone Intent without claiming any spec state contains it;
//! the audit happens at `Close`, when the Receipt is out.

use crate::examples::deposit::bank::DeferredBank;
use crate::examples::deposit::direct::emission_view;
use crate::examples::deposit::log::*;
use crate::examples::deposit::spec::*;
use vstd::prelude::*;

verus! {

/// The spec-level emission discipline: a behavior never leaves an Intent
/// dangling (Intent and Receipt go out in the same atomic step).
pub open spec fn no_dangling_intent(sent: Seq<BMsg>) -> bool {
    sent.len() == 0 || !(sent.last() is Intent)
}

/// Every reachable spec state obeys the discipline.
pub proof fn lemma_reachable_no_dangling_intent(s: BankState)
    requires
        reachable(s),
    ensures
        no_dangling_intent(s.sent),
{
    let n = choose|n: nat| reachable_n(s, n);
    if n > 0 {
        let (prev, v) = choose|prev: BankState, v: int| #![auto]
            reachable_n(prev, (n - 1) as nat) && LDeposit(prev, s, v);
        // s.sent ends in ...push(Intent(v)).push(Receipt(v)): the last
        // element is a Receipt.
        assert(s.sent.last() == BMsg::Receipt { amount: v });
    }
}

/// THE IMPOSSIBILITY THEOREM: an emission history ending in a lone
/// Intent is carried by NO reachable spec state -- so a concrete return
/// point with that history has no honest abstract image at all, no
/// matter how the abstraction function is chosen.
pub proof fn theorem_mid_state_has_no_abstraction(sent: Seq<BMsg>)
    requires
        sent.len() > 0,
        sent.last() is Intent,
    ensures
        forall|s_abs: BankState| #![auto] s_abs.sent == sent ==> !reachable(s_abs),
{
    assert forall|s_abs: BankState| #![auto]
        s_abs.sent == sent implies !reachable(s_abs) by {
        if reachable(s_abs) {
            lemma_reachable_no_dangling_intent(s_abs);
        }
    }
}

/// Both halves at the same program point: between `deposit` and `flush`,
/// direct refinement has nowhere to stand, and the ghost log stands.
pub fn demo_no_abstraction() {
    let mut b = DeferredBank::open_account();
    b.deposit(5);
    proof {
        let e = emission_view(b.outbox@);
        // The real emission history at this return point ends in a lone
        // Intent (from the coupling and the open-segment bookkeeping).
        assert(e.last() is Intent);
        // So no spec state is an honest image of this moment: any
        // abstraction that reports emissions faithfully is off every
        // behavior of the spec, whatever it does with the private fields.
        theorem_mid_state_has_no_abstraction(e);
        assert(forall|s_abs: BankState| #![auto] s_abs.sent == e ==> !reachable(s_abs));
        // Yet the log certifies the very same moment: closed segments
        // refine, and the lone Intent sits in the OPEN segment, which
        // claims nothing until `Close`.
        assert(log_inv(b.log@));
    }
    b.flush();
}

} // verus!

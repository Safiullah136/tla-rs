//! The abstract spec: a bank that must issue a receipt with every deposit.
//!
//! TLA style: the network is a state variable (`sent`), and the single
//! action `LDeposit` changes balance AND network in one atomic step.
//! This file is the WHOLE spec -- everything else in the example is
//! machinery for relating implementations to it.

use vstd::prelude::*;

verus! {

pub enum BMsg {
    /// "Processing your deposit" -- printed the moment the money is taken.
    Intent { amount: int },
    /// The formal receipt.
    Receipt { amount: int },
}

/// Abstract state. `sent` is the sequence of receipts issued so far.
pub struct BankState {
    pub balance: int,
    pub sent: Seq<BMsg>,
}

pub open spec fn init_state() -> BankState {
    BankState { balance: 0, sent: Seq::<BMsg>::empty() }
}

/// THE spec: one atomic action, one guard, three effects -- one internal
/// (the balance) and two OBSERVABLE (two messages, emitted atomically:
/// every Intent is immediately followed by its Receipt in `sent`). The
/// atomicity across the effects is what the example is about.
pub open spec fn LDeposit(s: BankState, s2: BankState, v: int) -> bool {
    &&& v > 0                                       // guard
    &&& s2.balance == s.balance + v                 // effect 1: state
    &&& s2.sent == s.sent                           // effects 2+3: network
        .push(BMsg::Intent { amount: v })
        .push(BMsg::Receipt { amount: v })
}

} // verus!

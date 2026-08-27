//! The abstract spec, batch edition. Identical action to the `deposit`
//! example with ONE change: the network is a MULTISET, not a sequence.
//!
//! Why this is forced by batching, not a convenience: with several
//! deposits in flight, the concrete emission order is I5, I3, R5, R3,
//! while any serial execution of atomic deposits emits I5, R5, I3, R3.
//! A sequence-valued network distinguishes these, so even the FINAL
//! state after a batch would refine nothing. An unordered network (the
//! standard TLA modelling of a message-passing network) identifies them,
//! and the question correctly narrows to how the interleaved MIDDLE is
//! segmented -- which is the log extension's job (`log.rs`).

use vstd::multiset::*;
use vstd::prelude::*;

verus! {

pub enum BMsg {
    /// "Processing your deposit" -- printed the moment the money is taken.
    Intent { amount: int },
    /// The formal receipt.
    Receipt { amount: int },
}

/// Abstract state. `sent` is the multiset of messages ever emitted.
pub struct BankState {
    pub balance: int,
    pub sent: Multiset<BMsg>,
}

pub open spec fn init_state() -> BankState {
    BankState { balance: 0, sent: Multiset::<BMsg>::empty() }
}

/// One atomic action: one guard, one private effect, two observable
/// effects emitted atomically.
pub open spec fn LDeposit(s: BankState, s2: BankState, v: int) -> bool {
    &&& v > 0
    &&& s2.balance == s.balance + v
    &&& s2.sent == s.sent
        .insert(BMsg::Intent { amount: v })
        .insert(BMsg::Receipt { amount: v })
}

} // verus!

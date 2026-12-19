//! The abstract spec: deposits with acknowledgments, and settlement.
//!
//! `LSettle` is the point of this example: it TRANSFERS THE WHOLE CURRENT
//! BALANCE out and clears it (a merchant payout: the platform pays the
//! merchant everything accrued). Its effect is an absolute write --
//! `balance := 0` -- and the transferred amount reads the state. Unlike a
//! withdrawal (a delta) this cannot be recorded away: whether a deposit's
//! money is included in a settlement depends on their ORDER, so no
//! order-insensitive summary of a log exists, and the refinement proof
//! must move entries explicitly (`log.rs`).

use vstd::multiset::*;
use vstd::prelude::*;

verus! {

pub enum BMsg {
    /// Deposit acknowledgment.
    Ack { amount: int },
    /// Settlement payout.
    Transfer { amount: int },
}

pub struct BankState {
    pub balance: int,
    pub sent: Multiset<BMsg>,
}

pub open spec fn init_state() -> BankState {
    BankState { balance: 0, sent: Multiset::<BMsg>::empty() }
}

pub open spec fn LDeposit(s: BankState, s2: BankState, v: int) -> bool {
    &&& v > 0
    &&& s2.balance == s.balance + v
    &&& s2.sent == s.sent.insert(BMsg::Ack { amount: v })
}

/// Pay out everything, atomically: emit the transfer AND clear.
pub open spec fn LSettle(s: BankState, s2: BankState) -> bool {
    &&& s2.balance == 0
    &&& s2.sent == s.sent.insert(BMsg::Transfer { amount: s.balance })
}

pub open spec fn LNext(s: BankState, s2: BankState) -> bool {
    ||| exists|v: int| #![auto] LDeposit(s, s2, v)
    ||| LSettle(s, s2)
}

} // verus!

//! # The settle example: where entry swap becomes unavoidable
//!
//! Third rung of the ladder. In [`super::deposit_batch`] every entry pair
//! commuted (deltas + multiset inserts), so serialization needed no swaps
//! -- replay factored through an order-free summary and any close order
//! was legal. This module adds ONE action that kills that shortcut:
//!
//! ```text
//! LSettle:  emit Transfer(balance)  /\  balance := 0     (merchant payout)
//! ```
//!
//! `balance := 0` is an ABSOLUTE write. It cannot be recorded away:
//! whether a deposit's money is included in a sweep depends on their
//! order ([Add 5; Settle] transfers 5, [Settle; Add 5] transfers 0 --
//! `log::lemma_add_settle_no_commute`). Reads can be tamed by recording
//! the observed value (the settle entry does record its amount); writes
//! cannot. So no order-insensitive image of the log exists, and the
//! serialization proof must move entries EXPLICITLY:
//!
//! - the mover table ([`log::lemma_apply_mover_commute`]): `Send`/`Close`
//!   commute with everything; `Add` and `Settle` are non-movers;
//! - the swap loop ([`log::lemma_mover_past_block`]): one mover bubbled
//!   across a block, one adjacent exchange per induction step -- the
//!   operation the previous examples never performed;
//! - the forced order: the serial position of each action is dictated by
//!   its non-mover's real position in the log. Closes are no longer
//!   free to serialize in any order.
//!
//! The settle entry records the amount actually swept; `settle_accurate`
//! pins the record to the balance at its true position, and the peel
//! transfers it to the serial position because movers are balance-neutral.
//!
//! [`bank::demo`] runs the canonical race: deposit lands, the sweep takes
//! its money BEFORE the ack goes out, the ack follows. The theorem
//! serializes it as deposit-then-settle -- the only order the data
//! permits -- bubbling the ack left across the sweep.
//!
//! The theorem's conclusion comes in full-trajectory form:
//! [`log::serialized`] materializes the serial witness (groups
//! concatenated in anchor order -- what a runtime validator would hand
//! back as "your interleaved execution is equivalent to this serial
//! history"), and [`log::serial_trace`] is the interleaved counterpart
//! of the contiguous world's `trace_of`: one state per action in SERIAL
//! order. Its interior states are logical time -- with interleaving they
//! may never have existed at any real moment (the mid-state "balance 5
//! with ack sent" of the serialized deposit-then-settle story never
//! occurred: the ack really went out after the sweep).
//!
//! What would NOT refine (and correctly fails here): a deposit whose
//! non-mover entries straddle a sweep -- e.g. two `Add`s of one group
//! with a `Settle` between them. No serialization exists; `log_inv`'s
//! exact shapes reject the log. The commutative world of
//! `deposit_batch` had no such refusable interleavings; this one does,
//! which is exactly what makes it the honest specimen for conditional
//! serializability.

pub mod bank;
pub mod log;
pub mod spec;

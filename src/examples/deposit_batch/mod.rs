//! # The batch example: extending the ghost log to interleaved actions
//!
//! Follow-up to [`super::deposit`]: there, at most one action was in
//! flight and the open segment was a contiguous log suffix. Here the
//! implementation batches -- `deposit` may be called repeatedly before
//! `flush` settles all owed receipts -- so SEVERAL actions are open at
//! once and their log entries genuinely interleave. This is the M-to-N
//! case the single-open-segment discipline deferred, and this module is
//! the "entry swap" extension that covers it.
//!
//! Three coordinated changes ([`spec`], [`log`]):
//!
//! 1. **Unordered network.** The spec's `sent` becomes a multiset.
//!    Batching reorders emissions ACROSS actions (I5, I3, R5, R3 versus
//!    the serial I5, R5, I3, R3), so a sequence-valued network would
//!    reject even the final state. TLA networks are sets anyway; the
//!    sequence in the single-flight example was a toy simplification.
//! 2. **Group-tagged delta entries.** Every entry names its action
//!    instance, and writes are recorded as deltas (`Add(g, v)`), not
//!    absolute values -- an absolute write would bake other in-flight
//!    groups' effects into this group's entry. Commutability is designed
//!    into the entry vocabulary, not proved after the fact. A segment is
//!    now the PROJECTION of the log onto one group.
//! 3. **Serialization instead of contiguity.** The recorded log is never
//!    modified (it stays the ground truth instrumentation wrote). The
//!    "swap" happens ghost-side, packaged as erasure factorization
//!    (`log::lemma_erase_facts`): since every entry pair commutes at the
//!    replay level, one group's effect factors out of the fold wholesale
//!    -- the adjacent-transposition (Lipton mover) argument run as a
//!    single induction. The theorem (`log::theorem_log_refines`) peels
//!    one closed group per step: any interleaving of individually-
//!    refining closed groups replays to a spec-reachable state.
//!
//! What the implementation newly owes ([`bank`]): group-id bookkeeping
//! (`pending[i]`'s group is `gbase + i` -- an annotation, not a proof),
//! and a loop invariant in `flush` splitting settled from still-open
//! groups. The per-group closing obligation is UNCHANGED from the
//! single-flight example: this group's accumulated effect is one
//! `LDeposit`. One flush call closes N interleaved groups.
//!
//! Honest scope note: in this specimen every entry pair commutes
//! unconditionally (int deltas + multiset inserts) and the guard
//! (`v > 0`) is state-independent. A protocol-grade version adds the two
//! things this hides: CONDITIONAL commutation (disjoint footprints,
//! per-key map deltas -- side conditions mostly discharged by SMT) and
//! rely-guarantee STABILITY of guards under other groups' effects (e.g.
//! a quorum count only grows) -- the one genuinely new piece of
//! implementation-side reasoning that interleaving costs.

pub mod bank;
pub mod log;
pub mod spec;

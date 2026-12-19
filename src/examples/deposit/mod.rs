//! # The deposit example: when direct refinement works, and when it CANNOT
//!
//! The smallest specimen that separates direct refinement from the
//! ghost-log method. The spec ([`spec`]) has ONE atomic action with one
//! private effect and two OBSERVABLE ones:
//!
//! ```text
//! LDeposit(v):  v > 0  /\  balance' = balance + v
//!                      /\  sent' = sent + [Intent(v), Receipt(v)]
//! ```
//!
//! Atomicity across the effects is the whole point: on every spec
//! behavior, an Intent is immediately followed by its Receipt.
//!
//! Direct refinement = choose an abstraction function `abs` + write a
//! per-call `ensures` ("this call is 0 or 1 spec steps") for every
//! function. Whether it works hinges entirely on whether a good `abs`
//! exists. The four cases:
//!
//! ## Case A — eager: naive `abs` works ([`direct`])
//!
//! All effects inside one call; every return lands on a step boundary;
//! the refinement contract is a single line.
//!
//! ## Case B' — deferred, emissions together: rewind `abs` works
//! ([`direct_deferred`])
//!
//! `deposit` only takes the money (private write) and records the debt;
//! `flush` emits BOTH messages. The naive `abs` strands `deposit`'s
//! return mid-step, but rewinding the PRIVATE state
//! (`abs.balance = balance - pending`) freezes the abstract view until
//! `flush`, where the whole step happens at once. Rewinding is a lie the
//! abstraction tells, and it is harmless exactly as long as nothing it
//! rewinds has been observed.
//!
//! ## Case B — deferred, emissions SPLIT: no `abs` exists
//! ([`bank`], proved in [`no_direct`])
//!
//! `deposit` takes the money and puts the Intent ON THE WIRE; `flush`
//! sends the Receipt. Between the calls the real emission history ends in
//! a lone Intent -- and no reachable spec state carries such a history,
//! so every abstraction that reports emissions faithfully (which honesty
//! demands: the wire was observed) has NOWHERE to map that return point.
//! Not "the ensures is hard to write": machine-checked impossible
//! ([`no_direct::theorem_mid_state_has_no_abstraction`]). Internal state
//! can be rewound; an emitted message cannot.
//!
//! ## The ghost log handles Case B ([`log`], [`bank`])
//!
//! The log is bookkeeping, not an abstraction: it never claims the
//! mid-state has a spec image. `deposit` appends its write and its send
//! and leaves the segment OPEN across the return; `flush` appends the
//! Receipt and closes the segment; only at `Close` is the segment audited
//! against `LDeposit` (only boundary states need be spec-legal). The
//! entry theorem ([`log::theorem_log_refines`]) then converts any fully
//! closed log satisfying the log invariant into the spec-level
//! conclusion. The spec is never modified.
//!
//! Correspondence with the full Raft development:
//! `spec.rs` ~ `protocol/Raft/raft.rs` (atomic actions),
//! `log.rs` ~ `protocol/Raft/ghost_log.rs` (entries/replay/segments/theorem),
//! `bank.rs` ~ `implementation/Raft/ghost_log_exp.rs` (instrumented impl).
//! Trimmed relative to the full method: no Recv/Tick openers or
//! well-formedness layer (trigger binding), and the network is a state
//! variable rather than a separate `sends_between` output.

pub mod bank;
pub mod direct;
pub mod direct_deferred;
pub mod log;
pub mod no_direct;
pub mod spec;

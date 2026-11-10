//! [O9] Spec subsumption: `raft-rs spec ⊑ RaftOR` (docs/ghost-log/openraft/roadmap.md §4 O9).
//!
//! RaftOR (`protocol::RaftOR`) is the copy of the raft-rs spec (`protocol::Raft`) widened for openraft (S2–S9,
//! `docs/ghost-log/spec/openraft-spec.md`). This module shows that every widening is one: a behavior of the
//! raft-rs spec lifts to a behavior of RaftOR under a state map that keeps every raft-rs field and chooses
//! RaftOR's four history variables (`accepted`, `durable_len`, `sent_len`, `conf_committed`) along the way, with
//! `conf_eager = false` (raft-rs's at-commit discipline). Each raft-rs step is one RaftOR step, preceded by an
//! `LFlush` where RaftOR asks for a durable log (a campaign, a commit the leader vouches for): raft-rs's log is
//! durable with every change, which RaftOR's flush step expresses.
//!
//! - `map`: the type lift (raft-rs's types are separate from RaftOR's), the state map and its inverse.
//! - `lifts`: the spec's helper functions commute with the lift.
//! - `actions` (elections, the leader's side), `follower`, `reads`, `members`: one lemma per raft-rs action: the
//!   lifted step is a RaftOR step with the lifted messages.
//! - `sim`: the simulation relation and the lift of the initial state.
//! - `node`: one raft-rs step of a node lifts to a RaftOR action (after a flush where RaftOR asks for one), and
//!   what the step tells about the lift (`node_step_ok`).
//! - `step`: one distributed raft-rs step lifts to one or two RaftOR steps that keep the relation; the hypothesis
//!   `clean_step` (T1: no step addresses its own node).
//! - `behavior`: the theorem `theorem_subsumption` (every prefix of a clean raft-rs behavior lifts to a valid RaftOR
//!   behavior ending in relation with its last state) and `theorem_subsumption_safety` (RaftOR's safety invariant at
//!   the lift).
//! - `plus` [B45, M2b]: Raft⁺, raft-rs's distributed model with crashes and early sends (durable lengths, flush and
//!   restart steps, RaftOR's guards on a campaign and on the leader's own count).
pub mod map;
pub mod lifts;
pub mod actions;
pub mod follower;
pub mod reads;
pub mod members;
pub mod sim;
pub mod node;
pub mod step;
pub mod behavior;
pub mod plus;
pub mod plus_node;
pub mod plus_step;
pub mod plus_embed;
pub mod plus_facts;

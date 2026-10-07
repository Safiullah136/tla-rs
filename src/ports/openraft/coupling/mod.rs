//! [O4] The ghost log and the coupling of the openraft port to the RaftOR spec
//! (docs/ghost-log/openraft/coupling.md). Port-own and hand-written: nothing here is seeded.
//!
//!   rank   the static node set as the spec's index space (K1); the ballot encoding `enc`
//!   gstate the ghost state on `RaftState` and the ghost operations (raft-rs A3's, over `RaftState`)
//!   view   the state view `α`, the shadow log's agreement with the log ids, `inv`, and `ghost_init`

pub mod rank;
pub mod gstate;
pub mod view;

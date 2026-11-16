//! [DL0] The Delta Lake commit protocol (docs/ghost-log/delta-rs/roadmap.md §3; spec.md): model and safety.
pub mod model;
pub mod safety;
pub mod live;
pub mod compose;
pub mod ghost_log;
pub mod content;
pub mod dist; // [DL7-1] the store and the writers as nodes that exchange messages (the distributed spec)
pub mod dist_compose; // [DL7-1, DL7-5] the distributed invariant, the library's composition and run theorem, safety
pub mod dist_log; // [DL7-2] a writer's log operations (learn, attempt, tell) through the log's handle

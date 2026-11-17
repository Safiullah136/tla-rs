//! [DL2] The coupling of the delta-rs port to the Delta spec (docs/ghost-log/delta-rs/coupling.md): the views of
//! concrete actions (`views.rs`), the abstraction to `src/protocol/Delta` and the conflict checker's soundness.
pub mod views;
pub mod checker;
pub mod store;
pub mod history;
pub mod landing;
pub mod compose;
pub mod writer; // [DL7-2] the writer's ghost log beside the store's view: the abstraction, lands => guar, the two record points
pub mod dist_bridge; // [DL7-3, DL7-5] the run-model bridge and the end-to-end theorem against the distributed spec

//! [DL2] The coupling of the delta-rs port to the Delta spec (docs/ghost-log/delta-rs/coupling.md): the views of
//! concrete actions (`views.rs`), the abstraction to `src/protocol/Delta` and the conflict checker's soundness.
pub mod views;
pub mod checker;
pub mod store;
pub mod history;
pub mod landing;
pub mod compose;

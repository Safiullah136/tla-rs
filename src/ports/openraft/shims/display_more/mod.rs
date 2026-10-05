//! [O1] Crate root of the display-more 0.2.6 shim (port's own): mirrors
//! `src/lib.rs` without `display_unix_epoch` (chrono-dependent, not reached).
//! The module bodies are seeded verbatim by scripts/port_seed_openraft.py.
mod display_btreeset;
mod display_into_iter;
mod display_iterator_options;
pub mod display_option;
mod display_result;
pub mod display_slice;

pub use display_btreeset::DisplayBTreeSet;
pub use display_btreeset::DisplayBTreeSetExt;
pub use display_into_iter::DisplayIntoIter;
pub use display_option::DisplayDebugOptionExt;
pub use display_option::DisplayOptionExt;
pub use display_result::DisplayResultExt;
pub use display_slice::DisplaySliceExt;

//! [O1] Crate root of the validit 0.2.6 shim (port's own): mirrors `src/lib.rs`
//! without the `bench` feature and the tests. The module bodies are seeded
//! verbatim by scripts/port_seed_openraft.py; the macros are reached by path,
//! so `macros.rs` ends with a `pub(crate) use` the seed script appends.
pub mod macros;

mod valid;
mod validate;
mod validate_ext;
mod validate_impl;

pub use valid::Valid;
pub use validate::Validate;
pub use validate_ext::ValidateExt;

pub(crate) use macros::{be_true, equal, greater, greater_equal, less, less_equal};

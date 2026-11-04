//! [DL1] The delta-rs commit path, ported (docs/ghost-log/delta-rs/roadmap.md §6, port-audit.md): the conflict
//! checker, the protocol checker, the commit loop and the committer of delta-rs at the pin of
//! third_party/delta-rs.lock.
//!
//! The four ported files (`kernel/transaction/{conflict_checker,protocol,mod}.rs`, `logstore/committer.rs`) are
//! seeded by scripts/port_seed_deltars.py; the rest of this tree is the port's own. It mirrors the paths of the
//! delta-rs items the ported files name (`crate::kernel`, `crate::logstore`, `crate::protocol`, `crate::table`,
//! `crate::errors`, `crate::delta_datafusion`), so that every `use crate::X` of a ported file becomes
//! `use crate::ports::deltars::X` and nothing else (T9-import). External crates (delta_kernel, object_store,
//! datafusion, tracing, serde_json, bytes) are shims with the surface the ported files use (`shims/`, T1).
//!
//! Host boundary (roadmap §2): the object store, listing, snapshot replay, DataFusion's predicate evaluation and
//! the JSON encoding of a commit are trusted, each behind one function of the port's own files.
#![allow(unused_imports, dead_code, non_camel_case_types, unused_variables, unused_mut)]

pub mod shims;
pub mod errors;
pub mod kernel;
pub mod logstore;
pub mod protocol;
pub mod table;
pub mod delta_datafusion;
pub mod coupling;

pub use errors::{DeltaResult, DeltaTableError};

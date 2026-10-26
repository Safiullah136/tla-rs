//! [D6] Not ported: timely `src/dataflow/channels/pact.rs` (the parallelization contracts, which
//! allocate a channel's push and pull endpoints through the worker's allocator). The trait, as
//! `builder_rc` / `builder_raw` name it, comes from `shims::dataflow::pact` (T30).

pub use crate::ports::timely::shims::dataflow::pact::*;

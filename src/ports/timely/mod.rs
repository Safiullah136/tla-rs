//! [D1] The port of timely-dataflow's progress tracking (pinned at
//! third_party/timely.lock; plan: docs/ghost-log/timely/roadmap.md). This
//! file mirrors the slice of timely `src/lib.rs` the progress module reaches:
//! the module tree (`order`, `progress`) and the two items `ExchangeData`
//! and `Bincode`, which live in `shims.rs` here.
//!
//! Module bodies are seeded verbatim from the original by
//! scripts/port_seed_timely.py (import re-anchoring and dropping external
//! derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md and measured by
//! scripts/port_diff_timely.sh. One file is the port's own: `shims.rs`,
//! which supplies the external crates (columnar, smallvec, serde,
//! itertools, columnation) and the timely modules the port does not carry
//! (logging, communication, scheduling, worker) as the smallest surface the
//! ported sources touch (T1 / T9 / T10 / T11 / T13 / T14).
//!
//! Verus treats everything outside `verus!` as external, so at D1 the port
//! is compiled by rustc only; D2 brings modules into the verified region.

#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
#![allow(unused_mut)]
#![allow(clippy::all)]

pub mod shims;
pub mod order;
pub mod progress;

pub use shims::{Bincode, ExchangeData};
pub use order::PartialOrder;

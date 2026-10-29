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
//! was compiled by rustc only; D2 brings modules into the verified region
//! one by one (the ledger: port-audit.md §4.3).

#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
#![allow(unused_mut)]
#![allow(clippy::all)]

// [D2] The panic family, shadowed textually for every module below (the
// raft-rs A2 pattern): the same runtime behaviour (abort), expressed in
// Verus-supported terms, and routed through `shims::panic::abort`, which
// carries `requires false`. Reaching one inside the verified region is a
// proof failure: every assertion and panic of the original is an obligation
// ("prove or find", roadmap §1 D2). `debug_assert*` keep std's semantics
// (checked when debug assertions are compiled in; verification runs at
// opt-level 0, so the verifier sees them).
macro_rules! assert {
    ($c:expr $(,)?) => { if !($c) { crate::ports::timely::shims::panic::abort("assertion failed") } };
    ($c:expr, $msg:expr $(, $($arg:tt)*)?) => { if !($c) { crate::ports::timely::shims::panic::abort($msg) } };
}
macro_rules! assert_eq {
    ($a:expr, $b:expr $(, $($arg:tt)*)?) => { if !($a == $b) { crate::ports::timely::shims::panic::abort("assertion failed: left == right") } };
}
macro_rules! assert_ne {
    ($a:expr, $b:expr $(, $($arg:tt)*)?) => { if !($a != $b) { crate::ports::timely::shims::panic::abort("assertion failed: left != right") } };
}
macro_rules! debug_assert {
    ($($t:tt)*) => { if cfg!(debug_assertions) { assert!($($t)*) } };
}
macro_rules! debug_assert_eq {
    ($($t:tt)*) => { if cfg!(debug_assertions) { assert_eq!($($t)*) } };
}
macro_rules! debug_assert_ne {
    ($($t:tt)*) => { if cfg!(debug_assertions) { assert_ne!($($t)*) } };
}
macro_rules! unreachable {
    ($($t:tt)*) => { crate::ports::timely::shims::panic::abort("internal error: entered unreachable code") };
}
macro_rules! unimplemented {
    ($($t:tt)*) => { crate::ports::timely::shims::panic::abort("not implemented") };
}
macro_rules! panic {
    ($msg:expr $(, $($arg:tt)*)?) => { crate::ports::timely::shims::panic::abort($msg) };
    () => { crate::ports::timely::shims::panic::abort("explicit panic") };
}

pub mod shims;
pub mod order;
pub mod progress;
pub mod alpha;
pub mod surface; // [A16] the audit surface: views, scope (the laws), coupling, bindings, the trusted manifest
pub mod refine;
pub mod glog; // [R1, R7 2026-10-16] the bridge to the worker's ghost log (protocol-side: `protocol::Timely::ghost_log`)
pub mod outputs;
pub mod acyclic;
pub mod outview;
pub mod dataflow;

pub use shims::{Bincode, ExchangeData};
// [D6] timely `lib.rs`: the container crate's re-exports and the two composite traits.
pub use shims::{container, bytes};
pub use shims::container::Accountable;
/// A composite trait for types usable as containers in timely dataflow.
pub trait Container: Accountable + Default + 'static { }
impl<C: Accountable + Default + 'static> Container for C { }
/// A composite trait for types usable as container builders in timely dataflow.
pub trait ContainerBuilder: container::ContainerBuilder<Container: Container> + Default + 'static {}
impl<CB: container::ContainerBuilder<Container: Container> + Default + 'static> ContainerBuilder for CB {}
pub use order::PartialOrder;

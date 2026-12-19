//! [N1] The port of smoltcp's TCP socket (pinned at third_party/smoltcp.lock; plan:
//! docs/ghost-log/smoltcp/roadmap.md). This file mirrors the slice of smoltcp `src/lib.rs` the TCP
//! socket reaches: the module tree (`rand`, `time`, `storage`, `wire`, `socket`) and the logging
//! macros of `src/macros.rs`.
//!
//! Module bodies are seeded from the original by scripts/port_seed_smoltcp.py (import re-anchoring,
//! feature resolution, test modules not carried); every further edit is logged in
//! docs/ghost-log/smoltcp/port-audit.md and measured by scripts/port_diff_smoltcp.sh. The port's own
//! files are this one, `shims.rs`, `socket/mod.rs` and `wire/mod.rs`: they supply what the ported
//! sources touch outside the socket (the interface's `Context`, the IP layer, `managed`, `phy`,
//! `config`) as the smallest faithful surface.
//!
//! Verus treats everything outside `verus!` as external, so at N1 the port is compiled by rustc only;
//! N2 brings modules into the verified region one by one.

#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_variables)]
#![allow(unused_mut)]
#![allow(unused_macros)]
#![allow(clippy::all)]

// From smoltcp `src/macros.rs`: the variant compiled without the `log` and `defmt` features (both
// off in the pinned feature set), so logging evaluates its arguments and does nothing else.
macro_rules! net_log {
    ($level:ident, $($arg:expr),*) => {{ $( let _ = $arg; )* }}
}
macro_rules! net_trace {
    ($($arg:expr),*) => (net_log!(trace, $($arg),*));
}
macro_rules! net_debug {
    ($($arg:expr),*) => (net_log!(debug, $($arg),*));
}

// [N2] The panic family, shadowed textually for every module below (the raft-rs A2 and Timely D2
// pattern): the same runtime behaviour (abort), routed through `shims::panic::abort`, which carries
// `requires false`. Reaching one inside the verified region is a proof failure: every assertion and
// panic of the original is an obligation, and one that cannot be proved goes to the failure log
// (roadmap §6). `debug_assert*` keep std's semantics (checked when debug assertions are compiled in;
// verification runs at opt-level 0, so the verifier sees them).
macro_rules! assert {
    ($c:expr $(,)?) => { if !($c) { crate::ports::smoltcp::shims::panic::abort("assertion failed") } };
    ($c:expr, $msg:expr $(, $($arg:tt)*)?) => { if !($c) { crate::ports::smoltcp::shims::panic::abort($msg) } };
}
macro_rules! assert_eq {
    ($a:expr, $b:expr $(, $($arg:tt)*)?) => { if !($a == $b) { crate::ports::smoltcp::shims::panic::abort("assertion failed: left == right") } };
}
macro_rules! debug_assert {
    ($($t:tt)*) => { if cfg!(debug_assertions) { assert!($($t)*) } };
}
macro_rules! debug_assert_eq {
    ($($t:tt)*) => { if cfg!(debug_assertions) { assert_eq!($($t)*) } };
}
macro_rules! unreachable {
    ($($t:tt)*) => { crate::ports::smoltcp::shims::panic::abort("internal error: entered unreachable code") };
}
macro_rules! panic {
    ($msg:expr $(, $($arg:tt)*)?) => { crate::ports::smoltcp::shims::panic::abort($msg) };
    () => { crate::ports::smoltcp::shims::panic::abort("explicit panic") };
}

pub mod shims;
pub mod rand;
pub mod time;
pub mod storage;
pub mod wire;
pub mod socket;

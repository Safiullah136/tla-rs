//! Dependency shims for the raft-rs port (audit doc §2, classes T1/T9).
//!
//! raft-rs pulls in `slog`, `rand`, `fail`, `raft-proto`, `fxhash`,
//! `getset`, `thiserror`, `bytes` and `itertools`. The verified crate is
//! std-only, so each is replaced here by the smallest surface the ported
//! sources actually touch, keeping every call site verbatim. Import lines
//! are re-anchored to this module by scripts/port_seed.py (counted per
//! file in the ledger); nothing else changes.
//!
//! - `slog`: `Logger` is a unit value; the logging macros expand to
//!   nothing (T1: 87 call sites / 501 lines stay in place, dead).
//! - `rand`: `rng().random_range(a..b)` is a process-global xorshift --
//!   any value in the range is admissible (election-timeout jitter).
//! - `fail`: `fail_point!` expands to nothing.
//! - `raft_proto`: re-exports `eraftpb` and its helpers.

pub mod slog {
    /// Unit logger: keeps `logger: Logger` fields and `&Logger` parameters.
    #[derive(Clone, Debug, Default)]
    pub struct Logger;

    impl Logger {
        pub fn new(&self, _kv: ()) -> Logger { Logger }
        pub fn root(_drain: (), _kv: ()) -> Logger { Logger }
    }

    // Each expands to `()` so call sites work in statement and expression
    // position alike (raft-rs uses `_ => info!(...)` match arms).
    macro_rules! o { ($($t:tt)*) => { () }; }
    macro_rules! trace { ($($t:tt)*) => { () }; }
    macro_rules! debug { ($($t:tt)*) => { () }; }
    macro_rules! info { ($($t:tt)*) => { () }; }
    macro_rules! error { ($($t:tt)*) => { () }; }
    macro_rules! crit { ($($t:tt)*) => { () }; }
    pub(crate) use {crit, debug, error, info, o, trace};
    // `warn` cannot be re-exported by `use` (it collides with the built-in
    // `#[warn]` attribute); it is defined textually in mod.rs instead, ahead
    // of the module declarations, and dropped from raft.rs's import list.
}

pub mod rand {
    use std::ops::Range;
    use std::sync::atomic::{AtomicU64, Ordering};

    static STATE: AtomicU64 = AtomicU64::new(0x9E37_79B9_7F4A_7C15);

    pub struct ThreadRng;

    pub fn rng() -> ThreadRng { ThreadRng }

    pub trait Rng {
        fn random_range(&mut self, r: Range<usize>) -> usize;
    }

    impl Rng for ThreadRng {
        /// xorshift64*; uniform enough for timeout jitter, no dependency.
        fn random_range(&mut self, r: Range<usize>) -> usize {
            let mut x = STATE.load(Ordering::Relaxed);
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            STATE.store(x, Ordering::Relaxed);
            let v = x.wrapping_mul(0x2545_F491_4F6C_DD1D);
            let span = (r.end - r.start) as u64;
            r.start + (v % span) as usize
        }
    }
}

pub mod fail {
    macro_rules! fail_point { ($($t:tt)*) => { () }; }
    pub(crate) use fail_point;
}

pub mod raft_proto {
    pub use crate::ports::raftrs::eraftpb;
    pub use crate::ports::raftrs::eraftpb::{
        conf_state_eq, new_conf_change_single, ConfChangeI,
    };
    pub mod protocompat {
        pub use crate::ports::raftrs::eraftpb::{PbError, PbMessage, PbMessageExt};
    }
    pub mod prelude {
        pub use crate::ports::raftrs::eraftpb::{
            ConfChange, ConfChangeSingle, ConfChangeTransition, ConfChangeType, ConfChangeV2,
            ConfState, Entry, EntryType, HardState, Message, MessageType, Snapshot,
            SnapshotMetadata,
        };
    }
}

//! Port of timely-dataflow `timely/src/dataflow/channels/pushers/mod.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

pub use self::tee::{Tee, TeeHelper};
pub use self::exchange::Exchange;
pub use self::counter::Counter;

pub mod tee;
pub mod exchange;
pub mod counter;
pub mod progress;

/// An output pusher which validates capabilities, records progress, and tees output.
pub type Output<T, C> = progress::Progress<T, counter::Counter<T, tee::Tee<T, C>>>;
/// An output session that will flush the output when dropped.
pub type OutputSession<'a, T, C> = progress::ProgressSession<'a, T, C, counter::Counter<T, tee::Tee<T, C>>>;

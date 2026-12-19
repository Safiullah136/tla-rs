//! [O1] Port of openraft `display_ext/display_instant.rs` (port's own copy;
//! T1). The original formats an `Instant` as a wall-clock time through
//! `chrono`, which this crate does not carry. Everything is verbatim except
//! the formatting block of `fmt`, where the four `chrono` `format` calls are
//! replaced by the `Debug` rendering of the same `SystemTime` (lines marked
//! `// T1`). The value is only ever interpolated into log messages, which the
//! `tracing` shim compiles out, and into `Display` impls of protocol state.
use std::fmt;

use crate::ports::openraft::Instant;

pub(crate) struct DisplayInstant<'a, T, const SIMPLE: bool = true, const LOCAL: bool = true>(pub &'a T);

impl<'a, T, const SIMPLE: bool, const LOCAL: bool> DisplayInstant<'a, T, SIMPLE, LOCAL> {
    #[allow(dead_code)]
    pub fn full(self) -> DisplayInstant<'a, T, false, LOCAL> {
        DisplayInstant(self.0)
    }

    #[allow(dead_code)]
    pub fn simple(self) -> DisplayInstant<'a, T, true, LOCAL> {
        DisplayInstant(self.0)
    }

    #[allow(dead_code)]
    pub fn local(self) -> DisplayInstant<'a, T, SIMPLE, true> {
        DisplayInstant(self.0)
    }

    #[allow(dead_code)]
    pub fn utc(self) -> DisplayInstant<'a, T, SIMPLE, false> {
        DisplayInstant(self.0)
    }
}

impl<T, const SIMPLE: bool, const LOCAL: bool> fmt::Display for DisplayInstant<'_, T, SIMPLE, LOCAL>
where T: Instant
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sys_t = {
            let sys_now = std::time::SystemTime::now();
            let now = T::now();

            if &now >= self.0 {
                let d = now - *self.0;
                sys_now - d
            } else {
                let d = *self.0 - now;
                sys_now + d
            }
        };

        // T1: the original renders `sys_t` through chrono (`%H:%M:%S%.6f`, or the
        // full ISO form when !SIMPLE, in local or UTC time); here it is the
        // `Debug` form of the `SystemTime`.
        let _ = (SIMPLE, LOCAL); // T1
        write!(f, "{:?}", sys_t) // T1
    }
}

pub(crate) trait DisplayInstantExt<'a, T> {
    fn display(&'a self) -> DisplayInstant<'a, T, true>;
}

impl<T> DisplayInstantExt<'_, T> for T
where T: Instant
{
    fn display(&self) -> DisplayInstant<'_, T, true> {
        DisplayInstant(self)
    }
}

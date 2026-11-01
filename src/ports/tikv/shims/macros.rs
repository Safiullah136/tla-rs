//! The macros the ported code invokes unqualified (T9-import): TiKV's `box_err!` (tikv_util), the
//! `fail` crate's `fail_point!` (a no-op without the `failpoints` feature, as in a release TiKV), and
//! slog's logging macros (no-ops: the port has no logger).
macro_rules! box_err {
    ($e:expr) => ({
        use std::error::Error;
        let e: Box<dyn Error + Sync + Send> = format!("[{}:{}]: {}", file!(), line!(),  $e).into();
        e.into()
    });
    ($f:tt, $($arg:expr),+) => ({
        box_err!(format!($f, $($arg),+))
    });
}

macro_rules! fail_point {
    ($name:expr) => {{}};
    ($name:expr, $e:expr) => {{}};
    ($name:expr, $cond:expr, $e:expr) => {{}};
}

macro_rules! error { ($($t:tt)*) => {{}}; }
macro_rules! warn { ($($t:tt)*) => {{}}; }
macro_rules! info { ($($t:tt)*) => {{}}; }
macro_rules! debug { ($($t:tt)*) => {{}}; }
macro_rules! trace { ($($t:tt)*) => {{}}; }

// [T2-3] `smallvec![]`: an empty `SmallVec` (the scheduler's task context starts with no woken-up requests)
macro_rules! smallvec {
    () => { $crate::ports::tikv::shims::smallvec::SmallVec::new() };
}

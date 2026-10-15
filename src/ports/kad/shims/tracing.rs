//! `tracing`: the logging macros do nothing (G7-like: logging is outside the proof); `enabled!` is false.
macro_rules! __kad_trace { ($($t:tt)*) => {{}}; }
macro_rules! __kad_debug { ($($t:tt)*) => {{}}; }
macro_rules! __kad_info { ($($t:tt)*) => {{}}; }
macro_rules! __kad_warn { ($($t:tt)*) => {{}}; }
macro_rules! __kad_error { ($($t:tt)*) => {{}}; }
macro_rules! __kad_enabled { ($($t:tt)*) => { false }; }
pub(crate) use __kad_trace as trace;
pub(crate) use __kad_debug as debug;
pub(crate) use __kad_info as info;
pub(crate) use __kad_warn as warn;
pub(crate) use __kad_error as error;
pub(crate) use __kad_enabled as enabled;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Level(u8);
impl Level {
    pub const TRACE: Level = Level(0);
    pub const DEBUG: Level = Level(1);
    pub const INFO: Level = Level(2);
    pub const WARN: Level = Level(3);
    pub const ERROR: Level = Level(4);
}

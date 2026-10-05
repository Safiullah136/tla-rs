//! [O1] Shim mod.rs for openraft `core/sm/` (port's own): the state-machine
//! worker is host code; only its `Command` type (seeded verbatim) is kept.
pub(crate) mod command;

pub(crate) use command::Command;

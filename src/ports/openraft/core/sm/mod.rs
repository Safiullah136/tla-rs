//! [O1] Shim mod.rs for openraft `core/sm/` (port's own): the state-machine
//! worker is host code; its `Command` and `Response` types (seeded verbatim)
//! are what the Engine emits and the lifted decisions consume.
pub(crate) mod command;
pub(crate) mod response;

pub(crate) use command::Command;
pub(crate) use response::CommandResult;
pub(crate) use response::Response;

// [O6] Stand-in for the `anyhow` dev-dependency of openraft's unit tests (the driver has no Cargo deps).
// `?` converts any error with a `Display` (the stand-in itself has none, so this does not overlap
// `From<T> for T`).
use vstd::prelude::*;
pub type Result<T, E = Error> = std::result::Result<T, E>;
#[derive(Debug)]
pub struct Error(pub String);
impl<E: std::fmt::Display> From<E> for Error {
    fn from(e: E) -> Self { Error(e.to_string()) }
}
impl Error {
    pub fn msg<M: std::fmt::Display>(m: M) -> Self { Error(m.to_string()) }
}

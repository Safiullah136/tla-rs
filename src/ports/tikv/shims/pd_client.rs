//! Shim for `pd_client` (T9-import): the error type an mvcc error wraps (never constructed in the gate).
#[derive(Debug)]
pub struct Error(pub String);
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "pd: {}", self.0) }
}
impl std::error::Error for Error {}

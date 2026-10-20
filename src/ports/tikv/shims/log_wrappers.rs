//! Shim for `log_wrappers` (T9-import): the key / value wrapper the error messages and `Debug` impls
//! print, as upper-case hex (TiKV's with redaction off).
use std::fmt;

pub struct Value<'a>(pub &'a [u8]);

/// Upper-case hex of a byte string (TiKV's `hex_encode_upper`).
pub fn hex_encode_upper(data: impl AsRef<[u8]>) -> String {
    data.as_ref().iter().map(|b| format!("{:02X}", b)).collect()
}

impl<'a> Value<'a> {
    pub fn key(key: &'a [u8]) -> Self { Value(key) }
    pub fn value(v: &'a [u8]) -> Self { Value(v) }
}

impl fmt::Display for Value<'_> {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for b in self.0 { write!(f, "{:02X}", b)?; }
        Ok(())
    }
}

impl fmt::Debug for Value<'_> {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Display::fmt(self, f) }
}

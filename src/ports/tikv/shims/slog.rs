//! Shim for `slog` (T9-import): the `Value` trait `TimeStamp` implements for structured logging, with the
//! types its signature names. Serialising is a no-op.
pub type Key = &'static str;
pub struct Record<'a> { _p: std::marker::PhantomData<&'a ()> }
pub trait Serializer {
    fn emit_u64(&mut self, _key: Key, _val: u64) -> Result { Ok(()) }
}
pub type Result<T = ()> = std::result::Result<T, Error>;
#[derive(Debug)]
pub struct Error;
pub trait Value {
    fn serialize(&self, record: &Record<'_>, key: Key, serializer: &mut dyn Serializer) -> Result;
}
impl Value for u64 {
    fn serialize(&self, _record: &Record<'_>, key: Key, serializer: &mut dyn Serializer) -> Result { serializer.emit_u64(key, *self) }
}

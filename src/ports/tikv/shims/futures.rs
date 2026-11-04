//! Shim for `futures` (T9-import, [T2-3]): the extension traits the scheduler imports. `FutureExt` / `StreamExt`
//! are named only by the host's steps (not carried); `Future01CompatExt::compat` is the identity (the timer
//! shim's delay is already a std future).
pub trait FutureExt: std::future::Future + Sized {}
impl<T: std::future::Future + Sized> FutureExt for T {}
pub trait StreamExt {}
pub mod compat {
    pub trait Future01CompatExt: Sized { fn compat(self) -> Self { self } }
    impl<T: std::future::Future> Future01CompatExt for T {}
}

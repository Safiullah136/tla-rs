//! Shim for `static_assertions` (T9-import): `const_assert!`, as a const evaluation.
#[macro_export]
macro_rules! tikv_const_assert {
    ($($e:expr),+ $(,)?) => { $( const _: () = assert!($e); )+ };
}
pub use tikv_const_assert as const_assert;

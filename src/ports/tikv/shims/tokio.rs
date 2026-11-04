//! Shim for `tokio` (T9-import, [T2-3]): the async mutex the scheduler's struct names (the pessimistic-lock
//! control mutex; never locked here).
pub mod sync {
    pub struct Mutex<T>(std::sync::Mutex<T>);
    impl<T> Mutex<T> { pub fn new(t: T) -> Self { Mutex(std::sync::Mutex::new(t)) } }
}

//! Shim for `parking_lot` (T9-import): `Mutex` / `RwLock` over std's, with parking_lot's shape (`lock()` returns
//! the guard; a poisoned lock is taken over, as parking_lot has no poisoning).
pub struct Mutex<T: ?Sized>(std::sync::Mutex<T>);
pub type MutexGuard<'a, T> = std::sync::MutexGuard<'a, T>;
impl<T> Mutex<T> {
    pub const fn new(v: T) -> Self { Mutex(std::sync::Mutex::new(v)) }
    pub fn into_inner(self) -> T { self.0.into_inner().unwrap_or_else(|e| e.into_inner()) }
}
impl<T: ?Sized> Mutex<T> {
    pub fn lock(&self) -> MutexGuard<'_, T> { self.0.lock().unwrap_or_else(|e| e.into_inner()) }
    pub fn try_lock(&self) -> Option<MutexGuard<'_, T>> {
        match self.0.try_lock() { Ok(g) => Some(g), Err(std::sync::TryLockError::Poisoned(e)) => Some(e.into_inner()), Err(_) => None }
    }
    pub fn get_mut(&mut self) -> &mut T { self.0.get_mut().unwrap_or_else(|e| e.into_inner()) }
}
impl<T: Default> Default for Mutex<T> { fn default() -> Self { Mutex::new(T::default()) } }
impl<T: ?Sized + std::fmt::Debug> std::fmt::Debug for Mutex<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.debug_struct("Mutex").finish_non_exhaustive() }
}

pub struct RwLock<T: ?Sized>(std::sync::RwLock<T>);
pub type RwLockReadGuard<'a, T> = std::sync::RwLockReadGuard<'a, T>;
pub type RwLockWriteGuard<'a, T> = std::sync::RwLockWriteGuard<'a, T>;
impl<T> RwLock<T> {
    pub const fn new(v: T) -> Self { RwLock(std::sync::RwLock::new(v)) }
}
impl<T: ?Sized> RwLock<T> {
    pub fn read(&self) -> RwLockReadGuard<'_, T> { self.0.read().unwrap_or_else(|e| e.into_inner()) }
    pub fn write(&self) -> RwLockWriteGuard<'_, T> { self.0.write().unwrap_or_else(|e| e.into_inner()) }
}

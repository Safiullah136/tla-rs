//! Shim for `collections` (T9-import): TiKV's `collections` crate is hashbrown behind std's names; the
//! std maps stand in (same API, a different hasher).
pub type HashMap<K, V> = std::collections::HashMap<K, V>;
pub type HashSet<T> = std::collections::HashSet<T>;
pub use std::collections::hash_map::Entry as HashMapEntry;

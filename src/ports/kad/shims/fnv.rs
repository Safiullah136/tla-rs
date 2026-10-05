//! `fnv`: the 64-bit FNV-1a hasher, as in the crate, and its map and set aliases.
use std::hash::{BuildHasherDefault, Hasher};
use vstd::prelude::*;

verus! {
/// [K2] Opaque to the verifier.
#[verifier::external_body]
pub struct FnvHasher(u64);

/// [K2] Trusted: FNV-1a is a deterministic function of the bytes written, so every hasher the builder
/// makes hashes equal keys equally (vstd's `builds_valid_hashers`, as its axiom for `RandomState`).
pub broadcast proof fn axiom_fnv_builds_valid_hashers()
    ensures #[trigger] vstd::std_specs::hash::builds_valid_hashers::<BuildHasherDefault<FnvHasher>>(),
{ admit(); }
} // verus!
impl Default for FnvHasher {
    fn default() -> FnvHasher { FnvHasher(0xcbf29ce484222325) }
}
impl Hasher for FnvHasher {
    fn finish(&self) -> u64 { self.0 }
    fn write(&mut self, bytes: &[u8]) {
        let mut hash = self.0;
        for byte in bytes.iter() {
            hash ^= *byte as u64;
            hash = hash.wrapping_mul(0x100000001b3);
        }
        self.0 = hash;
    }
}
pub type FnvBuildHasher = BuildHasherDefault<FnvHasher>;
pub type FnvHashMap<K, V> = std::collections::HashMap<K, V, FnvBuildHasher>;
pub type FnvHashSet<T> = std::collections::HashSet<T, FnvBuildHasher>;

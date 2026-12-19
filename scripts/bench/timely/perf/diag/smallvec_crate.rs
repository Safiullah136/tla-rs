pub mod smallvec {
    // [perf diagnostic, not the port] the smallvec crate behind the shim's interface: the port's code
    // unchanged, only the representation is the original's.
    use std::ops::Deref;
    pub use ::smallvec::Array;
    pub type Drain<'a, A> = ::smallvec::Drain<'a, A>;
    pub type IntoIter<A> = ::smallvec::IntoIter<A>;
    pub type VecDrain<'a, T> = std::vec::Drain<'a, T>;
    #[inline]
    pub fn drain_vec<'a, T>(v: &'a mut Vec<T>) -> VecDrain<'a, T> { v.drain(..) }

    pub struct SmallVec<A: Array>(::smallvec::SmallVec<A>);

    impl<A: Array> SmallVec<A> {
        #[inline] pub fn new() -> Self { SmallVec(::smallvec::SmallVec::new()) }
        #[inline] pub fn with_capacity(c: usize) -> Self { SmallVec(::smallvec::SmallVec::with_capacity(c)) }
        #[inline] pub fn len(&self) -> usize { self.0.len() }
        #[inline] pub fn is_empty(&self) -> bool { self.0.is_empty() }
        #[inline] pub fn as_slice(&self) -> &[A::Item] { self.0.as_slice() }
        #[inline] pub fn push(&mut self, x: A::Item) { self.0.push(x) }
        #[inline] pub fn clear(&mut self) { self.0.clear() }
        #[inline] pub fn reserve(&mut self, n: usize) { self.0.reserve(n) }
        #[inline] pub fn into_vec(self) -> Vec<A::Item> { self.0.into_vec() }
        #[inline] pub fn drain<'a>(&'a mut self, r: core::ops::RangeFull) -> Drain<'a, A> { self.0.drain(r) }
        #[inline] pub fn extend<I: Iterator<Item = A::Item>>(&mut self, it: I) { self.0.extend(it) }
        #[inline] pub fn sort_unstable_by<F: FnMut(&A::Item, &A::Item) -> core::cmp::Ordering>(&mut self, f: F) { self.0.sort_unstable_by(f) }
        #[inline] pub fn sort_by_first_key<K: Ord, U>(&mut self) where A: Array<Item = (K, U)> { self.0.sort_unstable_by(|x, y| x.0.cmp(&y.0)) }
        #[inline] pub fn retain_nonzero<T>(&mut self) where A: Array<Item = (T, i64)> { self.0.retain(|x| x.1 != 0) }
        #[inline] pub fn sort(&mut self) where A::Item: Ord { self.0.sort() }
        #[inline] pub fn retain_not_above(&mut self, e: &A::Item) where A::Item: crate::ports::timely::order::PartialOrder {
            self.0.retain(|x| !crate::ports::timely::order::PartialOrder::less_equal(e, x))
        }
        #[inline] pub fn retain<F: FnMut(&A::Item) -> bool>(&mut self, mut f: F) { self.0.retain(|x| f(x)) }
        #[inline] pub fn partition_point<F: FnMut(&A::Item) -> bool>(&self, p: F) -> usize { self.0.partition_point(p) }
        #[inline] pub fn pop(&mut self) -> Option<A::Item> { self.0.pop() }
        #[inline] pub fn insert(&mut self, i: usize, x: A::Item) { self.0.insert(i, x) }
        #[inline] pub fn from_vec(v: Vec<A::Item>) -> Self { SmallVec(::smallvec::SmallVec::from_vec(v)) }
        #[inline] pub fn from_slice(s: &[A::Item]) -> Self where A::Item: Clone { SmallVec(s.iter().cloned().collect()) }
    }
    impl<T, const N: usize> SmallVec<[T; N]> {
        #[inline] pub fn from_buf(buf: [T; N]) -> Self { SmallVec(::smallvec::SmallVec::from_buf(buf)) }
    }
    impl<K, const N: usize> SmallVec<[(K, i64); N]> {
        #[inline] pub fn set_delta(&mut self, i: usize, d: i64) { self.0[i].1 = d; }
    }
    impl<A: Array> Deref for SmallVec<A> {
        type Target = [A::Item];
        #[inline] fn deref(&self) -> &[A::Item] { &self.0 }
    }
    impl<A: Array> Default for SmallVec<A> { fn default() -> Self { Self::new() } }
    impl<T: Clone, const N: usize> Clone for SmallVec<[T; N]> { fn clone(&self) -> Self { SmallVec(self.0.clone()) } }
    impl<A: Array> std::fmt::Debug for SmallVec<A> where A::Item: std::fmt::Debug {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { self.as_slice().fmt(f) }
    }
    impl<A: Array> PartialEq for SmallVec<A> where A::Item: PartialEq { fn eq(&self, o: &Self) -> bool { self.as_slice() == o.as_slice() } }
    impl<A: Array> Eq for SmallVec<A> where A::Item: Eq {}
    impl<A: Array> PartialOrd for SmallVec<A> where A::Item: PartialOrd {
        fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> { self.as_slice().partial_cmp(o.as_slice()) }
    }
    impl<A: Array> Ord for SmallVec<A> where A::Item: Ord { fn cmp(&self, o: &Self) -> std::cmp::Ordering { self.as_slice().cmp(o.as_slice()) } }
    impl<A: Array> std::hash::Hash for SmallVec<A> where A::Item: std::hash::Hash {
        fn hash<H: std::hash::Hasher>(&self, s: &mut H) { self.as_slice().hash(s) }
    }
    impl<A: Array> std::iter::FromIterator<A::Item> for SmallVec<A> {
        fn from_iter<I: IntoIterator<Item = A::Item>>(it: I) -> Self { SmallVec(it.into_iter().collect()) }
    }
    impl<'a, A: Array> From<&'a [A::Item]> for SmallVec<A> where A::Item: Clone {
        fn from(s: &'a [A::Item]) -> Self { Self::from_slice(s) }
    }
    impl<A: Array> IntoIterator for SmallVec<A> {
        type Item = A::Item; type IntoIter = IntoIter<A>;
        fn into_iter(self) -> IntoIter<A> { self.0.into_iter() }
    }
    impl<'a, A: Array> IntoIterator for &'a SmallVec<A> {
        type Item = &'a A::Item; type IntoIter = std::slice::Iter<'a, A::Item>;
        fn into_iter(self) -> Self::IntoIter { self.as_slice().iter() }
    }
    impl<A: Array> ::serde::Serialize for SmallVec<A> where A::Item: ::serde::Serialize {
        fn serialize<S: ::serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { ::serde::Serialize::serialize(self.as_slice(), s) }
    }
    impl<'de, A: Array> ::serde::Deserialize<'de> for SmallVec<A> where A::Item: ::serde::Deserialize<'de> {
        fn deserialize<D: ::serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            let v: Vec<A::Item> = ::serde::Deserialize::deserialize(d)?;
            Ok(SmallVec::from_vec(v))
        }
    }
}

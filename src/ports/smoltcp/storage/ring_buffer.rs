//! Port of smoltcp `src/storage/ring_buffer.rs` (pinned: third_party/smoltcp.lock).
//! Seeded by scripts/port_seed_smoltcp.py (import re-anchoring, feature resolution,
//! test module not carried); every further edit is logged in
//! docs/ghost-log/smoltcp/port-audit.md. Measure with scripts/port_diff_smoltcp.sh.

// Some of the functions in ring buffer is marked as #[must_use]. It notes that
// these functions may have side effects, and it's implemented by [RFC 1940].
// [RFC 1940]: https://github.com/rust-lang/rust/issues/43302

use core::cmp;
use crate::ports::smoltcp::shims::managed::ManagedSlice;

use crate::ports::smoltcp::storage::Resettable;

use super::{Empty, Full};
use vstd::prelude::*;

// [port, N2] The module is inside `verus!`. The buffer's well-formedness (`wf`) and its length and
// capacity are closed specifications over the private fields; every method states what it does to
// them (added `requires` / `ensures`, [N2] markers). The contents are N3's (the coupling's view).
verus! {

/// A ring buffer.
///
/// This ring buffer implementation provides many ways to interact with it:
///
///   * Enqueueing or dequeueing one element from corresponding side of the buffer;
///   * Enqueueing or dequeueing a slice of elements from corresponding side of the buffer;
///   * Accessing allocated and unallocated areas directly.
///
/// It is also zero-copy; all methods provide references into the buffer's storage.
/// Note that all references are mutable; it is considered more important to allow
/// in-place processing than to protect from accidental mutation.
///
/// This implementation is suitable for both simple uses such as a FIFO queue
/// of UDP packets, and advanced ones such as a TCP reassembly buffer.
#[derive(Debug)]
pub struct RingBuffer<'a, T: 'a> {
    storage: ManagedSlice<'a, T>,
    read_at: usize,
    length: usize,
}

// [N2]
impl<'a, T: 'a> RingBuffer<'a, T> {
    pub closed spec fn spec_capacity(&self) -> nat {
        self.storage@.len()
    }

    pub closed spec fn spec_len(&self) -> nat {
        self.length as nat
    }

    /// Where element `idx` of the queue sits in the storage (what `get_idx` computes).
    pub closed spec fn spec_idx(&self, idx: nat) -> nat {
        if self.storage@.len() > 0 { ((self.read_at + idx) % (self.storage@.len() as int)) as nat } else { 0 }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.storage@.len() <= isize::MAX
        &&& self.length <= self.storage@.len()
        &&& if self.storage@.len() == 0 { self.read_at == 0 } else { self.read_at < self.storage@.len() }
    }

    /// [N2] Where the queue starts in the storage.
    pub closed spec fn spec_read_at(&self) -> nat {
        self.read_at as nat
    }

    /// [N3] The queued elements, front first.
    pub closed spec fn spec_content(&self) -> Seq<T> {
        Seq::new(self.length as nat, |i: int| self.storage@[self.spec_idx(i as nat) as int])
    }

    /// [N3] The element `j` places past the last queued one (the unallocated part).
    pub closed spec fn spec_free(&self, j: nat) -> T {
        self.storage@[self.spec_idx(self.length as nat + j) as int]
    }

    /// [N3] `spec_idx` without the modulus: no wrap, or one.
    proof fn lemma_idx(&self, i: nat)
        requires self.wf(), self.spec_capacity() > 0, i <= self.spec_capacity(),
        ensures self.spec_idx(i) == (if self.read_at + i < self.spec_capacity() { self.read_at + i }
            else { self.read_at + i - self.spec_capacity() }),
    {
        let (x, c) = (self.read_at + i, self.storage@.len() as int);
        if x < c { vstd::arithmetic::div_mod::lemma_small_mod(x as nat, c as nat); }
        else {
            vstd::arithmetic::div_mod::lemma_small_mod((x - c) as nat, c as nat);
            vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish(x, c);
        }
    }

    /// [N3] The content is as long as the queue.
    pub broadcast proof fn lemma_content_len(&self)
        ensures #[trigger] self.spec_content().len() == self.spec_len(),
    {
    }

    /// [N3] Distinct queue indices within the capacity sit at distinct places.
    proof fn lemma_idx_inj(&self, a: nat, b: nat)
        requires self.wf(), self.spec_capacity() > 0, a < self.spec_capacity(), b < self.spec_capacity(), a != b,
        ensures self.spec_idx(a) != self.spec_idx(b),
    {
        self.lemma_idx(a); self.lemma_idx(b);
    }

    /// [N2] What `wf` says about the length, for users of the buffer (`wf` is closed).
    pub proof fn lemma_len_bound(&self)
        requires self.wf(),
        ensures self.spec_len() <= self.spec_capacity() <= isize::MAX,
    {
    }
}

impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Create a ring buffer with the given storage.
    ///
    /// During creation, every element in `storage` is reset.
    pub fn new<S>(storage: S) -> (r: RingBuffer<'a, T>)
    where
        S: Into<ManagedSlice<'a, T>>,
        // [N2] a buffer holds at most `isize::MAX` elements (Rust's bound for a non-zero-sized `T`)
        requires call_requires(S::into, (storage,)),
            forall|v: ManagedSlice<'a, T>| #[trigger] call_ensures(S::into, (storage,), v) ==> v@.len() <= isize::MAX,
        ensures r.wf(), r.spec_len() == 0,
            exists|v: ManagedSlice<'a, T>| #[trigger] call_ensures(S::into, (storage,), v) && r.spec_capacity() == v@.len(),
    {
        RingBuffer {
            storage: storage.into(),
            read_at: 0,
            length: 0,
        }
    }

    /// Clear the ring buffer.
    pub fn clear(&mut self)
        requires old(self).wf(), // [N2]
        ensures self.wf(), self.spec_len() == 0, self.spec_capacity() == old(self).spec_capacity(),
            self.spec_content() =~= Seq::<T>::empty(), // [N3]
    {
        self.read_at = 0;
        self.length = 0;
    }

    /// Return the maximum number of elements in the ring buffer.
    pub fn capacity(&self) -> (r: usize)
        ensures r == self.spec_capacity(), // [N2]
    {
        self.storage.len()
    }

    /// Clear the ring buffer, and reset every element.
    #[verifier::external] // [N2] not reached by the TCP socket (its `T` is `u8`, not `Resettable`)
    pub fn reset(&mut self)
    where
        T: Resettable,
    {
        self.clear();
        for elem in self.storage.iter_mut() {
            elem.reset();
        }
    }

    /// Return the current number of elements in the ring buffer.
    pub fn len(&self) -> (r: usize)
        ensures r == self.spec_len(), self.wf() ==> r <= self.spec_capacity() <= isize::MAX, // [N2]
    {
        self.length
    }

    /// Return the number of elements that can be added to the ring buffer.
    pub fn window(&self) -> (r: usize)
        requires self.wf(), // [N2]
        ensures r == self.spec_capacity() - self.spec_len(),
    {
        self.capacity() - self.len()
    }

    /// Return the largest number of elements that can be added to the buffer
    /// without wrapping around (i.e. in a single `enqueue_many` call).
    pub fn contiguous_window(&self) -> (r: usize)
        requires self.wf(), // [N2]
        ensures r <= self.spec_capacity() - self.spec_len(), r <= self.spec_capacity() - self.spec_idx(self.spec_len()),
    {
        cmp::min(self.window(), self.capacity() - self.get_idx(self.length))
    }

    /// Query whether the buffer is empty.
    pub fn is_empty(&self) -> (r: bool)
        ensures r == (self.spec_len() == 0), // [N2]
    {
        self.len() == 0
    }

    /// Query whether the buffer is full.
    pub fn is_full(&self) -> (r: bool)
        requires self.wf(), // [N2]
        ensures r == (self.spec_len() == self.spec_capacity()),
    {
        self.window() == 0
    }

    /// Shorthand for `(self.read + idx) % self.capacity()` with an
    /// additional check to ensure that the capacity is not zero.
    fn get_idx(&self, idx: usize) -> (r: usize)
        requires self.wf(), idx <= isize::MAX, // [N2]
        ensures r == self.spec_idx(idx as nat), if self.spec_capacity() == 0 { r == 0 } else { r < self.spec_capacity() },
    {
        let len = self.capacity();
        if len > 0 {
            (self.read_at + idx) % len
        } else {
            0
        }
    }

    /// Shorthand for `(self.read + idx) % self.capacity()` with no
    /// additional checks to ensure the capacity is not zero.
    fn get_idx_unchecked(&self, idx: usize) -> (r: usize)
        requires self.wf(), idx <= isize::MAX, self.spec_capacity() > 0, // [N2]
        ensures r < self.spec_capacity(),
    {
        (self.read_at + idx) % self.capacity()
    }
}

/// This is the "discrete" ring buffer interface: it operates with single elements,
/// and boundary conditions (empty/full) are errors.
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Call `f` with a single buffer element, and enqueue the element if `f`
    /// returns successfully, or return `Err(Full)` if the buffer is full.
    #[verifier::external] // [N2] not reached by the TCP socket
    pub fn enqueue_one_with<'b, R, E, F>(&'b mut self, f: F) -> Result<Result<R, E>, Full>
    where
        F: FnOnce(&'b mut T) -> Result<R, E>,
    {
        if self.is_full() {
            return Err(Full);
        }

        let index = self.get_idx_unchecked(self.length);
        let res = f(&mut self.storage[index]);
        if res.is_ok() {
            self.length += 1;
        }
        Ok(res)
    }

    /// Enqueue a single element into the buffer, and return a reference to it,
    /// or return `Err(Full)` if the buffer is full.
    ///
    /// This function is a shortcut for `ring_buf.enqueue_one_with(Ok)`.
    #[verifier::external] // [N2] not reached by the TCP socket
    pub fn enqueue_one(&mut self) -> Result<&mut T, Full> {
        self.enqueue_one_with(Ok)?
    }

    /// Call `f` with a single buffer element, and dequeue the element if `f`
    /// returns successfully, or return `Err(Empty)` if the buffer is empty.
    #[verifier::external] // [N2] not reached by the TCP socket
    pub fn dequeue_one_with<'b, R, E, F>(&'b mut self, f: F) -> Result<Result<R, E>, Empty>
    where
        F: FnOnce(&'b mut T) -> Result<R, E>,
    {
        if self.is_empty() {
            return Err(Empty);
        }

        let next_at = self.get_idx_unchecked(1);
        let res = f(&mut self.storage[self.read_at]);

        if res.is_ok() {
            self.length -= 1;
            self.read_at = next_at;
        }
        Ok(res)
    }

    /// Dequeue an element from the buffer, and return a reference to it,
    /// or return `Err(Empty)` if the buffer is empty.
    ///
    /// This function is a shortcut for `ring_buf.dequeue_one_with(Ok)`.
    #[verifier::external] // [N2] not reached by the TCP socket
    pub fn dequeue_one(&mut self) -> Result<&mut T, Empty> {
        self.dequeue_one_with(Ok)?
    }
}

/// This is the "continuous" ring buffer interface: it operates with element slices,
/// and boundary conditions (empty/full) simply result in empty slices.
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Call `f` with the largest contiguous slice of unallocated buffer elements,
    /// and enqueue the amount of elements returned by `f`.
    ///
    /// # Panics
    /// This function panics if the amount of elements returned by `f` is larger
    /// than the size of the slice passed into it.
    pub fn enqueue_many_with<'b, R, F>(&'b mut self, f: F) -> (r: (usize, R))
    where
        F: FnOnce(&'b mut [T]) -> (usize, R),
        // [N2] `f` accepts any slice and returns at most its length (the original asserts it)
        requires old(self).wf(), forall|s: &'b mut [T]| #[trigger] f.requires((s,)),
            forall|s: &'b mut [T], x: (usize, R)| #[trigger] f.ensures((s,), x) ==> x.0 <= s@.len(),
        ensures self.wf(), self.spec_capacity() == old(self).spec_capacity(),
            r.0 <= old(self).spec_capacity() - old(self).spec_len(), self.spec_len() == old(self).spec_len() + r.0,
            exists|s: &'b mut [T]| #[trigger] f.ensures((s,), r),
            // [N3] what was queued stays queued, in front (behind it, what `f` wrote)
            self.spec_content().subrange(0, old(self).spec_len() as int) =~= old(self).spec_content(),
    {
        if self.length == 0 {
            // Ring is currently empty. Reset `read_at` to optimize
            // for contiguous space.
            self.read_at = 0;
        }

        let write_at = self.get_idx(self.length);
        let max_size = self.contiguous_window();
        proof { // [N3] the slice handed to `f` lies in the free part: the queued elements sit elsewhere
            let o = *self;
            if max_size > 0 {
                assert forall|k: int| 0 <= k < max_size implies #[trigger] o.spec_idx((o.length + k) as nat) == write_at + k by {
                    o.lemma_idx(o.length as nat); o.lemma_idx((o.length + k) as nat);
                }
                assert forall|i: nat| i < o.length implies #[trigger] o.spec_idx(i) < write_at || o.spec_idx(i) >= write_at + max_size by {
                    if write_at <= o.spec_idx(i) < write_at + max_size {
                        let k = o.spec_idx(i) - write_at;
                        assert(o.spec_idx((o.length + k) as nat) == write_at + k);
                        o.lemma_idx_inj(i, (o.length + k) as nat);
                    }
                }
            }
        }
        let (size, result) = f(&mut self.storage[write_at..write_at + max_size]);
        assert!(size <= max_size);
        self.length += size;
        (size, result)
    }

    /// Enqueue a slice of elements up to the given size into the buffer,
    /// and return a reference to them.
    ///
    /// This function may return a slice smaller than the given size
    /// if the free space in the buffer is not contiguous.
    #[must_use]
    #[verifier::external] // [N2] not reached by the TCP socket
    pub fn enqueue_many(&mut self, size: usize) -> &mut [T] {
        self.enqueue_many_with(|buf| {
            let size = cmp::min(size, buf.len());
            (size, &mut buf[..size])
        })
        .1
    }

    /// Enqueue as many elements from the given slice into the buffer as possible,
    /// and return the amount of elements that could fit.
    #[must_use]
    pub fn enqueue_slice(&mut self, data: &[T]) -> (r: usize)
    where
        T: Copy,
        requires old(self).wf(), // [N2]
        ensures self.wf(), self.spec_capacity() == old(self).spec_capacity(), r <= data@.len(),
            r <= old(self).spec_capacity() - old(self).spec_len(), self.spec_len() == old(self).spec_len() + r,
            self.spec_content() =~= old(self).spec_content() + data@.subrange(0, r as int), // [N3]
    {
        // [port, T3] The original passes `enqueue_many_with` two closures that copy from `data` (the
        // second from the rest of it); the same two steps, each `enqueue_many_with` with the closure's
        // body inlined (`enqueue_into`), as `dequeue_slice` does, so that the proof sees the copy.
        let size_1 = self.enqueue_into(data);
        let size_2 = self.enqueue_into(&data[size_1..]);
        proof { assert(data@.subrange(0, (size_1 + size_2) as int) =~= data@.subrange(0, size_1 as int) + data@.subrange(size_1 as int, data@.len() as int).subrange(0, size_2 as int)); }
        size_1 + size_2
    }

    /// [port, T3] One `enqueue_many_with(|buf| { let size = min(buf.len(), data.len());
    /// buf[..size].copy_from_slice(&data[..size]); (size, ..) })` of the original `enqueue_slice`,
    /// with the closure inlined.
    fn enqueue_into(&mut self, data: &[T]) -> (r: usize)
    where
        T: Copy,
        requires old(self).wf(),
        ensures self.wf(), self.spec_capacity() == old(self).spec_capacity(), r <= data@.len(),
            r <= old(self).spec_capacity() - old(self).spec_len(), self.spec_len() == old(self).spec_len() + r,
            self.spec_content() =~= old(self).spec_content() + data@.subrange(0, r as int), // [N3]
    {
        if self.length == 0 {
            // Ring is currently empty. Reset `read_at` to optimize
            // for contiguous space.
            self.read_at = 0;
        }

        let write_at = self.get_idx(self.length);
        let max_size = self.contiguous_window();
        proof { // [N3] the slice lies in the free part; the queued elements sit elsewhere
            let o = *self;
            if max_size > 0 {
                assert forall|k: int| 0 <= k < max_size implies #[trigger] o.spec_idx((o.length + k) as nat) == write_at + k by {
                    o.lemma_idx(o.length as nat); o.lemma_idx((o.length + k) as nat);
                }
                assert forall|i: nat| i < o.length implies #[trigger] o.spec_idx(i) < write_at || o.spec_idx(i) >= write_at + max_size by {
                    if write_at <= o.spec_idx(i) < write_at + max_size {
                        let k = o.spec_idx(i) - write_at;
                        assert(o.spec_idx((o.length + k) as nat) == write_at + k);
                        o.lemma_idx_inj(i, (o.length + k) as nat);
                    }
                }
            }
        }
        let ghost o = *self;
        let buf = &mut self.storage[write_at..write_at + max_size];
        let size = cmp::min(buf.len(), data.len());
        buf[..size].copy_from_slice(&data[..size]);
        assert!(size <= max_size);
        self.length += size;
        proof { // [N3] the queue's new tail is the copy
            assert forall|i: int| 0 <= i < self.length implies #[trigger] self.spec_content()[i]
                == (o.spec_content() + data@.subrange(0, size as int))[i] by {
                if i >= o.length {
                    assert(o.spec_idx((o.length + (i - o.length)) as nat) == write_at + (i - o.length));
                }
            }
        }
        size
    }

    /// Call `f` with the largest contiguous slice of allocated buffer elements,
    /// and dequeue the amount of elements returned by `f`.
    ///
    /// # Panics
    /// This function panics if the amount of elements returned by `f` is larger
    /// than the size of the slice passed into it.
    pub fn dequeue_many_with<'b, R, F>(&'b mut self, f: F) -> (r: (usize, R))
    where
        F: FnOnce(&'b mut [T]) -> (usize, R),
        // [N2] `f` accepts any slice and returns at most its length (the original asserts it)
        requires old(self).wf(), forall|s: &'b mut [T]| #[trigger] f.requires((s,)),
            forall|s: &'b mut [T], x: (usize, R)| #[trigger] f.ensures((s,), x) ==> x.0 <= s@.len(),
        ensures self.wf(), self.spec_capacity() == old(self).spec_capacity(),
            r.0 <= old(self).spec_len(), self.spec_len() == old(self).spec_len() - r.0,
            exists|s: &'b mut [T]| #[trigger] f.ensures((s,), r),
    {
        let capacity = self.capacity();
        let max_size = cmp::min(self.len(), capacity - self.read_at);
        let (size, result) = f(&mut self.storage[self.read_at..self.read_at + max_size]);
        assert!(size <= max_size);
        self.read_at = if capacity > 0 {
            (self.read_at + size) % capacity
        } else {
            0
        };
        self.length -= size;
        (size, result)
    }

    /// Dequeue a slice of elements up to the given size from the buffer,
    /// and return a reference to them.
    ///
    /// This function may return a slice smaller than the given size
    /// if the allocated space in the buffer is not contiguous.
    #[must_use]
    #[verifier::external] // [N2] not reached by the TCP socket
    pub fn dequeue_many(&mut self, size: usize) -> &mut [T] {
        self.dequeue_many_with(|buf| {
            let size = cmp::min(size, buf.len());
            (size, &mut buf[..size])
        })
        .1
    }

    /// Dequeue as many elements from the buffer into the given slice as possible,
    /// and return the amount of elements that could fit.
    #[must_use]
    pub fn dequeue_slice(&mut self, data: &mut [T]) -> (r: usize)
    where
        T: Copy,
        requires old(self).wf(), // [N2]
        ensures self.wf(), self.spec_capacity() == old(self).spec_capacity(), r <= old(data)@.len(),
            r <= old(self).spec_len(), self.spec_len() == old(self).spec_len() - r, data@.len() == old(data)@.len(),
            data@.subrange(0, r as int) =~= old(self).spec_content().subrange(0, r as int), // [N3]
            self.spec_content() =~= old(self).spec_content().skip(r as int),
            forall|j: nat| j < old(self).spec_capacity() - old(self).spec_len() ==> #[trigger] self.spec_free(j) == old(self).spec_free(j),
    {
        // [port, T3] The original passes two closures to `dequeue_many_with` that copy into `data`,
        // which a Verus closure may not capture mutably. The same two steps, each one
        // `dequeue_many_with` with the closure's body inlined (`dequeue_into`).
        let ghost c0 = self.spec_content(); // [N3]
        let size_1 = self.dequeue_into(data);
        let ghost d1 = data@;
        let ghost c1 = self.spec_content();
        let size_2 = self.dequeue_into(&mut data[size_1..]);
        proof { // [N3] the two copies, side by side
            let tail = data@.subrange(size_1 as int, data@.len() as int);
            assert(data@.subrange(0, size_1 as int) =~= d1.subrange(0, size_1 as int));
            assert(tail.subrange(0, size_2 as int) =~= c1.subrange(0, size_2 as int));
            assert(c1 =~= c0.skip(size_1 as int));
            assert forall|k: int| 0 <= k < size_1 + size_2 implies #[trigger] data@[k] == c0[k] by {
                if k < size_1 {
                    assert(d1.subrange(0, size_1 as int)[k] == c0.subrange(0, size_1 as int)[k]);
                    assert(data@.subrange(0, size_1 as int)[k] == d1.subrange(0, size_1 as int)[k]);
                } else {
                    let j = k - size_1;
                    assert(tail.subrange(0, size_2 as int)[j] == c1.subrange(0, size_2 as int)[j]);
                    assert(tail[j] == data@[k]);
                }
            }
        }
        size_1 + size_2
    }

    /// [port, T3] One `dequeue_many_with(|buf| { let size = min(buf.len(), data.len());
    /// data[..size].copy_from_slice(&buf[..size]); (size, ..) })` of the original `dequeue_slice`,
    /// with the closure inlined.
    fn dequeue_into(&mut self, data: &mut [T]) -> (r: usize)
    where
        T: Copy,
        requires old(self).wf(),
        ensures self.wf(), self.spec_capacity() == old(self).spec_capacity(), r <= old(data)@.len(),
            data@.len() == old(data)@.len(),
            r <= old(self).spec_len(), self.spec_len() == old(self).spec_len() - r,
            // [N3] the front `r` elements go to `data`; the rest stays queued; the free part is kept
            data@.subrange(0, r as int) =~= old(self).spec_content().subrange(0, r as int),
            data@.subrange(r as int, data@.len() as int) =~= old(data)@.subrange(r as int, old(data)@.len() as int),
            self.spec_content() =~= old(self).spec_content().skip(r as int),
            forall|j: nat| j < old(self).spec_capacity() - old(self).spec_len() ==> #[trigger] self.spec_free(j) == old(self).spec_free(j),
    {
        let capacity = self.capacity();
        let max_size = cmp::min(self.len(), capacity - self.read_at);
        let ghost o = *self; // [N3]
        proof { // [N3] the front `max_size` elements are contiguous from `read_at`
            if max_size > 0 {
                assert forall|k: int| 0 <= k < max_size implies #[trigger] o.storage@[o.read_at + k] == o.spec_content()[k] by {
                    o.lemma_idx(k as nat);
                }
            }
        }
        let buf = &self.storage[self.read_at..self.read_at + max_size];
        let size = cmp::min(buf.len(), data.len());
        data[..size].copy_from_slice(&buf[..size]);
        self.read_at = if capacity > 0 {
            (self.read_at + size) % capacity
        } else {
            0
        };
        self.length -= size;
        proof { // [N3] positions move by `size` with the start, modulo the capacity
            if o.spec_capacity() > 0 {
                o.lemma_idx(size as nat);
                assert forall|i: nat| i <= self.spec_capacity() implies #[trigger] self.spec_idx(i) == o.spec_idx((size + i) as nat)
                    || size + i > o.spec_capacity() by {
                    if size + i <= o.spec_capacity() { self.lemma_idx(i); o.lemma_idx((size + i) as nat); }
                }
            }
        }
        size
    }
}

/// This is the "random access" ring buffer interface: it operates with element slices,
/// and allows to access elements of the buffer that are not adjacent to its head or tail.
impl<'a, T: 'a> RingBuffer<'a, T> {
    /// Return the largest contiguous slice of unallocated buffer elements starting
    /// at the given offset past the last allocated element, and up to the given size.
    #[must_use]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn get_unallocated(&mut self, offset: usize, mut size: usize) -> (r: &mut [T])
        requires old(self).wf(), old(self).spec_len() + offset <= isize::MAX, // [N2]
        ensures r@.len() <= size, old(self).spec_len() + offset + r@.len() <= old(self).spec_capacity() || r@.len() == 0,
            final(self).wf(), final(self).spec_capacity() == old(self).spec_capacity(),
            final(self).spec_len() == old(self).spec_len(), final(self).spec_read_at() == old(self).spec_read_at(),
            // [N3] the slice is the free part from `offset`: the queue is untouched, and what is written
            // through the slice is the free part's new content there
            final(self).spec_content() =~= old(self).spec_content(),
            forall|j: nat| j < old(self).spec_capacity() - old(self).spec_len() ==> #[trigger] final(self).spec_free(j)
                == (if offset <= j < offset + r@.len() { final(r)@[j - offset] } else { old(self).spec_free(j) }),
            // within the window, as much as fits before the end of the storage
            old(self).spec_len() + offset <= old(self).spec_capacity() ==> r@.len() == vstd::math::min(
                vstd::math::min(size as int, old(self).spec_capacity() - old(self).spec_len() - offset),
                old(self).spec_capacity() - old(self).spec_idx((old(self).spec_len() + offset) as nat)),
    {
        let start_at = self.get_idx(self.length + offset);
        // We can't access past the end of unallocated data.
        if offset > self.window() {
            return &mut [];
        }
        // We can't enqueue more than there is free space.
        let clamped_window = self.window() - offset;
        if size > clamped_window {
            size = clamped_window
        }
        // We can't contiguously enqueue past the end of the storage.
        let until_end = self.capacity() - start_at;
        if size > until_end {
            size = until_end
        }

        proof { // [N3] the slice is the free part from `offset`, contiguous in the storage
            let o = *self;
            if size > 0 {
                assert forall|k: int| 0 <= k < size implies #[trigger] o.spec_idx((o.length + offset + k) as nat) == start_at + k by {
                    o.lemma_idx((o.length + offset) as nat); o.lemma_idx((o.length + offset + k) as nat);
                }
                assert forall|i: nat| i < o.spec_capacity() && !(o.length + offset <= i < o.length + offset + size)
                    implies #[trigger] o.spec_idx(i) < start_at || o.spec_idx(i) >= start_at + size by {
                    if start_at <= o.spec_idx(i) < start_at + size {
                        let k = o.spec_idx(i) - start_at;
                        assert(o.spec_idx((o.length + offset + k) as nat) == start_at + k);
                        o.lemma_idx_inj(i, (o.length + offset + k) as nat);
                    }
                }
                // the same, in `spec_free`'s own terms
                assert forall|j: nat| j < o.spec_capacity() - o.spec_len() implies
                    (offset <= j < offset + size ==> #[trigger] o.spec_idx(o.length as nat + j) == start_at + (j - offset))
                    && (!(offset <= j < offset + size) ==> (o.spec_idx(o.length as nat + j) < start_at || o.spec_idx(o.length as nat + j) >= start_at + size)) by {
                    if offset <= j < offset + size {
                        assert(o.spec_idx((o.length + offset + (j - offset)) as nat) == start_at + (j - offset));
                    } else {
                        assert(o.spec_idx(o.length as nat + j) < start_at || o.spec_idx(o.length as nat + j) >= start_at + size);
                    }
                }
            }
        }
        &mut self.storage[start_at..start_at + size]
    }

    /// Write as many elements from the given slice into unallocated buffer elements
    /// starting at the given offset past the last allocated element, and return
    /// the amount written.
    #[must_use]
    pub fn write_unallocated(&mut self, offset: usize, data: &[T]) -> (r: usize)
    where
        T: Copy,
        requires old(self).wf(), old(self).spec_len() + offset + data@.len() <= isize::MAX, // [N2]
        ensures self.wf(), self.spec_capacity() == old(self).spec_capacity(),
            self.spec_len() == old(self).spec_len(), r <= data@.len(),
            // all of it, when it fits the window
            old(self).spec_len() + offset + data@.len() <= old(self).spec_capacity() ==> r == data@.len(),
            // [N3] the queue is untouched; the free part holds `data[..r]` from `offset`
            self.spec_content() =~= old(self).spec_content(),
            forall|j: nat| j < old(self).spec_capacity() - old(self).spec_len() ==> #[trigger] self.spec_free(j)
                == (if offset <= j < offset + r { data@[j - offset] } else { old(self).spec_free(j) }),
    {
        let ghost o0 = *self; // [N3]
        let ghost data0 = data@;
        let ghost (cap, len, off, n) = (self.spec_capacity() as int, self.spec_len() as int, offset as int, data@.len() as int); // [N2]
        let ghost x = self.read_at + len + off; // [N2]
        let (size_1, offset, data) = {
            let slice = self.get_unallocated(offset, data.len());
            let slice_len = slice.len();
            slice.copy_from_slice(&data[..slice_len]);
            (slice_len, offset + slice_len, &data[slice_len..])
        };
        let ghost o1 = *self; // [N3]
        proof { assert(data@ =~= data0.subrange(size_1 as int, data0.len() as int)); }
        let size_2 = {
            let slice = self.get_unallocated(offset, data.len());
            let slice_len = slice.len();
            slice.copy_from_slice(&data[..slice_len]);
            slice_len
        };
        proof { // [N2] when the first slice stops at the end of the storage, the second starts at 0
            if len + off + n <= cap && size_1 < n {
                assert(cap > 0);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, cap);
                vstd::arithmetic::div_mod::lemma_mod_multiples_basic(x / cap + 1, cap);
                assert(x + (cap - x % cap) == (x / cap + 1) * cap) by (nonlinear_arith)
                    requires x == cap * (x / cap) + x % cap;
            }
        }
        size_1 + size_2
    }

    /// Enqueue the given number of unallocated buffer elements.
    ///
    /// # Panics
    /// Panics if the number of elements given exceeds the number of unallocated elements.
    pub fn enqueue_unallocated(&mut self, count: usize)
        requires old(self).wf(), count <= old(self).spec_capacity() - old(self).spec_len(), // [N2] the original asserts it
        ensures self.wf(), self.spec_capacity() == old(self).spec_capacity(),
            self.spec_len() == old(self).spec_len() + count,
            self.spec_content() =~= old(self).spec_content() + Seq::new(count as nat, |j: int| old(self).spec_free(j as nat)), // [N3]
            forall|j: nat| j < self.spec_capacity() - self.spec_len() ==> #[trigger] self.spec_free(j) == old(self).spec_free((j + count) as nat),
    {
        assert!(count <= self.window());
        self.length += count;
    }

    /// Return the largest contiguous slice of allocated buffer elements starting
    /// at the given offset past the first allocated element, and up to the given size.
    #[must_use]
    pub fn get_allocated(&self, offset: usize, mut size: usize) -> (r: &[T])
        requires self.wf(), offset <= isize::MAX, // [N2]
        ensures r@.len() <= size, offset <= self.spec_len() ==> r@.len() <= self.spec_len() - offset,
            offset > self.spec_len() ==> r@.len() == 0,
            offset <= self.spec_len() ==> r@ =~= self.spec_content().subrange(offset as int, offset + r@.len()), // [N3]
    {
        let start_at = self.get_idx(offset);
        // We can't read past the end of the allocated data.
        if offset > self.length {
            return &mut [];
        }
        // We can't read more than we have allocated.
        let clamped_length = self.length - offset;
        if size > clamped_length {
            size = clamped_length
        }
        // We can't contiguously dequeue past the end of the storage.
        let until_end = self.capacity() - start_at;
        if size > until_end {
            size = until_end
        }

        proof { // [N3] the slice is contiguous in the storage: element `offset + k` sits at `start_at + k`
            let (lo, hi) = (start_at as int, (start_at + size) as int);
            assert forall|k: int| 0 <= k < size implies #[trigger] self.storage@.subrange(lo, hi)[k]
                == self.spec_content().subrange(offset as int, offset + size)[k] by {
                self.lemma_idx(offset as nat); self.lemma_idx((offset + k) as nat);
                assert(self.spec_idx((offset + k) as nat) == start_at + k);
                assert(self.spec_content()[offset + k] == self.storage@[self.spec_idx((offset + k) as nat) as int]);
            }
            assert(self.storage@.subrange(lo, hi) =~= self.spec_content().subrange(offset as int, offset + size));
        }
        &self.storage[start_at..start_at + size]
    }

    /// Read as many elements from allocated buffer elements into the given slice
    /// starting at the given offset past the first allocated element, and return
    /// the amount read.
    #[must_use]
    pub fn read_allocated(&mut self, offset: usize, data: &mut [T]) -> (r: usize)
    where
        T: Copy,
        requires old(self).wf(), offset <= isize::MAX, // [N2]; [contract audit] not `offset + data.len()`: the amount read is within the buffer
        ensures *self == *old(self), r <= old(data)@.len(),
            data@.len() == old(data)@.len(), // [N3] the elements from `offset`, copied
            offset <= old(self).spec_len() ==> offset + r <= old(self).spec_len()
                && data@.subrange(0, r as int) =~= old(self).spec_content().subrange(offset as int, offset + r),
    {
        let ghost c0 = self.spec_content(); // [N3]
        let ghost off0 = offset as int;
        let ghost dlen = data@.len();
        let (size_1, offset, data) = {
            let slice = self.get_allocated(offset, data.len());
            data[..slice.len()].copy_from_slice(slice);
            proof { // [N3]
                if off0 <= c0.len() {
                    assert(data@.subrange(0, slice@.len() as int) =~= c0.subrange(off0, off0 + slice@.len()));
                }
            }
            (slice.len(), offset + slice.len(), &mut data[slice.len()..])
        };
        let size_2 = {
            let slice = self.get_allocated(offset, data.len());
            data[..slice.len()].copy_from_slice(slice);
            proof { // [N3]
                if off0 <= c0.len() {
                    assert(data@.subrange(0, slice@.len() as int) =~= c0.subrange(off0 + size_1, off0 + size_1 + slice@.len()));
                }
            }
            slice.len()
        };
        size_1 + size_2
    }

    /// Dequeue the given number of allocated buffer elements.
    ///
    /// # Panics
    /// Panics if the number of elements given exceeds the number of allocated elements.
    pub fn dequeue_allocated(&mut self, count: usize)
        requires old(self).wf(), count <= old(self).spec_len(), // [N2] the original asserts it
        ensures self.wf(), self.spec_capacity() == old(self).spec_capacity(),
            self.spec_len() == old(self).spec_len() - count,
            self.spec_content() =~= old(self).spec_content().skip(count as int), // [N3]
            forall|j: nat| j < old(self).spec_capacity() - old(self).spec_len() ==> #[trigger] self.spec_free(j) == old(self).spec_free(j),
    {
        assert!(count <= self.len());
        self.length -= count;
        self.read_at = self.get_idx(count);
        proof { // [N3] positions move by `count` with the start, modulo the capacity
            let o = old(self);
            if o.spec_capacity() > 0 {
                o.lemma_idx(count as nat);
                assert forall|i: nat| i <= self.spec_capacity() implies #[trigger] self.spec_idx(i) == o.spec_idx((count + i) as nat)
                    || count + i > o.spec_capacity() by {
                    if count + i <= o.spec_capacity() { self.lemma_idx(i); o.lemma_idx((count + i) as nat); }
                }
            }
        }
    }
}

// [N2] not reached by the TCP socket (a conversion on the host's side); a trait implementation
// cannot state the capacity bound `RingBuffer::new` requires.
#[verifier::external]
impl<'a, T: 'a> From<ManagedSlice<'a, T>> for RingBuffer<'a, T> {
    fn from(slice: ManagedSlice<'a, T>) -> RingBuffer<'a, T> {
        RingBuffer::new(slice)
    }
}

} // verus!

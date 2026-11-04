// [port, seeded] quinn-proto `src/connection/assembler.rs` at the pin (third_party/quinn.lock), by scripts/port_seed_quinn.py.
use std::{
    cmp::{Ordering, max},
    collections::VecDeque,
    mem,
};

use crate::ports::quinn::shims::bytes::{Buf, Bytes, BytesMut};

use crate::ports::quinn::range_set::RangeSet;

use vstd::prelude::*;

verus! {

// [port, Q2] The assembler's interface, at the level the receive part needs (its counters and its mode): the struct is
// opaque and every method below is trusted for its specification for now (QT4-pending: its bodies are verified in a
// later step, see port-audit.md §4.6). `bytes_read <= end`, the absence of duplicate delivery, is the property that
// step must prove.

/// The bytes the application has read (`bytes_read`), one past the largest offset inserted (`end`), and whether reads
/// are still ordered.
pub(super) uninterp spec fn asm_read(a: &Assembler) -> u64;
pub(super) uninterp spec fn asm_end(a: &Assembler) -> u64;
pub(super) uninterp spec fn asm_ordered(a: &Assembler) -> bool;
/// Nothing is buffered, so a read returns nothing (`clear`, a reset's state).
pub(super) uninterp spec fn asm_empty(a: &Assembler) -> bool;

/// [port, Q2, pending] Nothing is delivered twice, so the bytes read never exceed the bytes received.
pub(super) broadcast proof fn axiom_asm_read_le_end(a: &Assembler)
    ensures #[trigger] asm_read(a) <= asm_end(a),
{
    admit();
}

/// Helper to assemble unordered stream frames into an ordered stream
#[derive(Debug, Default)]
#[verifier::external_body]
pub(super) struct Assembler {
    state: State,
    /// Buffered chunks, in `Buffer::cmp` order
    data: VecDeque<Buffer>,
    /// Total number of buffered bytes, including duplicates in ordered mode.
    buffered: usize,
    /// Estimated number of allocated bytes, will never be less than `buffered`.
    allocated: usize,
    /// Number of bytes read by the application. When only ordered reads have been used, this is the
    /// length of the contiguous prefix of the stream which has been consumed by the application,
    /// aka the stream offset.
    bytes_read: u64,
    end: u64,
}

impl Assembler {
    #[verifier::external_body]
    pub(super) fn new() -> (r: Self)
        ensures asm_read(&r) == 0, asm_end(&r) == 0, asm_ordered(&r), asm_empty(&r),
    {
        Self::default()
    }

    /// Reset to the initial state
    #[verifier::external_body]
    pub(super) fn reinit(&mut self)
        ensures asm_read(self) == 0, asm_end(self) == 0, asm_ordered(self), asm_empty(self),
    {
        let old_data = mem::take(&mut self.data);
        *self = Self::default();
        self.data = old_data;
        self.data.clear();
    }

    #[verifier::external_body]
    pub(super) fn ensure_ordering(&mut self, ordered: bool) -> (r: Result<(), IllegalOrderedRead>)
        ensures
            asm_read(self) == asm_read(old(self)), asm_end(self) == asm_end(old(self)),
            r is Err <==> ordered && !asm_ordered(old(self)),
            asm_ordered(self) == (asm_ordered(old(self)) && ordered), asm_empty(self) == asm_empty(old(self)),
    {
        if ordered && !self.state.is_ordered() {
            return Err(IllegalOrderedRead);
        } else if !ordered && self.state.is_ordered() {
            // Enter unordered mode
            if !self.data.is_empty() {
                self.defragment(self.bytes_read);
            }
            let mut recvd = RangeSet::new();
            recvd.insert(0..self.bytes_read);
            for chunk in &self.data {
                recvd.insert(chunk.offset..chunk.end());
            }
            self.state = State::Unordered { recvd };
        }
        Ok(())
    }

    /// Get the the next chunk
    #[verifier::external_body]
    pub(super) fn read(&mut self, max_length: usize, ordered: bool) -> (r: Option<Chunk>)
        ensures
            asm_end(self) == asm_end(old(self)), asm_ordered(self) == asm_ordered(old(self)),
            match r {
                Some(c) => c.bytes@.len() <= max_length && asm_read(self) == asm_read(old(self)) + c.bytes@.len(),
                None => asm_read(self) == asm_read(old(self)),
            },
            asm_empty(old(self)) ==> r is None && asm_empty(self),
    {
        while ordered && self.data.front()?.end() <= self.bytes_read {
            // Next buffer ends before the current read index
            let front = self.data.pop_front().unwrap();
            self.buffered -= front.bytes.len();
            self.allocated -= front.allocation_size;
        }

        if ordered && self.data.front()?.offset > self.bytes_read {
            // Next buffer starts after the current read index
            return None;
        }

        let mut front = self.data.pop_front()?;
        // [port, T3, let chain] `if c && let p = e { .. }` -> `if c { if let p = e { .. } }` (no else)
        if ordered {
            if let Some(skip) = self.bytes_read.checked_sub(front.offset) {
                // Advance front to the slice of useful data
                front.bytes.advance(skip as usize);
                front.offset = self.bytes_read;
                self.buffered -= skip as usize;
            }
        }

        let chunk = if max_length < front.bytes.len() {
            // Take a prefix of the front buffer and reinsert the remainder
            let chunk = Chunk::new(front.offset, front.bytes.split_to(max_length));
            front.offset += max_length as u64;
            let idx = self.data.iter().take_while(|other| **other < front).count();
            self.data.insert(idx, front);
            chunk
        } else {
            // Take the entirety of the front buffer
            self.allocated -= front.allocation_size;
            Chunk::new(front.offset, front.bytes)
        };

        self.bytes_read += chunk.bytes.len() as u64;
        self.buffered -= chunk.bytes.len();
        Some(chunk)
    }

    /// Copy fragmented chunk data to new chunks backed by a single buffer
    ///
    /// This makes sure we're not unnecessarily holding on to many larger allocations.
    /// We merge contiguous chunks in the process of doing so. Bytes before `start`
    /// are treated as already delivered and discarded.
    #[verifier::external_body]
    fn defragment(&mut self, start: u64) {
        // Chunks smaller than min_chunk_size are merged regardless of fragmentation
        let min_chunk_size = max(self.buffered.div_ceil(MAX_CHUNKS), MIN_RETAINED_CHUNK_SIZE);
        let mut buffers = mem::take(&mut self.data);
        self.buffered = 0;
        let mut fragmented_buffered = 0;
        let mut offset = start;
        for chunk in &mut buffers {
            chunk.try_mark_defragment(offset);
            let size = chunk.bytes.len();
            offset = chunk.offset + size as u64;
            self.buffered += size;
            if !chunk.defragmented || size < min_chunk_size {
                fragmented_buffered += size;
            }
        }
        self.allocated = self.buffered;
        self.data.reserve(buffers.len());
        let mut buffer = BytesMut::with_capacity(fragmented_buffered);
        let mut offset = 0;
        for chunk in buffers {
            // bytes might be empty after try_mark_defragment
            if chunk.bytes.is_empty() {
                continue;
            }
            if chunk.defragmented && chunk.bytes.len() >= min_chunk_size {
                // The accumulated chunk starts before this one, so it goes first
                if !buffer.is_empty() {
                    self.data
                        .push_back(Buffer::new_defragmented(offset, buffer.split().freeze()));
                }
                offset = chunk.end();
                self.data.push_back(chunk);
                continue;
            }
            // Overlap is resolved by try_mark_defragment
            if chunk.offset != offset + (buffer.len() as u64) {
                if !buffer.is_empty() {
                    self.data
                        .push_back(Buffer::new_defragmented(offset, buffer.split().freeze()));
                }
                offset = chunk.offset;
            }
            buffer.extend_from_slice(&chunk.bytes);
        }
        if !buffer.is_empty() {
            self.data
                .push_back(Buffer::new_defragmented(offset, buffer.split().freeze()));
        }
    }

    // Note: If a packet contains many frames from the same stream, the estimated over-allocation
    // will be much higher because we are counting the same allocation multiple times.
    #[verifier::external_body]
    pub(super) fn insert(
        &mut self,
        mut offset: u64,
        mut bytes: Bytes,
        allocation_size: usize,
    ) -> (r: Result<(), TooManyChunks>)
        requires offset + bytes@.len() <= u64::MAX,
        ensures
            asm_read(self) == asm_read(old(self)), asm_ordered(self) == asm_ordered(old(self)),
            asm_end(self) == (if asm_end(old(self)) >= offset + bytes@.len() { asm_end(old(self)) } else {
                (offset + bytes@.len()) as u64 }),
    {
        debug_assert!(
            bytes.len() <= allocation_size,
            "allocation_size less than bytes.len(): {:?} < {:?}",
            allocation_size,
            bytes.len()
        );
        self.end = self.end.max(offset + bytes.len() as u64);
        if let State::Unordered { recvd } = &mut self.state {
            // Discard duplicate data
            // [port, QT3] `for d in recvd.replace(r) { .. }` -> the iterator's `next` and `Drop` called explicitly:
            // `replace_next` until `None`, then `replace_finish` (where the `for` loop dropped the iterator)
            let mut replace = recvd.replace(offset..offset + bytes.len() as u64);
            while let Some(duplicate) = recvd.replace_next(&mut replace) {
                if duplicate.start > offset {
                    let buffer = Buffer::new(
                        offset,
                        bytes.split_to((duplicate.start - offset) as usize),
                        allocation_size,
                    );
                    self.buffered += buffer.bytes.len();
                    self.allocated += buffer.allocation_size;
                    insert_ordered(&mut self.data, buffer);
                    offset = duplicate.start;
                }
                bytes.advance((duplicate.end - offset) as usize);
                offset = duplicate.end;
            }
            recvd.replace_finish(replace);
        } else if offset < self.bytes_read {
            if (offset + bytes.len() as u64) <= self.bytes_read {
                return Ok(());
            } else {
                let diff = self.bytes_read - offset;
                offset += diff;
                bytes.advance(diff as usize);
            }
        }

        // No early return when empty: the dedup loop above may already have pushed chunks.
        if !bytes.is_empty() {
            let buffer = Buffer::new(offset, bytes, allocation_size);
            self.buffered += buffer.bytes.len();
            self.allocated += buffer.allocation_size;
            insert_ordered(&mut self.data, buffer);
        }
        // `self.buffered` also counts duplicate bytes, therefore we use
        // `self.end - self.bytes_read` as an upper bound of buffered unique
        // bytes. This will cause a defragmentation if the amount of duplicate
        // bytes exceedes a proportion of the receive window size.
        let buffered = self.buffered.min((self.end - self.bytes_read) as usize);
        let over_allocation = self.allocated - buffered;
        // Rationale: on the one hand, we want to defragment rarely, ideally never
        // in non-pathological scenarios. However, a pathological or malicious
        // peer could send us one-byte frames, and since we use reference-counted
        // buffers in order to prevent copying, this could result in keeping a lot
        // of memory allocated. This limits over-allocation in proportion to the
        // buffered data. The constants are chosen somewhat arbitrarily and try to
        // balance between defragmentation overhead and over-allocation.
        let threshold = 32768.max(buffered * 3 / 2);
        // Small gapped frames hold over-allocation below the threshold, so bound the count too.
        if over_allocation > threshold || self.data.len() > COMPACT_THRESHOLD {
            self.defragment(0);
            // ngtcp2 uses a threshold of 4000 -- try to be a little more conservative?
            if self.data.len() > MAX_CHUNKS {
                return Err(TooManyChunks);
            }
        }

        Ok(())
    }

    /// Number of bytes consumed by the application
    #[verifier::external_body]
    pub(super) fn bytes_read(&self) -> (r: u64)
        ensures r == asm_read(self),
    {
        self.bytes_read
    }

    /// Discard all buffered data
    #[verifier::external_body]
    pub(super) fn clear(&mut self)
        ensures asm_read(self) == asm_read(old(self)), asm_end(self) == asm_end(old(self)),
            asm_ordered(self) == asm_ordered(old(self)), asm_empty(self),
    {
        self.data.clear();
        self.buffered = 0;
        self.allocated = 0;
    }
}

/// A chunk of data from the receive stream
#[derive(Debug, PartialEq, Eq)]
pub struct Chunk {
    /// The offset in the stream
    pub offset: u64,
    /// The contents of the chunk
    pub bytes: Bytes,
}

impl Chunk {
    fn new(offset: u64, bytes: Bytes) -> Self {
        Self { offset, bytes }
    }
}

} // verus!

#[derive(Debug, Eq)]
struct Buffer {
    offset: u64,
    bytes: Bytes,
    /// Size of the allocation behind `bytes`, if `defragmented == false`.
    /// Otherwise this will be set to `bytes.len()` by `try_mark_defragment`.
    /// Will never be less than `bytes.len()`.
    allocation_size: usize,
    defragmented: bool,
}

impl Buffer {
    /// Constructs a new fragmented Buffer
    fn new(offset: u64, bytes: Bytes, allocation_size: usize) -> Self {
        Self {
            offset,
            bytes,
            allocation_size,
            defragmented: false,
        }
    }

    /// Constructs a new defragmented Buffer
    fn new_defragmented(offset: u64, bytes: Bytes) -> Self {
        let allocation_size = bytes.len();
        Self {
            offset,
            bytes,
            allocation_size,
            defragmented: true,
        }
    }

    /// Exclusive upper bound of the covered index range
    fn end(&self) -> u64 {
        self.offset + self.bytes.len() as u64
    }

    /// Discards data before `offset` and flags `self` as defragmented if it has good utilization
    fn try_mark_defragment(&mut self, offset: u64) {
        let duplicate = offset.saturating_sub(self.offset) as usize;
        self.offset = self.offset.max(offset);
        if duplicate >= self.bytes.len() {
            // All bytes are duplicate
            self.bytes = Bytes::new();
            self.defragmented = true;
            self.allocation_size = 0;
            return;
        }
        self.bytes.advance(duplicate);
        // Make sure that fragmented buffers with high utilization become defragmented and
        // defragmented buffers remain defragmented
        self.defragmented = self.defragmented || self.bytes.len() * 6 / 5 >= self.allocation_size;
        if self.defragmented {
            // Make sure that defragmented buffers do not contribute to over-allocation
            self.allocation_size = self.bytes.len();
        }
    }
}

impl Ord for Buffer {
    // Ascending offset, longer chunks first at equal offsets
    fn cmp(&self, other: &Self) -> Ordering {
        self.offset
            .cmp(&other.offset)
            .then(other.bytes.len().cmp(&self.bytes.len()))
    }
}

impl PartialOrd for Buffer {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Buffer {
    fn eq(&self, other: &Self) -> bool {
        (self.offset, self.bytes.len()) == (other.offset, other.bytes.len())
    }
}

#[derive(Debug, Default)]
enum State {
    #[default]
    Ordered,
    Unordered {
        /// The set of offsets that have been received from the peer, including portions not yet
        /// read by the application.
        recvd: RangeSet,
    },
}

impl State {
    fn is_ordered(&self) -> bool {
        matches!(self, Self::Ordered)
    }
}

verus! {

/// Error indicating that an ordered read was performed on a stream after an unordered read
#[derive(Debug)]
pub(crate) struct IllegalOrderedRead;

/// Error indicating that too many chunks are buffered due to maliciously small/gapped frames
#[derive(Debug)]
pub(crate) struct TooManyChunks;

} // verus!

/// O(1) for a frame in order or below everything buffered, otherwise an insert that
/// shifts up to half of `data` (see `COMPACT_THRESHOLD`)
fn insert_ordered(data: &mut VecDeque<Buffer>, buffer: Buffer) {
    if data.back().is_none_or(|back| *back <= buffer) {
        data.push_back(buffer);
        return;
    }
    // Order among equal chunks is unspecified, as it was under the heap, so a duplicate
    // of the front takes this path rather than an insert
    if data.front().is_some_and(|front| buffer <= *front) {
        data.push_front(buffer);
        return;
    }
    let idx = data.partition_point(|chunk| *chunk <= buffer);
    data.insert(idx, buffer);
}

/// Bound on the number of distinct spans kept for a stream
///
/// Independent of how much memory those spans over-allocate. A frame is rejected only
/// if compaction cannot get the count back down to this.
const MAX_CHUNKS: usize = 1024;

/// Minimum size of a defragmented chunk that is retained without coalescing.
///
/// Chunks below this size will be copied on every compaction. 128 bytes balances
/// being cheap to copy while reducing the overhead of many small buffer nodes.
const MIN_RETAINED_CHUNK_SIZE: usize = 128;

/// Chunk count past which `insert` compacts before deciding whether to reject
///
/// Above `MAX_CHUNKS` so a flood of mergeable frames cannot force a defragmentation
/// per frame.
const COMPACT_THRESHOLD: usize = 2 * MAX_CHUNKS;


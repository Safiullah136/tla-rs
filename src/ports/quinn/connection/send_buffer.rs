// [port, seeded] quinn-proto `src/connection/send_buffer.rs` at the pin (third_party/quinn.lock), by scripts/port_seed_quinn.py.
use std::{collections::VecDeque, ops::Range};

use crate::ports::quinn::shims::bytes::{Buf, Bytes};

use crate::ports::quinn::{VarInt, range_set::RangeSet};
use crate::ports::quinn::range_set::{rs_has, rs_wf};
use crate::ports::quinn::support_specs::{vi, varint_bound, axiom_varint_bound};

use vstd::prelude::*;

verus! {

broadcast use axiom_varint_bound;

/// [port, Q2] The total length of the segments.
pub open spec fn sum_lens(q: Seq<Bytes>) -> nat
    decreases q.len(),
{
    if q.len() == 0 { 0 } else { q[0]@.len() + sum_lens(q.drop_first()) }
}

proof fn lemma_sum_lens_push(q: Seq<Bytes>, b: Bytes)
    ensures sum_lens(q.push(b)) == sum_lens(q) + b@.len(),
    decreases q.len(),
{
    let p = q.push(b);
    assert(sum_lens(p) == p[0]@.len() + sum_lens(p.drop_first()));
    if q.len() > 0 {
        assert(p.drop_first() =~= q.drop_first().push(b));
        assert(p[0] == q[0]);
        lemma_sum_lens_push(q.drop_first(), b);
        assert(sum_lens(q) == q[0]@.len() + sum_lens(q.drop_first()));
    } else {
        assert(p.drop_first() =~= Seq::<Bytes>::empty());
        assert(p[0] == b);
        assert(sum_lens(p.drop_first()) == 0);
    }
}

/// [port, Q3] The bytes the segments hold, in order.
pub open spec fn seg_bytes(q: Seq<Bytes>) -> Seq<u8>
    decreases q.len(),
{
    if q.len() == 0 { Seq::empty() } else { q[0]@ + seg_bytes(q.drop_first()) }
}

proof fn lemma_seg_bytes_push(q: Seq<Bytes>, b: Bytes)
    ensures seg_bytes(q.push(b)) == seg_bytes(q) + b@,
    decreases q.len(),
{
    let p = q.push(b);
    if q.len() > 0 {
        assert(p.drop_first() =~= q.drop_first().push(b));
        assert(p[0] == q[0]);
        lemma_seg_bytes_push(q.drop_first(), b);
        assert(seg_bytes(p) =~= seg_bytes(q) + b@);
    } else {
        assert(p.drop_first() =~= Seq::<Bytes>::empty());
        assert(p[0] == b);
        assert(seg_bytes(p.drop_first()) == Seq::<u8>::empty());
        assert(seg_bytes(q) == Seq::<u8>::empty());
        assert(seg_bytes(p) =~= seg_bytes(q) + b@);
    }
}

proof fn lemma_seg_bytes_len(q: Seq<Bytes>)
    ensures seg_bytes(q).len() == sum_lens(q),
    decreases q.len(),
{
    if q.len() > 0 { lemma_seg_bytes_len(q.drop_first()); }
}

/// Dropping the first segment drops its bytes.
proof fn lemma_seg_bytes_drop_first(q: Seq<Bytes>)
    requires q.len() > 0,
    ensures seg_bytes(q.drop_first()) == seg_bytes(q).subrange(q[0]@.len() as int, seg_bytes(q).len() as int),
{
    assert(seg_bytes(q) == q[0]@ + seg_bytes(q.drop_first()));
    assert(seg_bytes(q.drop_first()) =~= seg_bytes(q).subrange(q[0]@.len() as int, seg_bytes(q).len() as int));
}

/// Trimming `n` bytes off the first segment trims them off the whole.
proof fn lemma_seg_bytes_front(q: Seq<Bytes>, p: Seq<Bytes>, n: int)
    requires
        q.len() > 0, p.len() == q.len(), p.drop_first() == q.drop_first(), 0 <= n <= q[0]@.len(),
        p[0]@ == q[0]@.subrange(n, q[0]@.len() as int),
    ensures seg_bytes(p) == seg_bytes(q).subrange(n, seg_bytes(q).len() as int),
{
    assert(seg_bytes(q) == q[0]@ + seg_bytes(q.drop_first()));
    assert(seg_bytes(p) == p[0]@ + seg_bytes(p.drop_first()));
    assert(seg_bytes(p) =~= seg_bytes(q).subrange(n, seg_bytes(q).len() as int));
}

/// A segment count is at most the total length when no segment is empty.
proof fn lemma_count_le_sum(q: Seq<Bytes>)
    requires forall|i: int| 0 <= i < q.len() ==> (#[trigger] q[i])@.len() > 0,
    ensures q.len() <= sum_lens(q),
    decreases q.len(),
{
    if q.len() > 0 {
        assert forall|i: int| 0 <= i < q.drop_first().len() implies (#[trigger] q.drop_first()[i])@.len() > 0 by {
            assert(q.drop_first()[i] == q[i + 1]);
        }
        lemma_count_le_sum(q.drop_first());
    }
}

/// Buffer of outgoing retransmittable stream data
#[derive(Default, Debug)]
pub(super) struct SendBuffer {
    /// Data queued by the application but not yet acknowledged. May or may not have been sent.
    unacked_segments: VecDeque<Bytes>,
    /// Total size of `unacked_segments`
    unacked_len: usize,
    /// Acknowledged bytes removed from the first segment's view but still held by its allocation
    front_trimmed: usize,
    /// The first offset that hasn't been written by the application, i.e. the offset past the end of `unacked`
    offset: u64,
    /// The first offset that hasn't been sent
    ///
    /// Always lies in (offset - unacked.len())..offset
    unsent: u64,
    /// Acknowledged ranges which couldn't be discarded yet as they don't include the earliest
    /// offset in `unacked`
    // TODO: Recover storage from these by compacting (#700)
    acks: RangeSet,
    /// Previously transmitted ranges deemed lost
    retransmits: RangeSet,
}

impl SendBuffer {
    /// [port, Q2] The buffer's invariant: the segments hold `unacked_len` bytes, none empty; the unacknowledged
    /// bytes are the stream's last `unacked_len`; `unsent` lies in them; offsets stay below 2^62 (the stream's
    /// limit); acknowledged ranges not yet discarded lie past the discarded prefix; ranges to retransmit lie in it
    /// too, and in what was written.
    pub(super) closed spec fn wf(&self) -> bool {
        let base = self.offset - self.unacked_len;
        &&& self.acks.wf() && self.retransmits.wf()
        &&& sum_lens(self.unacked_segments@) == self.unacked_len
        &&& forall|i: int| 0 <= i < self.unacked_segments@.len() ==> (#[trigger] self.unacked_segments@[i])@.len() > 0
        &&& self.offset < varint_bound()
        &&& self.unacked_len + self.front_trimmed <= self.offset
        &&& base <= self.unsent <= self.offset
        &&& forall|y: u64| #[trigger] rs_has(self.acks@, y) ==> base <= y && y < self.unsent
        &&& forall|y: u64| #[trigger] rs_has(self.retransmits@, y) ==> base <= y && y < self.offset
        &&& forall|y: u64| #[trigger] rs_has(self.acks@, y) ==> !rs_has(self.retransmits@, y)
    }

    /// [port, Q3] The bounds `wf` gives, for the coupling: nothing past the end was sent, and the end is a `VarInt`.
    pub(super) proof fn lemma_wf_bounds(&self)
        requires self.wf(),
        ensures self.spec_unsent() <= self.spec_offset(), self.spec_offset() < crate::ports::quinn::support_specs::varint_bound(),
            0 <= self.spec_base() <= self.spec_unsent(), self.spec_data().len() == self.spec_offset() - self.spec_base(),
    {
        self.lemma_data_len();
    }

    pub(super) closed spec fn spec_offset(&self) -> u64 { self.offset }
    pub(super) closed spec fn spec_unsent(&self) -> u64 { self.unsent }
    /// The first offset not yet acknowledged (and discarded).
    pub(super) closed spec fn spec_base(&self) -> int { self.offset - self.unacked_len }
    pub(super) closed spec fn spec_unacked(&self) -> nat { self.unacked_len as nat }
    pub(super) closed spec fn spec_buffered(&self) -> nat { (self.unacked_len + self.front_trimmed) as nat }
    /// `y` is queued for retransmission.
    pub(super) closed spec fn spec_lost(&self, y: u64) -> bool { rs_has(self.retransmits@, y) }
    /// [port, Q3] The bytes the unacknowledged segments hold: the stream's bytes from `spec_base()` on.
    pub(super) closed spec fn spec_data(&self) -> Seq<u8> { seg_bytes(self.unacked_segments@) }

    /// [port, Q3] The unacknowledged bytes number `spec_unacked()`.
    pub(super) proof fn lemma_data_len(&self)
        requires self.wf(),
        ensures self.spec_data().len() == self.spec_unacked(),
    {
        lemma_seg_bytes_len(self.unacked_segments@);
    }

    /// Construct an empty buffer at the initial offset
    // [port, QT4] `Self::default()` (the derived `Default`): trusted for this specification
    #[verifier::external_body]
    pub(super) fn new() -> (r: Self)
        ensures r.wf(), r.spec_offset() == 0, r.spec_unsent() == 0, r.spec_unacked() == 0, r.spec_buffered() == 0,
            forall|y: u64| !#[trigger] r.spec_lost(y), r.spec_data() == Seq::<u8>::empty(), r.spec_base() == 0,
    {
        Self::default()
    }

    /// Append application data to the end of the stream
    pub(super) fn write(&mut self, data: Bytes)
        requires
            old(self).wf(), data@.len() > 0,
            old(self).spec_offset() + data@.len() < varint_bound(),
        ensures
            self.wf(),
            self.spec_offset() == old(self).spec_offset() + data@.len(),
            self.spec_unsent() == old(self).spec_unsent(),
            self.spec_base() == old(self).spec_base(),
            self.spec_buffered() == old(self).spec_buffered() + data@.len(),
            forall|y: u64| #[trigger] self.spec_lost(y) == old(self).spec_lost(y),
            self.spec_data() == old(self).spec_data() + data@, // [port, Q3]
    {
        let ghost q = self.unacked_segments@;
        self.unacked_len += data.len();
        self.offset += data.len() as u64;
        self.unacked_segments.push_back(data);
        proof {
            lemma_seg_bytes_push(q, data);
            lemma_sum_lens_push(q, data);
            assert forall|i: int| 0 <= i < self.unacked_segments@.len() implies (#[trigger] self.unacked_segments@[i])@.len() > 0 by {
                if i < q.len() { assert(self.unacked_segments@[i] == q[i]); }
            }
        }
    }

    /// Discard a range of acknowledged stream data
    pub(super) fn ack(&mut self, mut range: Range<u64>)
        requires
            old(self).wf(),
            // [host contract] an acknowledged range was sent, and is not queued for retransmission (a stream byte is
            // in at most one packet in flight: quinn retransmits a range only after its packet is declared lost)
            range.end <= old(self).spec_unsent(),
            forall|y: u64| range.start <= y && y < range.end ==> !#[trigger] old(self).spec_lost(y),
        ensures
            self.wf(),
            self.spec_offset() == old(self).spec_offset(),
            self.spec_unsent() == old(self).spec_unsent(),
            self.spec_base() >= old(self).spec_base(),
            self.spec_buffered() <= old(self).spec_buffered(),
            self.spec_unacked() <= old(self).spec_unacked(),
            forall|y: u64| #[trigger] self.spec_lost(y) == old(self).spec_lost(y),
            // [port, Q3] the acknowledged prefix leaves the bytes held
            self.spec_data() == old(self).spec_data().subrange(self.spec_base() - old(self).spec_base(),
                old(self).spec_data().len() as int),
    {
        proof { self.lemma_data_len(); }
        // Clamp the range to data which is still tracked
        let base_offset = self.offset - self.unacked_len as u64;
        range.start = base_offset.max(range.start);
        range.end = base_offset.max(range.end);

        let ghost a1 = self.acks@;
        let ghost rg = range;
        self.acks.insert(range);
        proof {
            assert forall|y: u64| #[trigger] rs_has(self.acks@, y) implies
                base_offset <= y && y < self.unsent && !rs_has(self.retransmits@, y) by {
                assert(self.acks.has(y));
                if !rs_has(a1, y) {
                    assert(rg.start <= y && y < rg.end);
                    assert(!old(self).spec_lost(y));
                }
            }
        }

        while self.acks.min() == Some(self.offset - self.unacked_len as u64)
            invariant
                self.wf(),
                self.offset == old(self).offset, self.unsent == old(self).unsent,
                self.retransmits == old(self).retransmits,
                self.offset - self.unacked_len >= old(self).offset - old(self).unacked_len,
                self.unacked_len + self.front_trimmed <= old(self).unacked_len + old(self).front_trimmed,
                // [port, Q3] the bytes held
                old(self).spec_data().len() == old(self).unacked_len,
                self.spec_data() == old(self).spec_data().subrange(self.spec_base() - old(self).spec_base(),
                    old(self).spec_data().len() as int),
            decreases self.acks@.dom().len(),
        {
            let ghost a0 = self.acks@;
            let ghost base = self.offset - self.unacked_len;
            proof { self.acks.lemma_finite(); }
            let prefix = self.acks.pop_min().unwrap();
            let mut to_advance = (prefix.end - prefix.start) as usize;
            proof {
                assert(prefix.start == base);
                // the prefix lies in what was written, and every later range starts past it
                assert(rs_has(a0, (prefix.end - 1) as u64));
                // nothing queued for retransmission lies in the prefix (it is acknowledged)
                assert forall|y: u64| #[trigger] rs_has(self.retransmits@, y) implies prefix.end <= y by {
                    if y < prefix.end { assert(a0.contains_key(prefix.start) && prefix.start <= y); assert(rs_has(a0, y)); }
                }
                assert forall|y: u64| #[trigger] rs_has(self.acks@, y) implies prefix.end <= y && y < self.unsent by {
                    let k = choose|k: u64| #[trigger] self.acks@.contains_key(k) && k <= y && y < self.acks@[k];
                    assert(a0.contains_key(k) && a0.contains_key(prefix.start) && k != prefix.start);
                    assert(rs_has(a0, y));
                }
            }

            self.unacked_len -= to_advance;
            let ghost uf0 = self.unacked_len + to_advance + self.front_trimmed;
            while to_advance > 0
                invariant
                    self.unacked_len + to_advance + self.front_trimmed <= uf0,
                    sum_lens(self.unacked_segments@) == self.unacked_len + to_advance,
                    forall|i: int| 0 <= i < self.unacked_segments@.len() ==> (#[trigger] self.unacked_segments@[i])@.len() > 0,
                    self.unacked_len + to_advance + self.front_trimmed <= self.offset,
                    self.offset < varint_bound(),
                    // [port, Q3] the bytes held: what the outer step started with, less what was trimmed
                    self.offset == old(self).offset,
                    old(self).spec_data().len() == old(self).unacked_len,
                    old(self).offset - old(self).unacked_len <= self.offset - self.unacked_len - to_advance,
                    seg_bytes(self.unacked_segments@) == old(self).spec_data().subrange(
                        (self.offset - self.unacked_len - to_advance) - (old(self).offset - old(self).unacked_len),
                        old(self).spec_data().len() as int),
                decreases to_advance,
            {
                let ghost q = self.unacked_segments@;
                let front = self
                    .unacked_segments
                    .front_mut()
                    .expect("Expected buffered data");

                if front.len() <= to_advance {
                    to_advance -= front.len();
                    self.unacked_segments.pop_front();
                    self.front_trimmed = 0;
                    proof {
                        assert(self.unacked_segments@ =~= q.drop_first());
                        lemma_seg_bytes_drop_first(q);
                        assert forall|i: int| 0 <= i < self.unacked_segments@.len() implies (#[trigger] self.unacked_segments@[i])@.len() > 0 by {
                            assert(self.unacked_segments@[i] == q[i + 1]);
                        }
                        lemma_count_le_sum(self.unacked_segments@);
                    }

                    if self.unacked_segments.len() * 4 < self.unacked_segments.capacity() {
                        self.unacked_segments.shrink_to_fit();
                    }
                } else {
                    let ghost f0 = *front;
                    let ghost to_advance_0 = to_advance;
                    front.advance(to_advance);
                    self.front_trimmed += to_advance;
                    to_advance = 0;
                    proof {
                        assert(self.unacked_segments@.drop_first() =~= q.drop_first());
                        assert forall|i: int| 0 <= i < self.unacked_segments@.len() implies (#[trigger] self.unacked_segments@[i])@.len() > 0 by {
                            if i > 0 { assert(self.unacked_segments@[i] == q[i]); }
                        }
                        lemma_seg_bytes_front(q, self.unacked_segments@, (to_advance_0 as int));
                    }
                }
            }
            proof {
                let nb = self.offset - self.unacked_len;
                assert(nb == prefix.end);
                assert(sum_lens(self.unacked_segments@) == self.unacked_len);
                assert(self.unacked_len + self.front_trimmed <= self.offset);
                assert(nb <= self.unsent <= self.offset);
                assert(forall|y: u64| #[trigger] rs_has(self.acks@, y) ==> nb <= y && y < self.unsent);
                assert(forall|y: u64| #[trigger] rs_has(self.retransmits@, y) ==> nb <= y && y < self.offset);
                assert forall|y: u64| #[trigger] rs_has(self.acks@, y) implies !rs_has(self.retransmits@, y) by {
                    crate::ports::quinn::range_set::lemma_has_remove(a0, prefix.start, y);
                }
            }
        }
    }

    /// Compute the next range to transmit on this stream and update state to account for that
    /// transmission.
    ///
    /// `max_len` here includes the space which is available to transmit the
    /// offset and length of the data to send. The caller has to guarantee that
    /// there is at least enough space available to write maximum-sized metadata
    /// (8 byte offset + 8 byte length).
    ///
    /// The method returns a tuple:
    /// - The first return value indicates the range of data to send
    /// - The second return value indicates whether the length needs to be encoded
    ///   in the STREAM frames metadata (`true`), or whether it can be omitted
    ///   since the selected range will fill the whole packet.
    pub(super) fn poll_transmit(&mut self, mut max_len: usize) -> (r: (Range<u64>, bool))
        requires old(self).wf(), max_len >= 8 + 8,
        ensures
            self.wf(),
            self.spec_offset() == old(self).spec_offset(),
            self.spec_base() == old(self).spec_base(),
            self.spec_buffered() == old(self).spec_buffered(),
            self.spec_unsent() >= old(self).spec_unsent(),
            // what to send lies past the discarded prefix and in what was written
            self.spec_base() <= r.0.start && r.0.start <= r.0.end && r.0.end <= self.spec_offset(),
            // [port, Q3] the retransmission queue only shrinks; when it lies below `unsent` (the host's contract on
            // `retransmit`), `unsent` becomes the larger of itself and the range's end
            forall|y: u64| #[trigger] self.spec_lost(y) ==> old(self).spec_lost(y), self.spec_data() == old(self).spec_data(),
            (forall|y: u64| #[trigger] old(self).spec_lost(y) ==> y < old(self).spec_unsent()) ==> self.spec_unsent()
                == (if r.0.end > old(self).spec_unsent() { r.0.end } else { old(self).spec_unsent() }),
    {
        debug_assert!(max_len >= 8 + 8);
        let mut encode_length = false;

        let ghost r0 = self.retransmits@;
        if let Some(range) = self.retransmits.pop_min() {
            // Retransmit sent data
            proof {
                // the popped range lies in what the queue held, so below 2^62
                assert(r0.contains_key(range.start) && range.start < r0[range.start]);
                assert(rs_has(r0, range.start));
                assert(rs_has(r0, (range.end - 1) as u64));
                // what is left of the queue is part of it
                assert forall|y: u64| #[trigger] rs_has(self.retransmits@, y) implies rs_has(r0, y) by {
                    crate::ports::quinn::range_set::lemma_has_remove(r0, range.start, y);
                }
            }

            // When the offset is known, we know how many bytes are required to encode it.
            // Offset 0 requires no space
            if range.start != 0 {
                max_len -= VarInt::size(unsafe { VarInt::from_u64_unchecked(range.start) });
            }
            if range.end - range.start < max_len as u64 {
                encode_length = true;
                max_len -= 8;
            }

            let end = range.end.min((max_len as u64).saturating_add(range.start));
            if end != range.end {
                let ghost r1 = self.retransmits@;
                self.retransmits.insert(end..range.end);
                proof {
                    assert forall|y: u64| #[trigger] rs_has(self.retransmits@, y) implies rs_has(r0, y) by {
                        assert(self.retransmits.has(y));
                        if !rs_has(r1, y) {
                            assert(range.start <= y && y < r0[range.start]);
                        }
                    }
                }
            }
            proof {
                assert forall|y: u64| #[trigger] rs_has(self.acks@, y) implies !rs_has(self.retransmits@, y) by {
                    if rs_has(self.retransmits@, y) { assert(rs_has(r0, y)); }
                }
                assert forall|y: u64| #[trigger] self.spec_lost(y) implies old(self).spec_lost(y) by {
                    assert(rs_has(r0, y));
                }
                // the range's last byte was queued, so below `unsent` when the queue is
                assert(old(self).spec_lost((range.end - 1) as u64));
            }
            return (range.start..end, encode_length);
        }

        // Transmit new data

        // When the offset is known, we know how many bytes are required to encode it.
        // Offset 0 requires no space
        if self.unsent != 0 {
            max_len -= VarInt::size(unsafe { VarInt::from_u64_unchecked(self.unsent) });
        }
        if self.offset - self.unsent < max_len as u64 {
            encode_length = true;
            max_len -= 8;
        }

        let end = self
            .offset
            .min((max_len as u64).saturating_add(self.unsent));
        let result = self.unsent..end;
        self.unsent = end;
        (result, encode_length)
    }

    /// Returns data which is associated with a range
    ///
    /// This function can return a subset of the range, if the data is stored
    /// in noncontiguous fashion in the send buffer. In this case callers
    /// should call the function again with an incremented start offset to
    /// retrieve more data.
    // [port, QT4] the loop over the segments returns a slice of one of them (`&segment[a..b]`, reached through
    // `Bytes`' `Deref`, which Verus does not follow): trusted for this specification
    #[verifier::external_body]
    pub(super) fn get(&self, offsets: Range<u64>) -> (r: &[u8])
        requires
            self.wf(),
            self.spec_base() <= offsets.start, offsets.start < offsets.end, offsets.end <= self.spec_offset(),
        ensures 0 < r@.len() <= offsets.end - offsets.start,
            // [port, Q3] the bytes held at those offsets
            r@ == self.spec_data().subrange(offsets.start - self.spec_base(), offsets.start - self.spec_base() + r@.len()),
    {
        let base_offset = self.offset - self.unacked_len as u64;

        let mut segment_offset = base_offset;
        for segment in self.unacked_segments.iter() {
            if offsets.start >= segment_offset
                && offsets.start < segment_offset + segment.len() as u64
            {
                let start = (offsets.start - segment_offset) as usize;
                let end = (offsets.end - segment_offset) as usize;

                return &segment[start..end.min(segment.len())];
            }
            segment_offset += segment.len() as u64;
        }

        &[]
    }

    /// Release abandoned data while preserving the final offset for RESET_STREAM
    // [port, QT4] `..Self::default()` (the derived `Default`): trusted for this specification
    #[verifier::external_body]
    pub(super) fn discard(&mut self)
        requires old(self).wf(),
        ensures
            self.wf(),
            self.spec_offset() == old(self).spec_offset(), self.spec_unsent() == old(self).spec_offset(),
            self.spec_unacked() == 0, self.spec_buffered() == 0,
            forall|y: u64| !#[trigger] self.spec_lost(y), self.spec_data() == Seq::<u8>::empty(),
            self.spec_base() == self.spec_offset() as int,
    {
        *self = Self {
            offset: self.offset,
            unsent: self.offset,
            ..Self::default()
        };
    }

    /// Queue a range of sent but unacknowledged data to be retransmitted
    pub(super) fn retransmit(&mut self, range: Range<u64>)
        requires
            old(self).wf(),
            // [host contract] a lost range was sent and has not been acknowledged (a stream byte is in at most one
            // packet in flight)
            range.end <= old(self).spec_unsent(),
            range.start < range.end ==> old(self).spec_base() <= range.start,
            forall|y: u64| range.start <= y && y < range.end ==> !#[trigger] old(self).spec_acked(y),
        ensures
            self.wf(),
            self.spec_offset() == old(self).spec_offset(), self.spec_unsent() == old(self).spec_unsent(),
            self.spec_base() == old(self).spec_base(), self.spec_buffered() == old(self).spec_buffered(),
            // [port, Q3] the queue gains the range
            forall|y: u64| #[trigger] self.spec_lost(y) ==> old(self).spec_lost(y) || (range.start <= y && y < range.end),
            self.spec_data() == old(self).spec_data(),
    {
        debug_assert!(range.end <= self.unsent, "unsent data can't be lost");
        let ghost r0 = self.retransmits@;
        self.retransmits.insert(range);
        proof {
            assert forall|y: u64| #[trigger] self.spec_lost(y) implies old(self).spec_lost(y)
                || (range.start <= y && y < range.end) by {
                assert(self.retransmits.has(y));
            }
            assert forall|y: u64| #[trigger] rs_has(self.retransmits@, y) implies
                self.offset - self.unacked_len <= y && y < self.offset && !rs_has(self.acks@, y) by {
                assert(self.retransmits.has(y));
                if !rs_has(r0, y) {
                    assert(range.start <= y && y < range.end);
                    assert(!old(self).spec_acked(y));
                }
            }
        }
    }

    pub(super) fn retransmit_all_for_0rtt(&mut self)
        requires
            old(self).wf(),
            // [host contract] nothing is acknowledged in 0-RTT
            old(self).spec_offset() == old(self).spec_unacked(),
            forall|y: u64| !#[trigger] old(self).spec_acked(y),
        ensures
            self.wf(),
            self.spec_offset() == old(self).spec_offset(), self.spec_unsent() == 0,
            self.spec_base() == old(self).spec_base(), self.spec_buffered() == old(self).spec_buffered(),
            self.spec_unacked() == old(self).spec_unacked(),
            forall|y: u64| #[trigger] self.spec_acked(y) == old(self).spec_acked(y),
    {
        debug_assert_eq!(self.offset, self.unacked_len as u64);
        self.unsent = 0;
        proof {
            assert forall|y: u64| #[trigger] rs_has(self.acks@, y) implies false by {
                assert(!old(self).spec_acked(y));
            }
        }
    }

    /// First stream offset unwritten by the application, i.e. the offset that the next write will
    /// begin at
    pub(super) fn offset(&self) -> (r: u64)
        ensures r == self.spec_offset(),
    {
        self.offset
    }

    /// Whether all sent data has been acknowledged
    pub(super) fn is_fully_acked(&self) -> (r: bool)
        ensures r == (self.spec_unacked() == 0),
    {
        self.unacked_len == 0
    }

    /// Whether there's data to send
    ///
    /// There may be sent unacknowledged data even when this is false.
    pub(super) fn has_unsent_data(&self) -> (r: bool)
        requires self.wf(),
    {
        self.unsent != self.offset || !self.retransmits.is_empty()
    }

    /// Bytes still retained from application writes, including acknowledged data
    pub(super) fn buffered(&self) -> (r: u64)
        requires self.wf(),
        ensures r == self.spec_buffered(),
    {
        (self.unacked_len + self.front_trimmed) as u64
    }

    /// `y` is acknowledged but not yet discarded.
    pub(super) closed spec fn spec_acked(&self, y: u64) -> bool { rs_has(self.acks@, y) }
}

} // verus!


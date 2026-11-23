//! Port of smoltcp `src/storage/assembler.rs` (pinned: third_party/smoltcp.lock).
//! Seeded by scripts/port_seed_smoltcp.py (import re-anchoring, feature resolution,
//! test module not carried); every further edit is logged in
//! docs/ghost-log/smoltcp/port-audit.md. Measure with scripts/port_diff_smoltcp.sh.

use core::fmt;

use crate::ports::smoltcp::shims::config::ASSEMBLER_MAX_SEGMENT_COUNT;
use vstd::prelude::*;

// [port, N2] The module is inside `verus!` (formatting outside, the code unmoved). The assembler's
// abstraction is the set of offsets it holds data for (`spec_has`) and how far that data reaches
// (`spec_extent`). Every body is verified against its contract (port-audit.md §5.14).
verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
pub struct TooManyHolesError;

} // verus! [port, T8]

impl fmt::Display for TooManyHolesError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "too many holes")
    }
}

impl core::error::Error for TooManyHolesError {}

verus! { // [port, T8]

/// A contiguous chunk of absent data, followed by a contiguous chunk of present data.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
struct Contig {
    hole_size: usize,
    data_size: usize,
}

} // verus! [port, T8]

impl fmt::Display for Contig {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.has_hole() {
            write!(f, "({})", self.hole_size)?;
        }
        if self.has_hole() && self.has_data() {
            write!(f, " ")?;
        }
        if self.has_data() {
            write!(f, "{}", self.data_size)?;
        }
        Ok(())
    }
}

#[cfg(feature = "defmt")]
impl defmt::Format for Contig {
    fn format(&self, fmt: defmt::Formatter) {
        if self.has_hole() {
            defmt::write!(fmt, "({})", self.hole_size);
        }
        if self.has_hole() && self.has_data() {
            defmt::write!(fmt, " ");
        }
        if self.has_data() {
            defmt::write!(fmt, "{}", self.data_size);
        }
    }
}

verus! { // [port, T8]

impl Contig {
    /// [N2] `empty` as a spec (for the `const` initializer in `Assembler::new`).
    closed spec fn spec_empty() -> Contig {
        Contig { hole_size: 0, data_size: 0 }
    }

    const fn empty() -> (r: Contig)
        ensures r.hole_size == 0 && r.data_size == 0, r == Contig::spec_empty(), // [N2]
    {
        Contig {
            hole_size: 0,
            data_size: 0,
        }
    }

    fn hole_and_data(hole_size: usize, data_size: usize) -> (r: Contig)
        ensures r.hole_size == hole_size && r.data_size == data_size, // [N2]
    {
        Contig {
            hole_size,
            data_size,
        }
    }

    fn has_hole(&self) -> (r: bool)
        ensures r == (self.hole_size != 0), // [N2]
    {
        self.hole_size != 0
    }

    fn has_data(&self) -> (r: bool)
        ensures r == (self.data_size != 0), // [N2]
    {
        self.data_size != 0
    }

    fn total_size(&self) -> (r: usize)
        requires self.hole_size + self.data_size <= usize::MAX, // [N2]
        ensures r == self.hole_size + self.data_size,
    {
        self.hole_size + self.data_size
    }

    fn shrink_hole_by(&mut self, size: usize)
        requires size <= old(self).hole_size, // [N2]
        ensures self.hole_size == old(self).hole_size - size, self.data_size == old(self).data_size,
    {
        self.hole_size -= size;
    }

    fn shrink_hole_to(&mut self, size: usize)
        requires size <= old(self).hole_size, old(self).hole_size + old(self).data_size <= usize::MAX, // [N2]
        ensures self.hole_size == size, self.hole_size + self.data_size == old(self).hole_size + old(self).data_size,
    {
        debug_assert!(self.hole_size >= size);

        let total_size = self.total_size();
        self.hole_size = size;
        self.data_size = total_size - size;
    }
}

/// A buffer (re)assembler.
///
/// Currently, up to a hardcoded limit of 4 or 32 holes can be tracked in the buffer.
#[derive(Debug, PartialEq, Eq, Clone, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
pub struct Assembler {
    contigs: [Contig; ASSEMBLER_MAX_SEGMENT_COUNT],
}

} // verus! [port, T8]

impl fmt::Display for Assembler {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "[ ")?;
        for contig in self.contigs.iter() {
            if !contig.has_data() {
                break;
            }
            write!(f, "{contig} ")?;
        }
        write!(f, "]")?;
        Ok(())
    }
}

#[cfg(feature = "defmt")]
impl defmt::Format for Assembler {
    fn format(&self, fmt: defmt::Formatter) {
        defmt::write!(fmt, "[ ");
        for contig in self.contigs.iter() {
            if !contig.has_data() {
                break;
            }
            defmt::write!(fmt, "{} ", contig);
        }
        defmt::write!(fmt, "]");
    }
}

verus! { // [port, T8]

// [N2] The abstraction, over the private contigs: contig `i` starts `start(i)` past the front; its
// hole comes first, then its data.
impl Assembler {
    pub closed spec fn spec_start(&self, i: int) -> int
        decreases i,
    {
        if i <= 0 { 0 } else { self.spec_start(i - 1) + self.contigs[i - 1].hole_size + self.contigs[i - 1].data_size }
    }

    /// Where contig `i`'s data starts and ends.
    pub closed spec fn spec_lo(&self, i: int) -> int {
        self.spec_start(i) + self.contigs[i].hole_size
    }

    pub closed spec fn spec_hi(&self, i: int) -> int {
        self.spec_lo(i) + self.contigs[i].data_size
    }

    /// One of the first `m` contigs holds data at offset `k` (a finite disjunction, so that proofs
    /// unfold it rather than search for a witness).
    pub closed spec fn has_upto(&self, k: int, m: int) -> bool
        decreases m,
    {
        if m <= 0 { false } else { self.has_upto(k, m - 1) || (self.spec_lo(m - 1) <= k < self.spec_hi(m - 1)) }
    }

    /// The assembler holds data at offset `k` (relative to the front).
    pub closed spec fn spec_has(&self, k: int) -> bool {
        self.has_upto(k, ASSEMBLER_MAX_SEGMENT_COUNT as int)
    }

    /// No offset holds data.
    pub closed spec fn spec_no_data(&self) -> bool {
        forall|k: int| !self.spec_has(k)
    }

    /// `self` is `old` with `[offset, offset + size)` added and the first `n` offsets removed (all
    /// of them held data). Named so that callers that only need the extent do not see the quantifiers.
    pub open spec fn spec_added(&self, old: &Self, n: int, offset: int, size: int) -> bool { // [N3] open: the socket's coupling reads it
        &&& forall|k: int| 0 <= k < n ==> (old.spec_has(k) || offset <= k < offset + size)
        &&& forall|k: int| 0 <= k ==> (self.spec_has(k) == (old.spec_has(k + n) || offset <= k + n < offset + size))
    }

    /// [N3] The extent is not negative.
    pub proof fn lemma_extent_nonneg(&self)
        ensures self.spec_extent() >= 0,
    {
        reveal_with_fuel(Assembler::spec_start, 1);
        self.lemma_start_mono(0, ASSEMBLER_MAX_SEGMENT_COUNT as int);
    }

    /// [N3] Data sits at or past the front contig's hole.
    pub proof fn lemma_has_from_front(&self, k: int)
        requires self.wf(), self.spec_has(k),
        ensures self.spec_lo(0) <= k,
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
    }

    /// [N3] Data sits below the extent.
    pub proof fn lemma_has_below_extent(&self, k: int)
        requires self.wf(), self.spec_has(k),
        ensures 0 <= k < self.spec_extent(),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
    }

    /// [N2] Contigs only add to the offset.
    pub proof fn lemma_start_mono(&self, a: int, b: int)
        requires 0 <= a <= b,
        ensures self.spec_start(a) <= self.spec_start(b),
        decreases b - a,
    {
        if a < b { self.lemma_start_mono(a, b - 1); }
    }

    /// [N2, `add_then_remove_front`] Text at offset 0 shorter than the front hole: the hole shrinks,
    /// as if the text were added and removed at once.
    proof fn lemma_front_hole(o: Assembler, n: Assembler, sz: int)
        requires o.wf(), 0 <= sz < o.contigs[0].hole_size,
            n.contigs[0].hole_size == o.contigs[0].hole_size - sz, n.contigs[0].data_size == o.contigs[0].data_size,
            forall|x: int| 0 < x < ASSEMBLER_MAX_SEGMENT_COUNT ==> #[trigger] n.contigs[x] == o.contigs[x],
        ensures n.wf(), n.spec_extent() + sz == o.spec_extent(), n.spec_added(&o, sz, 0, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert(o.contigs[0].data_size != 0);
    }

    /// [N2, `add`] Appending: the first empty contig `i` gets `(off, sz)`.
    proof fn lemma_append(o: Assembler, n: Assembler, i: int, off: int, sz: int)
        requires o.wf(), 0 <= i < ASSEMBLER_MAX_SEGMENT_COUNT, 0 < sz, 0 <= off, i > 0 ==> off > 0,
            forall|x: int| 0 <= x < i ==> #[trigger] o.contigs[x].data_size != 0,
            o.contigs[i].data_size == 0,
            n.contigs[i].hole_size == off && n.contigs[i].data_size == sz,
            forall|x: int| 0 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && x != i ==> #[trigger] n.contigs[x] == o.contigs[x],
            o.spec_start(i) + off + sz <= isize::MAX,
        ensures n.wf(), o.spec_extent() == o.spec_start(i), n.spec_extent() == o.spec_start(i) + off + sz,
            forall|k: int| 0 <= k ==> n.spec_has(k) == (o.spec_has(k) || o.spec_start(i) + off <= k < o.spec_start(i) + off + sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| i <= x < ASSEMBLER_MAX_SEGMENT_COUNT implies #[trigger] o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[i].data_size != 0); }
        }
        assert forall|x: int| 0 <= x < i implies #[trigger] n.contigs[x].data_size != 0 by { assert(n.contigs[x] == o.contigs[x]); }
    }

    /// [N2, `add`] Inserting: `(off, sz)` falls strictly inside contig `i`'s hole; a new contig goes
    /// in at `i`, the rest move up (the last one was empty).
    proof fn lemma_insert(o: Assembler, n: Assembler, i: int, off: int, sz: int)
        requires o.wf(), 0 <= i < ASSEMBLER_MAX_SEGMENT_COUNT, 0 < sz, 0 <= off, i > 0 ==> off > 0,
            o.contigs[i].data_size != 0, off + sz < o.contigs[i].hole_size,
            o.contigs[ASSEMBLER_MAX_SEGMENT_COUNT - 1].data_size == 0,
            forall|x: int| 0 <= x < i ==> #[trigger] n.contigs[x] == o.contigs[x],
            n.contigs[i].hole_size == off && n.contigs[i].data_size == sz,
            n.contigs[i + 1].hole_size == o.contigs[i].hole_size - off - sz,
            n.contigs[i + 1].data_size == o.contigs[i].data_size,
            forall|x: int| i + 1 < x < ASSEMBLER_MAX_SEGMENT_COUNT ==> #[trigger] n.contigs[x] == o.contigs[x - 1],
        ensures n.wf(), n.spec_extent() == o.spec_extent(),
            forall|k: int| 0 <= k ==> n.spec_has(k) == (o.spec_has(k) || o.spec_start(i) + off <= k < o.spec_start(i) + off + sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
    }

    /// [N2, `add`] Merging: `(off, sz)` starts within or right after contig `i`'s data (or in its
    /// hole and reaches the data); contigs `i + 1 .. m` are absorbed into `i`, whose data then reaches
    /// `max(start(m), end)`; contigs `m ..` move down to `i + 1 ..`, the first losing what the data
    /// grew past `start(m)` from its hole. `merge_pre` states the two states, `merge_post` the result.
    closed spec fn merge_pre(o: Assembler, n: Assembler, i: int, m: int, off: int, sz: int) -> bool {
        &&& o.wf() && 0 <= i < m <= ASSEMBLER_MAX_SEGMENT_COUNT && 0 < sz && 0 <= off <= o.contigs[i].hole_size + o.contigs[i].data_size
        &&& (i > 0 ==> off > 0) && o.contigs[i].data_size != 0 && (o.spec_start(i) + off + sz) <= isize::MAX
        &&& off < o.contigs[i].hole_size ==> off + sz >= o.contigs[i].hole_size
        &&& forall|x: int| i < x < m ==> #[trigger] o.contigs[x].data_size != 0 && (o.spec_start(i) + off + sz) >= o.spec_lo(x)
        &&& m < ASSEMBLER_MAX_SEGMENT_COUNT ==> (o.contigs[m].data_size == 0 || (o.spec_start(i) + off + sz) < o.spec_lo(m))
        &&& forall|x: int| 0 <= x < i ==> #[trigger] n.contigs[x] == o.contigs[x]
        &&& n.contigs[i].hole_size == (if off < o.contigs[i].hole_size { off } else { o.contigs[i].hole_size as int })
        &&& n.contigs[i].hole_size + n.contigs[i].data_size == (if (o.spec_start(i) + off + sz) > o.spec_start(m) { (o.spec_start(i) + off + sz) } else { o.spec_start(m) }) - o.spec_start(i)
        &&& forall|x: int| i < x < ASSEMBLER_MAX_SEGMENT_COUNT ==> #[trigger] n.contigs[x] == (if x - i - 1 + m < ASSEMBLER_MAX_SEGMENT_COUNT {
                Contig { hole_size: (o.contigs[x - i - 1 + m].hole_size - (if x == i + 1 && o.contigs[m].data_size != 0 && (o.spec_start(i) + off + sz) > o.spec_start(m)
                        { (o.spec_start(i) + off + sz) - o.spec_start(m) } else { 0 })) as usize,
                    data_size: o.contigs[x - i - 1 + m].data_size }
            } else { Contig::spec_empty() })
    }

    closed spec fn merge_post(o: Assembler, n: Assembler, i: int, off: int, sz: int) -> bool {
        &&& n.wf()
        &&& n.spec_extent() == (if (o.spec_start(i) + off + sz) > o.spec_extent() { (o.spec_start(i) + off + sz) } else { o.spec_extent() })
        &&& forall|k: int| 0 <= k ==> n.spec_has(k) == (o.spec_has(k) || o.spec_start(i) + off <= k < (o.spec_start(i) + off + sz))
    }

    /// [N2, `add`] `merge_pre` from what the three steps of `add` leave: `c1` after the coalescing,
    /// `c2` after the shift, `n` after the extension (each a plain field relation).
    proof fn lemma_merge_from_steps(o: Assembler, c1: Assembler, c2: Assembler, n: Assembler, i: int, m: int, off: int, sz: int)
        requires o.wf(), 0 <= i < m <= ASSEMBLER_MAX_SEGMENT_COUNT, 0 < sz, 0 <= off <= o.contigs[i].hole_size + o.contigs[i].data_size,
            i > 0 ==> off > 0, o.contigs[i].data_size != 0, (o.spec_start(i) + off + sz) <= isize::MAX,
            off < o.contigs[i].hole_size ==> off + sz >= o.contigs[i].hole_size,
            forall|x: int| i < x < m ==> #[trigger] o.contigs[x].data_size != 0 && (o.spec_start(i) + off + sz) >= o.spec_lo(x),
            m < ASSEMBLER_MAX_SEGMENT_COUNT ==> (o.contigs[m].data_size == 0 || (o.spec_start(i) + off + sz) < o.spec_lo(m)),
            // after the coalescing
            forall|x: int| 0 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && x != i ==> #[trigger] c1.contigs[x] == o.contigs[x],
            c1.contigs[i].hole_size == (if off < o.contigs[i].hole_size { off } else { o.contigs[i].hole_size as int }),
            c1.contigs[i].hole_size + c1.contigs[i].data_size == o.spec_start(m) - o.spec_start(i),
            // after the shift
            c2.contigs[i] == c1.contigs[i],
            forall|y: int| 0 <= y < i ==> #[trigger] c2.contigs[y] == o.contigs[y],
            forall|y: int| i < y < ASSEMBLER_MAX_SEGMENT_COUNT ==> #[trigger] c2.contigs[y] == (if y + (m - i - 1) < ASSEMBLER_MAX_SEGMENT_COUNT { o.contigs[y + (m - i - 1)] } else { Contig::spec_empty() }),
            // after the extension
            n.contigs[i].hole_size == c2.contigs[i].hole_size,
            n.contigs[i].hole_size + n.contigs[i].data_size == (if off + sz > c2.contigs[i].hole_size + c2.contigs[i].data_size { off + sz }
                else { c2.contigs[i].hole_size + c2.contigs[i].data_size }),
            forall|y: int| 0 <= y < ASSEMBLER_MAX_SEGMENT_COUNT && y != i && y != i + 1 ==> #[trigger] n.contigs[y] == c2.contigs[y],
            i + 1 < ASSEMBLER_MAX_SEGMENT_COUNT ==> n.contigs[i + 1].data_size == c2.contigs[i + 1].data_size,
            i + 1 < ASSEMBLER_MAX_SEGMENT_COUNT ==> n.contigs[i + 1].hole_size == c2.contigs[i + 1].hole_size
                - (if c2.contigs[i + 1].data_size != 0 && off + sz > c2.contigs[i].hole_size + c2.contigs[i].data_size
                    { off + sz - (c2.contigs[i].hole_size + c2.contigs[i].data_size) } else { 0 }),
        ensures Self::merge_post(o, n, i, off, sz),
    {
        assert(Self::merge_pre(o, n, i, m, off, sz));
        Self::lemma_merge(o, n, i, m, off, sz);
    }

    /// [N2] `lemma_merge` for each `(i, m)` (ten, one small query each; the generic body does not
    /// converge with `i` and `m` symbolic).
    proof fn lemma_merge_0_1(o: Assembler, n: Assembler, off: int, sz: int)
        requires Self::merge_pre(o, n, 0, 1, off, sz),
        ensures Self::merge_post(o, n, 0, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] 1 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[1].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[1].data_size != 0); }
        }
    }

    proof fn lemma_merge_0_2(o: Assembler, n: Assembler, off: int, sz: int)
        requires Self::merge_pre(o, n, 0, 2, off, sz),
        ensures Self::merge_post(o, n, 0, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] 2 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[2].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[2].data_size != 0); }
        }
    }

    proof fn lemma_merge_0_3(o: Assembler, n: Assembler, off: int, sz: int)
        requires Self::merge_pre(o, n, 0, 3, off, sz),
        ensures Self::merge_post(o, n, 0, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] 3 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[3].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[3].data_size != 0); }
        }
    }

    proof fn lemma_merge_0_4(o: Assembler, n: Assembler, off: int, sz: int)
        requires Self::merge_pre(o, n, 0, 4, off, sz),
        ensures Self::merge_post(o, n, 0, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] 4 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[4].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[4].data_size != 0); }
        }
    }

    proof fn lemma_merge_1_2(o: Assembler, n: Assembler, off: int, sz: int)
        requires Self::merge_pre(o, n, 1, 2, off, sz),
        ensures Self::merge_post(o, n, 1, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] 2 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[2].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[2].data_size != 0); }
        }
    }

    proof fn lemma_merge_1_3(o: Assembler, n: Assembler, off: int, sz: int)
        requires Self::merge_pre(o, n, 1, 3, off, sz),
        ensures Self::merge_post(o, n, 1, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] 3 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[3].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[3].data_size != 0); }
        }
    }

    proof fn lemma_merge_1_4(o: Assembler, n: Assembler, off: int, sz: int)
        requires Self::merge_pre(o, n, 1, 4, off, sz),
        ensures Self::merge_post(o, n, 1, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] 4 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[4].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[4].data_size != 0); }
        }
    }

    #[verifier::rlimit(30)] // at the default limit it passes or fails with the rest of the crate (it failed alone on main 4a6f53fe and in the whole crate on 2026-11-21); the proof is unchanged
    proof fn lemma_merge_2_3(o: Assembler, n: Assembler, off: int, sz: int)
        requires Self::merge_pre(o, n, 2, 3, off, sz),
        ensures Self::merge_post(o, n, 2, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] 3 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[3].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[3].data_size != 0); }
        }
    }

    proof fn lemma_merge_2_4(o: Assembler, n: Assembler, off: int, sz: int)
        requires Self::merge_pre(o, n, 2, 4, off, sz),
        ensures Self::merge_post(o, n, 2, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] 4 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[4].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[4].data_size != 0); }
        }
    }

    proof fn lemma_merge_3_4(o: Assembler, n: Assembler, off: int, sz: int)
        requires Self::merge_pre(o, n, 3, 4, off, sz),
        ensures Self::merge_post(o, n, 3, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] 4 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[4].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[4].data_size != 0); }
        }
    }

    proof fn lemma_merge(o: Assembler, n: Assembler, i: int, m: int, off: int, sz: int)
        requires Self::merge_pre(o, n, i, m, off, sz),
        ensures Self::merge_post(o, n, i, off, sz),
    {
        if i == 0 && m == 1 { Self::lemma_merge_0_1(o, n, off, sz);
        } else if i == 0 && m == 2 { Self::lemma_merge_0_2(o, n, off, sz);
        } else if i == 0 && m == 3 { Self::lemma_merge_0_3(o, n, off, sz);
        } else if i == 0 && m == 4 { Self::lemma_merge_0_4(o, n, off, sz);
        } else if i == 1 && m == 2 { Self::lemma_merge_1_2(o, n, off, sz);
        } else if i == 1 && m == 3 { Self::lemma_merge_1_3(o, n, off, sz);
        } else if i == 1 && m == 4 { Self::lemma_merge_1_4(o, n, off, sz);
        } else if i == 2 && m == 3 { Self::lemma_merge_2_3(o, n, off, sz);
        } else if i == 2 && m == 4 { Self::lemma_merge_2_4(o, n, off, sz);
        } else if i == 3 && m == 4 { Self::lemma_merge_3_4(o, n, off, sz);
        }
    }

    /// The data at the very front (none if the front contig has a hole).
    pub closed spec fn spec_front_data(&self) -> int {
        if self.contigs[0].hole_size == 0 { self.contigs[0].data_size as int } else { 0 }
    }

    /// One past the last offset with data.
    pub closed spec fn spec_extent(&self) -> int {
        self.spec_start(ASSEMBLER_MAX_SEGMENT_COUNT as int)
    }

    /// The invariant smoltcp documents just below: the contigs with data form a prefix, every
    /// contig with data but the first has a hole; and the data reaches at most `isize::MAX`.
    pub closed spec fn wf(&self) -> bool {
        &&& forall|i: int, j: int| 0 <= i < j < ASSEMBLER_MAX_SEGMENT_COUNT && #[trigger] self.contigs[j].data_size != 0
                ==> #[trigger] self.contigs[i].data_size != 0
        &&& forall|i: int| 0 < i < ASSEMBLER_MAX_SEGMENT_COUNT && #[trigger] self.contigs[i].data_size != 0
                ==> self.contigs[i].hole_size != 0
        &&& forall|i: int| 0 <= i < ASSEMBLER_MAX_SEGMENT_COUNT && #[trigger] self.contigs[i].data_size == 0
                ==> self.contigs[i].hole_size == 0
        &&& self.spec_extent() <= isize::MAX
    }
}

// Invariant on Assembler::contigs:
// - There's an index `i` where all contigs before have data, and all contigs after don't (are unused).
// - All contigs with data must have hole_size != 0, except the first.

impl Assembler {
    /// Create a new buffer assembler.
    pub const fn new() -> (r: Assembler)
        ensures r.wf(), r.spec_extent() == 0, r.spec_no_data(),
    {
        // [port, T3] `const EMPTY: Contig = Contig::empty();` as an `exec const` (Verus does not evaluate
        // an exec `const fn` in a const initializer), as `time.rs` does
        exec const EMPTY: Contig ensures EMPTY == Contig::spec_empty() { Contig::empty() }
        proof { reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5); } // [N2]
        Assembler {
            contigs: [EMPTY; ASSEMBLER_MAX_SEGMENT_COUNT],
        }
    }

    pub fn clear(&mut self)
        ensures self.wf(), self.spec_extent() == 0, self.spec_no_data(),
    {
        self.contigs.fill(Contig::empty());
        proof { reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5); } // [N2]
    }

    fn front(&self) -> (r: Contig)
        ensures r == self.contigs[0], // [N2]
    {
        self.contigs[0]
    }

    /// Return length of the front contiguous range without removing it from the assembler
    pub fn peek_front(&self) -> usize {
        let front = self.front();
        if front.has_hole() { 0 } else { front.data_size }
    }

    fn back(&self) -> (r: Contig)
        ensures r == self.contigs[ASSEMBLER_MAX_SEGMENT_COUNT - 1], // [N2]
    {
        self.contigs[self.contigs.len() - 1]
    }

    /// Return whether the assembler contains no data.
    pub fn is_empty(&self) -> (r: bool)
        requires self.wf(),
        ensures r == (self.spec_extent() == 0), r == self.spec_no_data(),
    {
        proof { // [N2] no data at the front means none at all (the data contigs are a prefix)
            reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
            if self.contigs[0].data_size != 0 { assert(self.spec_has(self.spec_lo(0))); }
            else { assert forall|i: int| 0 <= i < ASSEMBLER_MAX_SEGMENT_COUNT implies #[trigger] self.contigs[i].data_size == 0
                && self.contigs[i].hole_size == 0 by { if self.contigs[i].data_size != 0 { assert(self.contigs[0].data_size != 0); } } }
        }
        !self.front().has_data()
    }

    /// Remove a contig at the given index.
    fn remove_contig_at(&mut self, at: usize)
        requires old(self).wf(), at < ASSEMBLER_MAX_SEGMENT_COUNT, old(self).contigs[at as int].data_size != 0, // [N2]
        ensures // [N2] the contigs after `at` move down by one; the last becomes empty
            forall|j: int| 0 <= j < at ==> self.contigs[j] == old(self).contigs[j],
            forall|j: int| at <= j < ASSEMBLER_MAX_SEGMENT_COUNT - 1 ==> self.contigs[j] == old(self).contigs[j + 1],
            self.contigs[ASSEMBLER_MAX_SEGMENT_COUNT - 1].hole_size == 0,
            self.contigs[ASSEMBLER_MAX_SEGMENT_COUNT - 1].data_size == 0,
    {
        debug_assert!(self.contigs[at].has_data());

        for i in at..self.contigs.len() - 1
            invariant // [N2]
                old(self).wf(), at <= i,
                forall|j: int| 0 <= j < at ==> self.contigs[j] == old(self).contigs[j],
                forall|j: int| at <= j < i ==> self.contigs[j] == old(self).contigs[j + 1],
                forall|j: int| i <= j < ASSEMBLER_MAX_SEGMENT_COUNT ==> self.contigs[j] == old(self).contigs[j],
        {
            if !self.contigs[i].has_data() {
                proof { // [N2] contig `i` is past the data, and so is every later one: all empty
                    assert forall|j: int| #![trigger old(self).contigs[j]] i <= j < ASSEMBLER_MAX_SEGMENT_COUNT implies
                        old(self).contigs[j].data_size == 0 && old(self).contigs[j].hole_size == 0 by {
                        if old(self).contigs[j].data_size != 0 { assert(old(self).contigs[i as int].data_size != 0); }
                    }
                }
                return;
            }
            self.contigs[i] = self.contigs[i + 1];
        }

        // Removing the last one.
        self.contigs[self.contigs.len() - 1] = Contig::empty();
    }

    /// Add a contig at the given index, and return a pointer to it.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn add_contig_at(&mut self, at: usize) -> (r: Result<&mut Contig, TooManyHolesError>)
        requires at < ASSEMBLER_MAX_SEGMENT_COUNT, // [N2]
        ensures // [N2] the contigs from `at` move up by one, unless the last one is in use
            old(self).contigs[ASSEMBLER_MAX_SEGMENT_COUNT - 1].data_size != 0 ==> r is Err && *final(self) == *old(self),
            old(self).contigs[ASSEMBLER_MAX_SEGMENT_COUNT - 1].data_size == 0 ==> (r matches Ok(c) && {
                &&& *c == Contig::spec_empty()
                &&& final(self).contigs[at as int] == *final(c)
                &&& forall|j: int| 0 <= j < at ==> final(self).contigs[j] == old(self).contigs[j]
                &&& forall|j: int| at < j < ASSEMBLER_MAX_SEGMENT_COUNT ==> final(self).contigs[j] == old(self).contigs[j - 1]
            }),
    {
        if self.back().has_data() {
            return Err(TooManyHolesError);
        }

        // [port, T3] `for i in (at + 1..self.contigs.len()).rev() { .. }` as a descending `while` over
        // the same indices (Verus's for-loop over a reversed range exposes no position)
        let mut i = self.contigs.len();
        while i > at + 1
            invariant // [N2]
                at + 1 <= i <= ASSEMBLER_MAX_SEGMENT_COUNT,
                forall|j: int| 0 <= j < i ==> self.contigs[j] == old(self).contigs[j],
                forall|j: int| i <= j < ASSEMBLER_MAX_SEGMENT_COUNT ==> self.contigs[j] == old(self).contigs[j - 1],
            decreases i,
        {
            i -= 1;
            self.contigs[i] = self.contigs[i - 1];
        }

        self.contigs[at] = Contig::empty();
        Ok(&mut self.contigs[at])
    }

    /// Add a new contiguous range to the assembler,
    /// or return `Err(TooManyHolesError)` if too many discontinuities are already recorded.
    // [port, NT7] `add` is split at its own top-level statement boundaries into two private helpers:
    // `add_find` (the loop that finds the contig the range starts in, with the append) and `add_at`
    // (the insertion into a hole, or the merge). No statement changed; an early `return r` in the
    // first is `return Err(r)`, which `add` returns. As one body the proof did not stay below the
    // rlimit (port-audit.md §5.16).
    pub fn add(&mut self, mut offset: usize, size: usize) -> (r: Result<(), TooManyHolesError>)
        requires old(self).wf(), offset + size <= isize::MAX, // [N2]
        ensures // [N2] on success `[offset, offset + size)` is added; on failure nothing changes
            r is Err ==> *self == *old(self),
            r is Ok ==> self.wf() && self.spec_added(old(self), 0, offset as int, size as int)
                && self.spec_extent() == (if size == 0 || old(self).spec_extent() >= offset + size { old(self).spec_extent() } else { offset + size }),
            offset == 0 && size >= old(self).spec_lo(0) ==> r is Ok, // [N3] a range from the front reaching past its hole
    {
        proof { reveal_with_fuel(Assembler::spec_start, 1); } // [N3]
        if size == 0 {
            return Ok(());
        }

        let (i, offset) = match self.add_find(offset, size) { // [port, NT7]
            Ok(v) => v,
            Err(r) => return r,
        };
        proof { old(self).lemma_start_mono(0, i as int); } // [N3] offset 0 is contig 0's start
        self.add_at(i, offset, size) // [port, NT7]
    }

    /// [port, NT7] `add`, part 1: find the contig the range starts in (appending it after the last
    /// one, if it starts past all data).
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn add_find(&mut self, mut offset: usize, size: usize) -> (r: Result<(usize, usize), Result<(), TooManyHolesError>>)
        requires old(self).wf(), offset + size <= isize::MAX, size > 0, // [N2]
        ensures
            match r {
                Err(Err(_)) => *final(self) == *old(self) && offset > 0, // [N3] offset 0 lands in contig 0
                Err(Ok(())) => final(self).wf() && final(self).spec_added(old(self), 0, offset as int, size as int)
                    && final(self).spec_extent() == offset + size && old(self).spec_extent() < offset + size,
                Ok((i, off)) => {
                    &&& *final(self) == *old(self) && i < ASSEMBLER_MAX_SEGMENT_COUNT && old(self).contigs[i as int].data_size != 0
                    &&& off == offset - old(self).spec_start(i as int)
                    &&& off <= old(self).contigs[i as int].hole_size + old(self).contigs[i as int].data_size
                    &&& (i > 0 ==> off > 0)
                    &&& forall|x: int| 0 <= x < i ==> #[trigger] old(self).contigs[x].data_size != 0
                },
            },
    {
        let ghost o = *self; // [N2] the assembler on entry, and the range's absolute offset
        let ghost offset0 = offset as int;
        proof {
            assert forall|z: int| 0 <= z <= ASSEMBLER_MAX_SEGMENT_COUNT implies 0 <= #[trigger] o.spec_start(z) <= o.spec_start(ASSEMBLER_MAX_SEGMENT_COUNT as int) by {
                o.lemma_start_mono(0, z); o.lemma_start_mono(z, ASSEMBLER_MAX_SEGMENT_COUNT as int);
            }
        }

        let mut i = 0;

        // Find index of the contig containing the start of the range.
        #[verifier::loop_isolation(false)] // [N2] its early returns read the entry `offset` (in `ensures`)
        #[verifier::allow_complex_invariants]
        loop
            invariant // [N2] `offset` is relative to contig `i`; every contig before `i` holds data
                *self == o, *old(self) == o, o.wf(), 0 < size, offset0 + size <= isize::MAX, forall|z: int| 0 <= z <= ASSEMBLER_MAX_SEGMENT_COUNT ==> 0 <= #[trigger] o.spec_start(z) <= o.spec_start(ASSEMBLER_MAX_SEGMENT_COUNT as int),
                0 <= i <= ASSEMBLER_MAX_SEGMENT_COUNT, offset == offset0 - o.spec_start(i as int),
                forall|x: int| 0 <= x < i ==> #[trigger] o.contigs[x].data_size != 0,
                i > 0 ==> offset > 0,
            ensures
                *self == o, *old(self) == o, i < ASSEMBLER_MAX_SEGMENT_COUNT, o.contigs[i as int].data_size != 0, offset == offset0 - o.spec_start(i as int),
                offset <= o.contigs[i as int].hole_size + o.contigs[i as int].data_size, i > 0 ==> offset > 0,
            decreases ASSEMBLER_MAX_SEGMENT_COUNT - i,
        {
            if i == self.contigs.len() {
                // The new range is after all the previous ranges, but there/s no space to add it.
                return Err(Err(TooManyHolesError)); // [port, NT7]
            }
            proof { assert(o.spec_start(i as int + 1) <= o.spec_start(ASSEMBLER_MAX_SEGMENT_COUNT as int)); } // [N2]
            let contig = &mut self.contigs[i];
            if !contig.has_data() {
                // The new range is after all the previous ranges. Add it.
                *contig = Contig::hole_and_data(offset, size);
                proof { Self::lemma_append(o, *self, i as int, offset as int, size as int); } // [N2]
                return Err(Ok(())); // [port, NT7]
            }
            if offset <= contig.total_size() {
                proof { assert(self.contigs =~= o.contigs); } // [N2] the contig was only read
                break;
            }
            offset -= contig.total_size();
            proof { assert(self.contigs =~= o.contigs); } // [N2]
            i += 1;
        }

        Ok((i, offset)) // [port, NT7]
    }

    /// [port, NT7] `add`, part 2: the range starts in contig `i`, at `offset` past its start: insert
    /// it into the hole, or merge it with the data and what it reaches.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    // [N2] passed at 60, then 100 for a margin; [2026-11-04] 200: in the full-crate run it went past 100 once the quinn
    // port grew the crate's SMT context (the module alone still passed at 100)
    #[verifier::rlimit(200)]
    fn add_at(&mut self, i: usize, offset: usize, size: usize) -> (r: Result<(), TooManyHolesError>)
        requires old(self).wf(), i < ASSEMBLER_MAX_SEGMENT_COUNT, size > 0, old(self).contigs[i as int].data_size != 0, // [N2]
            offset <= old(self).contigs[i as int].hole_size + old(self).contigs[i as int].data_size,
            i > 0 ==> offset > 0, forall|x: int| 0 <= x < i ==> #[trigger] old(self).contigs[x].data_size != 0,
            old(self).spec_start(i as int) + offset + size <= isize::MAX,
        ensures
            r is Err ==> *final(self) == *old(self),
            r is Err ==> offset + size < old(self).contigs[i as int].hole_size, // [N3] only a range inside the hole needs a new contig
            r is Ok ==> {
                let a = old(self).spec_start(i as int) + offset;
                &&& final(self).wf() && final(self).spec_added(old(self), 0, a, size as int)
                &&& final(self).spec_extent() == (if old(self).spec_extent() >= a + size { old(self).spec_extent() } else { a + size })
            },
    {
        hide(Assembler::has_upto); // [N2] the coverage is the lemmas' business, not this body's
        hide(Assembler::spec_has);
        let ghost o = *self; // [N2]
        let ghost offset0 = o.spec_start(i as int) + offset;
        proof {
            o.lemma_start_mono(i as int + 1, ASSEMBLER_MAX_SEGMENT_COUNT as int);
            assert forall|z: int| 0 <= z <= ASSEMBLER_MAX_SEGMENT_COUNT implies 0 <= #[trigger] o.spec_start(z) <= o.spec_start(ASSEMBLER_MAX_SEGMENT_COUNT as int) by {
                o.lemma_start_mono(0, z); o.lemma_start_mono(z, ASSEMBLER_MAX_SEGMENT_COUNT as int);
            }
        }

        let contig = &mut self.contigs[i];
        if offset < contig.hole_size {
            // Range starts within the hole.

            if offset + size < contig.hole_size {
                // Range also ends within the hole.
                proof { assert(self.contigs =~= o.contigs); } // [N2] the contig was only read
                let new_contig = self.add_contig_at(i)?;
                new_contig.hole_size = offset;
                new_contig.data_size = size;

                // Previous contigs[index] got moved to contigs[index+1]
                self.contigs[i + 1].shrink_hole_by(offset + size);
                proof { Self::lemma_insert(o, *self, i as int, offset as int, size as int); } // [N2]
                return Ok(());
            }

            // The range being added covers both a part of the hole and a part of the data
            // in this contig, shrink the hole in this contig.
            contig.shrink_hole_to(offset);
        }

        let ghost h1 = self.contigs[i as int].hole_size; // [N2] contig `i`'s hole from here on
        proof {
            assert(h1 == (if offset < o.contigs[i as int].hole_size { offset as int } else { o.contigs[i as int].hole_size as int }));
            assert(forall|x: int| 0 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && x != i ==> #[trigger] self.contigs[x] == o.contigs[x]);
        }
        // coalesce contigs to the right.
        let mut j = i + 1;
        while j < self.contigs.len()
            && self.contigs[j].has_data()
            && offset + size >= self.contigs[i].total_size() + self.contigs[j].hole_size
            invariant // [N2] contig `i` has absorbed contigs `i + 1 .. j`
                *old(self) == o, o.wf(), i < ASSEMBLER_MAX_SEGMENT_COUNT, i + 1 <= j <= ASSEMBLER_MAX_SEGMENT_COUNT, forall|z: int| 0 <= z <= ASSEMBLER_MAX_SEGMENT_COUNT ==> 0 <= #[trigger] o.spec_start(z) <= o.spec_start(ASSEMBLER_MAX_SEGMENT_COUNT as int),
                offset == offset0 - o.spec_start(i as int), 0 < size, offset0 + size <= isize::MAX,
                j < ASSEMBLER_MAX_SEGMENT_COUNT ==> o.spec_start(j as int + 1) <= o.spec_start(ASSEMBLER_MAX_SEGMENT_COUNT as int),
                self.contigs[i as int].hole_size == h1,
                self.contigs[i as int].hole_size + self.contigs[i as int].data_size == o.spec_start(j as int) - o.spec_start(i as int),
                forall|x: int| 0 <= x < ASSEMBLER_MAX_SEGMENT_COUNT && x != i ==> #[trigger] self.contigs[x] == o.contigs[x],
                forall|x: int| i < x < j ==> #[trigger] o.contigs[x].data_size != 0 && offset0 + size >= o.spec_lo(x),
            decreases ASSEMBLER_MAX_SEGMENT_COUNT - j,
        {
            self.contigs[i].data_size += self.contigs[j].total_size();
            j += 1;
        }
        let ghost c1 = *self; // [N2] after the coalescing
        proof { assert(j == ASSEMBLER_MAX_SEGMENT_COUNT || o.contigs[j as int].data_size == 0 || offset0 + size < o.spec_lo(j as int)); }
        let shift = j - i - 1;
        proof { // [N2] with no shift, the contigs past `i` are already in place
            if shift == 0 {
                assert forall|y: int| i < y < ASSEMBLER_MAX_SEGMENT_COUNT implies #[trigger] self.contigs[y] == (if y + shift < ASSEMBLER_MAX_SEGMENT_COUNT { o.contigs[y + shift] } else { Contig::spec_empty() }) by {}
            }
        }
        if shift != 0 {
            for x in i + 1..self.contigs.len()
                invariant // [N2] contigs `i + 1 .. x` hold what was `shift` further up
                    *old(self) == o, o.wf(), i < ASSEMBLER_MAX_SEGMENT_COUNT, i + 1 + shift == j, j <= ASSEMBLER_MAX_SEGMENT_COUNT, shift > 0,
                    forall|y: int| 0 <= y <= i ==> #[trigger] self.contigs[y] == c1.contigs[y],
                    forall|y: int| i < y < x ==> #[trigger] self.contigs[y] == (if y + shift < ASSEMBLER_MAX_SEGMENT_COUNT { o.contigs[y + shift] } else { Contig::spec_empty() }),
                    forall|y: int| x <= y < ASSEMBLER_MAX_SEGMENT_COUNT ==> #[trigger] self.contigs[y] == c1.contigs[y],
                    forall|y: int| 0 <= y < ASSEMBLER_MAX_SEGMENT_COUNT && y != i ==> #[trigger] c1.contigs[y] == o.contigs[y],
                ensures
                    forall|y: int| 0 <= y <= i ==> #[trigger] self.contigs[y] == c1.contigs[y],
                    forall|y: int| i < y < ASSEMBLER_MAX_SEGMENT_COUNT ==> #[trigger] self.contigs[y] == (if y + shift < ASSEMBLER_MAX_SEGMENT_COUNT { o.contigs[y + shift] } else { Contig::spec_empty() }),
            {
                if !self.contigs[x].has_data() {
                    proof { // [N2] contig `x` is past the data, and so is every later one
                        assert forall|y: int| #![trigger o.contigs[y]] x <= y < ASSEMBLER_MAX_SEGMENT_COUNT implies
                            o.contigs[y].data_size == 0 && o.contigs[y].hole_size == 0 by {
                            if o.contigs[y].data_size != 0 { assert(o.contigs[x as int].data_size != 0); }
                        }
                        assert forall|y: int| i < y < ASSEMBLER_MAX_SEGMENT_COUNT implies #[trigger] self.contigs[y] == (if y + shift < ASSEMBLER_MAX_SEGMENT_COUNT { o.contigs[y + shift] } else { Contig::spec_empty() }) by {
                            if y >= x { assert(self.contigs[y] == c1.contigs[y]); assert(c1.contigs[y] == o.contigs[y]); }
                        }
                    }
                    break;
                }

                self.contigs[x] = self
                    .contigs
                    .get(x + shift)
                    .copied()
                    .unwrap_or_else(Contig::empty);
            }
        }
        proof { // [N2] the contigs past `i` are those from `j` on
            assert(self.contigs[i as int] == c1.contigs[i as int]);
            assert(forall|y: int| 0 <= y < i ==> #[trigger] self.contigs[y] == o.contigs[y]);
            assert(forall|y: int| i < y < ASSEMBLER_MAX_SEGMENT_COUNT ==> #[trigger] self.contigs[y] == (if y + shift < ASSEMBLER_MAX_SEGMENT_COUNT { o.contigs[y + shift] } else { Contig::spec_empty() }));
        }

        let ghost c2 = *self; // [N2] after the shift
        if offset + size > self.contigs[i].total_size() {
            // The added range still extends beyond the current contig. Increase data size.
            let left = offset + size - self.contigs[i].total_size();
            self.contigs[i].data_size += left;

            // Decrease hole size of the next, if any.
            if i + 1 < self.contigs.len() && self.contigs[i + 1].has_data() {
                self.contigs[i + 1].hole_size -= left;
            }
        }

        proof { Self::lemma_merge_from_steps(o, c1, c2, *self, i as int, j as int, offset as int, size as int); } // [N2]
        Ok(())
    }

    /// Remove a contiguous range from the front of the assembler.
    /// If no such range, return 0.
    pub fn remove_front(&mut self) -> (r: usize)
        requires old(self).wf(), // [N2]
        ensures self.wf(), self.spec_extent() + r == old(self).spec_extent(), self.spec_added(old(self), r as int, 0, 0),
            r == old(self).spec_front_data(),
            !self.spec_has(0), // [N3] what is left starts with a hole
    {
        proof { reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5); } // [N2]
        let front = self.front();
        if front.has_hole() || !front.has_data() {
            0
        } else {
            self.remove_contig_at(0);
            debug_assert!(front.data_size > 0);
            front.data_size
        }
    }

    /// Add a segment, then remove_front.
    ///
    /// This is equivalent to calling `add` then `remove_front` individually,
    /// except it's guaranteed to not fail when offset = 0.
    /// This is required for TCP: we must never drop the next expected segment, or
    /// the protocol might get stuck.
    pub fn add_then_remove_front(
        &mut self,
        offset: usize,
        size: usize,
    ) -> (r: Result<usize, TooManyHolesError>)
        // [N2] On success the data at `[offset, offset + size)` is added, and the contiguous data at
        // the front, `n` octets, is removed: what is left is shifted down by `n`. On failure (too
        // many holes) nothing changes.
        requires old(self).wf(), offset + size <= isize::MAX,
        ensures self.wf(),
            match r {
                Ok(n) => {
                    &&& n <= (if old(self).spec_extent() >= offset + size { old(self).spec_extent() } else { offset + size })
                    &&& self.spec_extent() + n == (if size == 0 { old(self).spec_extent() }
                            else if old(self).spec_extent() >= offset + size { old(self).spec_extent() } else { offset + size })
                        || (self.spec_extent() == 0 && n == 0)
                    &&& self.spec_added(old(self), n as int, offset as int, size as int)
                },
                Err(_) => *self == *old(self),
            },
            offset == 0 ==> r is Ok, // [N3] the next expected segment is never dropped
            r is Ok ==> !self.spec_has(0), // [N3]
    {
        // This is the only case where a segment at offset=0 would cause the
        // total amount of contigs to rise (and therefore can potentially cause
        // a TooManyHolesError). Handle it in a way that is guaranteed to succeed.
        let ghost o = *self; // [N2]
        proof { o.lemma_start_mono(0, ASSEMBLER_MAX_SEGMENT_COUNT as int); reveal_with_fuel(Assembler::spec_start, 1); }
        if offset == 0 && size < self.contigs[0].hole_size {
            self.contigs[0].hole_size -= size;
            proof { Self::lemma_front_hole(o, *self, size as int); o.lemma_start_mono(1, ASSEMBLER_MAX_SEGMENT_COUNT as int); } // [N2]
            proof { if self.spec_has(0) { self.lemma_has_from_front(0); } } // [N3] the front is still a hole
            return Ok(size);
        }

        self.add(offset, size)?;
        let ghost a1 = *self; // [N2] after `add`
        let r = self.remove_front(); // [port, T3] `Ok(self.remove_front())` with the call named, for the proof
        proof { // [N2] adding then removing the front is `spec_added` with both
            a1.lemma_start_mono(0, ASSEMBLER_MAX_SEGMENT_COUNT as int);
            self.lemma_start_mono(0, ASSEMBLER_MAX_SEGMENT_COUNT as int);
            assert forall|k: int| 0 <= k < r implies (o.spec_has(k) || offset <= k < offset + size) by {
                assert(a1.spec_has(k));
            }
            assert forall|k: int| 0 <= k implies (self.spec_has(k) == (o.spec_has(k + r) || offset <= k + r < offset + size)) by {
                assert(self.spec_has(k) == a1.spec_has(k + r));
            }
        }
        Ok(r)
    }

    /// Iterate over all of the contiguous data ranges.
    ///
    /// Returns `(offset, size)` tuples for each contiguous data range, where
    /// offset is relative to the start of the assembler.
    ///
    ///    Data        Hole        Data
    /// |--- 100 ---|--- 200 ---|--- 100 ---|
    ///
    /// Would return the ranges: ``(0, 100), (300, 400)``
    /// [port, T3] What `iter_data` yields for contig `i`, as one call: the data range
    /// `(left, right)` relative to the front if the contig holds data, `None` otherwise. Added for
    /// the socket's SACK option, whose iterator chains are loops over the contigs (port-audit.md §5).
    pub fn data_range(&self, i: usize) -> (r: Option<(usize, usize)>)
        requires self.wf(), i < ASSEMBLER_MAX_SEGMENT_COUNT,
        ensures r matches Some((left, right)) ==> left < right <= self.spec_extent(),
    {
        proof { reveal_with_fuel(Assembler::spec_start, 5); } // [N2]
        let mut offset = 0;
        let mut j = 0;
        while j < i
            invariant j <= i < ASSEMBLER_MAX_SEGMENT_COUNT, offset == self.spec_start(j as int), self.wf(), // [N2]
            decreases i - j,
        {
            proof { self.lemma_start_mono(j as int + 1, ASSEMBLER_MAX_SEGMENT_COUNT as int); } // [N2]
            offset += self.contigs[j].hole_size + self.contigs[j].data_size;
            j += 1;
        }
        let left = offset + self.contigs[i].hole_size;
        let right = left + self.contigs[i].data_size;
        if left < right { Some((left, right)) } else { None }
    }

    #[verifier::external] // [N2] returns an iterator Verus does not model; its callers are the SACK option (port-audit.md §5)
    pub fn iter_data(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        let mut offset = 0;
        self.contigs.iter().filter_map(move |contig| {
            offset += contig.hole_size;
            let left = offset;
            offset += contig.data_size;
            let right = offset;
            if left < right {
                Some((left, right))
            } else {
                None
            }
        })
    }
}

} // verus!

//! Port of smoltcp `src/storage/assembler.rs` (pinned: third_party/smoltcp.lock).
//! Seeded by scripts/port_seed_smoltcp.py (import re-anchoring, feature resolution,
//! test module not carried); every further edit is logged in
//! docs/ghost-log/smoltcp/port-audit.md. Measure with scripts/port_diff_smoltcp.sh.

use core::fmt;

use crate::ports::smoltcp::shims::config::ASSEMBLER_MAX_SEGMENT_COUNT;
use vstd::prelude::*;

// [port, N2] The module is inside `verus!` (formatting outside, the code unmoved). The assembler's
// abstraction is the set of offsets it holds data for (`spec_has`) and how far that data reaches
// (`spec_extent`). [N2 R1] marks a body not yet verified: its contract is stated and the body is
// trusted until the assembler step of N2 (port-audit.md §5) proves it.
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
    pub closed spec fn spec_added(&self, old: &Self, n: int, offset: int, size: int) -> bool {
        &&& forall|k: int| 0 <= k < n ==> (old.spec_has(k) || offset <= k < offset + size)
        &&& forall|k: int| 0 <= k ==> (self.spec_has(k) == (old.spec_has(k + n) || offset <= k + n < offset + size))
    }

    /// [N2] Contigs only add to the offset.
    pub proof fn lemma_start_mono(&self, a: int, b: int)
        requires 0 <= a <= b,
        ensures self.spec_start(a) <= self.spec_start(b),
        decreases b - a,
    {
        if a < b { self.lemma_start_mono(a, b - 1); }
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

    #[verifier::rlimit(60)] // [N2] ten cases over four contigs
    proof fn lemma_merge(o: Assembler, n: Assembler, i: int, m: int, off: int, sz: int)
        requires Self::merge_pre(o, n, i, m, off, sz),
        ensures Self::merge_post(o, n, i, off, sz),
    {
        reveal_with_fuel(Assembler::spec_start, 5); reveal_with_fuel(Assembler::has_upto, 5);
        assert forall|x: int| #![trigger o.contigs[x]] m <= x < ASSEMBLER_MAX_SEGMENT_COUNT && o.contigs[m].data_size == 0 implies
            o.contigs[x].data_size == 0 && o.contigs[x].hole_size == 0 by {
            if o.contigs[x].data_size != 0 { assert(o.contigs[m].data_size != 0); }
        }
        if i == 0 {
            if m == 1 { assert(Self::merge_post(o, n, 0, off, sz)); }
            else if m == 2 { assert(Self::merge_post(o, n, 0, off, sz)); }
            else if m == 3 { assert(Self::merge_post(o, n, 0, off, sz)); }
            else { assert(Self::merge_post(o, n, 0, off, sz)); }
        } else if i == 1 {
            if m == 2 { assert(Self::merge_post(o, n, 1, off, sz)); }
            else if m == 3 { assert(Self::merge_post(o, n, 1, off, sz)); }
            else { assert(Self::merge_post(o, n, 1, off, sz)); }
        } else if i == 2 {
            if m == 3 { assert(Self::merge_post(o, n, 2, off, sz)); }
            else { assert(Self::merge_post(o, n, 2, off, sz)); }
        } else {
            assert(Self::merge_post(o, n, 3, off, sz));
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
    #[verifier::external_body] // [N2 R1]
    pub fn add(&mut self, mut offset: usize, size: usize) -> Result<(), TooManyHolesError> {
        if size == 0 {
            return Ok(());
        }

        let mut i = 0;

        // Find index of the contig containing the start of the range.
        loop {
            if i == self.contigs.len() {
                // The new range is after all the previous ranges, but there/s no space to add it.
                return Err(TooManyHolesError);
            }
            let contig = &mut self.contigs[i];
            if !contig.has_data() {
                // The new range is after all the previous ranges. Add it.
                *contig = Contig::hole_and_data(offset, size);
                return Ok(());
            }
            if offset <= contig.total_size() {
                break;
            }
            offset -= contig.total_size();
            i += 1;
        }

        let contig = &mut self.contigs[i];
        if offset < contig.hole_size {
            // Range starts within the hole.

            if offset + size < contig.hole_size {
                // Range also ends within the hole.
                let new_contig = self.add_contig_at(i)?;
                new_contig.hole_size = offset;
                new_contig.data_size = size;

                // Previous contigs[index] got moved to contigs[index+1]
                self.contigs[i + 1].shrink_hole_by(offset + size);
                return Ok(());
            }

            // The range being added covers both a part of the hole and a part of the data
            // in this contig, shrink the hole in this contig.
            contig.shrink_hole_to(offset);
        }

        // coalesce contigs to the right.
        let mut j = i + 1;
        while j < self.contigs.len()
            && self.contigs[j].has_data()
            && offset + size >= self.contigs[i].total_size() + self.contigs[j].hole_size
        {
            self.contigs[i].data_size += self.contigs[j].total_size();
            j += 1;
        }
        let shift = j - i - 1;
        if shift != 0 {
            for x in i + 1..self.contigs.len() {
                if !self.contigs[x].has_data() {
                    break;
                }

                self.contigs[x] = self
                    .contigs
                    .get(x + shift)
                    .copied()
                    .unwrap_or_else(Contig::empty);
            }
        }

        if offset + size > self.contigs[i].total_size() {
            // The added range still extends beyond the current contig. Increase data size.
            let left = offset + size - self.contigs[i].total_size();
            self.contigs[i].data_size += left;

            // Decrease hole size of the next, if any.
            if i + 1 < self.contigs.len() && self.contigs[i + 1].has_data() {
                self.contigs[i + 1].hole_size -= left;
            }
        }

        Ok(())
    }

    /// Remove a contiguous range from the front of the assembler.
    /// If no such range, return 0.
    pub fn remove_front(&mut self) -> (r: usize)
        requires old(self).wf(), // [N2]
        ensures self.wf(), self.spec_extent() + r == old(self).spec_extent(), self.spec_added(old(self), r as int, 0, 0),
            r == old(self).spec_front_data(),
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
    #[verifier::external_body] // [N2 R1]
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
    {
        // This is the only case where a segment at offset=0 would cause the
        // total amount of contigs to rise (and therefore can potentially cause
        // a TooManyHolesError). Handle it in a way that is guaranteed to succeed.
        if offset == 0 && size < self.contigs[0].hole_size {
            self.contigs[0].hole_size -= size;
            return Ok(size);
        }

        self.add(offset, size)?;
        Ok(self.remove_front())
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

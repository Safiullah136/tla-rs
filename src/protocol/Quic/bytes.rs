//! [Q4] Lemmas about the spec's byte maps and offset sets (`store`, `mark`) and the offsets below a bound
//! (docs/ghost-log/quinn/spec.md §4). `lemma_store` and `lemma_mark` were the port's (`assembler.rs`, Q3); they are
//! statements about the spec, so they live here and the port uses them.
use vstd::prelude::*;
use super::endpoint::*;

verus! {

/// [premise D14, moved from the port's `assembler.rs`] A frame's bytes agree with what `m` already holds at their
/// offsets (RFC 9000 §2.2: the peer never changes the bytes at an offset). `delivery.rs` proves it of every STREAM frame
/// a peer that follows the spec emits (`theorem_d14`).
pub open spec fn bytes_agree(off: nat, s: Seq<u8>, m: Map<nat, u8>) -> bool {
    forall|k: nat| off <= k < off + s.len() && #[trigger] m.contains_key(k) ==> m[k] == s[k - off]
}

/// The offsets `0..n`.
pub open spec fn below(n: nat) -> Set<nat>
    decreases n,
{
    if n == 0 { Set::empty() } else { below((n - 1) as nat).insert((n - 1) as nat) }
}

pub proof fn lemma_below(n: nat)
    ensures
        below(n).finite(),
        below(n).len() == n,
        forall|k: nat| #[trigger] below(n).contains(k) <==> k < n,
    decreases n,
{
    if n > 0 {
        lemma_below((n - 1) as nat);
    }
}

/// The spec's `store`, pointwise: the run's offsets take its bytes, every other offset keeps `m`'s.
pub proof fn lemma_store(m: Map<nat, u8>, off: nat, data: Seq<u8>, n: nat)
    requires n <= data.len(),
    ensures
        forall|k: nat| off <= k < off + n ==> #[trigger] store(m, off, data, n).contains_key(k)
            && store(m, off, data, n)[k] == data[k - off],
        forall|k: nat| !(off <= k < off + n) ==> (#[trigger] store(m, off, data, n).contains_key(k)
            <==> m.contains_key(k)),
        forall|k: nat| !(off <= k < off + n) && m.contains_key(k) ==> #[trigger] store(m, off, data, n)[k] == m[k],
    decreases n,
{
    if n > 0 {
        lemma_store(m, off, data, (n - 1) as nat);
        let p = store(m, off, data, (n - 1) as nat);
        assert(store(m, off, data, n) == p.insert((off + n - 1) as nat, data[n - 1]));
    }
}

/// The spec's `mark`, pointwise.
pub proof fn lemma_mark(d: Set<nat>, lo: nat, n: nat)
    ensures forall|k: nat| #[trigger] mark(d, lo, n).contains(k) <==> (d.contains(k) || (lo <= k < lo + n)),
    decreases n,
{
    if n > 0 {
        lemma_mark(d, lo, (n - 1) as nat);
        assert(mark(d, lo, n) == mark(d, lo, (n - 1) as nat).insert((lo + n - 1) as nat));
    }
}

/// Marking `n` offsets none of which was marked adds `n` to the count.
pub proof fn lemma_mark_len(d: Set<nat>, lo: nat, n: nat)
    requires
        d.finite(),
        forall|k: nat| lo <= k < lo + n ==> !#[trigger] d.contains(k),
    ensures
        mark(d, lo, n).finite(),
        mark(d, lo, n).len() == d.len() + n,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_mark_len(d, lo, m);
        lemma_mark(d, lo, m);
        let k = (lo + n - 1) as nat;
        assert(!d.contains(k));
        assert(!mark(d, lo, m).contains(k));
        assert(mark(d, lo, n) == mark(d, lo, m).insert(k));
    }
}

/// A finite set of offsets all below `n` has at most `n` elements.
pub proof fn lemma_len_below(d: Set<nat>, n: nat)
    requires forall|k: nat| #[trigger] d.contains(k) ==> k < n,
    ensures d.finite(), d.len() <= n,
{
    lemma_below(n);
    assert(d.subset_of(below(n)));
    vstd::set_lib::lemma_len_subset(d, below(n));
}

} // verus!

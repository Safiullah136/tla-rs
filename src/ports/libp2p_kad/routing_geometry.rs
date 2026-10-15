//! Full 256-bit XOR geometry and corrected source-local nearest enumeration.
//! The SHA256/PeerId and exact Multiaddr adapters remain outside this proof.
//! Bucket traversal is descending set bits followed by ascending unset bits,
//! precisely the corrected Start/ZoomIn/ZoomOut traversal (bucket zero once).
use vstd::prelude::*;
use super::super::model::{Distance, distance_lt, lemma_distance_order, insert_at};
#[path = "routing_bits.rs"]
pub mod bits;

verus! {
pub open spec fn xor(a: Distance, b: Distance) -> Distance {
    Distance { words: [a.words[0] ^ b.words[0], a.words[1] ^ b.words[1], a.words[2] ^ b.words[2], a.words[3] ^ b.words[3]] }
}
pub fn xor_distance(a: &Distance, b: &Distance) -> (r: Distance)
    ensures r == xor(*a, *b),
{
    Distance { words: [a.words[0] ^ b.words[0], a.words[1] ^ b.words[1], a.words[2] ^ b.words[2], a.words[3] ^ b.words[3]] }
}
pub open spec fn bit(d: Distance, i: int) -> bool {
    0 <= i < 256 && ((d.words[(3 - i / 64) as int] >> ((i % 64) as u64)) & 1u64) == 1u64
}
pub fn distance_bit(d: &Distance, i: usize) -> (r: bool)
    requires i < 256,
    ensures r == bit(*d, i as int),
{
    ((d.words[3 - i / 64] >> (i % 64)) & 1) == 1
}
pub open spec fn in_bucket(d: Distance, i: int) -> bool {
    0 <= i < 256 && bit(d, i) && forall|j: int| i < j < 256 ==> !#[trigger] bit(d, j)
}
pub open spec fn zero(d: Distance) -> bool {
    d.words[0] == 0 && d.words[1] == 0 && d.words[2] == 0 && d.words[3] == 0
}
pub proof fn lemma_word_zero(word: u64)
    requires forall|i: u64| #![auto] i < 64 ==> ((word >> i) & 1u64) == 0u64,
    ensures word == 0,
{
    assert forall|i: u64| i < 64 implies bits::wbit(word, i) == bits::wbit(0u64, i) by {
        assert(((0u64 >> i) & 1u64) == 0u64) by(bit_vector);
    }
    bits::prefix(word, 0u64, 0u64);
    assert(word >> 0 == word) by(bit_vector);
    assert(0u64 >> 0 == 0u64) by(bit_vector);
}
pub proof fn lemma_no_bits(d: Distance)
    requires forall|i: int| 0 <= i < 256 ==> !#[trigger] bit(d, i),
    ensures zero(d),
{
    assert forall|i: u64| #![auto] i < 64 implies ((d.words[0] >> i) & 1u64) == 0u64 by { assert(!bit(d, 192 + i)); bits::mask(d.words[0], i); }
    assert forall|i: u64| #![auto] i < 64 implies ((d.words[1] >> i) & 1u64) == 0u64 by { assert(!bit(d, 128 + i)); bits::mask(d.words[1], i); }
    assert forall|i: u64| #![auto] i < 64 implies ((d.words[2] >> i) & 1u64) == 0u64 by { assert(!bit(d, 64 + i)); bits::mask(d.words[2], i); }
    assert forall|i: u64| #![auto] i < 64 implies ((d.words[3] >> i) & 1u64) == 0u64 by { assert(!bit(d, i as int)); bits::mask(d.words[3], i); }
    lemma_word_zero(d.words[0]); lemma_word_zero(d.words[1]); lemma_word_zero(d.words[2]); lemma_word_zero(d.words[3]);
}
pub proof fn lemma_zero_bit(d: Distance, i: int)
    requires zero(d), 0 <= i < 256,
    ensures !bit(d, i),
{
    let n = (i % 64) as u64;
    assert(((0u64 >> n) & 1u64) == 0u64) by(bit_vector);
    assert(d.words[3 - i / 64] == 0);
}
pub fn bucket_index(d: &Distance) -> (r: Option<usize>)
    ensures match r { Some(i) => i < 256 && in_bucket(*d, i as int), None => zero(*d) },
{
    let mut i = 256usize;
    while i > 0
        invariant i <= 256, forall|j: int| i <= j < 256 ==> !#[trigger] bit(*d, j),
        decreases i,
    {
        i -= 1;
        if distance_bit(d, i) { return Some(i); }
    }
    proof { lemma_no_bits(*d); }
    None
}
pub proof fn theorem_partition(d: Distance, i: int, j: int)
    requires in_bucket(d, i), in_bucket(d, j),
    ensures i == j,
{
    if i < j { assert(!bit(d, j)); }
    if j < i { assert(!bit(d, i)); }
}
pub proof fn lemma_concat_contains<A>(a: Seq<A>, b: Seq<A>, x: A)
    ensures (a + b).contains(x) == (a.contains(x) || b.contains(x)),
{
    if (a + b).contains(x) {
        let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == x;
        if i < a.len() { assert(a[i] == x); assert(a.contains(x)); }
        else { assert(b[i - a.len()] == x); assert(b.contains(x)); }
    }
    if a.contains(x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
        assert((a + b)[i] == x); assert((a + b).contains(x));
    }
    if b.contains(x) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        assert((a + b)[a.len() as int + i] == x); assert((a + b).contains(x));
    }
}
pub proof fn lemma_cons_contains<A>(head: A, tail: Seq<A>, x: A)
    ensures (seq![head] + tail).contains(x) == (head == x || tail.contains(x)),
{
    lemma_concat_contains(seq![head], tail, x);
    if seq![head].contains(x) {
        let i = choose|i: int| 0 <= i < 1 && seq![head][i] == x;
        assert(i == 0);
    }
    if head == x { assert(seq![head][0] == x); assert(seq![head].contains(x)); }
}
pub proof fn theorem_xor_identity(a: Distance, b: Distance)
    ensures zero(xor(a, b)) == (a == b), xor(xor(a, b), b) == a,
{
    bits::word_xor_identity(a.words[0], b.words[0]);
    bits::word_xor_identity(a.words[1], b.words[1]);
    bits::word_xor_identity(a.words[2], b.words[2]);
    bits::word_xor_identity(a.words[3], b.words[3]);
    if zero(xor(a, b)) { assert(a.words@ =~= b.words@); assert(a.words == b.words); }
    assert(xor(xor(a, b), b).words@ =~= a.words@);
    assert(xor(xor(a, b), b).words == a.words);
}
pub open spec fn down(d: Distance, n: nat) -> Seq<usize>
    decreases n,
{
    if n == 0 { Seq::empty() } else {
        let lower = down(d, (n - 1) as nat);
        if bit(d, n as int - 1) { seq![(n - 1) as usize] + lower } else { lower }
    }
}
pub open spec fn up(d: Distance, n: nat) -> Seq<usize>
    decreases n,
{
    if n == 0 { Seq::empty() } else {
        let lower = up(d, (n - 1) as nat);
        if bit(d, n as int - 1) { lower } else { lower.push((n - 1) as usize) }
    }
}
pub open spec fn schedule(d: Distance) -> Seq<usize> { down(d, 256) + up(d, 256) }
pub proof fn lemma_schedule(d: Distance, n: nat)
    requires n <= 256,
    ensures
        forall|i: usize| #[trigger] down(d, n).contains(i) == (i < n && bit(d, i as int)),
        forall|i: usize| #[trigger] up(d, n).contains(i) == (i < n && !bit(d, i as int)),
        down(d, n).len() + up(d, n).len() == n,
        forall|i: int, j: int| 0 <= i < j < down(d, n).len() ==> #[trigger] down(d, n)[i] > #[trigger] down(d, n)[j],
        forall|i: int, j: int| 0 <= i < j < up(d, n).len() ==> #[trigger] up(d, n)[i] < #[trigger] up(d, n)[j],
    decreases n,
{
    if n > 0 {
        lemma_schedule(d, (n - 1) as nat);
        let lo = down(d, (n - 1) as nat);
        let hi = up(d, (n - 1) as nat);
        assert forall|i: usize| #[trigger] down(d, n).contains(i) == (i < n && bit(d, i as int)) by {
            assert(lo.contains(i) == (i < n - 1 && bit(d, i as int)));
            if bit(d, n as int - 1) { lemma_cons_contains((n - 1) as usize, lo, i); }
        }
        assert forall|i: usize| #[trigger] up(d, n).contains(i) == (i < n && !bit(d, i as int)) by {
            assert(hi.contains(i) == (i < n - 1 && !bit(d, i as int)));
            if !bit(d, n as int - 1) {
                super::super::model::lemma_contains_drop_last(hi.push((n - 1) as usize), i);
                assert(hi.push((n - 1) as usize).drop_last() =~= hi);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < down(d, n).len() implies #[trigger] down(d, n)[i] > #[trigger] down(d, n)[j] by {
            if bit(d, n as int - 1) {
                if i == 0 {
                    assert(down(d, n)[j] == lo[j - 1]);
                    assert(lo.contains(down(d, n)[j]));
                    assert(down(d, n)[j] < n - 1);
                }
                else { assert(lo[i - 1] > lo[j - 1]); }
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < up(d, n).len() implies #[trigger] up(d, n)[i] < #[trigger] up(d, n)[j] by {
            if !bit(d, n as int - 1) && j == hi.len() {
                assert(up(d, n)[i] == hi[i]);
                assert(hi.contains(up(d, n)[i]));
                assert(up(d, n)[i] < n - 1);
            }
        }
    }
}
pub proof fn theorem_schedule(d: Distance)
    ensures schedule(d).len() == 256,
        forall|i: usize| schedule(d).contains(i) == (i < 256),
        forall|i: int, j: int| 0 <= i < j < schedule(d).len() ==> #[trigger] schedule(d)[i] != #[trigger] schedule(d)[j],
{
    lemma_schedule(d, 256);
    let a = down(d, 256);
    let b = up(d, 256);
    assert forall|i: usize| schedule(d).contains(i) == (i < 256) by {
        lemma_concat_contains(a, b, i);
        assert(a.contains(i) == (i < 256 && bit(d, i as int)));
        assert(b.contains(i) == (i < 256 && !bit(d, i as int)));
    }
    assert forall|i: int, j: int| 0 <= i < j < schedule(d).len() implies #[trigger] schedule(d)[i] != #[trigger] schedule(d)[j] by {
        if j < a.len() { assert(a[i] > a[j]); }
        else if i >= a.len() { assert(b[i - a.len()] < b[j - a.len()]); }
        else {
            assert(a.contains(schedule(d)[i])); assert(b.contains(schedule(d)[j]));
            assert(bit(d, schedule(d)[i] as int));
            assert(!bit(d, schedule(d)[j] as int));
        }
    }
}
/// Recursive construction follows the same descending-set/ascending-unset
/// sequence as the source iterator without duplicating its bucket-zero bug.
fn collect_down(d: &Distance, n: usize, out: &mut Vec<usize>)
    requires n <= 256, old(out).len() <= usize::MAX - n,
    ensures out@ == old(out)@ + down(*d, n as nat), out.len() <= old(out).len() + n,
    decreases n,
{
    if n > 0 {
        if distance_bit(d, n - 1) { out.push(n - 1); }
        collect_down(d, n - 1, out);
    }
}
fn collect_up(d: &Distance, n: usize, out: &mut Vec<usize>)
    requires n <= 256, old(out).len() <= usize::MAX - n,
    ensures out@ == old(out)@ + up(*d, n as nat), out.len() <= old(out).len() + n,
    decreases n,
{
    if n > 0 {
        collect_up(d, n - 1, out);
        if !distance_bit(d, n - 1) { out.push(n - 1); }
    }
}
pub fn bucket_schedule(d: &Distance) -> (r: Vec<usize>)
    ensures r@ == schedule(*d), r.len() == 256,
        forall|i: usize| r@.contains(i) == (i < 256),
        forall|i: int, j: int| 0 <= i < j < r.len() ==> #[trigger] r@[i] != #[trigger] r@[j],
{
    let mut result = Vec::new();
    collect_down(d, 256, &mut result);
    proof { lemma_schedule(*d, 256); }
    collect_up(d, 256, &mut result);
    proof { theorem_schedule(*d); }
    result
}
pub open spec fn sorted(keys: Seq<Distance>, target: Distance) -> bool {
    forall|i: int, j: int| 0 <= i < j < keys.len() ==>
        !distance_lt(xor(target, #[trigger] keys[j]), xor(target, #[trigger] keys[i]))
}
pub open spec fn sorted_insert(keys: Seq<Distance>, target: Distance, key: Distance) -> Seq<Distance>
    decreases keys.len(),
{
    if keys.len() == 0 { seq![key] }
    else if distance_lt(xor(target, key), xor(target, keys[0])) { seq![key] + keys }
    else { seq![keys[0]] + sorted_insert(keys.skip(1), target, key) }
}
pub open spec fn sort(keys: Seq<Distance>, target: Distance) -> Seq<Distance>
    decreases keys.len(),
{
    if keys.len() == 0 { keys } else { sorted_insert(sort(keys.drop_last(), target), target, keys.last()) }
}
pub proof fn lemma_sort_insert(keys: Seq<Distance>, target: Distance, key: Distance)
    requires sorted(keys, target),
    ensures sorted(sorted_insert(keys, target, key), target),
        sorted_insert(keys, target, key).len() == keys.len() + 1,
        forall|x: Distance| #![auto] sorted_insert(keys, target, key).contains(x) == (keys.contains(x) || x == key),
    decreases keys.len(),
{
    if keys.len() > 0 && !distance_lt(xor(target, key), xor(target, keys[0])) {
        lemma_sort_insert(keys.skip(1), target, key);
    }
    let r = sorted_insert(keys, target, key);
    assert forall|x: Distance| r.contains(x) == (keys.contains(x) || x == key) by {
        if keys.len() == 0 {
            assert(r =~= seq![key] + Seq::<Distance>::empty());
            lemma_cons_contains(key, Seq::empty(), x);
        } else if distance_lt(xor(target, key), xor(target, keys[0])) {
            lemma_cons_contains(key, keys, x);
        } else {
            assert(keys =~= seq![keys[0]] + keys.skip(1));
            lemma_cons_contains(keys[0], keys.skip(1), x);
            lemma_cons_contains(keys[0], sorted_insert(keys.skip(1), target, key), x);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < r.len() implies
        !distance_lt(xor(target, #[trigger] r[j]), xor(target, #[trigger] r[i])) by {
        if keys.len() > 0 {
            if distance_lt(xor(target, key), xor(target, keys[0])) {
                assert(r[j] == keys[j - 1]);
                if i == 0 {
                    assert(!distance_lt(xor(target, r[j]), xor(target, keys[0])));
                    lemma_distance_order(xor(target, key), xor(target, keys[0]), xor(target, r[j]));
                    lemma_distance_order(xor(target, r[j]), xor(target, key), xor(target, keys[0]));
                } else { assert(r[i] == keys[i - 1]); }
            } else {
                let tail = sorted_insert(keys.skip(1), target, key);
                assert(r[j] == tail[j - 1]);
                if i == 0 {
                    assert(tail.contains(r[j]));
                    assert(keys.skip(1).contains(r[j]) || r[j] == key);
                    if r[j] != key {
                        let k = choose|k: int| 0 <= k < keys.skip(1).len() && keys.skip(1)[k] == r[j];
                        assert(keys[k + 1] == r[j]);
                    }
                } else {
                    assert(r[i] == tail[i - 1]);
                    assert(!distance_lt(xor(target, tail[j - 1]), xor(target, tail[i - 1])));
                }
            }
        }
    }
}
pub proof fn theorem_sort(keys: Seq<Distance>, target: Distance)
    ensures sorted(sort(keys, target), target), sort(keys, target).len() == keys.len(),
        forall|x: Distance| #![auto] sort(keys, target).contains(x) == keys.contains(x),
    decreases keys.len(),
{
    if keys.len() > 0 {
        theorem_sort(keys.drop_last(), target);
        lemma_sort_insert(sort(keys.drop_last(), target), target, keys.last());
        assert forall|x: Distance| #![auto] sort(keys, target).contains(x) == keys.contains(x) by {
            super::super::model::lemma_contains_drop_last(keys, x);
        }
    }
}
fn sorted_add(keys: &mut Vec<Distance>, target: &Distance, key: Distance)
    requires sorted(old(keys)@, *target), old(keys).len() < usize::MAX,
    ensures keys@ == sorted_insert(old(keys)@, *target, key), sorted(keys@, *target), keys.len() == old(keys).len() + 1,
{
    let ghost before = keys@;
    let mut i = 0usize;
    let d = xor_distance(target, &key);
    proof {
        assert(before.skip(0) =~= before);
        assert(before.take(0) + sorted_insert(before, *target, key) =~= sorted_insert(before, *target, key));
    }
    while i < keys.len() && {
        let other = xor_distance(target, &keys[i]);
        !d.less(&other)
    }
        invariant i <= keys.len(), keys@ == before, d == xor(*target, key), sorted(before, *target),
            sorted_insert(before, *target, key) == before.take(i as int) + sorted_insert(before.skip(i as int), *target, key),
        decreases keys.len() - i,
    {
        proof {
            assert(before.skip(i as int).skip(1) =~= before.skip(i as int + 1));
            assert(before.take(i as int) + seq![before[i as int]] =~= before.take(i as int + 1));
            let rest = sorted_insert(before.skip(i as int + 1), *target, key);
            assert(sorted_insert(before.skip(i as int), *target, key) == seq![before[i as int]] + rest);
            assert(before.take(i as int) + (seq![before[i as int]] + rest)
                =~= (before.take(i as int) + seq![before[i as int]]) + rest);
        }
        i += 1;
    }
    keys.insert(i, key);
    proof {
        if i == before.len() {
            assert(before.skip(i as int) =~= Seq::<Distance>::empty());
        } else {
            assert(distance_lt(xor(*target, key), xor(*target, before[i as int])));
        }
        assert(sorted_insert(before.skip(i as int), *target, key) =~= seq![key] + before.skip(i as int));
        assert(insert_at(before, i as int, key) =~= before.take(i as int) + (seq![key] + before.skip(i as int)));
        assert(keys@ =~= insert_at(before, i as int, key));
        assert(keys@ =~= sorted_insert(before, *target, key));
        lemma_sort_insert(before, *target, key);
    }
}
/// Source's per-bucket buffer.sort_by(target XOR key), without source copying.
/// Call after that bucket's lazy Access; no snapshot of pending is exported.
pub fn sorted_bucket(keys: &Vec<Distance>, target: &Distance) -> (r: Vec<Distance>)
    ensures r@ == sort(keys@, *target), sorted(r@, *target), r.len() == keys.len(),
        forall|key: Distance| r@.contains(key) == keys@.contains(key),
{
    let mut result = Vec::new();
    let mut i = 0usize;
    while i < keys.len()
        invariant i <= keys.len(), result@ == sort(keys@.take(i as int), *target), sorted(result@, *target), result.len() == i,
        decreases keys.len() - i,
    {
        sorted_add(&mut result, target, keys[i]);
        proof {
            assert(keys@.take(i as int + 1).drop_last() =~= keys@.take(i as int));
            assert(keys@.take(i as int + 1).last() == keys@[i as int]);
        }
        i += 1;
    }
    proof { assert(keys@.take(keys.len() as int) =~= keys@); theorem_sort(keys@, *target); }
    result
}
} // verus!

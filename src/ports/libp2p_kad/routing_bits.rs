//! Bit-level bridge from bucket membership to the full Distance ordering.
use vstd::prelude::*;
use super::{bit, in_bucket, xor, schedule, down, up, lemma_schedule, theorem_schedule};
use super::super::super::model::{Distance, distance_lt};

verus! {
pub open spec fn wbit(w: u64, i: u64) -> bool { ((w >> i) & 1u64) == 1u64 }
pub proof fn mask(w: u64, i: u64)
    ensures ((w >> i) & 1u64) == 0u64 || ((w >> i) & 1u64) == 1u64,
{
    assert(((w >> i) & 1u64) == 0u64 || ((w >> i) & 1u64) == 1u64) by(bit_vector);
}
pub proof fn prefix(a: u64, b: u64, n: u64)
    requires n < 64, forall|j: u64| n <= j < 64 ==> wbit(a, j) == wbit(b, j),
    ensures a >> n == b >> n,
    decreases 64 - n,
{
    let one = ((a >> n) & 1u64) == ((b >> n) & 1u64);
    mask(a, n); mask(b, n);
    assert(wbit(a, n) == wbit(b, n));
    assert(one);
    if n == 63 {
        assert(a >> n == b >> n) by(bit_vector)
            requires n == 63, ((a >> n) & 1u64) == ((b >> n) & 1u64);
    } else {
        assert(n + 1 < 64);
        prefix(a, b, (n + 1) as u64);
        assert(a >> n == b >> n) by(bit_vector)
            requires n < 63, a >> (n + 1) == b >> (n + 1), ((a >> n) & 1u64) == ((b >> n) & 1u64);
    }
}
pub proof fn word_lt(a: u64, b: u64, n: u64)
    requires n < 64, !wbit(a, n), wbit(b, n),
        forall|j: u64| n < j < 64 ==> wbit(a, j) == wbit(b, j),
    ensures a < b,
{
    mask(a, n);
    if n == 63 {
        assert(a < b) by(bit_vector)
            requires n == 63, ((a >> n) & 1u64) == 0u64, ((b >> n) & 1u64) == 1u64;
    } else {
        assert(n + 1 < 64);
        prefix(a, b, (n + 1) as u64);
        assert(a < b) by(bit_vector)
            requires n < 63, a >> (n + 1) == b >> (n + 1), ((a >> n) & 1u64) == 0u64, ((b >> n) & 1u64) == 1u64;
    }
}
pub proof fn xor_bit(a: Distance, b: Distance, i: int)
    requires 0 <= i < 256,
    ensures bit(xor(a, b), i) == (bit(a, i) != bit(b, i)),
{
    let w = 3 - i / 64;
    let n = (i % 64) as u64;
    let x = a.words[w]; let y = b.words[w];
    assert((((x ^ y) >> n) & 1u64) == 1u64 <==>
        ((((x >> n) & 1u64) == 1u64) != (((y >> n) & 1u64) == 1u64))) by(bit_vector);
}
pub proof fn shift_zero(word: u64)
    ensures word >> 0 == word,
{
    assert(word >> 0 == word) by(bit_vector);
}
pub proof fn word_xor_identity(a: u64, b: u64)
    ensures (a ^ b == 0) == (a == b), (a ^ b) ^ b == a,
{
    assert((a ^ b == 0) == (a == b)) by(bit_vector);
    assert((a ^ b) ^ b == a) by(bit_vector);
}
pub proof fn equal_word(a: Distance, b: Distance, w: int)
    requires 0 <= w < 4,
        forall|j: int| (3 - w) * 64 <= j < (4 - w) * 64 ==> bit(a, j) == bit(b, j),
    ensures a.words[w] == b.words[w],
{
    assert forall|j: u64| j < 64 implies wbit(a.words[w], j) == wbit(b.words[w], j) by {
        let i = (3 - w) * 64 + j;
        assert(i / 64 == 3 - w);
        assert(i % 64 == j);
        assert(bit(a, i) == bit(b, i));
    }
    prefix(a.words[w], b.words[w], 0);
    shift_zero(a.words[w]);
    shift_zero(b.words[w]);
}
pub proof fn distance_from_bits(a: Distance, b: Distance, i: int)
    requires 0 <= i < 256, !bit(a, i), bit(b, i),
        forall|j: int| i < j < 256 ==> bit(a, j) == bit(b, j),
    ensures distance_lt(a, b),
{
    let w = 3 - i / 64;
    let n = (i % 64) as u64;
    assert forall|j: u64| n < j < 64 implies wbit(a.words[w], j) == wbit(b.words[w], j) by {
        let k = (3 - w) * 64 + j;
        assert(k > i && k < 256);
        assert(k / 64 == 3 - w && k % 64 == j);
        assert(bit(a, k) == bit(b, k));
    }
    word_lt(a.words[w], b.words[w], n);
    if w >= 1 { equal_word(a, b, 0); }
    if w >= 2 { equal_word(a, b, 1); }
    if w >= 3 { equal_word(a, b, 2); }
}
pub open spec fn bucket_before(d: Distance, a: int, b: int) -> bool {
    a != b && if a > b { bit(d, a) } else { !bit(d, b) }
}
pub proof fn schedule_before(d: Distance, a: int, b: int)
    requires 0 <= a < b < 256,
    ensures bucket_before(d, schedule(d)[a] as int, schedule(d)[b] as int),
{
    theorem_schedule(d); lemma_schedule(d, 256);
    let left = down(d, 256);
    let right = up(d, 256);
    if b < left.len() {
        assert(left[a] > left[b]); assert(left.contains(left[a]));
    } else if a >= left.len() {
        assert(right[a - left.len()] < right[b - left.len()]);
        assert(right.contains(right[b - left.len()]));
    } else {
        assert(left.contains(schedule(d)[a])); assert(right.contains(schedule(d)[b]));
    }
}
pub proof fn theorem_bucket_order(local: Distance, target: Distance, a: Distance, b: Distance, i: int, j: int)
    requires in_bucket(xor(local, a), i), in_bucket(xor(local, b), j), bucket_before(xor(local, target), i, j),
    ensures distance_lt(xor(target, a), xor(target, b)),
{
    let m = if i > j { i } else { j };
    xor_bit(local, a, m); xor_bit(local, b, m); xor_bit(local, target, m);
    xor_bit(target, a, m); xor_bit(target, b, m);
    assert(!bit(xor(target, a), m) && bit(xor(target, b), m));
    assert forall|k: int| m < k < 256 implies bit(xor(target, a), k) == bit(xor(target, b), k) by {
        assert(!bit(xor(local, a), k) && !bit(xor(local, b), k));
        xor_bit(local, a, k); xor_bit(local, b, k);
        xor_bit(target, a, k); xor_bit(target, b, k);
    }
    distance_from_bits(xor(target, a), xor(target, b), m);
}
} // verus!

//! Resident-snapshot port of KBucketsTable::count_nodes_between (kbucket.rs).
//! This is the source's estimator, not exact closer-peer cardinality: stop
//! before bucket zero, filter only the first bucket, sum the remaining sizes.
//! bucket::iter and num_entries read resident nodes without apply_pending;
//! advancing time alone therefore cannot change this immutable snapshot.
use vstd::prelude::*;
use super::Bucket;
use super::geometry::{bit, distance_bit, down, up, schedule, xor, xor_distance};
use super::super::model::{Distance, distance_lt};

verus! {
/// The actual resident sum is the representability boundary, not capacity or
/// a separately supplied estimate. Pending candidates are never included.
pub open spec fn resident_population(buckets: Seq<Bucket>, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else {
        resident_population(buckets, (n - 1) as nat) + buckets[n as int - 1].keys@.len()
    }
}
pub open spec fn filtered(keys: Seq<Distance>, local: Distance, d: Distance, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else {
        filtered(keys, local, d, (n - 1) as nat)
            + if !distance_lt(d, xor(local, keys[n as int - 1])) { 1nat } else { 0nat }
    }
}
pub open spec fn contribution(bucket: Bucket, local: Distance, d: Distance, first: bool) -> nat {
    if first { filtered(bucket.keys@, local, d, bucket.keys@.len()) } else { bucket.keys@.len() }
}
/// Literal take_while(index != 0), first-bucket filter, then num_entries sum.
pub open spec fn source_walk(buckets: Seq<Bucket>, local: Distance, d: Distance,
    order: Seq<usize>, first: bool) -> nat
    decreases order.len(),
{
    if order.len() == 0 || order[0] == 0 { 0 } else {
        contribution(buckets[order[0] as int], local, d, first)
            + source_walk(buckets, local, d, order.skip(1), false)
    }
}
pub open spec fn source_estimator(buckets: Seq<Bucket>, local: Distance, d: Distance) -> nat {
    source_walk(buckets, local, d, schedule(d), true)
}
/// Equivalent allocation-free descending SET-bit scan, excluding bit zero.
/// A zero-bit bucket contributes nothing, even if it contains closer peers.
pub open spec fn estimate(buckets: Seq<Bucket>, local: Distance, d: Distance,
    n: nat, first: bool) -> nat
    decreases n,
{
    if n <= 1 { 0 } else if bit(d, n as int - 1) {
        contribution(buckets[n as int - 1], local, d, first)
            + estimate(buckets, local, d, (n - 1) as nat, false)
    } else {
        estimate(buckets, local, d, (n - 1) as nat, first)
    }
}
pub proof fn lemma_up_zero(d: Distance, n: nat)
    requires 1 <= n <= 256, !bit(d, 0),
    ensures up(d, n).len() > 0, up(d, n)[0] == 0,
    decreases n,
{
    if n > 1 { lemma_up_zero(d, (n - 1) as nat); }
    else {
        reveal_with_fuel(up, 3);
        assert(up(d, n) =~= seq![0usize]);
    }
}
pub proof fn lemma_source_scan(buckets: Seq<Bucket>, local: Distance, d: Distance,
    n: nat, tail: Seq<usize>, first: bool)
    requires buckets.len() == 256, 1 <= n <= 256,
        bit(d, 0) || (tail.len() > 0 && tail[0] == 0),
    ensures source_walk(buckets, local, d, down(d, n) + tail, first)
        == estimate(buckets, local, d, n, first),
    decreases n,
{
    if n > 1 {
        if bit(d, n as int - 1) {
            let rest = down(d, (n - 1) as nat) + tail;
            assert((down(d, n) + tail).skip(1) =~= rest);
            assert((down(d, n) + tail)[0] == (n - 1) as usize);
            lemma_source_scan(buckets, local, d, (n - 1) as nat, tail, false);
        } else {
            lemma_source_scan(buckets, local, d, (n - 1) as nat, tail, first);
        }
    }
}
pub proof fn theorem_source_estimator(buckets: Seq<Bucket>, local: Distance, d: Distance)
    requires buckets.len() == 256,
    ensures source_estimator(buckets, local, d) == estimate(buckets, local, d, 256, true),
{
    if !bit(d, 0) { lemma_up_zero(d, 256); }
    lemma_source_scan(buckets, local, d, 256, up(d, 256), true);
}
pub proof fn lemma_filtered_bound(keys: Seq<Distance>, local: Distance, d: Distance, n: nat)
    requires n <= keys.len(),
    ensures filtered(keys, local, d, n) <= n,
    decreases n,
{
    if n > 0 { lemma_filtered_bound(keys, local, d, (n - 1) as nat); }
}
pub proof fn lemma_estimate_bound(buckets: Seq<Bucket>, local: Distance, d: Distance,
    n: nat, first: bool)
    requires n <= buckets.len(), n <= 256,
    ensures estimate(buckets, local, d, n, first) <= resident_population(buckets, n),
    decreases n,
{
    if n > 1 {
        if bit(d, n as int - 1) {
            lemma_filtered_bound(buckets[n as int - 1].keys@, local, d,
                buckets[n as int - 1].keys@.len());
            lemma_estimate_bound(buckets, local, d, (n - 1) as nat, false);
        } else {
            lemma_estimate_bound(buckets, local, d, (n - 1) as nat, first);
        }
    }
}
pub proof fn theorem_population_bound(buckets: Seq<Bucket>, local: Distance, d: Distance)
    requires buckets.len() == 256,
    ensures 0 <= source_estimator(buckets, local, d) <= resident_population(buckets, 256),
{
    theorem_source_estimator(buckets, local, d);
    lemma_estimate_bound(buckets, local, d, 256, true);
}
/// Status, pending candidates/deadlines, and maintenance history do not enter
/// this estimator. In particular this requires no local-key admission axiom.
pub proof fn lemma_resident_snapshot(a: Seq<Bucket>, b: Seq<Bucket>, local: Distance,
    d: Distance, n: nat, first: bool)
    requires a.len() == b.len(), n <= a.len(), n <= 256,
        forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i].keys@ == b[i].keys@,
    ensures resident_population(a, n) == resident_population(b, n),
        estimate(a, local, d, n, first) == estimate(b, local, d, n, first),
    decreases n,
{
    if n > 0 {
        assert(a[n as int - 1].keys@ == b[n as int - 1].keys@);
        lemma_resident_snapshot(a, b, local, d, (n - 1) as nat,
            if n > 1 && bit(d, n as int - 1) { false } else { first });
    }
}
pub proof fn theorem_resident_snapshot(a: Seq<Bucket>, b: Seq<Bucket>, local: Distance, d: Distance)
    requires a.len() == 256, b.len() == 256,
        forall|i: int| 0 <= i < 256 ==> #[trigger] a[i].keys@ == b[i].keys@,
    ensures source_estimator(a, local, d) == source_estimator(b, local, d),
        resident_population(a, 256) == resident_population(b, 256),
{
    theorem_source_estimator(a, local, d);
    theorem_source_estimator(b, local, d);
    lemma_resident_snapshot(a, b, local, d, 256, true);
}
fn count_filtered(keys: &Vec<Distance>, local: &Distance, d: &Distance) -> (count: usize)
    ensures count == filtered(keys@, *local, *d, keys@.len()), count <= keys.len(),
{
    let mut i = 0usize;
    let mut count = 0usize;
    while i < keys.len()
        invariant i <= keys.len(), count <= i,
            count == filtered(keys@, *local, *d, i as nat),
        decreases keys.len() - i,
    {
        let resident_distance = xor_distance(local, &keys[i]);
        if !d.less(&resident_distance) { count += 1; }
        i += 1;
    }
    count
}
fn scan(buckets: &Vec<Bucket>, local: &Distance, d: &Distance,
    n: usize, first: bool) -> (count: usize)
    requires buckets.len() == 256, n <= 256,
        resident_population(buckets@, n as nat) <= usize::MAX,
    ensures count == estimate(buckets@, *local, *d, n as nat, first),
        count <= resident_population(buckets@, n as nat),
    decreases n,
{
    if n <= 1 { return 0; }
    let i = n - 1;
    if distance_bit(d, i) {
        let current = if first { count_filtered(&buckets[i].keys, local, d) }
            else { buckets[i].keys.len() };
        let rest = scan(buckets, local, d, i, false);
        current + rest
    } else {
        scan(buckets, local, d, i, first)
    }
}
/// Read-only resident snapshot: unlike nearest::load, this never calls access
/// and needs no clock. The only arithmetic precondition is the actual total.
pub fn count_nodes_between(buckets: &Vec<Bucket>, local: &Distance, target: &Distance) -> (count: usize)
    requires buckets.len() == 256,
        resident_population(buckets@, 256) <= usize::MAX,
    ensures count == source_estimator(buckets@, *local, xor(*local, *target)),
        count <= resident_population(buckets@, 256),
{
    let d = xor_distance(local, target);
    let count = scan(buckets, local, &d, 256, true);
    proof { theorem_source_estimator(buckets@, *local, d); }
    count
}
} // verus!

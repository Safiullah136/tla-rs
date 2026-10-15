//! Resumable form of ClosestIter::next: Load is the internal bucket-access
//! boundary, not an externally returned peer. The caller supplies that bucket;
//! load performs its actual lazy maintenance before taking the sorted snapshot.
//! No wallclock-only expiration or simultaneous all-bucket snapshot is assumed.
use vstd::prelude::*;
use super::{Bucket, Outcome, State, accessed, unique};
use super::geometry::*;
use super::super::model::Distance;

verus! {
pub struct Sample { pub index: usize, pub keys: Seq<Distance>, pub before: State, pub now: u64 }
pub open spec fn sample_ok(s: Sample, local: Distance, target: Distance) -> bool {
    &&& s.index < 256
    &&& super::wf(s.before)
    &&& s.keys == sort(accessed(s.before, s.now).keys, target)
    &&& unique(s.keys)
    &&& forall|i: int| 0 <= i < s.keys.len() ==> in_bucket(xor(local, #[trigger] s.keys[i]), s.index as int)
}
pub open spec fn flatten(samples: Seq<Sample>) -> Seq<Distance>
    decreases samples.len(),
{
    if samples.len() == 0 { Seq::empty() } else { flatten(samples.drop_last()) + samples.last().keys }
}
pub open spec fn sampled(samples: Seq<Sample>, local: Distance, target: Distance) -> bool {
    &&& samples.len() <= 256
    &&& forall|i: int| 0 <= i < samples.len() ==> sample_ok(#[trigger] samples[i], local, target)
        && samples[i].index == schedule(xor(local, target))[i]
}
pub proof fn lemma_unique_insert(keys: Seq<Distance>, target: Distance, key: Distance)
    requires unique(keys), sorted(keys, target), !keys.contains(key),
    ensures unique(sorted_insert(keys, target, key)),
    decreases keys.len(),
{
    if keys.len() > 0 {
        if !super::super::model::distance_lt(xor(target, key), xor(target, keys[0])) {
            lemma_unique_insert(keys.skip(1), target, key);
            lemma_sort_insert(keys.skip(1), target, key);
        }
        let r = sorted_insert(keys, target, key);
        assert forall|i: int, j: int| 0 <= i < j < r.len() implies #[trigger] r[i] != #[trigger] r[j] by {
            if super::super::model::distance_lt(xor(target, key), xor(target, keys[0])) {
                assert(r[j] == keys[j - 1]);
                if i == 0 { assert(keys.contains(r[j])); }
                else { assert(r[i] == keys[i - 1]); }
            } else {
                let tail = sorted_insert(keys.skip(1), target, key);
                assert(r[j] == tail[j - 1]);
                if i == 0 {
                    assert(tail.contains(r[j]));
                    assert(keys.skip(1).contains(r[j]) || r[j] == key);
                    if r[j] != key {
                        let k = choose|k: int| 0 <= k < keys.skip(1).len() && keys.skip(1)[k] == r[j];
                        assert(keys[k + 1] == r[j]);
                        assert(keys[0] != keys[k + 1]);
                    }
                } else {
                    assert(r[i] == tail[i - 1]);
                    assert(tail[i - 1] != tail[j - 1]);
                }
            }
        }
    }
}
pub proof fn lemma_unique_sort(keys: Seq<Distance>, target: Distance)
    requires unique(keys),
    ensures unique(sort(keys, target)),
    decreases keys.len(),
{
    if keys.len() > 0 {
        lemma_unique_sort(keys.drop_last(), target);
        theorem_sort(keys.drop_last(), target);
        assert(!keys.drop_last().contains(keys.last()));
        lemma_unique_insert(sort(keys.drop_last(), target), target, keys.last());
    }
}
pub proof fn theorem_sample_membership(samples: Seq<Sample>, local: Distance, target: Distance)
    requires sampled(samples, local, target),
    ensures unique(flatten(samples)),
        forall|key: Distance| flatten(samples).contains(key) ==
            (exists|i: int| #![auto] 0 <= i < samples.len() && samples[i].keys.contains(key)),
    decreases samples.len(),
{
    if samples.len() > 0 {
        theorem_sample_membership(samples.drop_last(), local, target);
        theorem_schedule(xor(local, target));
        let prefix = flatten(samples.drop_last());
        let last = samples.last();
        assert forall|key: Distance| #![auto] prefix.contains(key) implies !last.keys.contains(key) by {
            let i = choose|i: int| #![auto] 0 <= i < samples.drop_last().len() && samples.drop_last()[i].keys.contains(key);
            assert(samples.drop_last()[i] == samples[i]);
            if last.keys.contains(key) {
                let a = choose|a: int| 0 <= a < samples[i].keys.len() && samples[i].keys[a] == key;
                let b = choose|b: int| 0 <= b < last.keys.len() && last.keys[b] == key;
                theorem_partition(xor(local, key), samples[i].index as int, last.index as int);
                assert(schedule(xor(local, target))[i] != schedule(xor(local, target))[samples.len() as int - 1]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < flatten(samples).len() implies
            #[trigger] flatten(samples)[i] != #[trigger] flatten(samples)[j] by {
            if i < prefix.len() && j >= prefix.len() { assert(prefix.contains(flatten(samples)[i])); assert(last.keys.contains(flatten(samples)[j])); }
        }
        assert forall|key: Distance| flatten(samples).contains(key) ==
            (exists|i: int| #![auto] 0 <= i < samples.len() && samples[i].keys.contains(key)) by {
            lemma_concat_contains(prefix, last.keys, key);
            if prefix.contains(key) {
                let i = choose|i: int| #![auto] 0 <= i < samples.drop_last().len() && samples.drop_last()[i].keys.contains(key);
                assert(samples[i].keys.contains(key));
                assert(exists|i: int| #![auto] 0 <= i < samples.len() && samples[i].keys.contains(key));
            }
            if last.keys.contains(key) { assert(samples[samples.len() as int - 1].keys.contains(key)); }
            if exists|i: int| #![auto] 0 <= i < samples.len() && samples[i].keys.contains(key) {
                let i = choose|i: int| #![auto] 0 <= i < samples.len() && samples[i].keys.contains(key);
                if i < samples.len() - 1 {
                    assert(samples.drop_last()[i].keys.contains(key));
                    assert(exists|i: int| #![auto] 0 <= i < samples.drop_last().len() && samples.drop_last()[i].keys.contains(key));
                    assert(prefix.contains(key));
                }
            }
        }
    }
}
/// Global ordering follows from XOR bucket separation, not an assumed sorted
/// table. Completeness is for each bucket at its own lazy access instant.
pub proof fn theorem_nearest(samples: Seq<Sample>, local: Distance, target: Distance)
    requires sampled(samples, local, target),
    ensures sorted(flatten(samples), target), unique(flatten(samples)),
        forall|key: Distance| flatten(samples).contains(key) ==
            (exists|i: int| #![auto] 0 <= i < samples.len() && accessed(samples[i].before, samples[i].now).keys.contains(key)),
    decreases samples.len(),
{
    theorem_sample_membership(samples, local, target);
    if samples.len() > 0 {
        theorem_nearest(samples.drop_last(), local, target);
        theorem_sample_membership(samples.drop_last(), local, target);
        let prefix = flatten(samples.drop_last());
        let last = samples.last();
        theorem_sort(accessed(last.before, last.now).keys, target);
        assert forall|i: int, j: int| 0 <= i < j < flatten(samples).len() implies
            !super::super::model::distance_lt(xor(target, #[trigger] flatten(samples)[j]), xor(target, #[trigger] flatten(samples)[i])) by {
            if i < prefix.len() && j >= prefix.len() {
                let a = flatten(samples)[i];
                let b = flatten(samples)[j];
                assert(prefix[i] == a);
                assert(prefix.contains(a));
                let k = choose|k: int| #![auto] 0 <= k < samples.drop_last().len() && samples.drop_last()[k].keys.contains(a);
                assert(samples.drop_last()[k] == samples[k]);
                let n = choose|n: int| 0 <= n < samples[k].keys.len() && samples[k].keys[n] == a;
                assert(last.keys[j - prefix.len()] == b);
                bits::schedule_before(xor(local, target), k, samples.len() as int - 1);
                bits::theorem_bucket_order(local, target, a, b, samples[k].index as int, last.index as int);
                super::super::model::lemma_distance_order(xor(target, a), xor(target, b), xor(target, a));
            }
        }
        assert forall|key: Distance| flatten(samples).contains(key) ==
            (exists|i: int| #![auto] 0 <= i < samples.len() && accessed(samples[i].before, samples[i].now).keys.contains(key)) by {
            if flatten(samples).contains(key) {
                let i = choose|i: int| #![auto] 0 <= i < samples.len() && samples[i].keys.contains(key);
                theorem_sort(accessed(samples[i].before, samples[i].now).keys, target);
            }
            if exists|i: int| #![auto] 0 <= i < samples.len() && accessed(samples[i].before, samples[i].now).keys.contains(key) {
                let i = choose|i: int| #![auto] 0 <= i < samples.len() && accessed(samples[i].before, samples[i].now).keys.contains(key);
                theorem_sort(accessed(samples[i].before, samples[i].now).keys, target);
            }
        }
    }
}
#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub enum Poll { Peer(Distance), Load(usize), Done }
pub struct Nearest {
    pub local: Distance, pub target: Distance, pub order: Vec<usize>, pub loaded: usize,
    pub buffer: Vec<Distance>, pub offset: usize,
    pub samples: Ghost<Seq<Sample>>, pub output: Ghost<Seq<Distance>>,
}
impl Nearest {
    pub open spec fn inv(&self) -> bool {
        &&& self.order@ == schedule(xor(self.local, self.target))
        &&& self.order.len() == 256
        &&& self.loaded == self.samples@.len()
        &&& sampled(self.samples@, self.local, self.target)
        &&& self.offset <= self.buffer.len()
        &&& if self.loaded == 0 { self.buffer.len() == 0 && self.output@.len() == 0 }
            else { self.buffer@ == self.samples@.last().keys && self.output@ ==
                flatten(self.samples@.drop_last()) + self.buffer@.take(self.offset as int) }
    }
    pub fn new(local: Distance, target: Distance) -> (r: Self)
        ensures r.inv(), r.output@.len() == 0, r.loaded == 0,
    {
        let distance = xor_distance(&local, &target);
        let order = bucket_schedule(&distance);
        Nearest { local, target, order, loaded: 0, buffer: Vec::new(), offset: 0,
            samples: Ghost(Seq::empty()), output: Ghost(Seq::empty()) }
    }
    pub fn poll(&mut self) -> (r: Poll)
        requires old(self).inv(),
        ensures self.inv(), self.samples == old(self).samples,
            match r {
                Poll::Peer(key) => self.output@ == old(self).output@.push(key) && self.offset == old(self).offset + 1,
                Poll::Load(i) => self.output == old(self).output && self.loaded < 256 && i == self.order@[self.loaded as int],
                Poll::Done => self.output == old(self).output && self.loaded == 256 && self.output@ == flatten(self.samples@),
            },
    {
        if self.offset < self.buffer.len() {
            let key = self.buffer[self.offset];
            proof {
                assert(self.buffer@.take(self.offset as int + 1) =~= self.buffer@.take(self.offset as int).push(key));
                self.output = Ghost(self.output@.push(key));
            }
            self.offset += 1;
            Poll::Peer(key)
        } else if self.loaded < 256 { Poll::Load(self.order[self.loaded]) }
        else { proof { assert(self.buffer@.take(self.offset as int) =~= self.buffer@); } Poll::Done }
    }
    pub fn load(&mut self, bucket: &mut Bucket, now: u64) -> (maintenance: Outcome)
        requires old(self).inv(), old(self).offset == old(self).buffer.len(), old(self).loaded < 256,
            old(bucket).inv(),
            super::partitioned(old(bucket).view(), old(self).local, old(self).order@[old(self).loaded as int] as int),
        ensures self.inv(), bucket.inv(), self.loaded == old(self).loaded + 1,
            self.output == old(self).output, bucket.view() == accessed(old(bucket).view(), now),
            self.samples@ == old(self).samples@.push(Sample { index: old(self).order@[old(self).loaded as int],
                keys: self.buffer@, before: old(bucket).view(), now }),
    {
        let ghost before = bucket.view();
        let ghost previous_samples = self.samples@;
        let outcome = bucket.access(now);
        let buffer = sorted_bucket(&bucket.keys, &self.target);
        proof {
            super::theorem_partition_preserved(before, super::Action::Access { now }, self.local, self.order@[self.loaded as int] as int);
            lemma_unique_sort(bucket.keys@, self.target);
            if self.loaded > 0 { assert(self.buffer@.take(self.offset as int) =~= self.buffer@); }
            else {
                assert(self.output@ =~= Seq::<Distance>::empty());
                assert(self.samples@ =~= Seq::<Sample>::empty());
            }
            assert(self.output@ == flatten(self.samples@));
        }
        self.buffer = buffer;
        self.offset = 0;
        proof {
            let sample = Sample { index: self.order@[self.loaded as int], keys: self.buffer@, before, now };
            assert forall|i: int| 0 <= i < self.buffer.len() implies
                in_bucket(xor(self.local, #[trigger] self.buffer@[i]), sample.index as int) by {
                assert(self.buffer@.contains(self.buffer@[i]));
                assert(bucket.keys@.contains(self.buffer@[i]));
            }
            assert(sample_ok(sample, self.local, self.target));
            self.samples = Ghost(previous_samples.push(sample));
            assert(self.samples@.drop_last() =~= previous_samples);
            assert forall|i: int| 0 <= i < self.samples@.len() implies
                sample_ok(#[trigger] self.samples@[i], self.local, self.target)
                    && self.samples@[i].index == schedule(xor(self.local, self.target))[i] by {
                if i < previous_samples.len() { assert(self.samples@[i] == previous_samples[i]); }
                else { assert(self.samples@[i] == sample); }
            }
            assert(self.buffer@.take(0) =~= Seq::<Distance>::empty());
            assert(flatten(previous_samples) + self.buffer@.take(0) =~= flatten(previous_samples));
        }
        self.loaded += 1;
        outcome
    }
}
} // verus!

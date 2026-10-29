//! [A15] Copied from experiments/ghost-log/contract-example/image.rs: the compressed
//! representation shared by RAM and the modeled durable store.
//! Concrete compressed representation used by RAM and the modeled durable store.
use vstd::prelude::*;

verus! {

pub open spec fn total(xs: Seq<u64>) -> int
    decreases xs.len(),
{
    if xs.len() == 0 { 0 } else { total(xs.drop_last()) + xs.last() }
}

pub proof fn total_concat(xs: Seq<u64>, ys: Seq<u64>)
    ensures total(xs + ys) == total(xs) + total(ys), total(ys) >= 0,
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        total_concat(xs, ys.drop_last());
        assert((xs + ys).drop_last() =~= xs + ys.drop_last());
    }
}

pub struct Image {
    pub base: usize,
    pub sum: u64,
    pub tail: Vec<u64>,
}

impl Image {
    pub open spec fn rep(&self, data: Seq<u64>) -> bool {
        &&& self.base <= data.len() <= usize::MAX
        &&& self.sum == total(data.take(self.base as int))
        &&& self.tail@ == data.skip(self.base as int)
    }

    pub open spec fn same(&self, other: &Self) -> bool {
        self.base == other.base && self.sum == other.sum && self.tail@ == other.tail@
    }

    pub fn empty() -> (im: Self)
        ensures im.rep(Seq::empty()),
    {
        proof {
            assert(Seq::<u64>::empty().take(0) =~= Seq::<u64>::empty());
            assert(Seq::<u64>::empty().skip(0) =~= Seq::<u64>::empty());
        }
        Self { base: 0, sum: 0, tail: Vec::new() }
    }

    pub fn copy(&self) -> (out: Self)
        ensures out.same(self),
    {
        let mut tail = Vec::new();
        let mut i = 0;
        while i < self.tail.len()
            invariant i <= self.tail.len(), tail@ == self.tail@.take(i as int),
            decreases self.tail.len() - i,
        {
            tail.push(self.tail[i]);
            proof { assert(self.tail@.take(i + 1) =~= self.tail@.take(i as int).push(self.tail@[i as int])); }
            i += 1;
        }
        proof { assert(self.tail@.take(self.tail@.len() as int) =~= self.tail@); }
        Self { base: self.base, sum: self.sum, tail }
    }

    pub fn push(&mut self, value: u64, Ghost(data): Ghost<Seq<u64>>)
        requires old(self).rep(data), data.len() < usize::MAX,
        ensures self.rep(data.push(value)),
    {
        self.tail.push(value);
        proof {
            assert(data.push(value).take(self.base as int) =~= data.take(self.base as int));
            assert(data.push(value).skip(self.base as int) =~= data.skip(self.base as int).push(value));
        }
    }

    /// Compact the whole remaining tail; the logical sequence is unchanged.
    pub fn compact(&mut self, Ghost(data): Ghost<Seq<u64>>)
        requires old(self).rep(data), total(data) <= u64::MAX,
        ensures self.rep(data), self.base == data.len(),
            self.sum == total(data), self.tail@.len() == 0,
    {
        let ghost tail = self.tail@;
        let ghost base = self.base;
        proof {
            assert(data =~= data.take(base as int) + data.skip(base as int));
            total_concat(data.take(base as int), tail);
        }
        let mut result = self.sum;
        let mut i: usize = 0;
        while i < self.tail.len()
            invariant
                i <= self.tail.len(), self.tail@ == tail,
                self.base == base, base + tail.len() == data.len(),
                result == total(data.take(base as int)) + total(tail.take(i as int)),
                total(data) == total(data.take(base as int)) + total(tail),
                total(data) <= u64::MAX,
            decreases self.tail.len() - i,
        {
            proof {
                assert(tail.take(i + 1) =~= tail.take(i as int).push(tail[i as int]));
                assert(tail.take(i as int).push(tail[i as int]).drop_last() =~= tail.take(i as int));
                assert(tail =~= tail.take(i + 1) + tail.skip(i + 1));
                total_concat(tail.take(i + 1), tail.skip(i + 1));
            }
            result = result + self.tail[i];
            i += 1;
        }
        proof { assert(tail.take(tail.len() as int) =~= tail); }
        self.base = self.base + self.tail.len();
        self.sum = result;
        self.tail = Vec::new();
        proof {
            assert(data.take(data.len() as int) =~= data);
            assert(data.skip(data.len() as int) =~= Seq::empty());
        }
    }
}

}

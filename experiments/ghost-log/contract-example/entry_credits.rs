//! Linear capacity permissions, not a cached protocol counter.
//! The lock's credit value is required to equal replay(H).entries.len().
use vstd::prelude::*;
use vstd::resource::{Loc, algebra::ResourceAlgebra, pcm::{PCM, Resource}};

verus! {

pub struct Count {
    pub n: nat,
}

impl ResourceAlgebra for Count {
    open spec fn valid(self) -> bool {
        self.n <= usize::MAX
    }

    open spec fn op(a: Self, b: Self) -> Self {
        Self { n: a.n + b.n }
    }

    proof fn associative(a: Self, b: Self, c: Self) {
    }

    proof fn commutative(a: Self, b: Self) {
    }

    proof fn valid_op(a: Self, b: Self) {
    }
}

impl PCM for Count {
    open spec fn unit() -> Self {
        Self { n: 0 }
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

pub tracked struct Credits {
    r: Resource<Count>,
}

impl Credits {
    pub closed spec fn id(self) -> Loc {
        self.r.loc()
    }

    pub closed spec fn view(self) -> nat {
        self.r.value().n
    }

    pub proof fn new() -> (tracked out: Self)
        ensures
            out@ == usize::MAX,
    {
        Self { r: Resource::alloc(Count { n: usize::MAX as nat }) }
    }

    pub proof fn split(tracked &mut self, n: nat) -> (tracked out: Self)
        requires
            n <= old(self)@,
        ensures
            final(self).id() == old(self).id(),
            out.id() == final(self).id(),
            out@ == n,
            final(self)@ == old(self)@ - n,
    {
        let tracked r = self.r.extract();
        let tracked (left, right) = r.split(Count { n: (r.value().n - n) as nat }, Count { n });
        self.r = left;
        Self { r: right }
    }

    pub proof fn combine(tracked &mut self, tracked other: Self)
        requires
            old(self).id() == other.id(),
        ensures
            final(self).id() == old(self).id(),
            final(self)@ == old(self)@ + other@,
    {
        let tracked r = self.r.extract();
        self.r = r.join(other.r);
    }

    pub proof fn bounded(tracked &mut self, tracked other: &Self)
        requires
            old(self).id() == other.id(),
        ensures
            *final(self) == *old(self),
            final(self)@ + other@ <= usize::MAX,
    {
        self.r.validate_2(&other.r);
    }
}

} // verus!

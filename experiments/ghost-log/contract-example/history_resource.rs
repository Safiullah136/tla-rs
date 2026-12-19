//! Copyable evidence that a history belongs to the same append-only log.
//! The authoritative set is exactly the prefixes of H, entirely derived from H.
use vstd::prelude::*;
use vstd::modes::tracked_swap;
use vstd::resource::Loc;
use vstd::resource::iset::{GhostISetAuth, GhostPersistentISubset, GhostPersistentISingleton};
use crate::concurrent_framework::{extends, extends_transitive};

verus! {

pub open spec fn prefixes<E>(h: Seq<E>) -> ISet<Seq<E>> {
    ISet::new(|p: Seq<E>| extends(p, h))
}

#[verifier::reject_recursive_types(E)]
pub tracked struct HistoryAuth<E> {
    ghost h: Seq<E>,
    auth: GhostISetAuth<Seq<E>>,
    known: GhostPersistentISubset<Seq<E>>,
}

#[verifier::reject_recursive_types(E)]
pub tracked struct Prefix<E> {
    token: GhostPersistentISingleton<Seq<E>>,
}

impl<E> HistoryAuth<E> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        self.auth@ == prefixes(self.h) && self.known@ == self.auth@ && self.known.id()
            == self.auth.id()
    }

    pub closed spec fn view(self) -> Seq<E> {
        self.h
    }

    pub closed spec fn id(self) -> Loc {
        self.auth.id()
    }

    pub proof fn new(h: Seq<E>) -> (tracked out: Self)
        ensures
            out@ == h,
    {
        let tracked (auth, all) = GhostISetAuth::new(prefixes(h));
        Self { h, auth, known: all.persist() }
    }

    pub proof fn snapshot(tracked &self) -> (tracked out: Prefix<E>)
        ensures
            out.id() == self.id(),
            out@ == self@,
    {
        use_type_invariant(self);
        assert(self.h.take(self.h.len() as int) =~= self.h);
        let tracked mut known = self.known.duplicate();
        Prefix { token: known.split_singleton(self.h) }
    }

    pub proof fn advance(tracked &mut self, h: Seq<E>)
        requires
            extends(old(self)@, h),
        ensures
            final(self).id() == old(self).id(),
            final(self)@ == h,
    {
        use_type_invariant(&*self);
        let ghost old_h = self.h;
        let tracked mut tmp = Self::new(Seq::empty());
        tracked_swap(self, &mut tmp);
        let tracked Self { h: _, mut auth, mut known } = tmp;
        let next = prefixes(h);
        let added = next.difference(auth@);
        assert forall|p: Seq<E>| #[trigger] prefixes(old_h).contains(p) implies next.contains(
            p,
        ) by {
            extends_transitive(p, old_h, h);
        }
        assert(auth@.disjoint(added));
        assert(auth@.union(added) =~= next);
        let tracked sub = auth.insert_set(added);
        known.combine(sub.persist());
        *self = Self { h, auth, known };
    }

    pub proof fn resume(tracked &self, tracked p: &Prefix<E>)
        requires
            p.id() == self.id(),
        ensures
            extends(p@, self@),
    {
        use_type_invariant(self);
        p.token.agree(&self.auth);
    }

    /// Reconcile an arbitrary finite collection of receipts with one authority.
    pub proof fn resume_all(tracked &self, tracked past: &Map<int, Prefix<E>>)
        requires forall|i: int| past.contains_key(i) ==>
            #[trigger] past[i].id() == self.id(),
        ensures forall|i: int| past.contains_key(i) ==>
            #[trigger] extends(past[i]@, self@),
    {
        self.resume_keys(past, past.dom());
    }

    proof fn resume_keys(tracked &self, tracked past: &Map<int, Prefix<E>>, keys: Set<int>)
        requires keys.subset_of(past.dom()),
            forall|i: int| past.contains_key(i) ==> #[trigger] past[i].id() == self.id(),
        ensures forall|i: int| keys.contains(i) ==> #[trigger] extends(past[i]@, self@),
        decreases keys.len(),
    {
        if keys.len() > 0 {
            let i = keys.choose();
            self.resume(past.tracked_borrow(i));
            self.resume_keys(past, keys.remove(i));
        }
    }
}

impl<E> Prefix<E> {
    pub closed spec fn id(self) -> Loc {
        self.token.id()
    }

    pub closed spec fn view(self) -> Seq<E> {
        self.token@
    }

    pub proof fn duplicate(tracked &self) -> (tracked out: Self)
        ensures
            out.id() == self.id(),
            out@ == self@,
    {
        Self { token: self.token.duplicate() }
    }
}

} // verus!

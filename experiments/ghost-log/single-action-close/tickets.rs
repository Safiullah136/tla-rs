//! Protocol-independent bookkeeping for ownership of raw effect occurrences.
//! The caller routes an operation to a ticket; the ledger records positions,
//! without searching message contents or changing the raw log order.
use vstd::prelude::*;
use crate::*;
use crate::soundness::{lemma_pending_range, lemma_push_unique, lemma_remove_members};

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

pub type Ticket = nat;

pub struct Book {
    pub next: nat,
    pub groups: Map<Ticket, Seq<int>>,
    pub closed: Set<Ticket>,
}

pub open spec fn empty() -> Book {
    Book { next: 0, groups: Map::empty(), closed: Set::empty() }
}

impl Book {
    pub open spec fn open(self, t: Ticket) -> bool {
        t < self.next && !self.closed.contains(t)
    }

    pub open spec fn ids(self, t: Ticket) -> Seq<int> { self.groups[t] }

    /// The newly issued ticket is the old value of `next`.
    pub open spec fn begin(self) -> Book {
        Book { next: self.next + 1,
            groups: self.groups.insert(self.next, Seq::empty()),
            closed: self.closed }
    }

    pub open spec fn record(self, t: Ticket, index: int) -> Book {
        Book { groups: self.groups.insert(t, self.ids(t).push(index)), ..self }
    }

    pub open spec fn retire(self, t: Ticket) -> Book {
        Book { closed: self.closed.insert(t), ..self }
    }

    /// Every effect has exactly one ticket owner. Only open owners have pending
    /// occurrences; closing a ticket consumes its entire group.
    pub open spec fn wf(self, h: Seq<Record>) -> bool {
        &&& forall|t: Ticket| #[trigger] self.groups.dom().contains(t) <==> t < self.next
        &&& self.closed.subset_of(self.groups.dom())
        &&& forall|t: Ticket| t < self.next ==> #[trigger] self.ids(t).no_duplicates()
        &&& forall|t: Ticket, i: int| t < self.next && #[trigger] self.ids(t).contains(i) ==> {
            &&& 0 <= i < h.len()
            &&& h[i] is Effect
            &&& pending(h).contains(i) <==> self.open(t)
        }
        &&& forall|t: Ticket, u: Ticket, i: int| t < self.next && u < self.next
            && #[trigger] self.ids(t).contains(i) && #[trigger] self.ids(u).contains(i) ==> t == u
        &&& forall|i: int| 0 <= i < h.len() && (#[trigger] h[i]) is Effect
            ==> exists|t: Ticket| t < self.next && self.ids(t).contains(i)
    }
}

pub proof fn lemma_empty()
    ensures empty().wf(Seq::empty()),
{
}

pub proof fn lemma_begin(h: Seq<Record>, b: Book)
    requires b.wf(h),
    ensures b.begin().wf(h), b.begin().open(b.next),
        b.begin().ids(b.next) == Seq::<int>::empty(),
        b.begin().next == b.next + 1,
        b.begin().closed == b.closed,
        forall|t: Ticket| t < b.next ==> b.begin().ids(t) == b.ids(t)
            && b.begin().open(t) == b.open(t),
{
    let next = b.begin();
    assert(!b.groups.dom().contains(b.next));
    assert(!b.closed.contains(b.next));
    assert(forall|t: Ticket| #[trigger] next.groups.dom().contains(t) <==> t < next.next);
    assert(next.closed.subset_of(next.groups.dom()));
    assert forall|t: Ticket| t < next.next implies #[trigger] next.ids(t).no_duplicates() by {
        if t == b.next { assert(next.ids(t) == Seq::<int>::empty()); }
        else { assert(next.ids(t) == b.ids(t)); }
    }
    assert forall|t: Ticket, i: int| t < next.next && #[trigger] next.ids(t).contains(i)
        implies 0 <= i < h.len() && h[i] is Effect
            && (pending(h).contains(i) <==> next.open(t)) by {
        assert(t < b.next);
        assert(next.ids(t) == b.ids(t));
        assert(b.ids(t).contains(i));
    }
    assert forall|t: Ticket, u: Ticket, i: int| t < next.next && u < next.next
        && #[trigger] next.ids(t).contains(i) && #[trigger] next.ids(u).contains(i)
        implies t == u by {
        assert(t < b.next && u < b.next);
        assert(b.ids(t).contains(i));
        assert(b.ids(u).contains(i));
    }
    assert forall|i: int| 0 <= i < h.len() && (#[trigger] h[i]) is Effect
        implies exists|t: Ticket| t < next.next && next.ids(t).contains(i) by {
        let t = choose|t: Ticket| t < b.next && b.ids(t).contains(i);
        assert(next.ids(t) == b.ids(t));
    }
}

pub proof fn lemma_record(h: Seq<Record>, b: Book, t: Ticket, e: Event)
    requires b.wf(h), b.open(t),
    ensures b.record(t, h.len() as int).wf(h.push(Record::Effect(e))),
        b.record(t, h.len() as int).open(t),
        b.record(t, h.len() as int).ids(t) == b.ids(t).push(h.len() as int),
        b.record(t, h.len() as int).next == b.next,
        b.record(t, h.len() as int).closed == b.closed,
        forall|u: Ticket| u < b.next && u != t ==>
            b.record(t, h.len() as int).ids(u) == b.ids(u),
{
    let next = b.record(t, h.len() as int);
    let h1 = h.push(Record::Effect(e));
    reveal_with_fuel(pending, 2);
    assert(h1.drop_last() =~= h);
    assert(pending(h1) == pending(h).push(h.len() as int));
    lemma_pending_range(h);
    assert(!b.ids(t).contains(h.len() as int));
    lemma_push_unique(b.ids(t), h.len() as int);
    assert(next.groups.dom() =~= b.groups.dom());
    assert(forall|u: Ticket| #[trigger] next.groups.dom().contains(u) <==> u < next.next);
    assert(next.closed.subset_of(next.groups.dom()));
    assert forall|u: Ticket| u < next.next implies #[trigger] next.ids(u).no_duplicates() by {
        if u == t { assert(next.ids(u) == b.ids(t).push(h.len() as int)); }
        else { assert(next.ids(u) == b.ids(u)); }
    }
    assert forall|u: Ticket, i: int| u < next.next && #[trigger] next.ids(u).contains(i)
        implies 0 <= i < h1.len() && h1[i] is Effect
            && (pending(h1).contains(i) <==> next.open(u)) by {
        if i == h.len() {
            if u != t { assert(b.ids(u).contains(i)); assert(false); }
            assert(h1[i] is Effect);
        } else {
            assert(b.ids(u).contains(i));
            assert(0 <= i < h.len());
            assert(h1[i] == h[i]);
        }
    }
    assert forall|u: Ticket, v: Ticket, i: int| u < next.next && v < next.next
        && #[trigger] next.ids(u).contains(i) && #[trigger] next.ids(v).contains(i)
        implies u == v by {
        if i == h.len() {
            if u != t { assert(b.ids(u).contains(i)); assert(false); }
            if v != t { assert(b.ids(v).contains(i)); assert(false); }
        } else {
            assert(b.ids(u).contains(i));
            assert(b.ids(v).contains(i));
        }
    }
    assert forall|i: int| 0 <= i < h1.len() && (#[trigger] h1[i]) is Effect
        implies exists|u: Ticket| u < next.next && next.ids(u).contains(i) by {
        if i == h.len() {
            assert(next.ids(t).contains(i));
        } else {
            assert(h1[i] == h[i]);
            let u = choose|u: Ticket| u < b.next && b.ids(u).contains(i);
            assert(next.ids(u).contains(i));
        }
    }
}

pub proof fn lemma_retire(h: Seq<Record>, b: Book, t: Ticket, a: Action)
    requires b.wf(h), b.open(t), close_ok(h, a, b.ids(t)),
    ensures b.retire(t).wf(h.push(Record::Close { action: a, selected: b.ids(t) })),
        !b.retire(t).open(t), b.retire(t).closed.contains(t),
        b.retire(t).groups == b.groups, b.retire(t).next == b.next,
        forall|u: Ticket| u != t ==> b.retire(t).open(u) == b.open(u),
{
    let next = b.retire(t);
    let ids = b.ids(t);
    let h1 = h.push(Record::Close { action: a, selected: ids });
    reveal_with_fuel(pending, 2);
    assert(h1.drop_last() =~= h);
    assert(pending(h1) == remove(pending(h), ids));
    lemma_remove_members(pending(h), ids);
    assert(next.groups == b.groups);
    assert(forall|u: Ticket| #[trigger] next.groups.dom().contains(u) <==> u < next.next);
    assert(next.closed.subset_of(next.groups.dom()));
    assert forall|u: Ticket| u < next.next implies #[trigger] next.ids(u).no_duplicates() by {
        assert(next.ids(u) == b.ids(u));
        assert(b.ids(u).no_duplicates());
    }
    assert forall|u: Ticket, v: Ticket, i: int| u < next.next && v < next.next
        && #[trigger] next.ids(u).contains(i) && #[trigger] next.ids(v).contains(i)
        implies u == v by {
        assert(b.ids(u).contains(i));
        assert(b.ids(v).contains(i));
    }
    assert forall|u: Ticket, i: int| u < next.next && #[trigger] next.ids(u).contains(i)
        implies 0 <= i < h1.len() && h1[i] is Effect
            && (pending(h1).contains(i) <==> next.open(u)) by {
        assert(next.ids(u) == b.ids(u));
        assert(b.ids(u).contains(i));
        assert(0 <= i < h.len());
        assert(h1[i] == h[i]);
        if u == t {
            assert(ids.contains(i));
            assert(!pending(h1).contains(i));
        } else {
            if ids.contains(i) {
                assert(b.ids(t).contains(i));
                assert(u == t);
            }
            assert(pending(h1).contains(i) == pending(h).contains(i));
        }
    }
    assert forall|i: int| 0 <= i < h1.len() && (#[trigger] h1[i]) is Effect
        implies exists|u: Ticket| u < next.next && next.ids(u).contains(i) by {
        assert(i < h.len());
        assert(h1[i] == h[i]);
        let u = choose|u: Ticket| u < b.next && b.ids(u).contains(i);
        assert(next.ids(u).contains(i));
    }
}

pub proof fn lemma_selection(h: Seq<Record>, b: Book, t: Ticket)
    requires b.wf(h), b.open(t), b.ids(t).len() > 0,
    ensures valid_selection(h, b.ids(t)),
{
    assert forall|i: int| 0 <= i < b.ids(t).len()
        implies pending(h).contains(#[trigger] b.ids(t)[i]) by {
        assert(b.ids(t).contains(b.ids(t)[i]));
    }
}

/// Append a real effect and register its occurrence with the supplied ticket.
/// The caller supplies an owner; the API allocates the raw log position.
pub proof fn append(h: Seq<Record>, b: Book, t: Ticket, e: Event)
    -> (out: (Seq<Record>, Book))
    requires b.wf(h), b.open(t), log_refines(h),
    ensures
        out.0 == h.push(Record::Effect(e)),
        out.1 == b.record(t, h.len() as int),
        out.1.wf(out.0), log_refines(out.0),
        replay(out.0) == match e { Event::Set(xs) => xs, _ => replay(h) },
        sends(out.0) == match e { Event::Send(m) => sends(h).push(m), _ => sends(h) },
        pending(out.0) == pending(h).push(h.len() as int),
        certified(out.0) == certified(h),
{
    lemma_record(h, b, t, e);
    crate::append_effect(h, e);
    (h.push(Record::Effect(e)), b.record(t, h.len() as int))
}

/// Certify exactly the supplied ticket's occurrences and retire its ownership.
/// The implementation-specific proof establishes `close_ok`; the API retrieves
/// the selected positions from the ledger rather than searching event contents.
pub proof fn close(h: Seq<Record>, b: Book, t: Ticket, a: Action)
    -> (out: (Seq<Record>, Book))
    requires b.wf(h), b.open(t), log_refines(h), close_ok(h, a, b.ids(t)),
    ensures
        out.0 == h.push(Record::Close { action: a, selected: b.ids(t) }),
        out.1 == b.retire(t),
        out.1.wf(out.0), log_refines(out.0),
        !out.1.open(t),
        replay(out.0) == replay(h), sends(out.0) == sends(h),
{
    lemma_retire(h, b, t, a);
    crate::close_proof(h, a, b.ids(t));
    (h.push(Record::Close { action: a, selected: b.ids(t) }), b.retire(t))
}

/// Every raw effect occurrence has one owner, and ownership does not hide
/// whether the occurrence still needs certification.
pub proof fn lemma_owner(h: Seq<Record>, b: Book, i: int) -> (owner: Ticket)
    requires b.wf(h), 0 <= i < h.len(), h[i] is Effect,
    ensures owner < b.next, b.ids(owner).contains(i),
        pending(h).contains(i) <==> b.open(owner),
        forall|t: Ticket| t < b.next && #[trigger] b.ids(t).contains(i) ==> t == owner,
{
    let owner = choose|t: Ticket| t < b.next && b.ids(t).contains(i);
    owner
}

/// No raw effect can be left unaccounted for after every ticket is retired.
pub proof fn lemma_fully_retired(h: Seq<Record>, b: Book)
    requires b.wf(h), forall|t: Ticket| t < b.next ==> #[trigger] b.closed.contains(t),
    ensures pending(h).len() == 0,
{
    lemma_pending_range(h);
    if pending(h).len() > 0 {
        let i = pending(h)[0];
        assert(pending(h).contains(i));
        let owner = lemma_owner(h, b, i);
        assert(b.open(owner));
        assert(b.closed.contains(owner));
        assert(false);
    }
}

/// Combines ledger coverage with the closing core's specification theorem.
pub proof fn lemma_retired_refines(h: Seq<Record>, b: Book)
    requires log_refines(h), b.wf(h),
        forall|t: Ticket| t < b.next ==> #[trigger] b.closed.contains(t),
    ensures raw_state(h) == crate::soundness::run_actions(init(), crate::soundness::action_path(h)),
        crate::soundness::legal_actions(init(), crate::soundness::action_path(h)),
{
    lemma_fully_retired(h, b);
    crate::soundness::lemma_complete_refines(h);
}

} // verus!

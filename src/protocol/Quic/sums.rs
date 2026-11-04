//! [Q0] Sums over sequences, for the connection-level flow-control totals of the stream spec (RFC 9000 §4.1: "the
//! sum of the largest received offsets on all streams"). Generic over the summed quantity.
use vstd::prelude::*;

verus! {

pub open spec fn sum_of<A>(s: Seq<A>, f: spec_fn(A) -> nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum_of(s.drop_last(), f) + f(s.last()) }
}

pub proof fn lemma_sum_push<A>(s: Seq<A>, f: spec_fn(A) -> nat, v: A)
    ensures sum_of(s.push(v), f) == sum_of(s, f) + f(v),
{
    assert(s.push(v).drop_last() =~= s);
}

/// Replacing one element changes the sum by the difference.
pub proof fn lemma_sum_update<A>(s: Seq<A>, f: spec_fn(A) -> nat, i: int, v: A)
    requires 0 <= i < s.len(),
    ensures sum_of(s.update(i, v), f) + f(s[i]) == sum_of(s, f) + f(v),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, v).drop_last() =~= s.drop_last());
    } else {
        lemma_sum_update(s.drop_last(), f, i, v);
        assert(s.update(i, v).drop_last() =~= s.drop_last().update(i, v));
    }
}

/// Appending elements whose quantity is zero leaves the sum unchanged.
pub proof fn lemma_sum_append_zero<A>(s: Seq<A>, f: spec_fn(A) -> nat, t: Seq<A>)
    requires forall|j: int| 0 <= j < t.len() ==> f(#[trigger] t[j]) == 0,
    ensures sum_of(s + t, f) == sum_of(s, f),
    decreases t.len(),
{
    if t.len() > 0 {
        assert((s + t).drop_last() =~= s + t.drop_last());
        lemma_sum_append_zero(s, f, t.drop_last());
    } else {
        assert(s + t =~= s);
    }
}

/// A pointwise bound gives the bound on the sums.
pub proof fn lemma_sum_le<A>(s: Seq<A>, f: spec_fn(A) -> nat, g: spec_fn(A) -> nat)
    requires forall|j: int| 0 <= j < s.len() ==> f(#[trigger] s[j]) <= g(s[j]),
    ensures sum_of(s, f) <= sum_of(s, g),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sum_le(s.drop_last(), f, g);
    }
}

/// One element is at most the sum.
pub proof fn lemma_sum_ge_elem<A>(s: Seq<A>, f: spec_fn(A) -> nat, i: int)
    requires 0 <= i < s.len(),
    ensures f(s[i]) <= sum_of(s, f),
    decreases s.len(),
{
    if i < s.len() - 1 {
        lemma_sum_ge_elem(s.drop_last(), f, i);
    }
}

} // verus!

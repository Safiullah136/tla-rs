//! [O4] The index space and the ballot encoding (coupling.md §2.2).
//!
//! The spec numbers servers 0..N-1; openraft names nodes by `u64` ids from a static universe `U` (K1).
//! `rank(U, n)` is the number of ids of `U` below `n` (raft-rs `rankidx.rs`, copied: the openraft line
//! has its own copy of the method layer). A leader id `(T, N)` is the spec term `enc(T, N) = T·|U| +
//! rank(N)`, an order embedding of the adv leader-id order (lexicographic) for `T > 0`; the term-0
//! ballots, which no election produces (a campaign is at `T + 1`), all read as the initial term 0.

use vstd::prelude::*;
use crate::ports::openraft::type_config::alias::LeaderIdOf;

verus! {

/// The server index of `id`: how many ids of the universe lie below it.
pub open spec fn rank(u: Set<u64>, id: u64) -> int {
    u.filter(|x: u64| x < id).len() as int
}

/// The id at a server index (the inverse of `rank` on the universe).
pub open spec fn unrank(u: Set<u64>, i: int) -> u64 {
    choose|x: u64| #[trigger] u.contains(x) && rank(u, x) == i
}

/// A set of ids as a set of server indices.
pub open spec fn idx_view(u: Set<u64>, s: Set<u64>) -> Set<int> {
    s.map(|x: u64| rank(u, x))
}

/// The spec term of a ballot.
pub open spec fn enc(u: Set<u64>, term: u64, node: u64) -> int {
    if term == 0 { 0 } else { term as int * u.len() as int + rank(u, node) }
}

/// The spec term of a leader id.
pub open spec fn enc_lid(u: Set<u64>, lid: LeaderIdOf) -> int {
    enc(u, lid.term, lid.node_id)
}

/// A member's rank is a server index.
pub proof fn lemma_rank_bounds(u: Set<u64>, id: u64)
    requires u.finite(), u.contains(id),
    ensures 0 <= rank(u, id) < u.len(),
{
    let below = u.filter(|x: u64| x < id);
    assert(below.subset_of(u.remove(id)));
    vstd::set_lib::lemma_len_subset(below, u.remove(id));
    vstd::set::lemma_set_remove_len(u, id);
}

/// Ranks are strictly monotone on the universe.
pub proof fn lemma_rank_lt(u: Set<u64>, a: u64, b: u64)
    requires u.finite(), u.contains(a), a < b,
    ensures rank(u, a) < rank(u, b),
{
    let ba = u.filter(|x: u64| x < a);
    let bb = u.filter(|x: u64| x < b);
    assert(ba.insert(a).subset_of(bb));
    assert(!ba.contains(a));
    vstd::set::lemma_set_insert_len(ba, a);
    vstd::set_lib::lemma_len_subset(ba.insert(a), bb);
}

/// Ranks are monotone (on all ids).
pub proof fn lemma_rank_le(u: Set<u64>, a: u64, b: u64)
    requires u.finite(), a <= b,
    ensures rank(u, a) <= rank(u, b),
{
    let ba = u.filter(|x: u64| x < a);
    let bb = u.filter(|x: u64| x < b);
    assert(ba.subset_of(bb));
    vstd::set_lib::lemma_len_subset(ba, bb);
}

pub proof fn lemma_unrank_rank(u: Set<u64>, id: u64)
    requires u.finite(), u.contains(id),
    ensures unrank(u, rank(u, id)) == id,
{
    let x = unrank(u, rank(u, id));
    assert(u.contains(x) && rank(u, x) == rank(u, id));
    if x < id { lemma_rank_lt(u, x, id); }
    if id < x { lemma_rank_lt(u, id, x); }
}

/// The universe's ranks are exactly the server indices 0..N-1.
pub proof fn lemma_idx_view_range(u: Set<u64>)
    requires u.finite(),
    ensures idx_view(u, u) == Set::<int>::range(0, u.len() as int),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let n = u.len() as int;
    let f = |x: u64| rank(u, x);
    let img = idx_view(u, u);
    let rg = Set::<int>::range(0, n);
    assert(img.subset_of(rg)) by {
        assert forall|y: int| img.contains(y) implies rg.contains(y) by {
            let x = choose|x: u64| #[trigger] u.contains(x) && y == rank(u, x);
            lemma_rank_bounds(u, x);
        }
    }
    assert(u.injective_on(f)) by {
        assert forall|a: u64, b: u64| u.contains(a) && u.contains(b) && f(a) == f(b) implies a == b by {
            if a < b { lemma_rank_lt(u, a, b); }
            if b < a { lemma_rank_lt(u, b, a); }
        }
    }
    vstd::set_lib::lemma_map_size(u, img, f);
    vstd::set_lib::lemma_int_range(0, n);
    assert(img =~= rg) by {
        if exists|y: int| rg.contains(y) && !img.contains(y) {
            let y = choose|y: int| rg.contains(y) && !img.contains(y);
            vstd::set::lemma_set_insert_len(img, y);
            vstd::set_lib::lemma_len_subset(img.insert(y), rg);
        }
    }
}

/// `enc` embeds the lexicographic ballot order: strictly above term 0, weakly everywhere, and an
/// encoded comparison is a ballot comparison.
pub proof fn lemma_enc_order(u: Set<u64>, ta: u64, na: u64, tb: u64, nb: u64)
    requires u.finite(), u.contains(na), u.contains(nb),
    ensures
        tb > 0 && (ta < tb || (ta == tb && na < nb)) ==> enc(u, ta, na) < enc(u, tb, nb),
        (ta < tb || (ta == tb && na <= nb)) ==> enc(u, ta, na) <= enc(u, tb, nb),
        enc(u, ta, na) < enc(u, tb, nb) ==> (ta < tb || (ta == tb && na < nb)),
        ta > 0 && tb > 0 && enc(u, ta, na) == enc(u, tb, nb) ==> ta == tb && na == nb,
        0 <= enc(u, ta, na),
        ta > 0 ==> enc(u, ta, na) >= u.len(),
{
    lemma_rank_bounds(u, na);
    lemma_rank_bounds(u, nb);
    if na < nb { lemma_rank_lt(u, na, nb); }
    if nb < na { lemma_rank_lt(u, nb, na); }
    let n = u.len() as int;
    let (ra, rb) = (rank(u, na), rank(u, nb));
    assert(ta > 0 ==> ta as int * n >= n) by (nonlinear_arith) requires n >= 0;
    assert(ta < tb ==> ta as int * n + n <= tb as int * n) by (nonlinear_arith) requires n >= 0;
    assert(tb < ta ==> tb as int * n + n <= ta as int * n) by (nonlinear_arith) requires n >= 0;
}


/// The ranks of a subset of the universe keep its cardinality (ranks are injective on the universe).
pub proof fn lemma_idx_view_len(u: Set<u64>, s: Set<u64>)
    requires u.finite(), s.subset_of(u),
    ensures idx_view(u, s).len() == s.len(),
{
    let f = |x: u64| rank(u, x);
    assert(s.injective_on(f)) by {
        assert forall|a: u64, b: u64| s.contains(a) && s.contains(b) && f(a) == f(b) implies a == b by {
            if a < b { lemma_rank_lt(u, a, b); }
            if b < a { lemma_rank_lt(u, b, a); }
        }
    }
    vstd::set_lib::lemma_map_size(s, idx_view(u, s), f);
}

} // verus!

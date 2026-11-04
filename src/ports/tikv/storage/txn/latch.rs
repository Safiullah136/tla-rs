//! Port of TiKV `src/storage/txn/latch.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2016 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
use std::{
    collections::{VecDeque, hash_map::DefaultHasher},
    hash::{Hash, Hasher},
};

use crate::ports::tikv::shims::crossbeam::utils::CachePadded;
use crate::ports::tikv::shims::parking_lot::{Mutex, MutexGuard};

use vstd::prelude::*;
use crate::ports::tikv::txn_types::Key;
use crate::ports::tikv::surface::codec::key_hash;
use vstd::resource::imap::GhostISubmap;
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::resource::Loc;
use crate::ports::tikv::surface::views::HashSlice;

verus! { // [port, T-slice] the latch queue, with its specification: the waiting (hash, cid) pairs, the holes dropped

const WAITING_LIST_SHRINK_SIZE: usize = 8;
const WAITING_LIST_MAX_CAPACITY: usize = 16;

/// The queue's meaning: its entries in order, the holes (`None`) dropped.
pub open spec fn compact(q: Seq<Option<(u64, u64)>>) -> Seq<(u64, u64)>
    decreases q.len(),
{
    if q.len() == 0 { Seq::empty() }
    else {
        match q[0] {
            Some(e) => seq![e] + compact(q.drop_first()),
            None => compact(q.drop_first()),
        }
    }
}

/// The command at the front of hash `h`'s queue: the first entry with that hash, if any (the latch's owner).
pub open spec fn first_by_hash(es: Seq<(u64, u64)>, h: u64) -> Option<u64>
    decreases es.len(),
{
    if es.len() == 0 { None }
    else if es[0].0 == h { Some(es[0].1) }
    else { first_by_hash(es.drop_first(), h) }
}

/// `es` with its first entry of hash `h` removed (itself when there is none).
pub open spec fn remove_first(es: Seq<(u64, u64)>, h: u64) -> Seq<(u64, u64)>
    decreases es.len(),
{
    if es.len() == 0 { es }
    else if es[0].0 == h { es.drop_first() }
    else { seq![es[0]] + remove_first(es.drop_first(), h) }
}

pub proof fn lemma_compact_push(q: Seq<Option<(u64, u64)>>, x: Option<(u64, u64)>)
    ensures compact(q.push(x)) == (match x { Some(e) => compact(q).push(e), None => compact(q) }),
    decreases q.len(),
{
    if q.len() == 0 {
        let q1 = q.push(x);
        assert(q1.len() == 1 && q1[0] == x);
        assert(q1.drop_first() =~= Seq::<Option<(u64, u64)>>::empty());
        assert(compact(Seq::<Option<(u64, u64)>>::empty()) =~= Seq::<(u64, u64)>::empty());
        assert(compact(q) =~= Seq::<(u64, u64)>::empty());
        match x {
            Some(e) => {
                assert(compact(q1) == seq![e] + compact(q1.drop_first()));
                assert(seq![e] + Seq::<(u64, u64)>::empty() =~= seq![e]);
                assert(compact(q).push(e) =~= seq![e]);
            },
            None => {
                assert(compact(q1) == compact(q1.drop_first()));
            },
        }
    } else {
        assert(q.push(x).drop_first() =~= q.drop_first().push(x));
        lemma_compact_push(q.drop_first(), x);
        match (q[0], x) {
            (Some(e0), Some(e)) => { assert(seq![e0] + compact(q.drop_first()).push(e) =~= (seq![e0] + compact(q.drop_first())).push(e)); },
            _ => {},
        }
    }
}

pub proof fn lemma_compact_push_front(q: Seq<Option<(u64, u64)>>, e: (u64, u64))
    ensures compact(seq![Some(e)] + q) == seq![e] + compact(q),
{
    assert((seq![Some(e)] + q).drop_first() =~= q);
}

/// A hole at the front means nothing.
pub proof fn lemma_compact_hole_front(q: Seq<Option<(u64, u64)>>)
    requires q.len() > 0, q[0] is None,
    ensures compact(q) == compact(q.drop_first()),
{
}

/// Filling the first `Some` of hash `h` with a hole removes the first entry of hash `h`.
pub proof fn lemma_compact_hole_at(q: Seq<Option<(u64, u64)>>, i: int, h: u64)
    requires
        0 <= i < q.len(), q[i] is Some, q[i].unwrap().0 == h,
        forall|j: int| 0 <= j < i && #[trigger] q[j] is Some ==> q[j].unwrap().0 != h,
    ensures
        compact(q.update(i, None)) == remove_first(compact(q), h),
        first_by_hash(compact(q), h) == Some(q[i].unwrap().1),
    decreases i,
{
    if i == 0 {
        assert(q.update(0, None).drop_first() =~= q.drop_first());
        assert(compact(q).drop_first() =~= compact(q.drop_first()));
    } else {
        assert(q.update(i, None).drop_first() =~= q.drop_first().update(i - 1, None));
        assert forall|j: int| 0 <= j < i - 1 && #[trigger] q.drop_first()[j] is Some implies q.drop_first()[j].unwrap().0 != h by {
            assert(q.drop_first()[j] == q[j + 1]);
        }
        lemma_compact_hole_at(q.drop_first(), i - 1, h);
        match q[0] {
            Some(e0) => {
                assert(e0.0 != h);
                assert((seq![e0] + compact(q.drop_first())).drop_first() =~= compact(q.drop_first()));
            },
            None => {},
        }
    }
}

/// The first entry of hash `h` searched prefix by prefix.
pub proof fn lemma_first_append(a: Seq<(u64, u64)>, b: Seq<(u64, u64)>, h: u64)
    ensures first_by_hash(a + b, h) == (if first_by_hash(a, h) is Some { first_by_hash(a, h) } else { first_by_hash(b, h) }),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        lemma_first_append(a.drop_first(), b, h);
    }
}

/// No entry of hash `h` among the first `i` queue positions: the owner search has not found one.
pub open spec fn none_before(q: Seq<Option<(u64, u64)>>, i: int, h: u64) -> bool {
    forall|j: int| 0 <= j < i && #[trigger] q[j] is Some ==> q[j].unwrap().0 != h
}

pub proof fn lemma_none_before_first(q: Seq<Option<(u64, u64)>>, i: int, h: u64)
    requires 0 <= i <= q.len(), none_before(q, i, h),
    ensures first_by_hash(compact(q.take(i)), h) is None,
    decreases i,
{
    if i == 0 {
        assert(q.take(0) =~= Seq::<Option<(u64, u64)>>::empty());
    } else {
        lemma_none_before_first(q, i - 1, h);
        assert(q.take(i) =~= q.take(i - 1).push(q[i - 1]));
        lemma_compact_push(q.take(i - 1), q[i - 1]);
        match q[i - 1] {
            Some(e) => {
                assert(compact(q.take(i)) == compact(q.take(i - 1)).push(e));
                assert(compact(q.take(i - 1)).push(e) =~= compact(q.take(i - 1)) + seq![e]);
                lemma_first_append(compact(q.take(i - 1)), seq![e], h);
                assert(e.0 != h);
                assert(seq![e].drop_first() =~= Seq::<(u64, u64)>::empty());
                assert(first_by_hash(Seq::<(u64, u64)>::empty(), h) is None);
                assert(first_by_hash(seq![e], h) is None);
            },
            None => {},
        }
    }
}

pub proof fn lemma_none_before_found(q: Seq<Option<(u64, u64)>>, i: int, h: u64)
    requires 0 <= i < q.len(), none_before(q, i, h), q[i] is Some, q[i].unwrap().0 == h,
    ensures first_by_hash(compact(q), h) == Some(q[i].unwrap().1),
{
    lemma_compact_hole_at(q, i, h);
}

pub proof fn lemma_none_before_all(q: Seq<Option<(u64, u64)>>, h: u64)
    requires none_before(q, q.len() as int, h),
    ensures first_by_hash(compact(q), h) is None,
{
    lemma_none_before_first(q, q.len() as int, h);
    assert(q.take(q.len() as int) =~= q);
}

/// Latch which is used to serialize accesses to resources hashed to the same
/// slot.
///
/// Latches are indexed by slot IDs. The keys of a command are hashed into
/// unsigned numbers, then the command is added to the waiting queues of the
/// latches.
///
/// If command A is ahead of command B in one latch, it must be ahead of command
/// B in all the overlapping latches. This is an invariant ensured by the
/// `gen_lock`, `acquire` and `release`.
/// [T2] The ownership tokens of a set of hashes (roadmap §3.5): a submap of the store's token map, one entry per
/// hash, its value the hash's slice of the applied view as the store last recorded it (`views::slice_of`). The
/// resource makes them exclusive: two submaps of one map are disjoint.
pub type Toks = GhostISubmap<u64, HashSlice>;

// [T2] the infinite-set and infinite-map lemmas (`ISet::new` membership, extensionality, `IMap::empty`) are not in
// the verifier's default group
broadcast use vstd::iset::group_iset_lemmas, vstd::imap::group_imap_lemmas, vstd::imap_lib::group_imap_union, vstd::imap_lib::group_imap_properties;

/// The set of a sequence of hashes.
pub open spec fn hash_set(hs: Seq<u64>) -> ISet<u64> { ISet::new(|h: u64| hs.contains(h)) }

/// [T2] The domain of a union of token maps (`combine`): the union of the domains.
pub proof fn lemma_toks_union_dom(a: IMap<u64, HashSlice>, b: IMap<u64, HashSlice>, u: IMap<u64, HashSlice>)
    requires u == a.union_prefer_right(b),
    ensures
        forall|h: u64| #[trigger] u.dom().contains(h) == (a.dom().contains(h) || b.dom().contains(h)),
        forall|h: u64| a.dom().contains(h) && !b.dom().contains(h) ==> #[trigger] u[h] == a[h],
{
}

// [port, T2, T9-syntax] `#[derive(Clone)]` dropped (the tokens are not clonable; the original clones no slot);
// `Default` (the placeholder of `take_slot`) is written out below, outside the verifier's view
pub struct Latch {
    // store hash value of the key and command ID which requires this key.
    pub waiting: VecDeque<Option<(u64, u64)>>,
    /// [T2] the tokens of this slot's hashes that no command holds: a hash's token leaves the slot when a command
    /// comes to own the hash (`acquire`) and returns when it releases it (`release`)
    pub toks: Tracked<Toks>,
    /// [T2] the hashes of this slot whose front command holds the token
    pub collected: Ghost<Set<u64>>,
}

/// [port, T-slice, T9-call] `it.take()` on the `iter_mut` element at position `i`: the entry taken, a hole left.
#[verifier::external_body]
fn take_at(v: &mut VecDeque<Option<(u64, u64)>>, i: usize) -> (r: Option<(u64, u64)>)
    requires i < old(v)@.len(),
    ensures r == old(v)@[i as int], v@ == old(v)@.update(i as int, None),
{
    v[i].take()
}

/// [port, T-slice, T9-call] `capacity()` / `shrink_to_fit()`: the allocation, not the contents (no specification in vstd).
#[verifier::external_body]
fn shrink_if_small(v: &mut VecDeque<Option<(u64, u64)>>)
    ensures v@ == old(v)@,
{
    if v.capacity() > WAITING_LIST_MAX_CAPACITY && v.len() < WAITING_LIST_SHRINK_SIZE {
        v.shrink_to_fit();
    }
}

impl Latch {
    /// The queue's meaning.
    pub open spec fn view(&self) -> Seq<(u64, u64)> { compact(self.waiting@) }

    /// Creates a latch with an empty waiting queue.
    /// [port, T2, T9-ghost] the slot's tokens come in as a ghost argument (minted by the store, deposited by
    /// `Latches::new`)
    pub fn new(Tracked(toks): Tracked<Toks>) -> (r: Latch)
        ensures r@ == Seq::<(u64, u64)>::empty(), r.toks@ == toks, r.collected@ == Set::<u64>::empty(),
    {
        Latch {
            waiting: VecDeque::new(),
            toks: Tracked(toks),
            collected: Ghost(Set::empty()),
        }
    }

    /// Find the first command ID in the queue whose hash value is equal to
    /// hash.
    pub fn get_first_req_by_hash(&self, hash: u64) -> (r: Option<u64>)
        ensures r == first_by_hash(self@, hash),
    {
        // [port, T-slice, T3] `for (h, cid) in self.waiting.iter().flatten()` as an index loop (the verifier's loops
        // carry invariants)
        let mut i: usize = 0;
        while i < self.waiting.len()
            invariant i <= self.waiting@.len(), none_before(self.waiting@, i as int, hash),
            decreases self.waiting@.len() - i,
        {
            if let Some((h, cid)) = self.waiting[i] {
                if h == hash {
                    proof { lemma_none_before_found(self.waiting@, i as int, hash); }
                    return Some(cid);
                }
            }
            i += 1;
        }
        proof { lemma_none_before_all(self.waiting@, hash); }
        None
    }

    /// Remove the first command ID in the queue whose hash value is equal to
    /// hash_key. If the element which would be removed does not appear at the
    /// front of the queue, it will leave a hole in the queue. So we must remove
    /// consecutive hole when remove the head of the queue to make the queue not
    /// too long.
    pub fn pop_front(&mut self, key_hash: u64) -> (r: Option<(u64, u64)>)
        ensures
            self.toks@ == old(self).toks@, self.collected@ == old(self).collected@, // [T2] the queue alone changes
            match r {
                Some(e) => e.0 == key_hash && first_by_hash(old(self)@, key_hash) == Some(e.1)
                    && self@ == remove_first(old(self)@, key_hash),
                None => first_by_hash(old(self)@, key_hash) is None && self@ == old(self)@,
            },
    {
        let ghost q0 = self.waiting@;
        if let Some(item) = self.waiting.pop_front() {
            // [port, T-slice, T3] `item.as_ref()` matched directly (the verifier's `Option::as_ref` leaves the pattern opaque)
            if let Some((k, _)) = item {
                if k == key_hash {
                    proof {
                        lemma_compact_hole_at(q0, 0, key_hash);
                        assert(q0.update(0, None).drop_first() =~= q0.drop_first());
                        assert(compact(q0.update(0, None)) == compact(q0.drop_first()));
                    }
                    self.maybe_shrink();
                    return item;
                }
                self.waiting.push_front(item);
                proof { assert(self.waiting@ =~= q0); }
            } else {
                proof { lemma_compact_hole_front(q0); }
            }
            let ghost q1 = self.waiting@;
            // [port, T-slice, T3] `for it in self.waiting.iter_mut()` as an index loop; `it.take()` through `take_at`
            let mut i: usize = 0;
            while i < self.waiting.len()
                invariant
                    self.waiting@ == q1, i <= q1.len(),
                    old(self).waiting@ == q0, // [the loop body sees its invariants only]
                    self.toks@ == old(self).toks@, self.collected@ == old(self).collected@, // [T2]
                    compact(q1) == compact(q0),
                    none_before(q1, i as int, key_hash),
                decreases q1.len() - i,
            {
                if let Some((v, _)) = self.waiting[i] {
                    if v == key_hash {
                        proof { lemma_compact_hole_at(q1, i as int, key_hash); }
                        let r = take_at(&mut self.waiting, i);
                        return r;
                    }
                }
                i += 1;
            }
            proof { lemma_none_before_all(q1, key_hash); }
        }
        None
    }

    pub fn wait_for_wake(&mut self, key_hash: u64, cid: u64)
        ensures self@ == old(self)@.push((key_hash, cid)), self.toks@ == old(self).toks@, self.collected@ == old(self).collected@,
    {
        self.waiting.push_back(Some((key_hash, cid)));
        proof { lemma_compact_push(old(self).waiting@, Some((key_hash, cid))); }
    }

    /// Pushes the cid to the front of the queue. Be careful when using it.
    pub(crate) fn push_preemptive(&mut self, key_hash: u64, cid: u64) // [T2-4a] reached by `clatch.rs`
        ensures self@ == seq![(key_hash, cid)] + old(self)@, self.toks@ == old(self).toks@, self.collected@ == old(self).collected@,
    {
        self.waiting.push_front(Some((key_hash, cid)));
        proof { lemma_compact_push_front(old(self).waiting@, (key_hash, cid)); }
    }

    /// For some hot keys, the waiting list maybe very long, so we should shrink
    /// the waiting VecDeque after pop.
    fn maybe_shrink(&mut self)
        ensures self@ == old(self)@, self.toks@ == old(self).toks@, self.collected@ == old(self).collected@,
    {
        // Pop item which is none to make queue not too long.
        // [port, T-slice, T3] `while let Some(item) = self.waiting.front()` as a length-and-index test (no `front`
        // specification in vstd)
        while self.waiting.len() > 0 && self.waiting[0].is_none()
            invariant compact(self.waiting@) == compact(old(self).waiting@), self.toks@ == old(self).toks@, self.collected@ == old(self).collected@,
            decreases self.waiting@.len(),
        {
            proof { lemma_compact_hole_front(self.waiting@); }
            self.waiting.pop_front().unwrap();
        }
        shrink_if_small(&mut self.waiting);
    }
}

} // verus!

// [port, T2, T9-syntax] the slot placeholder of `take_slot` (`mem::take`): an empty queue with no tokens, never read
impl Default for Latch {
    fn default() -> Self {
        Latch { waiting: VecDeque::new(), toks: Tracked::assume_new(), collected: Ghost::assume_new() }
    }
}

verus! { // [port, T-slice] the lock of a command (its constructor, generic over the key type, stays outside: below)

/// Lock required for a command.
#[derive(Clone)]
pub struct Lock {
    /// The hash value of the keys that a command must acquire before being able
    /// to be processed.
    pub required_hashes: Vec<u64>,

    /// The number of latches that the command has acquired.
    pub owned_count: usize,
}

} // verus!

impl Lock {
    /// Creates a lock specifing all the required latches for a command.
    pub fn new<'a, K, I>(keys: I) -> Lock
    where
        K: Hash + 'a,
        I: IntoIterator<Item = &'a K>,
    {
        // prevent from deadlock, so we sort and deduplicate the index
        let mut required_hashes: Vec<u64> = keys.into_iter().map(|key| Self::hash(key)).collect();
        required_hashes.sort_unstable();
        required_hashes.dedup();
        Lock {
            required_hashes,
            owned_count: 0,
        }
    }

    pub fn hash<K: Hash>(key: &K) -> u64 {
        let mut s = DefaultHasher::new();
        key.hash(&mut s);
        s.finish()
    }
}

verus! { // [port, T-slice] the lock of a command and the latches: the queue facts the scheduler's ownership rests on (roadmap §3.5)

// ---------------------------------------------------------------------------------------------------
// The queue facts: who is at the front of a hash, who is queued for it; how a push or a pop moves them
// ---------------------------------------------------------------------------------------------------

/// No entry twice (a command queues for a hash at most once).
pub open spec fn no_dups(es: Seq<(u64, u64)>) -> bool {
    forall|a: int, b: int| 0 <= a < b < es.len() ==> #[trigger] es[a] != #[trigger] es[b]
}

pub proof fn lemma_first_some_contains(es: Seq<(u64, u64)>, h: u64)
    requires first_by_hash(es, h) is Some,
    ensures es.contains((h, first_by_hash(es, h).unwrap())),
    decreases es.len(),
{
    if es[0].0 == h {
        assert(es[0] == (h, first_by_hash(es, h).unwrap()));
    } else {
        lemma_first_some_contains(es.drop_first(), h);
        let c = first_by_hash(es, h).unwrap();
        let k = choose|k: int| 0 <= k < es.drop_first().len() && es.drop_first()[k] == (h, c);
        assert(es[k + 1] == (h, c));
    }
}

pub proof fn lemma_first_none(es: Seq<(u64, u64)>, h: u64)
    requires first_by_hash(es, h) is None,
    ensures forall|c: u64| !es.contains((h, c)),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_first_none(es.drop_first(), h);
        assert(es[0].0 != h);
        assert forall|c: u64| !es.contains((h, c)) by {
            if es.contains((h, c)) {
                let k = choose|k: int| 0 <= k < es.len() && es[k] == (h, c);
                if k == 0 {
                    assert(es[0] == (h, c));
                } else {
                    assert(es.drop_first()[k - 1] == (h, c));
                    assert(es.drop_first().contains((h, c)));
                }
            }
        }
    }
}

pub proof fn lemma_first_push(es: Seq<(u64, u64)>, x: (u64, u64), h: u64)
    ensures first_by_hash(es.push(x), h) == (if first_by_hash(es, h) is Some { first_by_hash(es, h) } else if x.0 == h { Some(x.1) } else { None }),
{
    assert(es.push(x) =~= es + seq![x]);
    lemma_first_append(es, seq![x], h);
    assert(seq![x].drop_first() =~= Seq::<(u64, u64)>::empty());
    assert(first_by_hash(Seq::<(u64, u64)>::empty(), h) is None);
    assert(first_by_hash(seq![x], h) == (if x.0 == h { Some(x.1) } else { None }));
}

pub proof fn lemma_first_push_front(es: Seq<(u64, u64)>, x: (u64, u64), h: u64)
    ensures first_by_hash(seq![x] + es, h) == (if x.0 == h { Some(x.1) } else { first_by_hash(es, h) }),
{
    assert((seq![x] + es).drop_first() =~= es);
}

/// Removing the first entry of hash `h`: the other hashes' fronts stay, the queued pairs stay except that one.
pub proof fn lemma_remove_first(es: Seq<(u64, u64)>, h: u64)
    requires no_dups(es),
    ensures
        no_dups(remove_first(es, h)),
        forall|h2: u64| h2 != h ==> #[trigger] first_by_hash(remove_first(es, h), h2) == first_by_hash(es, h2),
        forall|h2: u64, c: u64| h2 != h ==> (#[trigger] remove_first(es, h).contains((h2, c)) == es.contains((h2, c))),
        forall|c: u64| #[trigger] remove_first(es, h).contains((h, c)) ==> es.contains((h, c)) && first_by_hash(es, h) != Some(c),
        forall|c: u64| es.contains((h, c)) && first_by_hash(es, h) != Some(c) ==> #[trigger] remove_first(es, h).contains((h, c)),
        first_by_hash(remove_first(es, h), h) is Some ==> remove_first(es, h).contains((h, first_by_hash(remove_first(es, h), h).unwrap())),
    decreases es.len(),
{
    let r = remove_first(es, h);
    if es.len() == 0 {
    } else if es[0].0 == h {
        // r == es.drop_first()
        assert forall|a: int, b: int| 0 <= a < b < r.len() implies #[trigger] r[a] != #[trigger] r[b] by { assert(es[a + 1] != es[b + 1]); }
        assert forall|h2: u64| h2 != h implies #[trigger] first_by_hash(r, h2) == first_by_hash(es, h2) by {}
        assert forall|h2: u64, c: u64| h2 != h implies (#[trigger] r.contains((h2, c)) == es.contains((h2, c))) by {
            if r.contains((h2, c)) {
                let k = choose|k: int| 0 <= k < r.len() && r[k] == (h2, c);
                assert(es[k + 1] == (h2, c));
            }
            if es.contains((h2, c)) {
                let k = choose|k: int| 0 <= k < es.len() && es[k] == (h2, c);
                assert(k > 0);
                assert(r[k - 1] == (h2, c));
            }
        }
        assert forall|c: u64| #[trigger] r.contains((h, c)) implies es.contains((h, c)) && first_by_hash(es, h) != Some(c) by {
            let k = choose|k: int| 0 <= k < r.len() && r[k] == (h, c);
            assert(es[k + 1] == (h, c));
            assert(es[0] != es[k + 1]);
        }
        assert forall|c: u64| es.contains((h, c)) && first_by_hash(es, h) != Some(c) implies #[trigger] r.contains((h, c)) by {
            let k = choose|k: int| 0 <= k < es.len() && es[k] == (h, c);
            assert(k > 0);
            assert(r[k - 1] == (h, c));
        }
        if first_by_hash(r, h) is Some { lemma_first_some_contains(r, h); }
    } else {
        let r0 = remove_first(es.drop_first(), h);
        assert forall|a: int, b: int| 0 <= a < b < es.drop_first().len() implies #[trigger] es.drop_first()[a] != #[trigger] es.drop_first()[b] by {
            assert(es[a + 1] != es[b + 1]);
        }
        lemma_remove_first(es.drop_first(), h);
        assert(r == seq![es[0]] + r0);
        assert(r.drop_first() =~= r0);
        assert(r[0] == es[0]);
        // no dups: the head is in neither tail
        assert forall|a: int, b: int| 0 <= a < b < r.len() implies #[trigger] r[a] != #[trigger] r[b] by {
            if a == 0 {
                // r[b] is an entry of r0, hence of es.drop_first(), hence es[k+1] for some k; es[0] != es[k+1]
                assert(r0.contains(r[b]));
                let (h2, c) = r[b];
                if h2 != h {
                    assert(es.drop_first().contains((h2, c)));
                } else {
                    assert(es.drop_first().contains((h2, c)));
                }
                let k = choose|k: int| 0 <= k < es.drop_first().len() && es.drop_first()[k] == r[b];
                assert(es[k + 1] == r[b]);
                assert(es[0] != es[k + 1]);
            } else {
                assert(r0[a - 1] != r0[b - 1]);
            }
        }
        assert forall|h2: u64| h2 != h implies #[trigger] first_by_hash(r, h2) == first_by_hash(es, h2) by {
            assert(first_by_hash(r0, h2) == first_by_hash(es.drop_first(), h2));
            if es[0].0 == h2 {
            } else {
                assert(first_by_hash(r, h2) == first_by_hash(r0, h2));
                assert(first_by_hash(es, h2) == first_by_hash(es.drop_first(), h2));
            }
        }
        assert forall|h2: u64, c: u64| h2 != h implies (#[trigger] r.contains((h2, c)) == es.contains((h2, c))) by {
            if r.contains((h2, c)) {
                let k = choose|k: int| 0 <= k < r.len() && r[k] == (h2, c);
                if k == 0 { assert(es[0] == (h2, c)); } else { assert(r0[k - 1] == (h2, c)); assert(r0.contains((h2, c))); assert(es.drop_first().contains((h2, c))); let m = choose|m: int| 0 <= m < es.drop_first().len() && es.drop_first()[m] == (h2, c); assert(es[m + 1] == (h2, c)); }
            }
            if es.contains((h2, c)) {
                let k = choose|k: int| 0 <= k < es.len() && es[k] == (h2, c);
                if k == 0 { assert(r[0] == (h2, c)); } else { assert(es.drop_first()[k - 1] == (h2, c)); assert(r0.contains((h2, c))); let m = choose|m: int| 0 <= m < r0.len() && r0[m] == (h2, c); assert(r[m + 1] == (h2, c)); }
            }
        }
        assert forall|c: u64| #[trigger] r.contains((h, c)) implies es.contains((h, c)) && first_by_hash(es, h) != Some(c) by {
            let k = choose|k: int| 0 <= k < r.len() && r[k] == (h, c);
            assert(k > 0);
            assert(r0[k - 1] == (h, c));
            assert(r0.contains((h, c)));
            assert(es.drop_first().contains((h, c)));
            let m = choose|m: int| 0 <= m < es.drop_first().len() && es.drop_first()[m] == (h, c);
            assert(es[m + 1] == (h, c));
        }
        assert forall|c: u64| es.contains((h, c)) && first_by_hash(es, h) != Some(c) implies #[trigger] r.contains((h, c)) by {
            let k = choose|k: int| 0 <= k < es.len() && es[k] == (h, c);
            assert(k > 0);
            assert(es.drop_first()[k - 1] == (h, c));
            assert(r0.contains((h, c)));
            let m = choose|m: int| 0 <= m < r0.len() && r0[m] == (h, c);
            assert(r[m + 1] == (h, c));
        }
        if first_by_hash(r, h) is Some { lemma_first_some_contains(r, h); }
    }
}

pub proof fn lemma_push_nodup(es: Seq<(u64, u64)>, x: (u64, u64))
    requires no_dups(es), !es.contains(x),
    ensures no_dups(es.push(x)),
{
    assert forall|a: int, b: int| 0 <= a < b < es.push(x).len() implies #[trigger] es.push(x)[a] != #[trigger] es.push(x)[b] by {
        if b == es.len() { assert(es[a] != x); }
    }
}

pub proof fn lemma_push_front_nodup(es: Seq<(u64, u64)>, x: (u64, u64))
    requires no_dups(es), !es.contains(x),
    ensures no_dups(seq![x] + es),
{
    let r = seq![x] + es;
    assert forall|a: int, b: int| 0 <= a < b < r.len() implies #[trigger] r[a] != #[trigger] r[b] by {
        if a == 0 { assert(r[b] == es[b - 1]); } else { assert(r[a] == es[a - 1] && r[b] == es[b - 1]); }
    }
}

pub proof fn lemma_push_contains(es: Seq<(u64, u64)>, x: (u64, u64))
    ensures forall|y: (u64, u64)| #[trigger] es.push(x).contains(y) == (es.contains(y) || y == x),
{
    assert forall|y: (u64, u64)| #[trigger] es.push(x).contains(y) == (es.contains(y) || y == x) by {
        if es.push(x).contains(y) {
            let k = choose|k: int| 0 <= k < es.push(x).len() && es.push(x)[k] == y;
            if k < es.len() { assert(es[k] == y); }
        }
        if es.contains(y) {
            let k = choose|k: int| 0 <= k < es.len() && es[k] == y;
            assert(es.push(x)[k] == y);
        }
        if y == x { assert(es.push(x)[es.len() as int] == y); }
    }
}

pub proof fn lemma_push_front_contains(es: Seq<(u64, u64)>, x: (u64, u64))
    ensures forall|y: (u64, u64)| #[trigger] (seq![x] + es).contains(y) == (es.contains(y) || y == x),
{
    let r = seq![x] + es;
    assert forall|y: (u64, u64)| #[trigger] r.contains(y) == (es.contains(y) || y == x) by {
        if r.contains(y) {
            let k = choose|k: int| 0 <= k < r.len() && r[k] == y;
            if k > 0 { assert(es[k - 1] == y); }
        }
        if es.contains(y) {
            let k = choose|k: int| 0 <= k < es.len() && es[k] == y;
            assert(r[k + 1] == y);
        }
        if y == x { assert(r[0] == y); }
    }
}

// ---------------------------------------------------------------------------------------------------
// The lock of a command
// ---------------------------------------------------------------------------------------------------

impl Lock {
    /// The hashes strictly sorted (`new` sorts and deduplicates), the owned prefix within them.
    pub open spec fn wf(&self) -> bool {
        &&& self.owned_count <= self.required_hashes@.len()
        &&& forall|a: int, b: int| 0 <= a < b < self.required_hashes@.len() ==>
            #[trigger] self.required_hashes@[a] < #[trigger] self.required_hashes@[b]
    }

    pub open spec fn hashes(&self) -> Seq<u64> { self.required_hashes@ }

    /// The hashes acquired so far.
    pub open spec fn owned(&self) -> Seq<u64> { self.required_hashes@.take(self.owned_count as int) }

    /// Returns true if all the required latches have be acquired, false
    /// otherwise.
    pub fn acquired(&self) -> (r: bool)
        ensures r == (self.required_hashes@.len() == self.owned_count),
    {
        self.required_hashes.len() == self.owned_count
    }

    /// Force set the state of the `Lock` to be already-acquired. Be careful
    /// when using it.
    pub fn force_assume_acquired(&mut self)
        ensures self.required_hashes == old(self).required_hashes, self.owned_count == self.required_hashes@.len(),
    {
        self.owned_count = self.required_hashes.len();
    }

    pub fn is_write_lock(&self) -> (r: bool)
        ensures r == (self.required_hashes@.len() > 0),
    {
        !self.required_hashes.is_empty()
    }
}

/// [port, T-slice, T9-call] `Lock::hash` at `Key` (the slice's keys), as the codec's `key_hash`.
#[verifier::external_body]
pub fn hash_key(key: &Key) -> (r: u64)
    ensures r == key_hash(key.0@),
{
    Lock::hash(key)
}

/// [port, T-slice, T9-call] `sort_unstable` then `dedup` (no specification in vstd): strictly sorted, the same set.
#[verifier::external_body]
fn sort_dedup(v: &mut Vec<u64>)
    ensures
        forall|a: int, b: int| 0 <= a < b < v@.len() ==> #[trigger] v@[a] < #[trigger] v@[b],
        forall|h: u64| #[trigger] v@.contains(h) == old(v)@.contains(h),
{
    v.sort_unstable();
    v.dedup();
}

/// `Lock::new` at a vector of keys (what the slice's commands hold): the keys' hashes, sorted and deduplicated.
pub fn lock_for_keys(keys: &Vec<Key>) -> (r: Lock)
    ensures
        r.wf(), r.owned_count == 0,
        forall|j: int| 0 <= j < keys@.len() ==> r.hashes().contains(key_hash((#[trigger] keys@[j]).0@)),
        forall|h: u64| #[trigger] r.hashes().contains(h) ==> exists|j: int| 0 <= j < keys@.len() && #[trigger] key_hash(keys@[j].0@) == h,
{
    let mut hashes: Vec<u64> = Vec::new();
    let mut j: usize = 0;
    while j < keys.len()
        invariant
            j <= keys@.len(), hashes@.len() == j,
            forall|m: int| 0 <= m < j ==> hashes@[m] == key_hash((#[trigger] keys@[m]).0@),
        decreases keys@.len() - j,
    {
        let h = hash_key(&keys[j]);
        hashes.push(h);
        j += 1;
    }
    let ghost hb = hashes@;
    sort_dedup(&mut hashes);
    proof {
        assert forall|j: int| 0 <= j < keys@.len() implies hashes@.contains(key_hash((#[trigger] keys@[j]).0@)) by {
            assert(hb[j] == key_hash(keys@[j].0@));
            assert(hb.contains(key_hash(keys@[j].0@)));
        }
        assert forall|h: u64| #[trigger] hashes@.contains(h) implies exists|j: int| 0 <= j < keys@.len() && #[trigger] key_hash(keys@[j].0@) == h by {
            assert(hb.contains(h));
            let m = choose|m: int| 0 <= m < hb.len() && hb[m] == h;
            assert(key_hash(keys@[m].0@) == h);
        }
    }
    Lock { required_hashes: hashes, owned_count: 0 }
}

// ---------------------------------------------------------------------------------------------------
// The latches
// ---------------------------------------------------------------------------------------------------

/// Latches which are used for concurrency control in the scheduler.
///
/// Each latch is indexed by a slot ID, hence the term latch and slot are used
/// interchangeably, but conceptually a latch is a queue, and a slot is an index
/// to the queue.
pub struct Latches {
    // [port, T-slice, T9-syntax] `Vec<CachePadded<Mutex<Latch>>>`: std's `Mutex` has no specification, so the slot
    // mutex's interior mutability is made explicit (`&mut self`; a slot is taken out and put back around its use,
    // `take_slot` / `put_slot`, where the original locks and unlocks it); the padding is a layout matter. The
    // multi-threaded scheduler (T2) will put the mutex back around this sequential core.
    pub slots: Vec<Latch>,
    pub size: usize,
    /// [T2] the location of the store's token map: every slot's tokens, and every command's, are its submaps
    pub tok_id: Ghost<Loc>,
}

/// [port, T-slice, T9-call] the slot mutex's `lock()`: the slot taken out (the vector keeps a placeholder).
#[verifier::external_body]
fn take_slot(v: &mut Vec<Latch>, idx: usize) -> (r: Latch)
    requires idx < old(v)@.len(),
    ensures
        r == old(v)@[idx as int], v@.len() == old(v)@.len(),
        forall|s: int| 0 <= s < v@.len() && s != idx ==> v@[s] == old(v)@[s],
{
    core::mem::take(&mut v[idx])
}

/// [port, T-slice, T9-call] the slot mutex's unlock (the guard's drop): the slot put back.
#[verifier::external_body]
fn put_slot(v: &mut Vec<Latch>, idx: usize, latch: Latch)
    requires idx < old(v)@.len(),
    ensures v@ == old(v)@.update(idx as int, latch),
{
    v[idx] = latch;
}

/// [port, T-slice, T9-call] `usize::next_power_of_two` (no specification in vstd).
#[verifier::external_body]
pub(crate) fn next_power_of_two(size: usize) -> (r: usize) // [T2-4a] reached by `clatch.rs`
    requires size > 0,
    ensures r >= size, r > 0,
{
    usize::next_power_of_two(size)
}

/// [T2-4a] The latches' abstract value: the slots' contents as a sequence, the size, the store's token location.
/// The sequential `Latches` is a view of it (`Latches@`); the concurrent latches (`clatch.rs`) share it as ghost
/// state (per-slot halves), so every specification below is stated of the value, and `Latches` forwards.
pub ghost struct LView {
    pub slots: Seq<Latch>,
    pub size: usize,
    pub tok_id: Loc,
}

impl View for Latches {
    type V = LView;
    #[verifier::inline]
    open spec fn view(&self) -> LView { LView { slots: self.slots@, size: self.size, tok_id: self.tok_id@ } }
}

impl LView {
    pub open spec fn wf(&self) -> bool {
        &&& self.size > 0
        &&& self.slots.len() == self.size
        &&& forall|s: int| 0 <= s < self.slots.len() ==> no_dups(#[trigger] self.slots[s]@)
        &&& forall|s: int| 0 <= s < self.slots.len() ==> #[trigger] Self::slot_wf(self.size, self.tok_id, s, self.slots[s])
    }


    /// The slot index of a hash, from the size alone.
    pub open spec fn slot_of_size(size: usize, h: u64) -> int { (h & ((size - 1) as u64)) as int }


    /// [T2] A slot's tokens (roadmap §3.5): submaps of the store's map; the slot holds the token of each of its hashes
    /// that no command has collected; a collected hash is one of the slot's and has a front command (its holder).
    pub open spec fn slot_wf(size: usize, tok_id: Loc, s: int, l: Latch) -> bool {
        &&& l.toks@.id() == tok_id
        &&& l.toks@@.dom() == ISet::new(|h: u64| Self::slot_of_size(size, h) == s && !l.collected@.contains(h))
        &&& forall|h: u64| #[trigger] l.collected@.contains(h) ==> Self::slot_of_size(size, h) == s && first_by_hash(l@, h) is Some
    }


    /// [T2] The token of `h` is held by the command at its front (not by the slot).
    pub open spec fn collected(&self, h: u64) -> bool { self.slots[self.slot_of(h)].collected@.contains(h) }


    /// The slot of a hash.
    pub open spec fn slot_of(&self, h: u64) -> int { (h & ((self.size - 1) as u64)) as int }


    /// The queue a hash is waited for in (the slot's, shared with the other hashes of the slot).
    pub open spec fn queue(&self, h: u64) -> Seq<(u64, u64)> { self.slots[self.slot_of(h)]@ }


    /// The command at the front of hash `h`: the latch's owner.
    pub open spec fn owner(&self, h: u64) -> Option<u64> { first_by_hash(self.queue(h), h) }


    /// Command `c` is queued for hash `h`.
    pub open spec fn queued(&self, h: u64, c: u64) -> bool { self.queue(h).contains((h, c)) }


    pub proof fn lemma_slot_of(&self, h: u64)
        requires self.wf(),
        ensures 0 <= self.slot_of(h) < self.size,
    {
        Self::lemma_slot_of_size(self.size, h);
    }

    /// [T2-4a] The slot of a hash is within the size (stated of the size alone, for the concurrent latches).
    pub proof fn lemma_slot_of_size(size: usize, h: u64)
        requires size > 0,
        ensures 0 <= Self::slot_of_size(size, h) < size,
    {
        let m = (size - 1) as u64;
        assert(h & m <= m) by (bit_vector);
    }


    /// [T2-4a] A slot of a well-formed value is well formed (stated of the value's fields, so that a caller holding
    /// a `Latches` reaches the quantified clause through the view).
    pub proof fn lemma_slot_wf_at(&self, s: int)
        requires self.wf(), 0 <= s < self.slots.len(),
        ensures no_dups(self.slots[s]@), Self::slot_wf(self.size, self.tok_id, s, self.slots[s]),
    {
    }

    /// A lock's state in the latches, between the scheduler's calls (roadmap §3.5): the owned prefix is owned
    /// (`who` is at the front of each hash); the hashes beyond the next are not queued for `who`.
    pub open spec fn lock_ok(&self, lock: Lock, who: u64) -> bool {
        &&& forall|j: int| 0 <= j < lock.owned_count ==> self.owner(#[trigger] lock.hashes()[j]) == Some(who)
        // [T2] and `who` holds their tokens
        &&& forall|j: int| 0 <= j < lock.owned_count ==> self.collected(#[trigger] lock.hashes()[j])
        &&& forall|j: int| lock.owned_count < j < lock.hashes().len() ==> !self.queued(#[trigger] lock.hashes()[j], who)
    }


    /// [T2] `toks` are the tokens of the hashes `lock` owns.
    pub open spec fn holds(&self, toks: Toks, lock: Lock) -> bool {
        &&& toks.id() == self.tok_id
        &&& toks@.dom() == hash_set(lock.owned())
    }


    /// Ready to (re-)enter `acquire`: `lock_ok`, and the next hash is either not queued for `who` (a first call) or
    /// already fronted by `who` (a wake-up: the previous owner released it).
    pub open spec fn lock_ready(&self, lock: Lock, who: u64) -> bool {
        &&& self.lock_ok(lock, who)
        &&& (lock.owned_count < lock.hashes().len() ==> {
            let h = lock.hashes()[lock.owned_count as int];
            !self.queued(h, who) || (self.owner(h) == Some(who) && !self.collected(h))
        })
    }


    /// Parked after a failed `acquire`: `lock_ok`, and the next hash is queued for `who` behind its owner.
    pub open spec fn lock_waiting(&self, lock: Lock, who: u64) -> bool {
        &&& self.lock_ok(lock, who)
        &&& lock.owned_count < lock.hashes().len()
        &&& self.queued(lock.hashes()[lock.owned_count as int], who)
        &&& self.owner(lock.hashes()[lock.owned_count as int]) != Some(who)
    }


    /// The hashes an `acquire` call pushed `who` onto: those of the scanned range `who` was not at the front of.
    pub open spec fn pushed_upto(l0: Lock, upto: int, s0: LView, who: u64, h: u64) -> bool {
        exists|j: int| l0.owned_count <= j < upto && j < l0.hashes().len() && #[trigger] l0.hashes()[j] == h && s0.owner(h) != Some(who)
    }


    /// Scanning one more hash: the hashes other than it are pushed as before; it is pushed iff `who` was not at its front.
    pub proof fn lemma_pushed_step(l0: Lock, i: int, s0: LView, who: u64)
        requires l0.wf(), l0.owned_count <= i < l0.hashes().len(),
        ensures
            forall|h: u64| h != l0.hashes()[i] ==> #[trigger] Self::pushed_upto(l0, i + 1, s0, who, h) == Self::pushed_upto(l0, i, s0, who, h),
            Self::pushed_upto(l0, i + 1, s0, who, l0.hashes()[i]) == (s0.owner(l0.hashes()[i]) != Some(who)),
    {
        assert forall|h: u64| h != l0.hashes()[i] implies #[trigger] Self::pushed_upto(l0, i + 1, s0, who, h) == Self::pushed_upto(l0, i, s0, who, h) by {
            if Self::pushed_upto(l0, i + 1, s0, who, h) {
                let j = choose|j: int| l0.owned_count <= j < i + 1 && j < l0.hashes().len() && #[trigger] l0.hashes()[j] == h && s0.owner(h) != Some(who);
                assert(j < i);
            }
        }
        if Self::pushed_upto(l0, i + 1, s0, who, l0.hashes()[i]) {
        } else if s0.owner(l0.hashes()[i]) != Some(who) {
            assert(l0.hashes()[i] == l0.hashes()[i]);
        }
    }


    /// One slot replaced: the hashes of that slot read the new queue, the others are untouched.
    pub proof fn lemma_slot_update(before: LView, after: LView, idx: int, latch: Latch)
        requires before.wf(), 0 <= idx < before.size, after.slots == before.slots.update(idx, latch), after.size == before.size,
        ensures
            forall|h: u64| #[trigger] after.queue(h) == (if before.slot_of(h) == idx { latch@ } else { before.queue(h) }),
            forall|h: u64| #[trigger] after.slot_of(h) == before.slot_of(h),
    {
        assert forall|h: u64| #[trigger] after.queue(h) == (if before.slot_of(h) == idx { latch@ } else { before.queue(h) }) by {
            before.lemma_slot_of(h);
        }
    }


    /// [T2] One slot replaced by a well-formed slot: the latches stay well formed; a hash's collected flag reads the
    /// new slot.
    pub proof fn lemma_slot_wf_update(before: LView, after: LView, idx: int, latch: Latch)
        requires
            before.wf(), 0 <= idx < before.size, after.slots == before.slots.update(idx, latch), after.size == before.size,
            after.tok_id == before.tok_id,
            no_dups(latch@), Self::slot_wf(before.size, before.tok_id, idx, latch),
        ensures
            after.wf(),
            forall|h: u64| #[trigger] after.collected(h) == (if before.slot_of(h) == idx { latch.collected@.contains(h) } else { before.collected(h) }),
    {
        assert forall|s: int| 0 <= s < after.slots.len() implies no_dups(#[trigger] after.slots[s]@) by {}
        assert forall|s: int| 0 <= s < after.slots.len() implies #[trigger] Self::slot_wf(after.size, after.tok_id, s, after.slots[s]) by {
            if s != idx { assert(Self::slot_wf(before.size, before.tok_id, s, before.slots[s])); }
        }
        assert forall|h: u64| #[trigger] after.collected(h) == (if before.slot_of(h) == idx { latch.collected@.contains(h) } else { before.collected(h) }) by {
            before.lemma_slot_of(h);
        }
    }


    /// [T2] A hash whose slot has no front command for it is not collected (the holder would be at the front).
    pub proof fn lemma_uncollected_if_free(&self, h: u64)
        requires self.wf(), self.owner(h) is None,
        ensures !self.collected(h),
    {
        self.lemma_slot_of(h);
        assert(Self::slot_wf(self.size, self.tok_id, self.slot_of(h), self.slots[self.slot_of(h)]));
    }


    /// [T2] A slot holds the token of each of its uncollected hashes.
    pub proof fn lemma_slot_has_token(&self, h: u64)
        requires self.wf(), !self.collected(h),
        ensures self.slots[self.slot_of(h)].toks@@.dom().contains(h),
    {
        self.lemma_slot_of(h);
        assert(Self::slot_wf(self.size, self.tok_id, self.slot_of(h), self.slots[self.slot_of(h)]));
    }


    /// `h` is one of the kept latches (the next command takes it over without re-acquiring).
    pub open spec fn kept(keep: Option<(u64, Lock)>, h: u64) -> bool {
        keep is Some && keep.unwrap().1.hashes().contains(h)
    }


    /// `c` is the new owner of one of the first `upto` released (not kept) hashes of `lock`.
    pub open spec fn woken(&self, lock: Lock, keep: Option<(u64, Lock)>, upto: int, c: u64) -> bool {
        exists|j: int| 0 <= j < upto && j < lock.owned_count && !Self::kept(keep, lock.hashes()[j]) && self.owner(#[trigger] lock.hashes()[j]) == Some(c)
    }


    /// What a release leaves of hash `h`: `who` out of its queue; the next command at its front if kept, else
    /// whoever is next in the queue.
    pub open spec fn released(s0: LView, s: LView, keep: Option<(u64, Lock)>, who: u64, h: u64) -> bool {
        if Self::kept(keep, h) {
            &&& s.owner(h) == Some(keep.unwrap().0)
            &&& forall|c: u64| #[trigger] s.queued(h, c) == ((s0.queued(h, c) && c != who) || c == keep.unwrap().0)
        } else {
            &&& forall|c: u64| #[trigger] s.queued(h, c) == (s0.queued(h, c) && c != who)
            &&& (s.owner(h) is Some ==> s.queued(h, s.owner(h).unwrap()))
            &&& (s.owner(h) is None ==> forall|c: u64| !s.queued(h, c))
        }
    }


    /// The first `j` owned hashes are released.
    pub open spec fn processed_ok(s0: LView, s: LView, lock: Lock, keep: Option<(u64, Lock)>, who: u64, j: int) -> bool {
        forall|m: int| 0 <= m < j ==> Self::released(s0, s, keep, who, #[trigger] lock.hashes()[m])
    }


    /// The hashes outside the first `j` owned ones are as at the start.
    pub open spec fn untouched_ok(s0: LView, s: LView, lock: Lock, j: int) -> bool {
        &&& forall|h: u64| !lock.hashes().take(j).contains(h) ==> #[trigger] s.owner(h) == s0.owner(h)
        &&& forall|h: u64, c: u64| !lock.hashes().take(j).contains(h) ==> #[trigger] s.queued(h, c) == s0.queued(h, c)
    }


    /// The kept-hash index: exactly the kept hashes among the first `j` owned ones are consumed.
    pub open spec fn keep_index_ok(lock: Lock, keep: Option<(u64, Lock)>, ki: int, j: int) -> bool {
        keep is Some ==> {
            let kl = keep.unwrap().1;
            &&& 0 <= ki <= kl.hashes().len()
            &&& forall|k: int| 0 <= k < kl.hashes().len() ==>
                ((k < ki) <==> exists|m: int| 0 <= m < j && lock.hashes()[m] == #[trigger] kl.hashes()[k])
        }
    }


    /// [T2-3b] The wake-up list a release produces, as a sequence: for each released (not kept) hash in order, its new
    /// front command if it has one.
    pub open spec fn wake_seq(s: LView, lock: Lock, keep: Option<(u64, Lock)>, j: int) -> Seq<u64>
        decreases j,
    {
        if j <= 0 { Seq::<u64>::empty() } else {
            let prev = Self::wake_seq(s, lock, keep, j - 1);
            let h = lock.hashes()[j - 1];
            if !Self::kept(keep, h) && s.owner(h) is Some { prev.push(s.owner(h).unwrap()) } else { prev }
        }
    }


    /// The list over the first `j` hashes reads only their fronts: equal where those are.
    pub proof fn lemma_wake_seq_stable(before: LView, after: LView, lock: Lock, keep: Option<(u64, Lock)>, j: int)
        requires 0 <= j <= lock.hashes().len(), forall|m: int| 0 <= m < j ==> after.owner(#[trigger] lock.hashes()[m]) == before.owner(lock.hashes()[m]),
        ensures Self::wake_seq(after, lock, keep, j) == Self::wake_seq(before, lock, keep, j),
        decreases j,
    {
        if j > 0 { Self::lemma_wake_seq_stable(before, after, lock, keep, j - 1); }
    }


    /// `c` is the front of one of the first `j` released (not kept) hashes.
    pub open spec fn wake_entry_ok(s: LView, lock: Lock, keep: Option<(u64, Lock)>, j: int, c: u64) -> bool {
        exists|m: int| 0 <= m < j && !Self::kept(keep, lock.hashes()[m]) && s.owner(#[trigger] lock.hashes()[m]) == Some(c)
    }


    /// Each entry of the list is the front of one of the first `j` released hashes.
    pub proof fn lemma_wake_seq_entries(s: LView, lock: Lock, keep: Option<(u64, Lock)>, j: int)
        requires 0 <= j <= lock.hashes().len(),
        ensures forall|k: int| 0 <= k < Self::wake_seq(s, lock, keep, j).len() ==>
            Self::wake_entry_ok(s, lock, keep, j, #[trigger] Self::wake_seq(s, lock, keep, j)[k]),
        decreases j,
    {
        if j > 0 {
            Self::lemma_wake_seq_entries(s, lock, keep, j - 1);
            let prev = Self::wake_seq(s, lock, keep, j - 1);
            let cur = Self::wake_seq(s, lock, keep, j);
            assert forall|k: int| 0 <= k < cur.len() implies Self::wake_entry_ok(s, lock, keep, j, #[trigger] cur[k]) by {
                if k < prev.len() {
                    assert(cur[k] == prev[k]);
                    assert(Self::wake_entry_ok(s, lock, keep, j - 1, prev[k]));
                    let m = choose|m: int| 0 <= m < j - 1 && !Self::kept(keep, lock.hashes()[m]) && s.owner(#[trigger] lock.hashes()[m]) == Some(prev[k]);
                    assert(s.owner(lock.hashes()[m]) == Some(cur[k]));
                } else {
                    assert(s.owner(lock.hashes()[j - 1]) == Some(cur[k]));
                }
            }
        }
    }


    /// Distinct released hashes with distinct fronts make the list injective.
    pub proof fn lemma_wake_seq_distinct(s: LView, lock: Lock, keep: Option<(u64, Lock)>, j: int)
        requires
            lock.wf(), 0 <= j <= lock.hashes().len(),
            forall|m1: int, m2: int| 0 <= m1 < j && 0 <= m2 < j && m1 != m2
                && s.owner(#[trigger] lock.hashes()[m1]) is Some && s.owner(#[trigger] lock.hashes()[m2]) is Some
                ==> s.owner(lock.hashes()[m1]) != s.owner(lock.hashes()[m2]),
        ensures forall|k1: int, k2: int| 0 <= k1 < Self::wake_seq(s, lock, keep, j).len() && 0 <= k2 < Self::wake_seq(s, lock, keep, j).len() && k1 != k2
            ==> Self::wake_seq(s, lock, keep, j)[k1] != Self::wake_seq(s, lock, keep, j)[k2],
        decreases j,
    {
        if j > 0 {
            Self::lemma_wake_seq_distinct(s, lock, keep, j - 1);
            Self::lemma_wake_seq_entries(s, lock, keep, j - 1);
            let prev = Self::wake_seq(s, lock, keep, j - 1);
            let cur = Self::wake_seq(s, lock, keep, j);
            assert forall|k1: int, k2: int| 0 <= k1 < cur.len() && 0 <= k2 < cur.len() && k1 != k2 implies cur[k1] != cur[k2] by {
                if k1 < prev.len() && k2 < prev.len() {
                    assert(cur[k1] == prev[k1] && cur[k2] == prev[k2]);
                } else {
                    // one of them is the new entry: the front of `hashes()[j - 1]`; the other the front of an earlier hash
                    let (ko, kn) = if k1 < prev.len() { (k1, k2) } else { (k2, k1) };
                    assert(cur[kn] == s.owner(lock.hashes()[j - 1]).unwrap());
                    assert(cur[ko] == prev[ko]);
                    assert(Self::wake_entry_ok(s, lock, keep, j - 1, prev[ko]));
                    let m = choose|m: int| 0 <= m < j - 1 && !Self::kept(keep, lock.hashes()[m]) && s.owner(#[trigger] lock.hashes()[m]) == Some(prev[ko]);
                    assert(s.owner(lock.hashes()[m]) != s.owner(lock.hashes()[j - 1]));
                }
            }
        }
    }


    /// The wake-up list is the new owners of the first `j` released hashes.
    pub open spec fn wakeup_ok(s: LView, lock: Lock, keep: Option<(u64, Lock)>, wl: Seq<u64>, j: int) -> bool {
        &&& forall|k: int| 0 <= k < wl.len() ==> s.woken(lock, keep, j, #[trigger] wl[k])
        &&& forall|m: int| 0 <= m < j && !Self::kept(keep, lock.hashes()[m]) && s.owner(#[trigger] lock.hashes()[m]) is Some
            ==> wl.contains(s.owner(lock.hashes()[m]).unwrap())
    }


    pub proof fn lemma_take_push_contains(hs: Seq<u64>, j: int, h: u64)
        requires 0 <= j < hs.len(),
        ensures hs.take(j + 1).contains(h) == (hs.take(j).contains(h) || hs[j] == h),
    {
        let t1 = hs.take(j + 1);
        let t0 = hs.take(j);
        assert(t1 =~= t0.push(hs[j]));
        if t1.contains(h) {
            let k = choose|k: int| 0 <= k < t1.len() && t1[k] == h;
            if k < j { assert(t0[k] == h); }
        }
        if t0.contains(h) {
            let k = choose|k: int| 0 <= k < t0.len() && t0[k] == h;
            assert(t1[k] == h);
        }
        if hs[j] == h { assert(t1[j] == h); }
    }


    /// The slot of `h` replaced by `latch1` after `h`'s entries changed: the other hashes keep their fronts and queued
    /// pairs.
    pub proof fn lemma_other_hashes(before: LView, after: LView, idx: int, h: u64, q1: Seq<(u64, u64)>, latch1: Latch, kept: bool, next: u64)
        requires
            before.wf(), 0 <= idx < before.size, idx == before.slot_of(h),
            after.slots == before.slots.update(idx, latch1), after.size == before.size,
            no_dups(before.queue(h)),
            q1 == remove_first(before.queue(h), h),
            kept ==> latch1@ == seq![(h, next)] + q1,
            !kept ==> latch1@ == q1,
        ensures
            forall|h2: u64| h2 != h ==> #[trigger] after.owner(h2) == before.owner(h2),
            forall|h2: u64, c: u64| h2 != h ==> #[trigger] after.queued(h2, c) == before.queued(h2, c),
    {
        Self::lemma_slot_update(before, after, idx, latch1);
        lemma_remove_first(before.queue(h), h);
        assert forall|h2: u64| h2 != h implies #[trigger] after.owner(h2) == before.owner(h2) by {
            if before.slot_of(h2) == idx {
                assert(after.queue(h2) == latch1@);
                assert(before.queue(h2) == before.queue(h));
                if kept { lemma_first_push_front(q1, (h, next), h2); }
            } else {
                assert(after.queue(h2) == before.queue(h2));
            }
        }
        assert forall|h2: u64, c: u64| h2 != h implies #[trigger] after.queued(h2, c) == before.queued(h2, c) by {
            if before.slot_of(h2) == idx {
                assert(after.queue(h2) == latch1@);
                assert(before.queue(h2) == before.queue(h));
                if kept { lemma_push_front_contains(q1, (h, next)); }
            } else {
                assert(after.queue(h2) == before.queue(h2));
            }
        }
    }


    /// The released hash's own facts.
    pub proof fn lemma_released_hash(s0: LView, before: LView, after: LView, keep: Option<(u64, Lock)>, who: u64, h: u64,
        q1: Seq<(u64, u64)>, latch1: Latch, kept: bool)
        requires
            before.owner(h) == Some(who), no_dups(before.queue(h)),
            q1 == remove_first(before.queue(h), h),
            forall|c: u64| #[trigger] before.queued(h, c) == s0.queued(h, c),
            after.queue(h) == latch1@,
            kept == Self::kept(keep, h),
            kept ==> latch1@ == seq![(h, keep.unwrap().0)] + q1 && !before.queued(h, keep.unwrap().0) && keep.unwrap().0 != who,
            !kept ==> latch1@ == q1,
        ensures Self::released(s0, after, keep, who, h),
    {
        let q = before.queue(h);
        lemma_remove_first(q, h);
        if kept {
            let next = keep.unwrap().0;
            lemma_first_push_front(q1, (h, next), h);
            lemma_push_front_contains(q1, (h, next));
            assert(after.owner(h) == Some(next));
            assert forall|c: u64| #[trigger] after.queued(h, c) == ((s0.queued(h, c) && c != who) || c == next) by {
                assert(after.queued(h, c) == (q1.contains((h, c)) || c == next));
                assert(before.queued(h, c) == q.contains((h, c)));
                if q1.contains((h, c)) { assert(q.contains((h, c)) && first_by_hash(q, h) != Some(c)); }
                if q.contains((h, c)) && c != who { assert(q1.contains((h, c))); }
            }
        } else {
            assert forall|c: u64| #[trigger] after.queued(h, c) == (s0.queued(h, c) && c != who) by {
                assert(after.queued(h, c) == q1.contains((h, c)));
                assert(before.queued(h, c) == q.contains((h, c)));
                if q1.contains((h, c)) { assert(q.contains((h, c)) && first_by_hash(q, h) != Some(c)); }
                if q.contains((h, c)) && c != who { assert(q1.contains((h, c))); }
            }
            if after.owner(h) is Some {
                assert(after.queued(h, after.owner(h).unwrap()));
            } else {
                lemma_first_none(q1, h);
                assert forall|c: u64| !after.queued(h, c) by { assert(!q1.contains((h, c))); }
            }
        }
    }


    /// The wake-up list after one hash: the earlier new owners keep their fronts; the new one is appended.
    pub proof fn lemma_wakeup_step(before: LView, after: LView, lock: Lock, keep: Option<(u64, Lock)>, wl0: Seq<u64>, wl1: Seq<u64>, j: int, new_owner: Option<u64>)
        requires
            lock.wf(), 0 <= j < lock.owned_count,
            Self::wakeup_ok(before, lock, keep, wl0, j),
            forall|h: u64| h != lock.hashes()[j] ==> #[trigger] after.owner(h) == before.owner(h),
            !Self::kept(keep, lock.hashes()[j]) ==> new_owner == after.owner(lock.hashes()[j]),
            Self::kept(keep, lock.hashes()[j]) ==> new_owner is None,
            wl1 == (if new_owner is Some { wl0.push(new_owner.unwrap()) } else { wl0 }),
        ensures Self::wakeup_ok(after, lock, keep, wl1, j + 1),
    {
        let hj = lock.hashes()[j];
        assert forall|k: int| 0 <= k < wl1.len() implies after.woken(lock, keep, j + 1, #[trigger] wl1[k]) by {
            if k < wl0.len() {
                assert(wl1[k] == wl0[k]);
                assert(before.woken(lock, keep, j, wl0[k]));
                let m = choose|m: int| 0 <= m < j && m < lock.owned_count && !Self::kept(keep, lock.hashes()[m]) && before.owner(#[trigger] lock.hashes()[m]) == Some(wl0[k]);
                assert(lock.hashes()[m] < hj);
                assert(after.owner(lock.hashes()[m]) == Some(wl0[k]));
            } else {
                assert(wl1[k] == new_owner.unwrap());
                assert(after.owner(hj) == new_owner);
            }
        }
        assert forall|m: int| 0 <= m < j + 1 && !Self::kept(keep, lock.hashes()[m]) && after.owner(#[trigger] lock.hashes()[m]) is Some
            implies wl1.contains(after.owner(lock.hashes()[m]).unwrap()) by {
            if m < j {
                assert(lock.hashes()[m] < hj);
                assert(before.owner(lock.hashes()[m]) == after.owner(lock.hashes()[m]));
                assert(wl0.contains(before.owner(lock.hashes()[m]).unwrap()));
                let k = choose|k: int| 0 <= k < wl0.len() && wl0[k] == before.owner(lock.hashes()[m]).unwrap();
                assert(wl1[k] == wl0[k]);
            } else {
                assert(wl1[wl1.len() - 1] == new_owner.unwrap());
            }
        }
    }


    /// One owned hash released (its queue changed, the others' facts unchanged): the bookkeeping advances.
    pub proof fn lemma_release_step(s0: LView, before: LView, after: LView, lock: Lock, keep: Option<(u64, Lock)>, who: u64, j: int)
        requires
            lock.wf(), 0 <= j < lock.owned_count,
            Self::processed_ok(s0, before, lock, keep, who, j), Self::untouched_ok(s0, before, lock, j),
            forall|h: u64| h != lock.hashes()[j] ==> #[trigger] after.owner(h) == before.owner(h),
            forall|h: u64, c: u64| h != lock.hashes()[j] ==> #[trigger] after.queued(h, c) == before.queued(h, c),
            Self::released(s0, after, keep, who, lock.hashes()[j]),
        ensures
            Self::processed_ok(s0, after, lock, keep, who, j + 1), Self::untouched_ok(s0, after, lock, j + 1),
    {
        let hj = lock.hashes()[j];
        assert forall|m: int| 0 <= m < j + 1 implies Self::released(s0, after, keep, who, #[trigger] lock.hashes()[m]) by {
            if m < j {
                let h = lock.hashes()[m];
                assert(h < hj);
                assert(Self::released(s0, before, keep, who, h));
                assert forall|c: u64| #[trigger] after.queued(h, c) == before.queued(h, c) by {}
                assert(after.owner(h) == before.owner(h));
            }
        }
        assert forall|h: u64| !lock.hashes().take(j + 1).contains(h) implies #[trigger] after.owner(h) == s0.owner(h) by {
            Self::lemma_take_push_contains(lock.hashes(), j, h);
        }
        assert forall|h: u64, c: u64| !lock.hashes().take(j + 1).contains(h) implies #[trigger] after.queued(h, c) == s0.queued(h, c) by {
            Self::lemma_take_push_contains(lock.hashes(), j, h);
        }
    }


    /// [T2] The owned hashes from `j + 1` on: those from `j` on, minus the `j`th (they are strictly sorted).
    pub proof fn lemma_owned_skip(lock: Lock, j: int, h: u64)
        requires lock.wf(), 0 <= j < lock.owned_count,
        ensures lock.owned().skip(j + 1).contains(h) == (lock.owned().skip(j).contains(h) && h != lock.hashes()[j]),
    {
        let o = lock.owned();
        let o0 = o.skip(j);
        let o1 = o.skip(j + 1);
        if o1.contains(h) {
            let k = choose|k: int| 0 <= k < o1.len() && o1[k] == h;
            assert(o0[k + 1] == h);
            assert(lock.hashes()[j] < lock.hashes()[j + 1 + k]);
        }
        if o0.contains(h) && h != lock.hashes()[j] {
            let k = choose|k: int| 0 <= k < o0.len() && o0[k] == h;
            assert(k >= 1);
            assert(o1[k - 1] == h);
        }
    }


    /// An owned hash is not among the earlier owned hashes (they are strictly sorted).
    pub proof fn lemma_not_in_prefix(lock: Lock, j: int)
        requires lock.wf(), 0 <= j < lock.owned_count,
        ensures !lock.hashes().take(j).contains(lock.hashes()[j]),
    {
        if lock.hashes().take(j).contains(lock.hashes()[j]) {
            let m = choose|m: int| 0 <= m < j && lock.hashes().take(j)[m] == lock.hashes()[j];
            assert(lock.hashes()[m] < lock.hashes()[j]);
        }
    }


    /// The kept hash at the index is an owned hash not yet processed: at or after the current one.
    pub proof fn lemma_keep_at_or_after(lock: Lock, keep: Option<(u64, Lock)>, ki: int, j: int)
        requires
            lock.wf(), 0 <= j < lock.owned_count, keep is Some, Self::keep_index_ok(lock, keep, ki, j),
            keep.unwrap().1.wf(),
            forall|k: int| 0 <= k < keep.unwrap().1.hashes().len() ==> lock.owned().contains(#[trigger] keep.unwrap().1.hashes()[k]),
            ki < keep.unwrap().1.hashes().len(),
        ensures keep.unwrap().1.hashes()[ki] >= lock.hashes()[j],
    {
        let kl = keep.unwrap().1;
        let m = choose|m: int| 0 <= m < lock.owned().len() && lock.owned()[m] == kl.hashes()[ki];
        assert(lock.hashes()[m] == kl.hashes()[ki]);
        if m < j { assert(ki < ki); }
        if m > j { assert(lock.hashes()[j] < lock.hashes()[m]); }
    }


    /// The kept-hash index after one owned hash: consumed iff it was the kept hash at the index.
    pub proof fn lemma_keep_index_step(lock: Lock, keep: Option<(u64, Lock)>, ki: int, j: int, consumed: bool)
        requires
            lock.wf(), 0 <= j < lock.owned_count, Self::keep_index_ok(lock, keep, ki, j),
            keep is Some ==> {
                let kl = keep.unwrap().1;
                &&& kl.wf()
                &&& forall|k: int| 0 <= k < kl.hashes().len() ==> lock.owned().contains(#[trigger] kl.hashes()[k])
                &&& consumed == (ki < kl.hashes().len() && kl.hashes()[ki] == lock.hashes()[j])
            },
            keep is None ==> !consumed,
        ensures
            Self::keep_index_ok(lock, keep, ki + (if consumed { 1int } else { 0int }), j + 1),
            consumed == Self::kept(keep, lock.hashes()[j]),
    {
        if keep is Some {
            let kl = keep.unwrap().1;
            let hj = lock.hashes()[j];
            let ki2 = ki + (if consumed { 1int } else { 0int });
            // the kept hash at `ki`, if any, is an owned hash not yet processed: at or after this one
            if ki < kl.hashes().len() {
                let m = choose|m: int| 0 <= m < lock.owned().len() && lock.owned()[m] == kl.hashes()[ki];
                assert(lock.hashes()[m] == kl.hashes()[ki]);
                if m < j { assert(ki < ki); }
                if m > j { assert(lock.hashes()[j] < lock.hashes()[m]); }
            }
            assert forall|k: int| 0 <= k < kl.hashes().len() implies
                ((k < ki2) <==> exists|m: int| 0 <= m < j + 1 && lock.hashes()[m] == #[trigger] kl.hashes()[k]) by {
                if exists|m: int| 0 <= m < j + 1 && lock.hashes()[m] == kl.hashes()[k] {
                    let m = choose|m: int| 0 <= m < j + 1 && lock.hashes()[m] == kl.hashes()[k];
                    if m == j {
                        if k < ki { let m2 = choose|m2: int| 0 <= m2 < j && lock.hashes()[m2] == kl.hashes()[k]; assert(lock.hashes()[m2] < hj); }
                        if k > ki { assert(kl.hashes()[ki] < kl.hashes()[k]); }
                        assert(k == ki);
                    }
                }
                if k < ki2 && !(k < ki) {
                    assert(k == ki && consumed);
                    assert(lock.hashes()[j] == kl.hashes()[k]);
                }
            }
            // kept iff consumed
            if Self::kept(keep, hj) {
                let k = choose|k: int| 0 <= k < kl.hashes().len() && kl.hashes()[k] == hj;
                if k < ki { let m2 = choose|m2: int| 0 <= m2 < j && lock.hashes()[m2] == kl.hashes()[k]; assert(lock.hashes()[m2] < hj); }
                if k > ki { assert(kl.hashes()[ki] < kl.hashes()[k]); }
                assert(k == ki);
            }
        }
    }


    /// The kept-latch argument as a value (its lock copied), for the specifications.
    pub open spec fn keep_view(keep: Option<(u64, &Lock)>) -> Option<(u64, Lock)> {
        match keep { Some((c, l)) => Some((c, *l)), None => None }
    }
}

impl Latches {

    /// Creates latches.
    ///
    /// The size will be rounded up to the power of 2.
    /// [port, T2, T9-ghost] the store's token map comes in as a ghost argument (every hash's token; the slots share
    /// it out by hash)
    pub fn new(size: usize, Tracked(all): Tracked<Toks>) -> (r: Latches)
        requires size > 0, all@.dom() == ISet::<u64>::full(),
        ensures
            r.wf(), r.tok_id@ == all.id(),
            forall|h: u64| #[trigger] r.queue(h) == Seq::<(u64, u64)>::empty(),
            forall|h: u64| !(#[trigger] r.collected(h)),
    {
        let size = next_power_of_two(size);
        let ghost tok_id = all.id();
        let tracked mut all = all;
        let mut slots: Vec<Latch> = Vec::with_capacity(size);
        // [port, T-slice, T3] `(0..size).for_each(|_| slots.push(..))` as a loop
        let mut i: usize = 0;
        while i < size
            invariant
                i <= size, slots@.len() == i, forall|s: int| 0 <= s < i ==> #[trigger] slots@[s]@ == Seq::<(u64, u64)>::empty(),
                all.id() == tok_id,
                ISet::new(|h: u64| Self::slot_of_size(size, h) >= i) <= all@.dom(),
                forall|s: int| 0 <= s < i ==> #[trigger] Self::slot_wf(size, tok_id, s, slots@[s]),
                forall|s: int| 0 <= s < i ==> #[trigger] slots@[s].collected@ == Set::<u64>::empty(),
            decreases size - i,
        {
            let ghost mine_set = ISet::new(|h: u64| Self::slot_of_size(size, h) == i);
            proof {
                assert forall|h: u64| #[trigger] mine_set.contains(h) implies all@.dom().contains(h) by {
                    assert(ISet::new(|h: u64| Self::slot_of_size(size, h) >= i).contains(h));
                }
            }
            let tracked part = all.split(mine_set);
            slots.push(Latch::new(Tracked(part)));
            proof {
                let l = slots@[i as int];
                assert(l.toks@@.dom() =~= ISet::new(|h: u64| Self::slot_of_size(size, h) == i && !l.collected@.contains(h)));
                assert(Self::slot_wf(size, tok_id, i as int, l));
                let next_set = ISet::new(|h: u64| Self::slot_of_size(size, h) >= i + 1);
                assert forall|h: u64| #[trigger] next_set.contains(h) implies all@.dom().contains(h) by {
                    assert(ISet::new(|h: u64| Self::slot_of_size(size, h) >= i).contains(h));
                    assert(!mine_set.contains(h));
                }
            }
            i += 1;
        }
        let r = Latches { slots, size, tok_id: Ghost(tok_id) };
        proof {
            assert forall|s: int| 0 <= s < r.slots@.len() implies no_dups(#[trigger] r.slots@[s]@) by {}
            assert(r.wf());
            assert forall|h: u64| #[trigger] r.queue(h) == Seq::<(u64, u64)>::empty() by { r.lemma_slot_of(h); }
            assert forall|h: u64| !(#[trigger] r.collected(h)) by { r.lemma_slot_of(h); }
        }
        r
    }


    /// [T2] An empty token map of this store (the start of a command's holdings).
    pub fn empty_toks(&self) -> (r: Tracked<Toks>)
        requires self.wf(),
        ensures r@.id() == self.tok_id@, r@@ == IMap::<u64, HashSlice>::empty(),
    {
        proof { self@.lemma_slot_wf_at(0); assert(Self::slot_wf(self.size, self.tok_id@, 0, self.slots@[0])); }
        let slot0 = &self.slots[0];
        let tracked e = slot0.toks.borrow().empty();
        Tracked(e)
    }


    /// The slot index of a hash (`lock_latch`'s computation).
    fn slot_index(&self, hash: u64) -> (r: usize)
        requires self.wf(),
        ensures r == self.slot_of(hash), r < self.size,
    {
        proof { self.lemma_slot_of(hash); }
        (hash as usize) & (self.size - 1)
    }


    /// Tries to acquire the latches specified by the `lock` for command with ID
    /// `who`.
    ///
    /// This method will enqueue the command ID into the waiting queues of the
    /// latches. A latch is considered acquired if the command ID is the first
    /// one of elements in the queue which have the same hash value. Returns
    /// true if all the Latches are acquired, false otherwise.
    /// [port, T2, T9-ghost] `mine`: the tokens `who` holds (those of its owned hashes); the call adds the tokens of the
    /// hashes it comes to own
    pub fn acquire(&mut self, lock: &mut Lock, who: u64, Tracked(mine): Tracked<&mut Toks>) -> (r: bool)
        requires old(self).wf(), old(lock).wf(), old(self).lock_ready(*old(lock), who), old(self).holds(*old(mine), *old(lock)),
        ensures
            self.wf(), self.size == old(self).size, self.tok_id == old(self).tok_id,
            // [T2] the tokens: those of the owned hashes, the old ones with their values; the owned hashes collected
            self.holds(*mine, *lock),
            forall|h: u64| old(mine)@.dom().contains(h) ==> #[trigger] mine@[h] == old(mine)@[h],
            forall|h: u64| #[trigger] self.collected(h) == (old(self).collected(h) || hash_set(lock.owned()).contains(h)),
            lock.wf(), lock.required_hashes == old(lock).required_hashes, old(lock).owned_count <= lock.owned_count,
            r == (lock.owned_count == lock.hashes().len()),
            r ==> self.lock_ok(*lock, who),
            !r ==> self.lock_waiting(*lock, who),
            // every hash: queued as before, plus `who` on the hashes pushed; at the front as before, or `who` where
            // the queue of the hash was empty
            forall|h: u64, c: u64| #[trigger] self.queued(h, c) ==
                (old(self).queued(h, c) || (c == who && Self::pushed_upto(*old(lock), lock.owned_count + (if r { 0int } else { 1int }), *old(self), who, h))),
            forall|h: u64| #[trigger] self.owner(h) ==
                (if old(self).owner(h) is Some { old(self).owner(h) }

                 else if Self::pushed_upto(*old(lock), lock.owned_count + (if r { 0int } else { 1int }), *old(self), who, h) { Some(who) } else { None }),
    {
        let ghost l0 = *lock;
        let ghost s0 = *self;
        let ghost m0 = mine@;
        let mut acquired_count: usize = 0;
        let mut broke = false;
        proof {
            assert(l0.owned() == l0.hashes().take(l0.owned_count as int));
            assert forall|h: u64| #[trigger] hash_set(l0.owned()).contains(h) implies s0.collected(h) by {
                let j = choose|j: int| 0 <= j < l0.owned().len() && l0.owned()[j] == h;
                assert(l0.hashes()[j] == h);
            }
        }
        // [port, T-slice, T3] `for &key_hash in &lock.required_hashes[lock.owned_count..] { .. break; }` as an index
        // loop whose condition carries the break
        let mut i: usize = lock.owned_count;
        while i < lock.required_hashes.len() && !broke
            invariant
                self.wf(), self.size == s0.size, *lock == l0, l0.wf(), s0.wf(), s0.lock_ready(l0, who),
                l0.owned_count <= i <= l0.hashes().len(), i == l0.owned_count + acquired_count,
                forall|j: int| 0 <= j < i ==> self.owner(#[trigger] l0.hashes()[j]) == Some(who),
                forall|j: int| i < j < l0.hashes().len() ==> !self.queued(#[trigger] l0.hashes()[j], who),
                !broke && i < l0.hashes().len() ==> (!self.queued(l0.hashes()[i as int], who) || (self.owner(l0.hashes()[i as int]) == Some(who) && !self.collected(l0.hashes()[i as int]))),
                broke ==> i < l0.hashes().len() && self.queued(l0.hashes()[i as int], who) && self.owner(l0.hashes()[i as int]) != Some(who),
                // [T2] the tokens: those of the scanned prefix; the old ones keep their values; the prefix is collected
                self.tok_id == s0.tok_id, mine.id() == s0.tok_id@,
                mine@.dom() == hash_set(l0.hashes().take(i as int)),
                m0.dom() == hash_set(l0.owned()),
                forall|h: u64| m0.dom().contains(h) ==> #[trigger] mine@[h] == m0[h],
                forall|h: u64| #[trigger] self.collected(h) == (s0.collected(h) || hash_set(l0.hashes().take(i as int)).contains(h)),
                forall|h: u64, c: u64| #[trigger] self.queued(h, c) ==
                    (s0.queued(h, c) || (c == who && Self::pushed_upto(l0, i + (if broke { 1int } else { 0int }), s0, who, h))),
                forall|h: u64| #[trigger] self.owner(h) ==
                    (if s0.owner(h) is Some { s0.owner(h) } else if Self::pushed_upto(l0, i + (if broke { 1int } else { 0int }), s0, who, h) { Some(who) } else { None }),
            decreases l0.hashes().len() - i + (if broke { 0int } else { 1int }),
        {
            let key_hash = lock.required_hashes[i];
            let idx = self.slot_index(key_hash);
            let ghost before = *self;
            let mut latch = take_slot(&mut self.slots, idx);
            let ghost q = latch@;
            let ghost c0 = latch.collected@;
            assert(q == before.queue(key_hash));
            proof { before@.lemma_slot_wf_at(idx as int); assert(Self::slot_wf(before.size, before.tok_id@, idx as int, latch)); }
            let mut pushed = false;
            let ghost mut collected_now = false;
            let ghost m_before = mine@;
            let ghost mut tv = IMap::<u64, HashSlice>::empty();
            match latch.get_first_req_by_hash(key_hash) {
                Some(cid) => {
                    if cid == who {
                        proof {
                            // [T2] a wake-up: `who` is queued for the hash, so the ready state says the slot has its token
                            lemma_first_some_contains(q, key_hash);
                            assert(before.queued(key_hash, who));
                            assert(!before.collected(key_hash));
                            before.lemma_slot_has_token(key_hash);
                            let tracked t = latch.toks.borrow_mut().split(ISet::empty().insert(key_hash));
                            tv = t@;
                            mine.combine(t);
                            collected_now = true;
                            lemma_toks_union_dom(m_before, tv, mine@);
                        }
                        latch.collected = Ghost(c0.insert(key_hash));
                        acquired_count += 1;
                    } else {
                        proof { lemma_push_nodup(q, (key_hash, who)); }
                        latch.wait_for_wake(key_hash, who);
                        pushed = true;
                        broke = true;
                    }
                }
                None => {
                    proof {
                        lemma_push_nodup(q, (key_hash, who));
                        // [T2] the hash is free: nobody holds its token
                        before.lemma_uncollected_if_free(key_hash);
                        before.lemma_slot_has_token(key_hash);
                        let tracked t = latch.toks.borrow_mut().split(ISet::empty().insert(key_hash));
                        tv = t@;
                        mine.combine(t);
                        collected_now = true;
                        lemma_toks_union_dom(m_before, tv, mine@);
                    }
                    latch.collected = Ghost(c0.insert(key_hash));
                    latch.wait_for_wake(key_hash, who);
                    pushed = true;
                    acquired_count += 1;
                }
            }
            let ghost latch1 = latch;
            put_slot(&mut self.slots, idx, latch);
            proof {
                assert(self.slots@ =~= before.slots@.update(idx as int, latch1));
                Self::lemma_slot_update(before, *self, idx as int, latch1);
                // [T2] the slot stays well formed: its tokens are those of its uncollected hashes, every collected
                // hash has a front command
                assert(latch1.toks@@.dom() =~= ISet::new(|h: u64| Self::slot_of_size(before.size, h) == idx as int && !latch1.collected@.contains(h)));
                assert forall|h: u64| #[trigger] latch1.collected@.contains(h) implies
                    Self::slot_of_size(before.size, h) == idx as int && first_by_hash(latch1@, h) is Some by {
                    if pushed { lemma_first_push(q, (key_hash, who), h); }
                    if h == key_hash && collected_now {
                        assert(first_by_hash(latch1@, key_hash) == Some(who));
                    } else {
                        assert(c0.contains(h));
                    }
                }
                Self::lemma_slot_wf_update(before, *self, idx as int, latch1);
                let ni0 = i + (if collected_now { 1int } else { 0int });
                assert forall|h: u64| #[trigger] self.collected(h) == (s0.collected(h) || hash_set(l0.hashes().take(ni0)).contains(h)) by {
                    Self::lemma_take_push_contains(l0.hashes(), i as int, h);
                    assert(before.collected(h) == (s0.collected(h) || hash_set(l0.hashes().take(i as int)).contains(h)));
                    if before.slot_of(h) == idx as int {
                        assert(before.collected(h) == c0.contains(h));
                        assert(self.collected(h) == latch1.collected@.contains(h));
                        if collected_now { assert(latch1.collected@ == c0.insert(key_hash)); } else { assert(latch1.collected@ == c0); }
                    } else {
                        assert(self.collected(h) == before.collected(h));
                        assert(h != key_hash);
                    }
                }
                assert forall|h: u64| #[trigger] mine@.dom().contains(h) == hash_set(l0.hashes().take(ni0)).contains(h) by {
                    Self::lemma_take_push_contains(l0.hashes(), i as int, h);
                    if collected_now {
                        assert(mine@.dom().contains(h) == (m_before.dom().contains(h) || tv.dom().contains(h)));
                    }
                }
                assert(mine@.dom() =~= hash_set(l0.hashes().take(ni0)));
                // the tokens held before keep their values: the new one's hash is above every owned hash
                assert forall|h: u64| m0.dom().contains(h) implies #[trigger] mine@[h] == m0[h] by {
                    if collected_now {
                        let j = choose|j: int| 0 <= j < l0.owned().len() && l0.owned()[j] == h;
                        assert(l0.hashes()[j] == h);
                        assert(l0.hashes()[j] < l0.hashes()[i as int]);
                        assert(!tv.dom().contains(h));
                        assert(mine@[h] == m_before[h]);
                    }
                }
                let upto = i + 1;
                Self::lemma_pushed_step(l0, i as int, s0, who);
                if pushed {
                    assert(latch1@ == q.push((key_hash, who)));
                    // the front was not `who` (none, or another command): it was not `who` at the start either
                    assert(before.owner(key_hash) != Some(who));
                    assert(s0.owner(key_hash) != Some(who));
                    lemma_push_contains(q, (key_hash, who));
                    assert(Self::pushed_upto(l0, upto, s0, who, key_hash));
                    assert forall|h: u64| #[trigger] self.owner(h) ==
                        (if s0.owner(h) is Some { s0.owner(h) } else if Self::pushed_upto(l0, upto, s0, who, h) { Some(who) } else { None }) by {
                        assert(before.owner(h) == (if s0.owner(h) is Some { s0.owner(h) } else if Self::pushed_upto(l0, i as int, s0, who, h) { Some(who) } else { None }));
                        if before.slot_of(h) == idx {
                            assert(self.queue(h) == q.push((key_hash, who)));
                            assert(before.queue(h) == q);
                            lemma_first_push(q, (key_hash, who), h);
                            if h != key_hash { assert(Self::pushed_upto(l0, upto, s0, who, h) == Self::pushed_upto(l0, i as int, s0, who, h)); }
                        } else {
                            assert(self.queue(h) == before.queue(h));
                            assert(Self::pushed_upto(l0, upto, s0, who, h) == Self::pushed_upto(l0, i as int, s0, who, h));
                        }
                    }
                    assert forall|h: u64, c: u64| #[trigger] self.queued(h, c) ==
                        (s0.queued(h, c) || (c == who && Self::pushed_upto(l0, upto, s0, who, h))) by {
                        assert(before.queued(h, c) == (s0.queued(h, c) || (c == who && Self::pushed_upto(l0, i as int, s0, who, h))));
                        if before.slot_of(h) == idx {
                            assert(self.queue(h) == q.push((key_hash, who)));
                            assert(before.queue(h) == q);
                            assert(self.queued(h, c) == (q.contains((h, c)) || (h, c) == (key_hash, who)));
                            if h != key_hash { assert(Self::pushed_upto(l0, upto, s0, who, h) == Self::pushed_upto(l0, i as int, s0, who, h)); }
                        } else {
                            assert(self.queue(h) == before.queue(h));
                            assert(Self::pushed_upto(l0, upto, s0, who, h) == Self::pushed_upto(l0, i as int, s0, who, h));
                        }
                    }
                } else {
                    assert(latch1@ == q);
                    // [T2] nothing pushed: the queues are as before (the slot's token fields may have changed)
                    assert forall|h: u64| #[trigger] self.queue(h) == before.queue(h) by {
                        if before.slot_of(h) == idx as int { assert(before.queue(h) == q); }
                    }
                    // nothing pushed: `who` was at the front already, so the hash was owned at the start
                    assert(before.owner(key_hash) == Some(who));
                    assert(!Self::pushed_upto(l0, i as int, s0, who, key_hash)) by {
                        if Self::pushed_upto(l0, i as int, s0, who, key_hash) {
                            let j = choose|j: int| l0.owned_count <= j < i && j < l0.hashes().len() && #[trigger] l0.hashes()[j] == key_hash && s0.owner(key_hash) != Some(who);
                            assert(l0.hashes()[j] < l0.hashes()[i as int]);
                        }
                    }
                    assert(s0.owner(key_hash) == Some(who));
                    assert(!Self::pushed_upto(l0, upto, s0, who, key_hash));
                    assert forall|h: u64| #[trigger] Self::pushed_upto(l0, upto, s0, who, h) == Self::pushed_upto(l0, i as int, s0, who, h) by {}
                    assert forall|h: u64| #[trigger] self.owner(h) ==
                        (if s0.owner(h) is Some { s0.owner(h) } else if Self::pushed_upto(l0, upto, s0, who, h) { Some(who) } else { None }) by {
                        assert(self.queue(h) == before.queue(h));
                        assert(before.owner(h) == (if s0.owner(h) is Some { s0.owner(h) } else if Self::pushed_upto(l0, i as int, s0, who, h) { Some(who) } else { None }));
                    }
                    assert forall|h: u64, c: u64| #[trigger] self.queued(h, c) ==
                        (s0.queued(h, c) || (c == who && Self::pushed_upto(l0, upto, s0, who, h))) by {
                        assert(self.queue(h) == before.queue(h));
                        assert(before.queued(h, c) == (s0.queued(h, c) || (c == who && Self::pushed_upto(l0, i as int, s0, who, h))));
                    }
                }
                // the scanned prefix stays owned (the pending hash, if the scan broke, is not), the rest stays unqueued
                let ni = i + (if broke { 0int } else { 1int });
                assert forall|j: int| 0 <= j < ni implies self.owner(#[trigger] l0.hashes()[j]) == Some(who) by {
                    if j < i { assert(before.owner(l0.hashes()[j]) == Some(who)); }
                }
                assert forall|j: int| ni < j < l0.hashes().len() implies !self.queued(#[trigger] l0.hashes()[j], who) by {
                    assert(l0.hashes()[i as int] < l0.hashes()[j]);
                    assert(!before.queued(l0.hashes()[j], who));
                }
                if !broke && i + 1 < l0.hashes().len() {
                    assert(l0.hashes()[i as int] < l0.hashes()[i + 1]);
                    assert(!before.queued(l0.hashes()[i + 1], who));
                }
            }
            if !broke {
                i += 1;
            }
        }
        lock.owned_count += acquired_count;
        let r = lock.acquired();
        proof {
            if r {
                assert(lock.owned_count == l0.hashes().len());
            } else {
                assert(broke);
            }
            assert(lock.owned() == l0.hashes().take(i as int));
            assert forall|j: int| 0 <= j < lock.owned_count implies self.collected(#[trigger] lock.hashes()[j]) by {
                assert(lock.owned()[j] == lock.hashes()[j]);
                assert(lock.owned().contains(lock.hashes()[j]));
            }
        }
        r
    }

    /// [T2-3b] A woken command whose deadline has passed takes the pending hash as owned without re-acquiring
    /// (`acquire_lock_on_wakeup`: `tctx.lock.owned_count += 1`, so that `release` pops it): the token of that hash,
    /// which the slot holds for it (`lock_ready`: `who` at the front, uncollected), moves to the command. A ghost
    /// step: the queues do not change.
    pub fn collect_pending(&mut self, lock: &Lock, who: u64, Tracked(mine): Tracked<&mut Toks>)
        requires
            old(self).wf(), lock.wf(), lock.owned_count < lock.hashes().len(),
            old(self).lock_ready(*lock, who), old(self).holds(*old(mine), *lock),
            old(self).owner(lock.hashes()[lock.owned_count as int]) == Some(who),
        ensures
            self.wf(), self.size == old(self).size, self.tok_id == old(self).tok_id,
            forall|h: u64| #[trigger] self.queue(h) == old(self).queue(h),
            forall|h: u64| #[trigger] self.owner(h) == old(self).owner(h),
            forall|h: u64, c: u64| #[trigger] self.queued(h, c) == old(self).queued(h, c),
            forall|h: u64| #[trigger] self.collected(h) == (old(self).collected(h) || h == lock.hashes()[lock.owned_count as int]),
            mine.id() == old(mine).id(),
            mine@.dom() == hash_set(lock.hashes().take(lock.owned_count + 1)),
            forall|h: u64| old(mine)@.dom().contains(h) ==> #[trigger] mine@[h] == old(mine)@[h],
    {
        let ghost s0 = *self;
        let ghost m0 = mine@;
        let key_hash = lock.required_hashes[lock.owned_count];
        let idx = self.slot_index(key_hash);
        let mut latch = take_slot(&mut self.slots, idx);
        let ghost q = latch@;
        let ghost c0 = latch.collected@;
        proof {
            s0@.lemma_slot_wf_at(idx as int);
            assert(Self::slot_wf(s0.size, s0.tok_id@, idx as int, latch));
            // `who` is at the front, so it is queued for the hash: the ready state's wake-up case says the token is in the slot
            lemma_first_some_contains(s0.queue(key_hash), key_hash);
            assert(s0.queued(key_hash, who));
            assert(!s0.collected(key_hash));
            s0.lemma_slot_has_token(key_hash);
            let tracked t = latch.toks.borrow_mut().split(ISet::empty().insert(key_hash));
            let ghost tv = t@;
            mine.combine(t);
            lemma_toks_union_dom(m0, tv, mine@);
            assert forall|h: u64| #[trigger] mine@.dom().contains(h) == hash_set(lock.hashes().take(lock.owned_count + 1)).contains(h) by {
                Self::lemma_take_push_contains(lock.hashes(), lock.owned_count as int, h);
            }
            assert(mine@.dom() =~= hash_set(lock.hashes().take(lock.owned_count + 1)));
            assert forall|h: u64| m0.dom().contains(h) implies #[trigger] mine@[h] == m0[h] by {
                let j = choose|j: int| 0 <= j < lock.owned().len() && lock.owned()[j] == h;
                assert(lock.hashes()[j] == h);
                assert(lock.hashes()[j] < lock.hashes()[lock.owned_count as int]);
                assert(!tv.dom().contains(h));
            }
        }
        latch.collected = Ghost(c0.insert(key_hash));
        let ghost latch1 = latch;
        put_slot(&mut self.slots, idx, latch);
        proof {
            assert(self.slots@ =~= s0.slots@.update(idx as int, latch1));
            Self::lemma_slot_update(s0, *self, idx as int, latch1);
            assert(latch1.toks@@.dom() =~= ISet::new(|h: u64| Self::slot_of_size(s0.size, h) == idx as int && !latch1.collected@.contains(h)));
            assert forall|h: u64| #[trigger] latch1.collected@.contains(h) implies
                Self::slot_of_size(s0.size, h) == idx as int && first_by_hash(latch1@, h) is Some by {
                if h == key_hash { assert(first_by_hash(q, key_hash) == Some(who)); } else { assert(c0.contains(h)); }
            }
            Self::lemma_slot_wf_update(s0, *self, idx as int, latch1);
            assert forall|h: u64| #[trigger] self.queue(h) == s0.queue(h) by {
                if s0.slot_of(h) == idx as int { assert(s0.queue(h) == q); }
            }
        }
    }


    /// Releases all latches owned by the `lock` of command with ID `who`,
    /// returns the wakeup list.
    ///
    /// Optionally, this function can release partial of the given `Lock` while
    /// leaving the renaming unlocked, so that some of the latches can be
    /// used in another command. This can be done by passing the cid of the
    /// command who will use the kept latch slots later, and the `Lock` that
    /// need to be kept via the parameter `keep_latches_for_next_cmd`. Note
    /// that the lock in it is assumed to be a subset of the parameter
    /// `lock` which is going to be released.
    ///
    /// Preconditions: the caller must ensure the command is at the front of the
    /// latches.
    /// [port, T2, T9-ghost] `mine`: the tokens `who` holds (those of its owned hashes), returned to the slots
    pub fn release(
        &mut self,
        lock: &Lock,
        who: u64,
        keep_latches_for_next_cmd: Option<(u64, &Lock)>,
        Tracked(mine): Tracked<Toks>,
    ) -> (wakeup_list: Vec<u64>)
        requires
            old(self).wf(), lock.wf(), old(self).holds(mine, *lock),
            forall|j: int| 0 <= j < lock.owned_count ==> old(self).owner(#[trigger] lock.hashes()[j]) == Some(who),
            forall|j: int| 0 <= j < lock.owned_count ==> old(self).collected(#[trigger] lock.hashes()[j]),
            keep_latches_for_next_cmd is Some ==> {
                let (next, kl) = keep_latches_for_next_cmd.unwrap();
                &&& kl.wf() && next != who
                &&& forall|k: int| 0 <= k < kl.hashes().len() ==> lock.owned().contains(#[trigger] kl.hashes()[k])
                &&& forall|k: int| 0 <= k < kl.hashes().len() ==> !old(self).queued(#[trigger] kl.hashes()[k], next)
            },
        ensures
            self.wf(), self.size == old(self).size, self.tok_id == old(self).tok_id,
            // the owned hashes released (`released`: `who` leaves the queue; a kept hash goes to the next command, the
            // others to whoever is next in their queues); the other hashes untouched; the wake-up list the new owners
            Self::processed_ok(*old(self), *self, *lock, Self::keep_view(keep_latches_for_next_cmd), who, lock.owned_count as int),
            Self::untouched_ok(*old(self), *self, *lock, lock.owned_count as int),
            Self::wakeup_ok(*self, *lock, Self::keep_view(keep_latches_for_next_cmd), wakeup_list@, lock.owned_count as int),
            // [T2-3b] the wake-up list is exactly the released hashes' new fronts, in order
            wakeup_list@ == Self::wake_seq(*self, *lock, Self::keep_view(keep_latches_for_next_cmd), lock.owned_count as int),
            // [T2] the owned hashes' tokens are back in their slots (a kept one waits there for the next command)
            forall|h: u64| #[trigger] self.collected(h) == (old(self).collected(h) && !lock.owned().contains(h)),
    {
        let ghost s0 = *self;
        let ghost keep = Self::keep_view(keep_latches_for_next_cmd);
        let tracked mut mine = mine;
        proof { assert(lock.owned().skip(0) =~= lock.owned()); }
        // [port, T-slice, T3] the peekable iterator over the kept hashes as an index (`ki`); the `None` case's empty
        // `dummy_vec` is the index staying at zero
        let mut ki: usize = 0;
        let mut wakeup_list: Vec<u64> = vec![];
        proof { assert(lock.hashes().take(0) =~= Seq::<u64>::empty()); }
        // [port, T-slice, T3] `for &key_hash in &lock.required_hashes[..lock.owned_count]` as an index loop
        let mut j: usize = 0;
        while j < lock.owned_count
            invariant
                self.wf(), self.size == s0.size, s0.wf(), lock.wf(), j <= lock.owned_count,
                keep == Self::keep_view(keep_latches_for_next_cmd),
                forall|m: int| 0 <= m < lock.owned_count ==> s0.owner(#[trigger] lock.hashes()[m]) == Some(who),
                keep is Some ==> {
                    let (next, kl) = keep.unwrap();
                    &&& kl.wf() && next != who
                    &&& forall|k: int| 0 <= k < kl.hashes().len() ==> lock.owned().contains(#[trigger] kl.hashes()[k])
                    &&& forall|k: int| 0 <= k < kl.hashes().len() ==> !s0.queued(#[trigger] kl.hashes()[k], next)
                },
                keep is None ==> ki == 0,
                Self::keep_index_ok(*lock, keep, ki as int, j as int),
                Self::processed_ok(s0, *self, *lock, keep, who, j as int),
                Self::untouched_ok(s0, *self, *lock, j as int),
                Self::wakeup_ok(*self, *lock, keep, wakeup_list@, j as int),
                wakeup_list@ == Self::wake_seq(*self, *lock, keep, j as int),
                // [T2] the tokens still held are those of the owned hashes not yet released; the released ones are back
                forall|m: int| 0 <= m < lock.owned_count ==> s0.collected(#[trigger] lock.hashes()[m]),
                self.tok_id == s0.tok_id, mine.id() == s0.tok_id@,
                mine@.dom() == hash_set(lock.owned().skip(j as int)),
                forall|h: u64| #[trigger] self.collected(h) == (s0.collected(h) && !lock.hashes().take(j as int).contains(h)),
            decreases lock.owned_count - j,
        {
            let key_hash = lock.required_hashes[j];
            let idx = self.slot_index(key_hash);
            let ghost before = *self;
            let mut latch = take_slot(&mut self.slots, idx);
            let ghost q = latch@;
            let ghost c0 = latch.collected@;
            proof {
                assert(q == before.queue(key_hash));
                Self::lemma_not_in_prefix(*lock, j as int);
                assert(before.owner(key_hash) == s0.owner(key_hash));
                assert(before.owner(key_hash) == Some(who));
                lemma_remove_first(q, key_hash);
                before@.lemma_slot_wf_at(idx as int);
                assert(Self::slot_wf(before.size, before.tok_id@, idx as int, latch));
            }
            let popped = latch.pop_front(key_hash);
            let (v, front) = popped.unwrap();
            // [port, T-slice, T3] `assert_eq!` as the verifier's assertions (the preconditions of the call)
            assert(front == who);
            assert(v == key_hash);
            let ghost q1 = latch@;
            let ghost m_before = mine@;
            let ghost slot_before = latch.toks@@;
            proof {
                // [T2] `who`'s token of the hash returns to the slot
                assert(lock.owned().skip(j as int)[0] == key_hash);
                assert(lock.owned().skip(j as int).contains(key_hash));
                let tracked t = mine.split(ISet::empty().insert(key_hash));
                let ghost tv = t@;
                latch.toks.borrow_mut().combine(t);
                lemma_toks_union_dom(slot_before, tv, latch.toks@@);
                assert forall|h: u64| #[trigger] mine@.dom().contains(h) == (m_before.dom().contains(h) && h != key_hash) by {}
                assert(s0.collected(lock.hashes()[j as int]));
                assert(!lock.hashes().take(j as int).contains(key_hash));
                assert(before.collected(key_hash) == (s0.collected(key_hash) && !lock.hashes().take(j as int).contains(key_hash)));
                assert(before.collected(key_hash));
                assert(c0.contains(key_hash));
            }
            latch.collected = Ghost(c0.remove(key_hash));

            let keep_for_next_cmd = match keep_latches_for_next_cmd {
                Some((_, kl)) => {
                    if ki < kl.required_hashes.len() {
                        let next_keep_hash = kl.required_hashes[ki];
                        proof { Self::lemma_keep_at_or_after(*lock, keep, ki as int, j as int); }
                        assert(next_keep_hash >= key_hash);
                        if next_keep_hash == key_hash {
                            ki += 1;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                None => false,
            };
            proof {
                Self::lemma_keep_index_step(*lock, keep, (ki - (if keep_for_next_cmd { 1int } else { 0int })) as int, j as int, keep_for_next_cmd);
            }

            let ghost wl0 = wakeup_list@;
            let mut new_owner: Option<u64> = None;
            if !keep_for_next_cmd {
                if let Some(wakeup) = latch.get_first_req_by_hash(key_hash) {
                    wakeup_list.push(wakeup);
                    new_owner = Some(wakeup);
                }
            } else {
                let next_cid = keep_latches_for_next_cmd.unwrap().0;
                proof {
                    assert(before.queued(key_hash, next_cid) == s0.queued(key_hash, next_cid));
                    assert(!before.queued(key_hash, next_cid));
                    lemma_push_front_nodup(q1, (key_hash, next_cid));
                }
                latch.push_preemptive(key_hash, next_cid);
            }
            let ghost latch1 = latch;
            put_slot(&mut self.slots, idx, latch);
            proof {
                assert(self.slots@ =~= before.slots@.update(idx as int, latch1));
                let next = if keep is Some { keep.unwrap().0 } else { 0u64 };
                // [T2] the slot stays well formed
                assert(latch1.toks@@.dom() =~= ISet::new(|h: u64| Self::slot_of_size(before.size, h) == idx as int && !latch1.collected@.contains(h)));
                assert forall|h: u64| #[trigger] latch1.collected@.contains(h) implies
                    Self::slot_of_size(before.size, h) == idx as int && first_by_hash(latch1@, h) is Some by {
                    assert(c0.contains(h) && h != key_hash);
                    assert(first_by_hash(q1, h) == first_by_hash(q, h));
                    if keep_for_next_cmd { lemma_first_push_front(q1, (key_hash, next), h); }
                }
                Self::lemma_slot_wf_update(before, *self, idx as int, latch1);
                assert forall|h: u64| #[trigger] self.collected(h) == (s0.collected(h) && !lock.hashes().take(j + 1).contains(h)) by {
                    Self::lemma_take_push_contains(lock.hashes(), j as int, h);
                    assert(before.collected(h) == (s0.collected(h) && !lock.hashes().take(j as int).contains(h)));
                    if before.slot_of(h) == idx as int {
                        assert(before.collected(h) == c0.contains(h));
                        assert(self.collected(h) == latch1.collected@.contains(h));
                        assert(latch1.collected@ == c0.remove(key_hash));
                    } else {
                        assert(self.collected(h) == before.collected(h));
                        assert(h != key_hash);
                    }
                }
                assert forall|h: u64| #[trigger] mine@.dom().contains(h) == hash_set(lock.owned().skip(j + 1)).contains(h) by {
                    Self::lemma_owned_skip(*lock, j as int, h);
                    assert(mine@.dom().contains(h) == (m_before.dom().contains(h) && h != key_hash));
                }
                assert(mine@.dom() =~= hash_set(lock.owned().skip(j + 1)));
                Self::lemma_other_hashes(before, *self, idx as int, key_hash, q1, latch1, keep_for_next_cmd, next);
                assert forall|c: u64| #[trigger] before.queued(key_hash, c) == s0.queued(key_hash, c) by {}
                assert(self.queue(key_hash) == latch1@) by { Self::lemma_slot_update(before, *self, idx as int, latch1); }
                Self::lemma_released_hash(s0, before, *self, keep, who, key_hash, q1, latch1, keep_for_next_cmd);
                Self::lemma_release_step(s0, before, *self, *lock, keep, who, j as int);
                Self::lemma_wakeup_step(before, *self, *lock, keep, wl0, wakeup_list@, j as int, new_owner);
                // [T2-3b] the list so far reads the earlier hashes' fronts, which this step left alone; this step's entry is
                // the new front of its hash (if any, and if the hash is not kept)
                assert forall|m: int| 0 <= m < j implies self.owner(#[trigger] lock.hashes()[m]) == before.owner(lock.hashes()[m]) by {
                    assert(lock.hashes()[m] < key_hash);
                }
                Self::lemma_wake_seq_stable(before, *self, *lock, keep, j as int);
                assert(wakeup_list@ == Self::wake_seq(*self, *lock, keep, j + 1));
            }
            j += 1;
        }
        proof {
            if keep is Some {
                let (next, kl) = keep.unwrap();
                assert forall|k: int| 0 <= k < kl.hashes().len() && lock.owned().contains(#[trigger] kl.hashes()[k]) implies k < ki by {
                    let m = choose|m: int| 0 <= m < lock.owned().len() && lock.owned()[m] == kl.hashes()[k];
                    assert(lock.hashes()[m] == kl.hashes()[k]);
                }
                if ki < kl.hashes().len() {
                    assert(lock.owned().contains(kl.hashes()[ki as int]));
                }
            }
        }
        // [port, T-slice, T3] `assert!(keep_latches_it.next().is_none())`
        match keep_latches_for_next_cmd {
            Some((_, kl)) => { assert(ki == kl.required_hashes.len()); },
            None => {},
        }
        wakeup_list
    }

    /// [T2-4a] As [`LView::wf`] of the view.
    #[verifier::inline]
    pub open spec fn wf(&self) -> bool { self@.wf() }

    /// [T2-4a] As [`LView::slot_of_size`] of the view.
    #[verifier::inline]
    pub open spec fn slot_of_size(size: usize, h: u64) -> int { LView::slot_of_size(size, h) }

    /// [T2-4a] As [`LView::slot_wf`] of the view.
    #[verifier::inline]
    pub open spec fn slot_wf(size: usize, tok_id: Loc, s: int, l: Latch) -> bool { LView::slot_wf(size, tok_id, s, l) }

    /// [T2-4a] As [`LView::collected`] of the view.
    #[verifier::inline]
    pub open spec fn collected(&self, h: u64) -> bool { self@.collected(h) }

    /// [T2-4a] As [`LView::slot_of`] of the view.
    #[verifier::inline]
    pub open spec fn slot_of(&self, h: u64) -> int { self@.slot_of(h) }

    /// [T2-4a] As [`LView::queue`] of the view.
    #[verifier::inline]
    pub open spec fn queue(&self, h: u64) -> Seq<(u64, u64)> { self@.queue(h) }

    /// [T2-4a] As [`LView::owner`] of the view.
    #[verifier::inline]
    pub open spec fn owner(&self, h: u64) -> Option<u64> { self@.owner(h) }

    /// [T2-4a] As [`LView::queued`] of the view.
    #[verifier::inline]
    pub open spec fn queued(&self, h: u64, c: u64) -> bool { self@.queued(h, c) }

    /// [T2-4a] As [`LView::lemma_slot_of`] of the view.
    pub proof fn lemma_slot_of(&self, h: u64)
        requires self.wf(),
        ensures 0 <= self.slot_of(h) < self.size,
    {
        self@.lemma_slot_of(h);
    }

    /// [T2-4a] As [`LView::lock_ok`] of the view.
    #[verifier::inline]
    pub open spec fn lock_ok(&self, lock: Lock, who: u64) -> bool { self@.lock_ok(lock, who) }

    /// [T2-4a] As [`LView::holds`] of the view.
    #[verifier::inline]
    pub open spec fn holds(&self, toks: Toks, lock: Lock) -> bool { self@.holds(toks, lock) }

    /// [T2-4a] As [`LView::lock_ready`] of the view.
    #[verifier::inline]
    pub open spec fn lock_ready(&self, lock: Lock, who: u64) -> bool { self@.lock_ready(lock, who) }

    /// [T2-4a] As [`LView::lock_waiting`] of the view.
    #[verifier::inline]
    pub open spec fn lock_waiting(&self, lock: Lock, who: u64) -> bool { self@.lock_waiting(lock, who) }

    /// [T2-4a] As [`LView::pushed_upto`] of the view.
    #[verifier::inline]
    pub open spec fn pushed_upto(l0: Lock, upto: int, s0: Latches, who: u64, h: u64) -> bool { LView::pushed_upto(l0, upto, s0@, who, h) }

    /// [T2-4a] As [`LView::lemma_pushed_step`] of the view.
    proof fn lemma_pushed_step(l0: Lock, i: int, s0: Latches, who: u64)
        requires l0.wf(), l0.owned_count <= i < l0.hashes().len(),
        ensures
            forall|h: u64| h != l0.hashes()[i] ==> #[trigger] Self::pushed_upto(l0, i + 1, s0, who, h) == Self::pushed_upto(l0, i, s0, who, h),
            Self::pushed_upto(l0, i + 1, s0, who, l0.hashes()[i]) == (s0.owner(l0.hashes()[i]) != Some(who)),
    {
        LView::lemma_pushed_step(l0, i, s0@, who);
    }

    /// [T2-4a] As [`LView::lemma_slot_update`] of the view.
    proof fn lemma_slot_update(before: Latches, after: Latches, idx: int, latch: Latch)
        requires before.wf(), 0 <= idx < before.size, after.slots@ == before.slots@.update(idx, latch), after.size == before.size,
        ensures
            forall|h: u64| #[trigger] after.queue(h) == (if before.slot_of(h) == idx { latch@ } else { before.queue(h) }),
            forall|h: u64| #[trigger] after.slot_of(h) == before.slot_of(h),
    {
        LView::lemma_slot_update(before@, after@, idx, latch);
    }

    /// [T2-4a] As [`LView::lemma_slot_wf_update`] of the view.
    proof fn lemma_slot_wf_update(before: Latches, after: Latches, idx: int, latch: Latch)
        requires
            before.wf(), 0 <= idx < before.size, after.slots@ == before.slots@.update(idx, latch), after.size == before.size,
            after.tok_id == before.tok_id,
            no_dups(latch@), Self::slot_wf(before.size, before.tok_id@, idx, latch),
        ensures
            after.wf(),
            forall|h: u64| #[trigger] after.collected(h) == (if before.slot_of(h) == idx { latch.collected@.contains(h) } else { before.collected(h) }),
    {
        LView::lemma_slot_wf_update(before@, after@, idx, latch);
    }

    /// [T2-4a] As [`LView::lemma_uncollected_if_free`] of the view.
    proof fn lemma_uncollected_if_free(&self, h: u64)
        requires self.wf(), self.owner(h) is None,
        ensures !self.collected(h),
    {
        self@.lemma_uncollected_if_free(h);
    }

    /// [T2-4a] As [`LView::lemma_slot_has_token`] of the view.
    proof fn lemma_slot_has_token(&self, h: u64)
        requires self.wf(), !self.collected(h),
        ensures self.slots@[self.slot_of(h)].toks@@.dom().contains(h),
    {
        self@.lemma_slot_has_token(h);
    }

    /// [T2-4a] As [`LView::kept`] of the view.
    #[verifier::inline]
    pub open spec fn kept(keep: Option<(u64, Lock)>, h: u64) -> bool { LView::kept(keep, h) }

    /// [T2-4a] As [`LView::woken`] of the view.
    #[verifier::inline]
    pub open spec fn woken(&self, lock: Lock, keep: Option<(u64, Lock)>, upto: int, c: u64) -> bool { self@.woken(lock, keep, upto, c) }

    /// [T2-4a] As [`LView::released`] of the view.
    #[verifier::inline]
    pub open spec fn released(s0: Latches, s: Latches, keep: Option<(u64, Lock)>, who: u64, h: u64) -> bool { LView::released(s0@, s@, keep, who, h) }

    /// [T2-4a] As [`LView::processed_ok`] of the view.
    #[verifier::inline]
    pub open spec fn processed_ok(s0: Latches, s: Latches, lock: Lock, keep: Option<(u64, Lock)>, who: u64, j: int) -> bool { LView::processed_ok(s0@, s@, lock, keep, who, j) }

    /// [T2-4a] As [`LView::untouched_ok`] of the view.
    #[verifier::inline]
    pub open spec fn untouched_ok(s0: Latches, s: Latches, lock: Lock, j: int) -> bool { LView::untouched_ok(s0@, s@, lock, j) }

    /// [T2-4a] As [`LView::keep_index_ok`] of the view.
    #[verifier::inline]
    pub open spec fn keep_index_ok(lock: Lock, keep: Option<(u64, Lock)>, ki: int, j: int) -> bool { LView::keep_index_ok(lock, keep, ki, j) }

    /// [T2-4a] As [`LView::wake_seq`] of the view.
    #[verifier::inline]
    pub open spec fn wake_seq(s: Latches, lock: Lock, keep: Option<(u64, Lock)>, j: int) -> Seq<u64> { LView::wake_seq(s@, lock, keep, j) }

    /// [T2-4a] As [`LView::lemma_wake_seq_stable`] of the view.
    pub proof fn lemma_wake_seq_stable(before: Latches, after: Latches, lock: Lock, keep: Option<(u64, Lock)>, j: int)
        requires 0 <= j <= lock.hashes().len(), forall|m: int| 0 <= m < j ==> after.owner(#[trigger] lock.hashes()[m]) == before.owner(lock.hashes()[m]),
        ensures Self::wake_seq(after, lock, keep, j) == Self::wake_seq(before, lock, keep, j),
    {
        LView::lemma_wake_seq_stable(before@, after@, lock, keep, j);
    }

    /// [T2-4a] As [`LView::wake_entry_ok`] of the view.
    #[verifier::inline]
    pub open spec fn wake_entry_ok(s: Latches, lock: Lock, keep: Option<(u64, Lock)>, j: int, c: u64) -> bool { LView::wake_entry_ok(s@, lock, keep, j, c) }

    /// [T2-4a] As [`LView::lemma_wake_seq_entries`] of the view.
    pub proof fn lemma_wake_seq_entries(s: Latches, lock: Lock, keep: Option<(u64, Lock)>, j: int)
        requires 0 <= j <= lock.hashes().len(),
        ensures forall|k: int| 0 <= k < Self::wake_seq(s, lock, keep, j).len() ==>
            Self::wake_entry_ok(s, lock, keep, j, #[trigger] Self::wake_seq(s, lock, keep, j)[k]),
    {
        LView::lemma_wake_seq_entries(s@, lock, keep, j);
    }

    /// [T2-4a] As [`LView::lemma_wake_seq_distinct`] of the view.
    pub proof fn lemma_wake_seq_distinct(s: Latches, lock: Lock, keep: Option<(u64, Lock)>, j: int)
        requires
            lock.wf(), 0 <= j <= lock.hashes().len(),
            forall|m1: int, m2: int| 0 <= m1 < j && 0 <= m2 < j && m1 != m2
                && s.owner(#[trigger] lock.hashes()[m1]) is Some && s.owner(#[trigger] lock.hashes()[m2]) is Some
                ==> s.owner(lock.hashes()[m1]) != s.owner(lock.hashes()[m2]),
        ensures forall|k1: int, k2: int| 0 <= k1 < Self::wake_seq(s, lock, keep, j).len() && 0 <= k2 < Self::wake_seq(s, lock, keep, j).len() && k1 != k2
            ==> Self::wake_seq(s, lock, keep, j)[k1] != Self::wake_seq(s, lock, keep, j)[k2],
    {
        LView::lemma_wake_seq_distinct(s@, lock, keep, j);
    }

    /// [T2-4a] As [`LView::wakeup_ok`] of the view.
    #[verifier::inline]
    pub open spec fn wakeup_ok(s: Latches, lock: Lock, keep: Option<(u64, Lock)>, wl: Seq<u64>, j: int) -> bool { LView::wakeup_ok(s@, lock, keep, wl, j) }

    /// [T2-4a] As [`LView::lemma_take_push_contains`] of the view.
    proof fn lemma_take_push_contains(hs: Seq<u64>, j: int, h: u64)
        requires 0 <= j < hs.len(),
        ensures hs.take(j + 1).contains(h) == (hs.take(j).contains(h) || hs[j] == h),
    {
        LView::lemma_take_push_contains(hs, j, h);
    }

    /// [T2-4a] As [`LView::lemma_other_hashes`] of the view.
    proof fn lemma_other_hashes(before: Latches, after: Latches, idx: int, h: u64, q1: Seq<(u64, u64)>, latch1: Latch, kept: bool, next: u64)
        requires
            before.wf(), 0 <= idx < before.size, idx == before.slot_of(h),
            after.slots@ == before.slots@.update(idx, latch1), after.size == before.size,
            no_dups(before.queue(h)),
            q1 == remove_first(before.queue(h), h),
            kept ==> latch1@ == seq![(h, next)] + q1,
            !kept ==> latch1@ == q1,
        ensures
            forall|h2: u64| h2 != h ==> #[trigger] after.owner(h2) == before.owner(h2),
            forall|h2: u64, c: u64| h2 != h ==> #[trigger] after.queued(h2, c) == before.queued(h2, c),
    {
        LView::lemma_other_hashes(before@, after@, idx, h, q1, latch1, kept, next);
    }

    /// [T2-4a] As [`LView::lemma_released_hash`] of the view.
    proof fn lemma_released_hash(s0: Latches, before: Latches, after: Latches, keep: Option<(u64, Lock)>, who: u64, h: u64,
        q1: Seq<(u64, u64)>, latch1: Latch, kept: bool)
        requires
            before.owner(h) == Some(who), no_dups(before.queue(h)),
            q1 == remove_first(before.queue(h), h),
            forall|c: u64| #[trigger] before.queued(h, c) == s0.queued(h, c),
            after.queue(h) == latch1@,
            kept == Self::kept(keep, h),
            kept ==> latch1@ == seq![(h, keep.unwrap().0)] + q1 && !before.queued(h, keep.unwrap().0) && keep.unwrap().0 != who,
            !kept ==> latch1@ == q1,
        ensures Self::released(s0, after, keep, who, h),
    {
        LView::lemma_released_hash(s0@, before@, after@, keep, who, h, q1, latch1, kept);
    }

    /// [T2-4a] As [`LView::lemma_wakeup_step`] of the view.
    proof fn lemma_wakeup_step(before: Latches, after: Latches, lock: Lock, keep: Option<(u64, Lock)>, wl0: Seq<u64>, wl1: Seq<u64>, j: int, new_owner: Option<u64>)
        requires
            lock.wf(), 0 <= j < lock.owned_count,
            Self::wakeup_ok(before, lock, keep, wl0, j),
            forall|h: u64| h != lock.hashes()[j] ==> #[trigger] after.owner(h) == before.owner(h),
            !Self::kept(keep, lock.hashes()[j]) ==> new_owner == after.owner(lock.hashes()[j]),
            Self::kept(keep, lock.hashes()[j]) ==> new_owner is None,
            wl1 == (if new_owner is Some { wl0.push(new_owner.unwrap()) } else { wl0 }),
        ensures Self::wakeup_ok(after, lock, keep, wl1, j + 1),
    {
        LView::lemma_wakeup_step(before@, after@, lock, keep, wl0, wl1, j, new_owner);
    }

    /// [T2-4a] As [`LView::lemma_release_step`] of the view.
    proof fn lemma_release_step(s0: Latches, before: Latches, after: Latches, lock: Lock, keep: Option<(u64, Lock)>, who: u64, j: int)
        requires
            lock.wf(), 0 <= j < lock.owned_count,
            Self::processed_ok(s0, before, lock, keep, who, j), Self::untouched_ok(s0, before, lock, j),
            forall|h: u64| h != lock.hashes()[j] ==> #[trigger] after.owner(h) == before.owner(h),
            forall|h: u64, c: u64| h != lock.hashes()[j] ==> #[trigger] after.queued(h, c) == before.queued(h, c),
            Self::released(s0, after, keep, who, lock.hashes()[j]),
        ensures
            Self::processed_ok(s0, after, lock, keep, who, j + 1), Self::untouched_ok(s0, after, lock, j + 1),
    {
        LView::lemma_release_step(s0@, before@, after@, lock, keep, who, j);
    }

    /// [T2-4a] As [`LView::lemma_owned_skip`] of the view.
    proof fn lemma_owned_skip(lock: Lock, j: int, h: u64)
        requires lock.wf(), 0 <= j < lock.owned_count,
        ensures lock.owned().skip(j + 1).contains(h) == (lock.owned().skip(j).contains(h) && h != lock.hashes()[j]),
    {
        LView::lemma_owned_skip(lock, j, h);
    }

    /// [T2-4a] As [`LView::lemma_not_in_prefix`] of the view.
    proof fn lemma_not_in_prefix(lock: Lock, j: int)
        requires lock.wf(), 0 <= j < lock.owned_count,
        ensures !lock.hashes().take(j).contains(lock.hashes()[j]),
    {
        LView::lemma_not_in_prefix(lock, j);
    }

    /// [T2-4a] As [`LView::lemma_keep_at_or_after`] of the view.
    proof fn lemma_keep_at_or_after(lock: Lock, keep: Option<(u64, Lock)>, ki: int, j: int)
        requires
            lock.wf(), 0 <= j < lock.owned_count, keep is Some, Self::keep_index_ok(lock, keep, ki, j),
            keep.unwrap().1.wf(),
            forall|k: int| 0 <= k < keep.unwrap().1.hashes().len() ==> lock.owned().contains(#[trigger] keep.unwrap().1.hashes()[k]),
            ki < keep.unwrap().1.hashes().len(),
        ensures keep.unwrap().1.hashes()[ki] >= lock.hashes()[j],
    {
        LView::lemma_keep_at_or_after(lock, keep, ki, j);
    }

    /// [T2-4a] As [`LView::lemma_keep_index_step`] of the view.
    proof fn lemma_keep_index_step(lock: Lock, keep: Option<(u64, Lock)>, ki: int, j: int, consumed: bool)
        requires
            lock.wf(), 0 <= j < lock.owned_count, Self::keep_index_ok(lock, keep, ki, j),
            keep is Some ==> {
                let kl = keep.unwrap().1;
                &&& kl.wf()
                &&& forall|k: int| 0 <= k < kl.hashes().len() ==> lock.owned().contains(#[trigger] kl.hashes()[k])
                &&& consumed == (ki < kl.hashes().len() && kl.hashes()[ki] == lock.hashes()[j])
            },
            keep is None ==> !consumed,
        ensures
            Self::keep_index_ok(lock, keep, ki + (if consumed { 1int } else { 0int }), j + 1),
            consumed == Self::kept(keep, lock.hashes()[j]),
    {
        LView::lemma_keep_index_step(lock, keep, ki, j, consumed);
    }

    /// [T2-4a] As [`LView::keep_view`] of the view.
    #[verifier::inline]
    pub open spec fn keep_view(keep: Option<(u64, &Lock)>) -> Option<(u64, Lock)> { LView::keep_view(keep) }
}

/// [T2] Two token maps of one store are disjoint (the resource's exclusivity, roadmap §3.5): no hash is owned twice,
/// so no key is.
pub proof fn lemma_tokens_disjoint(tracked a: &mut Toks, tracked b: &Toks)
    requires old(a).id() == b.id(),
    ensures a@ == old(a)@, a.id() == old(a).id(), a@.dom().disjoint(b@.dom()),
{
    a.disjoint(b);
}

} // verus!

#[cfg(test)]
mod tests {
    use std::iter::once;

    use super::*;
    // [port, T2, T9-ghost] the ghost token arguments of the tests' calls are `Tracked::assume_new()`

    #[test]
    fn test_wakeup() {
        let mut latches = Latches::new(256, Tracked::assume_new());

        let keys_a = ["k1", "k3", "k5"];
        let mut lock_a = Lock::new(keys_a.iter());
        let keys_b = ["k4", "k5", "k6"];
        let mut lock_b = Lock::new(keys_b.iter());
        let cid_a: u64 = 1;
        let cid_b: u64 = 2;

        // a acquire lock success
        let acquired_a = latches.acquire(&mut lock_a, cid_a, Tracked::assume_new());
        assert!(acquired_a);

        // b acquire lock failed
        let mut acquired_b = latches.acquire(&mut lock_b, cid_b, Tracked::assume_new());
        assert!(!acquired_b);

        // a release lock, and get wakeup list
        let wakeup = latches.release(&lock_a, cid_a, None, Tracked::assume_new());
        assert_eq!(wakeup[0], cid_b);

        // b acquire lock success
        acquired_b = latches.acquire(&mut lock_b, cid_b, Tracked::assume_new());
        assert!(acquired_b);
    }

    #[test]
    fn test_wakeup_by_multi_cmds() {
        let mut latches = Latches::new(256, Tracked::assume_new());

        let keys_a = ["k1", "k2", "k3"];
        let keys_b = ["k4", "k5", "k6"];
        let keys_c = ["k3", "k4"];
        let mut lock_a = Lock::new(keys_a.iter());
        let mut lock_b = Lock::new(keys_b.iter());
        let mut lock_c = Lock::new(keys_c.iter());
        let cid_a: u64 = 1;
        let cid_b: u64 = 2;
        let cid_c: u64 = 3;

        // a acquire lock success
        let acquired_a = latches.acquire(&mut lock_a, cid_a, Tracked::assume_new());
        assert!(acquired_a);

        // b acquire lock success
        let acquired_b = latches.acquire(&mut lock_b, cid_b, Tracked::assume_new());
        assert!(acquired_b);

        // c acquire lock failed, cause a occupied slot 3
        let mut acquired_c = latches.acquire(&mut lock_c, cid_c, Tracked::assume_new());
        assert!(!acquired_c);

        // a release lock, and get wakeup list
        let wakeup = latches.release(&lock_a, cid_a, None, Tracked::assume_new());
        assert_eq!(wakeup[0], cid_c);

        // c acquire lock failed again, cause b occupied slot 4
        acquired_c = latches.acquire(&mut lock_c, cid_c, Tracked::assume_new());
        assert!(!acquired_c);

        // b release lock, and get wakeup list
        let wakeup = latches.release(&lock_b, cid_b, None, Tracked::assume_new());
        assert_eq!(wakeup[0], cid_c);

        // finally c acquire lock success
        acquired_c = latches.acquire(&mut lock_c, cid_c, Tracked::assume_new());
        assert!(acquired_c);
    }

    #[test]
    fn test_wakeup_by_small_latch_slot() {
        let mut latches = Latches::new(5, Tracked::assume_new());

        let keys_a = ["k1", "k2", "k3"];
        let keys_b = ["k6", "k7", "k8"];
        let keys_c = ["k3", "k4"];
        let keys_d = ["k7", "k10"];
        let mut lock_a = Lock::new(keys_a.iter());
        let mut lock_b = Lock::new(keys_b.iter());
        let mut lock_c = Lock::new(keys_c.iter());
        let mut lock_d = Lock::new(keys_d.iter());
        let cid_a: u64 = 1;
        let cid_b: u64 = 2;
        let cid_c: u64 = 3;
        let cid_d: u64 = 4;

        let acquired_a = latches.acquire(&mut lock_a, cid_a, Tracked::assume_new());
        assert!(acquired_a);

        // c acquire lock failed, cause a occupied slot 3
        let mut acquired_c = latches.acquire(&mut lock_c, cid_c, Tracked::assume_new());
        assert!(!acquired_c);

        // b acquire lock success
        let acquired_b = latches.acquire(&mut lock_b, cid_b, Tracked::assume_new());
        assert!(acquired_b);

        // d acquire lock failed, cause a occupied slot 7
        let mut acquired_d = latches.acquire(&mut lock_d, cid_d, Tracked::assume_new());
        assert!(!acquired_d);

        // a release lock, and get wakeup list
        let wakeup = latches.release(&lock_a, cid_a, None, Tracked::assume_new());
        assert_eq!(wakeup[0], cid_c);

        // c acquire lock success
        acquired_c = latches.acquire(&mut lock_c, cid_c, Tracked::assume_new());
        assert!(acquired_c);

        // b release lock, and get wakeup list
        let wakeup = latches.release(&lock_b, cid_b, None, Tracked::assume_new());
        assert_eq!(wakeup[0], cid_d);

        // finally d acquire lock success
        acquired_d = latches.acquire(&mut lock_d, cid_d, Tracked::assume_new());
        assert!(acquired_d);
    }

    fn check_latch_holder(latches: &Latches, key: &[u8], expected_holder_cid: Option<u64>) {
        let hash = Lock::hash(&key);
        let actual_holder = latches.lock_latch(hash).get_first_req_by_hash(hash);
        assert_eq!(actual_holder, expected_holder_cid);
    }

    fn is_latches_empty(latches: &Latches) -> bool {
        for i in 0..(latches.size as u64) {
            if !latches.lock_latch(i).waiting.iter().all(|x| x.is_none()) {
                return false;
            }
        }
        true
    }

    fn test_partially_releasing_impl(size: usize) {
        let mut latches = Latches::new(size, Tracked::assume_new());

        // Single key.
        let key = b"k1";
        let mut lock = Lock::new(once(key));
        assert!(latches.acquire(&mut lock, 1, Tracked::assume_new()));
        assert!(!is_latches_empty(&latches));
        let mut lock2 = Lock::new(once(key));
        let wakeup = latches.release(&lock, 1, Some((2, &lock2)));
        assert!(wakeup.is_empty());
        check_latch_holder(&latches, key, Some(2));
        lock2.force_assume_acquired();
        let wakeup = latches.release(&lock2, 2, None, Tracked::assume_new());
        assert!(wakeup.is_empty());
        assert!(is_latches_empty(&latches));

        // Single key with queueing commands.
        let mut lock = Lock::new(once(key));
        let mut queueing_lock = Lock::new(once(key));
        assert!(latches.acquire(&mut lock, 3, Tracked::assume_new()));
        assert!(!latches.acquire(&mut queueing_lock, 4, Tracked::assume_new()));
        let mut lock2 = Lock::new(once(key));
        let wakeup = latches.release(&lock, 3, Some((5, &lock2)));
        assert!(wakeup.is_empty());
        check_latch_holder(&latches, key, Some(5));
        lock2.force_assume_acquired();
        let wakeup = latches.release(&lock2, 5, None, Tracked::assume_new());
        assert_eq!(wakeup, vec![4u64]);
        assert!(latches.acquire(&mut queueing_lock, 4, Tracked::assume_new()));
        let wakeup = latches.release(&queueing_lock, 4, None, Tracked::assume_new());
        assert!(wakeup.is_empty());
        assert!(is_latches_empty(&latches));

        // Multi keys, keep all.
        let keys = vec![b"k1", b"k2", b"k3", b"k4"];
        let mut lock = Lock::new(keys.iter());
        assert!(latches.acquire(&mut lock, 11, Tracked::assume_new()));
        let mut lock2 = Lock::new(keys.iter());
        let wakeup = latches.release(&lock, 11, Some((12, &lock2)));
        assert!(wakeup.is_empty());
        for &key in &keys {
            check_latch_holder(&latches, key, Some(12));
        }
        assert!(!is_latches_empty(&latches));
        lock2.force_assume_acquired();
        let wakeup = latches.release(&lock2, 12, None, Tracked::assume_new());
        assert!(wakeup.is_empty());
        assert!(is_latches_empty(&latches));

        // Multi keys, keep all, with queueing command.
        let mut lock = Lock::new(keys.iter());
        assert!(latches.acquire(&mut lock, 11, Tracked::assume_new()));
        let mut queueing_locks: Vec<_> = keys.iter().map(|k| Lock::new(once(k))).collect();
        for (cid, lock) in (12..16).zip(queueing_locks.iter_mut()) {
            assert!(!latches.acquire(lock, cid, Tracked::assume_new()));
        }
        let mut lock2 = Lock::new(keys.iter());
        let wakeup = latches.release(&lock, 11, Some((17, &lock2)));
        assert!(wakeup.is_empty());
        for &key in &keys {
            check_latch_holder(&latches, key, Some(17));
        }
        assert!(!is_latches_empty(&latches));
        lock2.force_assume_acquired();
        let mut wakeup = latches.release(&lock2, 17, None, Tracked::assume_new());
        wakeup.sort_unstable();
        // Wake up queueing commands.
        assert_eq!(wakeup, vec![12u64, 13, 14, 15]);
        for (cid, mut lock) in (12..16).zip(queueing_locks) {
            assert!(latches.acquire(&mut lock, cid, Tracked::assume_new()));
            let wakeup = latches.release(&lock, cid, None, Tracked::assume_new());
            assert!(wakeup.is_empty());
        }
        assert!(is_latches_empty(&latches));

        // 4 keys, keep 2 of them.
        for (i1, &k1) in keys[0..3].iter().enumerate() {
            for &k2 in keys[i1 + 1..4].iter() {
                let mut lock = Lock::new(keys.iter());
                assert!(latches.acquire(&mut lock, 21, Tracked::assume_new()));
                let mut lock2 = Lock::new(vec![k1, k2]);
                let wakeup = latches.release(&lock, 21, Some((22, &lock2)));
                assert!(wakeup.is_empty());
                check_latch_holder(&latches, k1, Some(22));
                check_latch_holder(&latches, k2, Some(22));
                lock2.force_assume_acquired();
                let wakeup = latches.release(&lock2, 22, None, Tracked::assume_new());
                assert!(wakeup.is_empty());
                assert!(is_latches_empty(&latches));
            }
        }

        // 4 keys keep 2 of them, with queueing commands.
        for (i1, &k1) in keys[0..3].iter().enumerate() {
            for (i2, &k2) in keys[i1 + 1..4].iter().enumerate() {
                let mut lock = Lock::new(keys.iter());
                assert!(latches.acquire(&mut lock, 21, Tracked::assume_new()));

                let mut queueing_locks: Vec<_> = keys.iter().map(|k| Lock::new(once(k))).collect();
                for (cid, lock) in (22..26).zip(queueing_locks.iter_mut()) {
                    assert!(!latches.acquire(lock, cid, Tracked::assume_new()));
                }

                let mut lock2 = Lock::new(vec![k1, k2]);
                let mut wakeup = latches.release(&lock, 21, Some((27, &lock2)));
                assert_eq!(wakeup.len(), 2);

                // The latch of k1 and k2 is preempted, and queueing locks on the other two keys
                // will be woken up.
                let preempted_cids = vec![(i1 + 22) as u64, (i1 + 1 + i2 + 22) as u64];
                let expected_wakeup_cids: Vec<_> = (22..26u64)
                    .filter(|x| !preempted_cids.contains(x))
                    .collect();
                wakeup.sort_unstable();
                assert_eq!(wakeup, expected_wakeup_cids);

                check_latch_holder(&latches, k1, Some(27));
                check_latch_holder(&latches, k2, Some(27));

                lock2.force_assume_acquired();
                let mut wakeup = latches.release(&lock2, 27, None, Tracked::assume_new());
                wakeup.sort_unstable();
                assert_eq!(wakeup, preempted_cids);

                for (cid, mut lock) in (22..26).zip(queueing_locks) {
                    assert!(latches.acquire(&mut lock, cid, Tracked::assume_new()));
                    let wakeup = latches.release(&lock, cid, None, Tracked::assume_new());
                    assert!(wakeup.is_empty());
                }

                assert!(is_latches_empty(&latches));
            }
        }
    }

    #[test]
    fn test_partially_releasing() {
        test_partially_releasing_impl(256);
        test_partially_releasing_impl(4);
        test_partially_releasing_impl(2);
    }
}

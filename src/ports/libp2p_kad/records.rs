//! Record/publication safety ports of rust-libp2p 4c083786.
//!
//! Source map: behaviour.rs Quorum::eval, put_record/put_record_to,
//! GetRecordRes missing-record cache, and accepted PutRecordRes branch.
//! `accepted_ack` consumes the parent's request/phase/key/value/source acceptance
//! contract. It is not another response correlator. A vote means an accepted RPC
//! acknowledgement, NOT application acceptance, persistence, or a stored replica.
//! Memory admission, filtering, expiry and snapshot maintenance live in the owned
//! sibling modules. Hashing of keys/peer identities remains a host adapter.
//! There is deliberately no read-quorum, winner selection, automatic repair,
//! crash durability, content availability, or unconditional convergence theorem.
use vstd::prelude::*;
use super::model::{Distance, PeerState, ordered, insert_keys, insert_at, lemma_insert};
use super::closest::ordered_impl::find_slot;

#[path = "records_store.rs"]
pub mod memory;
#[path = "records_time.rs"]
pub mod time;
#[path = "records_jobs.rs"]
pub mod jobs;
#[path = "records_expiry.rs"]
pub mod expiry;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quorum { One, Majority, All, N(usize) }

pub open spec fn threshold(q: Quorum, denominator: nat) -> nat {
    if denominator == 0 { 1 } else {
        match q {
            Quorum::One => 1,
            Quorum::Majority => denominator / 2 + 1,
            Quorum::All => denominator,
            Quorum::N(n) => if n < denominator { n as nat } else { denominator },
        }
    }
}

pub fn eval_quorum(q: Quorum, denominator: usize) -> (n: usize)
    requires match q { Quorum::N(n) => n > 0, _ => true },
    ensures n as nat == threshold(q, denominator as nat), n > 0,
        denominator > 0 ==> n <= denominator,
{
    if denominator == 0 { return 1; }
    match q {
        Quorum::One => 1,
        Quorum::Majority => denominator / 2 + 1,
        Quorum::All => denominator,
        Quorum::N(n) => if n < denominator { n } else { denominator },
    }
}

pub struct State {
    pub denominator: nat,
    pub required: nat,
    pub votes: Seq<Distance>,
    pub cache: Seq<Distance>,
    pub cache_bound: nat,
}

pub enum Write {
    Vote { peer: Distance },
    CacheInsert { index: int, distance: Distance },
    CachePop,
}
pub enum Action { AcceptedAck { peer: Distance }, MissingRecord { distance: Distance } }
pub struct Segment { pub writes: Seq<Write>, pub action: Action }

pub open spec fn bounded_cache(cache: Seq<Distance>, key: Distance, bound: nat) -> Seq<Distance> {
    let inserted = insert_keys(cache, key);
    inserted.take(if inserted.len() <= bound { inserted.len() as int } else { bound as int })
}
pub proof fn lemma_cache_insert(cache: Seq<Distance>, key: Distance)
    requires ordered(cache),
    ensures ordered(insert_keys(cache, key)), insert_keys(cache, key).len() <= cache.len() + 1,
        forall|d: Distance| #![auto] insert_keys(cache, key).contains(d) == (cache.contains(d) || d == key),
{
    lemma_insert(cache, Seq::new(cache.len(), |i: int| PeerState::NotContacted), key);
}
pub proof fn lemma_cache_bound(cache: Seq<Distance>, key: Distance, bound: nat)
    requires ordered(cache), cache.len() <= bound,
    ensures ordered(bounded_cache(cache, key, bound)), bounded_cache(cache, key, bound).len() <= bound,
        forall|i: int| #![auto] 0 <= i < bounded_cache(cache, key, bound).len() ==>
            bounded_cache(cache, key, bound)[i] == key || cache.contains(bounded_cache(cache, key, bound)[i]),
{
    lemma_cache_insert(cache, key);
    assert forall|i: int| #![auto] 0 <= i < bounded_cache(cache, key, bound).len() implies
        bounded_cache(cache, key, bound)[i] == key || cache.contains(bounded_cache(cache, key, bound)[i]) by {
        assert(insert_keys(cache, key).contains(insert_keys(cache, key)[i]));
    }
}
pub open spec fn wf(s: State) -> bool {
    s.required > 0 && (s.denominator == 0 || s.required <= s.denominator)
        && s.votes.no_duplicates() && ordered(s.cache) && s.cache.len() <= s.cache_bound
}
pub open spec fn apply(s: State, w: Write) -> State {
    match w {
        Write::Vote { peer } => State { votes: s.votes.push(peer), ..s },
        Write::CacheInsert { index, distance } => State { cache: insert_at(s.cache, index, distance), ..s },
        Write::CachePop => State { cache: s.cache.drop_last(), ..s },
    }
}
pub open spec fn writes(s: State, ws: Seq<Write>) -> State
    decreases ws.len(),
{
    if ws.len() == 0 { s } else { apply(writes(s, ws.drop_last()), ws.last()) }
}
pub open spec fn step(pre: State, post: State, a: Action) -> bool {
    match a {
        Action::AcceptedAck { peer } => !pre.votes.contains(peer)
            && post == State { votes: pre.votes.push(peer), ..pre },
        Action::MissingRecord { distance } => post == State {
            cache: bounded_cache(pre.cache, distance, pre.cache_bound), ..pre },
    }
}
pub open spec fn replay(initial: State, log: Seq<Segment>) -> State
    decreases log.len(),
{
    if log.len() == 0 { initial }
    else { writes(replay(initial, log.drop_last()), log.last().writes) }
}
pub open spec fn log_wf(initial: State, log: Seq<Segment>) -> bool
    decreases log.len(),
{
    if log.len() == 0 { wf(initial) } else {
        log_wf(initial, log.drop_last())
            && step(replay(initial, log.drop_last()), replay(initial, log), log.last().action)
    }
}
pub proof fn preserve(pre: State, post: State, action: Action)
    requires wf(pre), step(pre, post, action),
    ensures wf(post),
{
    match action {
        Action::AcceptedAck { peer } => {},
        Action::MissingRecord { distance } => {
            lemma_cache_bound(pre.cache, distance, pre.cache_bound);
        },
    }
}
pub proof fn replay_wf(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log),
    ensures wf(replay(initial, log)),
    decreases log.len(),
{
    if log.len() > 0 {
        replay_wf(initial, log.drop_last());
        preserve(replay(initial, log.drop_last()), replay(initial, log), log.last().action);
    }
}
pub proof fn prefix(initial: State, log: Seq<Segment>, n: int)
    requires log_wf(initial, log), 0 <= n <= log.len(),
    ensures log_wf(initial, log.take(n)),
    decreases log.len(),
{
    if n == log.len() { assert(log.take(n) =~= log); }
    else {
        assert(log.drop_last().take(n) =~= log.take(n));
        prefix(initial, log.drop_last(), n);
    }
}
pub proof fn theorem_log_refines(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log),
    ensures forall|i: int| 0 <= i < log.len() ==> step(
        replay(initial, log.take(i)), replay(initial, log.take(i + 1)), #[trigger] log[i].action),
        forall|i: int| 0 <= i <= log.len() ==> wf(replay(initial, #[trigger] log.take(i))),
{
    assert forall|i: int| 0 <= i < log.len() implies step(
        replay(initial, log.take(i)), replay(initial, log.take(i + 1)), #[trigger] log[i].action) by {
        prefix(initial, log, i + 1);
        assert(log.take(i + 1).drop_last() =~= log.take(i));
    }
    assert forall|i: int| 0 <= i <= log.len() implies wf(replay(initial, #[trigger] log.take(i))) by {
        prefix(initial, log, i);
        replay_wf(initial, log.take(i));
    }
}

/// Ordered cache entries are target-relative full XOR distances, not vector ranks.
/// The host retains the distance -> PeerId association used for put_record_to.
pub struct Publication {
    pub denominator: usize,
    pub required: usize,
    pub votes: Vec<Distance>,
    pub cache: Vec<Distance>,
    pub cache_bound: usize,
    pub initial: Ghost<State>,
    pub log: Ghost<Seq<Segment>>,
}
impl Publication {
    pub open spec fn state(self) -> State {
        State { denominator: self.denominator as nat, required: self.required as nat,
            votes: self.votes@, cache: self.cache@, cache_bound: self.cache_bound as nat }
    }
    pub open spec fn inv(self) -> bool {
        wf(self.state()) && log_wf(self.initial@, self.log@) && replay(self.initial@, self.log@) == self.state()
    }
    /// Ordinary publication passes configured replication_factor, never the
    /// number of reachable peers. Custom publication passes distinct destinations
    /// in the corrected fork (the original raw-length counterexample is retained).
    pub fn new(q: Quorum, denominator: usize, cache_bound: usize) -> (p: Self)
        requires match q { Quorum::N(n) => n > 0, _ => true },
        ensures p.inv(), p.required as nat == threshold(q, denominator as nat),
            p.denominator == denominator, p.cache_bound == cache_bound,
            p.votes@.len() == 0, p.cache@.len() == 0, p.log@.len() == 0,
    {
        let required = eval_quorum(q, denominator);
        let ghost initial = State { denominator: denominator as nat, required: required as nat,
            votes: Seq::empty(), cache: Seq::empty(), cache_bound: cache_bound as nat };
        Self { denominator, required, votes: Vec::new(), cache: Vec::new(), cache_bound,
            initial: Ghost(initial), log: Ghost(Seq::empty()) }
    }
    proof fn close(&self, pre: State, ws: Seq<Write>, action: Action) -> (log: Seq<Segment>)
        requires log_wf(self.initial@, self.log@),
            replay(self.initial@, self.log@) == pre,
            self.state() == writes(pre, ws), step(pre, self.state(), action),
        ensures wf(self.state()), log_wf(self.initial@, log),
            replay(self.initial@, log) == self.state(),
            log == self.log@.push(Segment { writes: ws, action }),
    {
        replay_wf(self.initial@, self.log@);
        preserve(pre, self.state(), action);
        let ghost log = self.log@.push(Segment { writes: ws, action });
        assert(log.drop_last() =~= self.log@);
        log
    }
    /// Precondition is supplied by the proved callback-accepted guard: only a
    /// matching outstanding request transitioning this peer may call this method.
    pub fn accepted_ack(&mut self, peer: Distance)
        requires old(self).inv(), !old(self).votes@.contains(peer),
        ensures self.inv(), self.initial == old(self).initial,
            self.votes@ == old(self).votes@.push(peer),
            self.cache@ == old(self).cache@,
            self.log@ == old(self).log@.push(Segment {
                writes: seq![Write::Vote { peer }], action: Action::AcceptedAck { peer } }),
    {
        let ghost pre = self.state();
        self.votes.push(peer);
        proof {
            reveal_with_fuel(writes, 4);
            let log = self.close(pre, seq![Write::Vote { peer }], Action::AcceptedAck { peer });
            self.log = Ghost(log);
        }
    }
    pub fn quorum_reached(&self) -> (yes: bool)
        requires self.inv(),
        ensures yes == (self.votes@.len() >= self.required),
            yes ==> self.votes@.no_duplicates() && self.votes@.len() >= self.required && self.required > 0,
    { self.votes.len() >= self.required }

    pub fn missing_record(&mut self, distance: Distance)
        requires old(self).inv(), old(self).cache.len() < usize::MAX,
        ensures self.inv(), self.initial == old(self).initial,
            self.cache@ == bounded_cache(old(self).cache@, distance, self.cache_bound as nat),
            self.cache_bound == old(self).cache_bound,
            self.votes@ == old(self).votes@,
            self.log@.take(old(self).log@.len() as int) == old(self).log@,
            self.log@.len() == old(self).log@.len() + 1,
            forall|i: int| #![auto] 0 <= i < self.cache@.len() ==> self.cache@[i] == distance || old(self).cache@.contains(self.cache@[i]),
    {
        let ghost pre = self.state();
        let i = find_slot(&self.cache, distance);
        let ghost ws = Seq::<Write>::empty();
        if i == self.cache.len() || !self.cache[i].equal(&distance) {
            self.cache.insert(i, distance);
            proof {
                assert(self.cache@ =~= insert_at(pre.cache, i as int, distance));
                ws = ws.push(Write::CacheInsert { index: i as int, distance });
            }
        }
        proof {
            lemma_cache_insert(pre.cache, distance);
            assert(self.cache@ == insert_keys(pre.cache, distance));
        }
        if self.cache.len() > self.cache_bound {
            let ghost before = self.cache@;
            self.cache.pop();
            proof { ws = ws.push(Write::CachePop); assert(self.cache@ == before.drop_last()); }
        }
        proof {
            reveal_with_fuel(writes, 5);
            assert(self.cache@ =~= bounded_cache(pre.cache, distance, pre.cache_bound));
            lemma_cache_bound(pre.cache, distance, pre.cache_bound);
            let log = self.close(pre, ws, Action::MissingRecord { distance });
            self.log = Ghost(log);
            assert(self.log@.take(old(self).log@.len() as int) =~= old(self).log@);
        }
    }
}

} // verus!

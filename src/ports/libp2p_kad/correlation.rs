//! Private-fork QueryPool ID allocation and Behaviour response admission.
//! Public IDs survive continuations; every phase consumes a fresh counter ID.
//! QueryInfo's request variants normalize to Kind without copying payloads.
//! Swarm authenticates the source; the unchanged one-response-per-stream handler
//! transports the locally attached token. Neither property is proved here.
use vstd::prelude::*;

verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Token { pub query: usize, pub generation: usize }

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kind { FindNode, GetProviders, GetRecord, PutRecord, AddProvider, Error }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Disposition { Ignore, FailContact, Accept }

pub struct Context {
    pub token: Token,
    pub kind: Kind,
    pub key: Vec<u8>,
    pub value: Vec<u8>,
}

pub open spec fn matches_body(context: &Context, kind: Kind, key: Seq<u8>, value: Seq<u8>, has_record: bool) -> bool {
    match (context.kind, kind) {
        (Kind::FindNode, Kind::FindNode) => true,
        (Kind::GetProviders, Kind::GetProviders) => true,
        (Kind::GetRecord, Kind::GetRecord) => !has_record || key == context.key@,
        (Kind::PutRecord, Kind::PutRecord) => key == context.key@ && value == context.value@,
        _ => false,
    }
}

pub open spec fn classify_spec(context: &Context, token: Token, kind: Kind,
    key: Seq<u8>, value: Seq<u8>, has_record: bool) -> Disposition
{
    if token != context.token { Disposition::Ignore }
    else if matches_body(context, kind, key, value, has_record) { Disposition::Accept }
    else { Disposition::FailContact }
}

fn bytes_equal(left: &Vec<u8>, right: &Vec<u8>) -> (same: bool)
    ensures same == (left@ == right@),
{
    if left.len() != right.len() { return false; }
    let mut i = 0;
    while i < left.len()
        invariant left.len() == right.len(), i <= left.len(),
            forall|j: int| 0 <= j < i ==> left@[j] == right@[j],
        decreases left.len() - i,
    {
        if left[i] != right[i] { return false; }
        i += 1;
    }
    proof { assert(left@ =~= right@); }
    true
}

/// Same phase check, response-kind match and byte comparisons as the fork's
/// on_connection_handler_event / QueryInfo::matches_response. No payload clones.
pub fn classify(context: &Context, token: Token, kind: Kind,
    key: &Vec<u8>, value: &Vec<u8>, has_record: bool) -> (result: Disposition)
    ensures result == classify_spec(context, token, kind, key@, value@, has_record),
{
    if token.query != context.token.query || token.generation != context.token.generation {
        return Disposition::Ignore;
    }
    let matched = match (context.kind, kind) {
        (Kind::FindNode, Kind::FindNode) => true,
        (Kind::GetProviders, Kind::GetProviders) => true,
        (Kind::GetRecord, Kind::GetRecord) => !has_record || bytes_equal(key, &context.key),
        (Kind::PutRecord, Kind::PutRecord) => bytes_equal(key, &context.key) && bytes_equal(value, &context.value),
        _ => false,
    };
    if matched { Disposition::Accept } else { Disposition::FailContact }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Allocation { pub issued: usize, pub counter_after: usize }

pub struct Allocator {
    pub next: usize,
    pub log: Ghost<Seq<Allocation>>,
}

impl Allocator {
    pub open spec fn inv(&self) -> bool {
        self.log@.len() == self.next as nat
        && forall|i: int| 0 <= i < self.log@.len() ==> #[trigger] self.log@[i].issued == i
            && self.log@[i].counter_after == i + 1
    }

    pub fn new() -> (pool: Self)
        ensures pool.inv(), pool.next == 0,
    {
        Allocator { next: 0, log: Ghost(Seq::empty()) }
    }

    /// The source uses checked_add(...).expect(...): exhaustion is fail-stop,
    /// never ID reuse. This terminating contract excludes exhausted counters.
    pub fn allocate(&mut self) -> (id: usize)
        requires old(self).inv(), old(self).next < usize::MAX,
        ensures self.inv(), id == old(self).next, self.next == id + 1,
            self.log@ == old(self).log@.push(Allocation { issued: id, counter_after: self.next }),
            forall|i: int| #![auto] 0 <= i < old(self).log@.len() ==> old(self).log@[i].issued != id,
    {
        let id = self.next;
        self.next += 1;
        proof {
            self.log = Ghost(self.log@.push(Allocation { issued: id, counter_after: self.next }));
        }
        id
    }
}

/// Every concrete counter write replays as a fresh-ID transition, not wraparound.
pub proof fn theorem_allocation_trace(pool: &Allocator)
    requires pool.inv(),
    ensures
        forall|i: int| 0 <= i < pool.log@.len() ==> #[trigger] pool.log@[i].counter_after == i + 1,
        forall|i: int, j: int| #![auto] 0 <= i < j < pool.log@.len() ==> pool.log@[i].issued != pool.log@[j].issued,
{
    assert forall|i: int| 0 <= i < pool.log@.len() implies
        #[trigger] pool.log@[i].counter_after == i + 1 by {
        assert(pool.log@[i].issued == i);
    };
}

pub proof fn theorem_old_phase_ignored(context: &Context, old_token: Token, kind: Kind,
    key: Seq<u8>, value: Seq<u8>, has_record: bool)
    requires old_token.query == context.token.query, old_token.generation < context.token.generation,
    ensures classify_spec(context, old_token, kind, key, value, has_record) == Disposition::Ignore,
{
}

pub proof fn theorem_accepted_record_bound(context: &Context, token: Token,
    key: Seq<u8>, value: Seq<u8>)
    requires classify_spec(context, token, Kind::GetRecord, key, value, true) == Disposition::Accept,
    ensures token == context.token, context.kind == Kind::GetRecord, key == context.key@,
{
}

pub proof fn theorem_accepted_ack_bound(context: &Context, token: Token,
    key: Seq<u8>, value: Seq<u8>)
    requires classify_spec(context, token, Kind::PutRecord, key, value, false) == Disposition::Accept,
    ensures token == context.token, context.kind == Kind::PutRecord,
        key == context.key@, value == context.value@,
{
}
}

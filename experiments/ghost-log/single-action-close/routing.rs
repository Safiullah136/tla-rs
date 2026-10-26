//! Service-specific meaning of ticket ownership, separate from ledger validity.
use vstd::prelude::*;
use crate::*;
use crate::tickets::{Book, Ticket};

verus! {

pub struct QueryInfo {
    pub request: usize,
    pub at_len: nat,
}

/// An append ticket owns its entry's snapshot and, once sent, that entry's Ack.
pub open spec fn append_job(
    es: Seq<u64>, h: Seq<Record>, b: Book, k: usize, t: Ticket,
) -> bool {
    let ids = b.ids(t);
    &&& 0 < k <= es.len()
    &&& b.open(t)
    &&& (ids.len() == 1 || ids.len() == 2)
    &&& 0 <= ids[0] < h.len()
    &&& h[ids[0]] == Record::Effect(Event::Set(es.take(k as int)))
    &&& (ids.len() == 2 ==> {
        &&& 0 <= ids[1] < h.len()
        &&& h[ids[1]] == Record::Effect(Event::Send(Msg::Ack(k)))
    })
}

/// Retain the actual query argument and the state observed when its reply arose.
pub open spec fn query_job(
    h: Seq<Record>, b: Book, t: Ticket, q: QueryInfo,
) -> bool {
    let ids = b.ids(t);
    &&& b.open(t)
    &&& ids.len() == 1
    &&& 0 <= ids[0] < h.len()
    &&& h[ids[0]] == Record::Effect(Event::Send(Msg::Reply(q.request >= q.at_len)))
    &&& replay(h.take(ids[0])).len() == q.at_len
}

/// Every open ticket has exactly one service purpose, with the corresponding
/// event contents. Book::wf separately enforces occurrence ownership and coverage.
pub open spec fn routing(
    es: Seq<u64>, h: Seq<Record>, b: Book,
    apps: Map<usize, Ticket>, queries: Map<Ticket, QueryInfo>,
) -> bool {
    &&& forall|k: usize| #[trigger] apps.dom().contains(k)
        ==> append_job(es, h, b, k, apps[k])
    &&& forall|t: Ticket| #[trigger] queries.dom().contains(t)
        ==> query_job(h, b, t, queries[t])
    &&& forall|k: usize, j: usize| apps.dom().contains(k) && apps.dom().contains(j)
        && #[trigger] apps[k] == #[trigger] apps[j] ==> k == j
    &&& forall|k: usize| #[trigger] apps.dom().contains(k)
        ==> !queries.dom().contains(apps[k])
    &&& forall|t: Ticket| #[trigger] b.open(t) ==> (
        queries.dom().contains(t)
        || exists|k: usize| apps.dom().contains(k) && apps[k] == t)
}

/// Later appends preserve an earlier entry's complete prefix snapshot.
pub proof fn lemma_frame_append(
    es: Seq<u64>, es2: Seq<u64>, h: Seq<Record>, h2: Seq<Record>,
    b: Book, b2: Book, k: usize, t: Ticket,
)
    requires
        append_job(es, h, b, k, t),
        es.len() <= es2.len(), es2.take(es.len() as int) == es,
        h.len() <= h2.len(), h2.take(h.len() as int) == h,
        b2.open(t), b2.ids(t) == b.ids(t),
    ensures append_job(es2, h2, b2, k, t),
{
    let ids = b.ids(t);
    assert(es2.take(k as int) =~= es.take(k as int));
    assert(h2[ids[0]] == h[ids[0]]);
    if ids.len() == 2 {
        assert(h2[ids[1]] == h[ids[1]]);
    }
}

/// New effects do not change the reply record or its earlier state prefix.
pub proof fn lemma_frame_query(
    h: Seq<Record>, h2: Seq<Record>, b: Book, b2: Book, t: Ticket, q: QueryInfo,
)
    requires
        query_job(h, b, t, q),
        h.len() <= h2.len(), h2.take(h.len() as int) == h,
        b2.open(t), b2.ids(t) == b.ids(t),
    ensures query_job(h2, b2, t, q),
{
    let i = b.ids(t)[0];
    assert(h2[i] == h[i]);
    assert(h2.take(i) =~= h.take(i));
}

} // verus!

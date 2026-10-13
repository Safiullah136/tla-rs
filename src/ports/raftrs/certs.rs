//! [A11, A14 H2] The persistence certificates of a node, as positions of its
//! ghost log. A `Ready` handed to the host is recorded as a mark carrying the
//! Ready's number and the hard state it reports; the certificate at that mark
//! is the log before it, with its replayed state. A report "persisted up to
//! `n`" is recorded as a `Persisted` mark; the durable certificate is the one
//! at the last `Ready` mark that a later `Persisted` mark covers, and the
//! pending ones are the `Ready` marks after it. Nothing is stored beside the
//! log: a certificate is read off it (`cert_at`), and `certs_ok_of`, opaque,
//! says every `Ready` mark sits on a closed, refining, well-formed and routed
//! prefix whose hard state is its state's.
//!
//! Ready numbers restart with the node, so a `Persisted` mark covers only the
//! `Ready` marks before it; a restart records `Ready(0), Persisted(0)` at the
//! end of the previous incarnation's certificate (`new_from_store`).

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, LMark, fully_closed, log_inv, wf as log_wf, routed, replay, init_state};
use crate::protocol::Raft::ghost_log::{log_grows, lemma_log_grows_push, lemma_empty_log_refines, lemma_routed_empty, dangling_opener};
use crate::ports::raftrs::rankidx::rank;
use crate::ports::raftrs::eraftpb::HardState;

verus! {

/// A certificate: the ghost log as of a Ready, its replayed state, the hard
/// state the host persists with it, and the Ready's number (what
/// `on_persist_ready` reports persisted).
// [port, T9] a ghost-only record (spec-typed fields, `pub` for the contracts that read them)
pub struct Cert {
    pub log: Seq<GEntry>, // [port, T9]
    pub view: LState, // [port, T9]
    pub hs: HardState, // [port, T9]
    pub number: u64, // [port, T9]
}

impl Cert {
    /// The certificate of a fresh node: the empty log, the initial state, the zero hard state.
    pub open spec fn empty() -> Cert {
        Cert { log: Seq::<GEntry>::empty(), view: init_state(), hs: HardState { term: 0, vote: 0, commit: 0 }, number: 0 }
    }
}

// ---------------------------------------------------------------
// Marks
// ---------------------------------------------------------------

pub open spec fn ready_mark_of(hs: HardState, number: u64) -> GEntry {
    GEntry::Mark(LMark::Ready { number, term: hs.term, vote: hs.vote, commit: hs.commit })
}

pub open spec fn persisted_mark_of(number: u64) -> GEntry {
    GEntry::Mark(LMark::Persisted(number))
}

pub open spec fn is_ready_mark(e: GEntry) -> bool {
    e is Mark && e->Mark_0 is Ready
}

pub open spec fn is_persisted_mark(e: GEntry) -> bool {
    e is Mark && e->Mark_0 is Persisted
}

pub open spec fn mark_number(e: GEntry) -> u64 {
    match e {
        GEntry::Mark(LMark::Ready { number, .. }) => number,
        GEntry::Mark(LMark::Persisted(n)) => n,
        _ => 0,
    }
}

pub open spec fn mark_hs(e: GEntry) -> HardState {
    match e {
        GEntry::Mark(LMark::Ready { term, vote, commit, .. }) => HardState { term, vote, commit },
        _ => HardState { term: 0, vote: 0, commit: 0 },
    }
}

/// The certificate at position `p` (a `Ready` mark): the log before it.
pub open spec fn cert_at(log: Seq<GEntry>, p: int) -> Cert {
    Cert { log: log.take(p), view: replay(log.take(p)), hs: mark_hs(log[p]), number: mark_number(log[p]) }
}

/// The position of the last `Ready` mark, -1 if none.
pub open spec fn last_ready_pos(log: Seq<GEntry>) -> int
    decreases log.len(),
{
    if log.len() == 0 { -1 } else if is_ready_mark(log.last()) { log.len() - 1 } else { last_ready_pos(log.drop_last()) }
}

pub open spec fn has_ready(log: Seq<GEntry>) -> bool {
    last_ready_pos(log) >= 0
}

/// The last certificate handed out.
pub open spec fn last_cert(log: Seq<GEntry>) -> Cert {
    cert_at(log, last_ready_pos(log))
}

/// A `Ready` mark a later `Persisted` mark covers.
pub open spec fn covered(log: Seq<GEntry>, p: int) -> bool {
    &&& 0 <= p < log.len() && is_ready_mark(log[p])
    &&& exists|q: int| p < q < log.len() && is_persisted_mark(#[trigger] log[q]) && mark_number(log[p]) <= mark_number(log[q])
}

/// The last covered `Ready` mark below `n`, -1 if none.
pub open spec fn durable_pos_upto(log: Seq<GEntry>, n: int) -> int
    decreases n,
{
    if n <= 0 { -1 } else if covered(log, n - 1) { n - 1 } else { durable_pos_upto(log, n - 1) }
}

pub open spec fn durable_pos(log: Seq<GEntry>) -> int {
    durable_pos_upto(log, log.len() as int)
}

/// The durable certificate: what a crash leaves, and what a restart resumes from.
pub open spec fn durable_cert(log: Seq<GEntry>) -> Cert {
    if durable_pos(log) >= 0 { cert_at(log, durable_pos(log)) } else { Cert::empty() }
}

// ---------------------------------------------------------------
// What a certificate is
// ---------------------------------------------------------------

/// A certificate is a closed, refining (for `c`), well-formed, routed ghost log
/// that replays to its recorded state, whose term, vote (ranked in the universe
/// `u`) and commit index are the hard state the host persists with it.
pub open spec fn cert_ok_of(k: Cert, c: LConstants, u: Set<u64>) -> bool {
    &&& fully_closed(k.log)
    &&& log_inv(k.log, c)
    &&& log_wf(k.log)
    &&& routed(k.log)
    &&& replay(k.log) == k.view
    &&& k.view.current_term == k.hs.term as int
    &&& k.view.commit_index == k.hs.commit as int
    &&& k.view.has_voted == (k.hs.vote != 0)
    &&& k.view.voted_for == (if k.hs.vote == 0 { 0int } else { rank(u, k.hs.vote) })
}

/// Every `Ready` mark of the log carries a certificate.
#[verifier::opaque]
pub open spec fn certs_ok_of(c: LConstants, u: Set<u64>, log: Seq<GEntry>) -> bool {
    forall|p: int| 0 <= p < log.len() && is_ready_mark(#[trigger] log[p]) ==> cert_ok_of(cert_at(log, p), c, u)
}

// ---------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------

/// A certificate below the end is unchanged by a push.
pub proof fn lemma_cert_at_push(l: Seq<GEntry>, e: GEntry, p: int)
    requires 0 <= p < l.len(),
    ensures cert_at(l.push(e), p) == cert_at(l, p),
{
    assert(l.push(e).take(p) =~= l.take(p));
    assert(l.push(e)[p] == l[p]);
}

/// A push that is no `Ready` mark keeps the certificates (the automatic form:
/// what lets `inv` survive every ghost helper without a word in each).
pub broadcast proof fn lemma_certs_push_auto(c: LConstants, u: Set<u64>, l: Seq<GEntry>, e: GEntry)
    requires certs_ok_of(c, u, l), !is_ready_mark(e),
    ensures #[trigger] certs_ok_of(c, u, l.push(e)),
{
    reveal(certs_ok_of);
    let l2 = l.push(e);
    assert forall|p: int| 0 <= p < l2.len() && is_ready_mark(#[trigger] l2[p]) implies cert_ok_of(cert_at(l2, p), c, u) by {
        assert(p < l.len()) by { if p == l.len() { assert(l2[p] == e); } }
        assert(l2[p] == l[p]);
        lemma_cert_at_push(l, e, p);
    }
}

/// Recording a `Ready` mark: the caller owes the certificate of the log as it stands.
pub proof fn lemma_certs_push_ready(c: LConstants, u: Set<u64>, l: Seq<GEntry>, hs: HardState, n: u64)
    requires certs_ok_of(c, u, l), cert_ok_of(Cert { log: l, view: replay(l), hs, number: n }, c, u),
    ensures
        certs_ok_of(c, u, l.push(ready_mark_of(hs, n))),
        last_ready_pos(l.push(ready_mark_of(hs, n))) == l.len(),
        last_cert(l.push(ready_mark_of(hs, n))) == (Cert { log: l, view: replay(l), hs, number: n }),
{
    reveal(certs_ok_of);
    let e = ready_mark_of(hs, n);
    let l2 = l.push(e);
    assert(l2.take(l.len() as int) =~= l);
    assert(l2[l.len() as int] == e);
    assert forall|p: int| 0 <= p < l2.len() && is_ready_mark(#[trigger] l2[p]) implies cert_ok_of(cert_at(l2, p), c, u) by {
        if p < l.len() { assert(l2[p] == l[p]); lemma_cert_at_push(l, e, p); }
        else { assert(cert_at(l2, p) == (Cert { log: l, view: replay(l), hs, number: n })); }
    }
    assert(l2.drop_last() =~= l);
}

/// The last `Ready` mark moves only when one is pushed.
pub proof fn lemma_last_ready_push(l: Seq<GEntry>, e: GEntry)
    requires !is_ready_mark(e),
    ensures last_ready_pos(l.push(e)) == last_ready_pos(l), has_ready(l) ==> last_cert(l.push(e)) == last_cert(l),
    decreases l.len(),
{
    assert(l.push(e).drop_last() =~= l);
    if has_ready(l) {
        lemma_last_ready_bounds(l);
        lemma_cert_at_push(l, e, last_ready_pos(l));
    }
}

pub proof fn lemma_last_ready_bounds(l: Seq<GEntry>)
    ensures -1 <= last_ready_pos(l) < l.len(), has_ready(l) ==> is_ready_mark(l[last_ready_pos(l)]),
    decreases l.len(),
{
    if l.len() > 0 && !is_ready_mark(l.last()) {
        lemma_last_ready_bounds(l.drop_last());
        if has_ready(l) { assert(l.drop_last()[last_ready_pos(l)] == l[last_ready_pos(l)]); }
    }
}

/// [A14 H2] What every ghost operation but a `Ready` mark keeps: the last
/// certificate handed out (the frame the Ready and LightReady contracts need).
pub open spec fn marks_kept(l: Seq<GEntry>, l2: Seq<GEntry>) -> bool {
    &&& last_ready_pos(l2) == last_ready_pos(l)
    &&& has_ready(l) ==> last_cert(l2) == last_cert(l)
}

pub broadcast proof fn lemma_marks_kept_push_auto(l: Seq<GEntry>, e: GEntry)
    requires !is_ready_mark(e),
    ensures #[trigger] marks_kept(l, l.push(e)),
{
    lemma_last_ready_push(l, e);
}

pub proof fn lemma_marks_kept_grow(l: Seq<GEntry>, l2: Seq<GEntry>)
    requires log_grows(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark(#[trigger] l2[k]),
    ensures marks_kept(l, l2),
    decreases l2.len() - l.len(),
{
    if l2.len() == l.len() {
        assert(l2.take(l.len() as int) =~= l2);
    } else {
        let l1 = l2.drop_last();
        assert(l1.take(l.len() as int) =~= l2.take(l.len() as int));
        assert forall|k: int| l.len() <= k < l1.len() implies !is_ready_mark(#[trigger] l1[k]) by { assert(l1[k] == l2[k]); }
        lemma_marks_kept_grow(l, l1);
        assert(l2 =~= l1.push(l2.last()));
        lemma_last_ready_push(l1, l2.last());
    }
}

pub proof fn lemma_marks_kept_drop_opener(l0: Seq<GEntry>, l: Seq<GEntry>)
    requires dangling_opener(l, l0),
    ensures marks_kept(l, l0),
{
    lemma_last_ready_push(l0, l.last());
}

/// A `Ready` mark at `k` puts the last one at or past `k`.
pub proof fn lemma_last_ready_ge(l: Seq<GEntry>, k: int)
    requires 0 <= k < l.len(), is_ready_mark(l[k]),
    ensures last_ready_pos(l) >= k,
    decreases l.len(),
{
    if k < l.len() - 1 && !is_ready_mark(l.last()) {
        lemma_last_ready_ge(l.drop_last(), k);
        assert(l.drop_last()[k] == l[k]);
    }
}

/// [A14 L3] Growth that keeps the last certificate adds no `Ready` mark, so it
/// keeps the certificates: the frame a function that records no Ready gives.
pub proof fn lemma_certs_grow_kept(c: LConstants, u: Set<u64>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires certs_ok_of(c, u, l), log_grows(l, l2), marks_kept(l, l2),
    ensures certs_ok_of(c, u, l2),
{
    lemma_last_ready_bounds(l);
    assert forall|k: int| l.len() <= k < l2.len() implies !is_ready_mark(#[trigger] l2[k]) by {
        if is_ready_mark(l2[k]) { lemma_last_ready_ge(l2, k); }
    }
    lemma_certs_grow(c, u, l, l2);
}

/// Any growth that adds no `Ready` mark keeps the certificates (an emission, the
/// accept rewrite).
pub proof fn lemma_certs_grow(c: LConstants, u: Set<u64>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires certs_ok_of(c, u, l), log_grows(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark(#[trigger] l2[k]),
    ensures certs_ok_of(c, u, l2),
{
    reveal(certs_ok_of);
    assert forall|p: int| 0 <= p < l2.len() && is_ready_mark(#[trigger] l2[p]) implies cert_ok_of(cert_at(l2, p), c, u) by {
        assert(p < l.len());
        assert(l2.take(l.len() as int)[p] == l[p]);
        assert(l2.take(p) =~= l.take(p));
        assert(cert_at(l2, p) == cert_at(l, p));
    }
}

/// Rolling a dangling opener back keeps them (`settle`).
pub proof fn lemma_certs_drop_opener(c: LConstants, u: Set<u64>, l0: Seq<GEntry>, l: Seq<GEntry>)
    requires certs_ok_of(c, u, l), dangling_opener(l, l0),
    ensures certs_ok_of(c, u, l0),
{
    reveal(certs_ok_of);
    assert forall|p: int| 0 <= p < l0.len() && is_ready_mark(#[trigger] l0[p]) implies cert_ok_of(cert_at(l0, p), c, u) by {
        assert(l[p] == l0[p]);
        assert(l.take(p) =~= l0.take(p));
        assert(cert_at(l, p) == cert_at(l0, p));
    }
}

/// A fresh node: the empty log carries no certificate yet, and its durable one is the empty certificate.
pub proof fn lemma_certs_empty(c: LConstants, u: Set<u64>)
    ensures certs_ok_of(c, u, Seq::<GEntry>::empty()), cert_ok_of(Cert::empty(), c, u),
{
    reveal(certs_ok_of);
    lemma_empty_log_refines(c);
    lemma_routed_empty();
}

/// The certificates of a certified log's prefix at a `Ready` mark: what a restart hands the next incarnation.
pub proof fn lemma_certs_ok_at(c: LConstants, u: Set<u64>, log: Seq<GEntry>, p: int)
    requires certs_ok_of(c, u, log), 0 <= p < log.len(), is_ready_mark(log[p]),
    ensures cert_ok_of(cert_at(log, p), c, u), certs_ok_of(c, u, log.take(p)),
{
    reveal(certs_ok_of);
    let lp = log.take(p);
    assert forall|q: int| 0 <= q < lp.len() && is_ready_mark(#[trigger] lp[q]) implies cert_ok_of(cert_at(lp, q), c, u) by {
        assert(lp[q] == log[q]);
        assert(lp.take(q) =~= log.take(q));
        assert(cert_at(lp, q) == cert_at(log, q));
    }
}

/// The durable certificate is one of the log's, or the empty one.
pub proof fn lemma_durable_cert_ok(c: LConstants, u: Set<u64>, log: Seq<GEntry>)
    requires certs_ok_of(c, u, log),
    ensures cert_ok_of(durable_cert(log), c, u),
{
    lemma_durable_pos_bounds(log, log.len() as int);
    if durable_pos(log) >= 0 {
        lemma_certs_ok_at(c, u, log, durable_pos(log));
    } else {
        lemma_certs_empty(c, u);
    }
}

pub proof fn lemma_durable_pos_bounds(log: Seq<GEntry>, n: int)
    requires 0 <= n <= log.len(),
    ensures -1 <= durable_pos_upto(log, n) < n, durable_pos_upto(log, n) >= 0 ==> covered(log, durable_pos_upto(log, n)),
    decreases n,
{
    if n > 0 && !covered(log, n - 1) { lemma_durable_pos_bounds(log, n - 1); }
}

/// [A11] A restart's log: the previous certificate, a covered `Ready(0)` mark
/// right after it, then entries that are no `Ready` marks. Its durable
/// certificate is the previous one.
pub proof fn lemma_durable_pos_restart(prev: Seq<GEntry>, hs: HardState, log: Seq<GEntry>)
    requires
        log.len() >= prev.len() + 2,
        log.take(prev.len() as int) == prev,
        log[prev.len() as int] == ready_mark_of(hs, 0),
        log[prev.len() as int + 1] == persisted_mark_of(0),
        forall|k: int| prev.len() + 2 <= k < log.len() ==> !is_ready_mark(#[trigger] log[k]),
    ensures durable_pos(log) == prev.len(), durable_cert(log).log == prev, durable_cert(log).hs == hs,
{
    let p = prev.len() as int;
    assert(covered(log, p)) by {
        assert(is_persisted_mark(log[p + 1]) && mark_number(log[p]) <= mark_number(log[p + 1]));
    }
    assert forall|k: int| p + 1 <= k < log.len() implies !is_ready_mark(#[trigger] log[k]) by {
        if k == p + 1 { assert(log[k] == persisted_mark_of(0)); }
    }
    lemma_durable_pos_upto_from(log, log.len() as int, p);
}

/// Below `n`, with `p` covered and no `Ready` mark in `(p, n)`, the last covered mark is `p`.
proof fn lemma_durable_pos_upto_from(log: Seq<GEntry>, n: int, p: int)
    requires covered(log, p), p < n <= log.len(), forall|k: int| p + 1 <= k < n ==> !is_ready_mark(#[trigger] log[k]),
    ensures durable_pos_upto(log, n) == p,
    decreases n,
{
    if n - 1 > p {
        assert(!covered(log, n - 1)) by { if covered(log, n - 1) { assert(is_ready_mark(log[n - 1])); } }
        lemma_durable_pos_upto_from(log, n - 1, p);
    }
}

} // verus!

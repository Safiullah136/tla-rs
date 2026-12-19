//! [A14 T1] Certificates as positions in the log, for any protocol whose marks say
//! which of them is a `Ready` (a state handed to the host with a durable summary and
//! a number) and which a `Persisted` (a number the host reports persisted).
//!
//! A certificate is the log before a `Ready` mark, with its replayed state, the
//! durable summary the mark carries, and the mark's number. `certs_ok` says every
//! `Ready` mark of the log carries one that passes `cert_ok`: closed, refining, and
//! what the protocol itself asks of it (`CertProtocol::cert_local_ok`). The lemmas
//! say how the certificates survive every way a log grows: a push that is no `Ready`
//! mark, a `Ready` mark whose certificate the caller owes, growth by several entries
//! with no `Ready` among them, and the rollback of a dangling opener. `durable_cert`
//! is the last `Ready` mark a later `Persisted` mark covers: what a crash leaves.
//!
//! The bodies come from raft-rs's `certs.rs` (A14 H2), generalized; that module is
//! now the Raft instance of this one.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay, fully_closed, log_inv, log_grows, dangling_opener, lemma_empty_log_refines};

verus! {

/// What a protocol with certificates supplies beyond `LogProtocol`.
pub trait CertProtocol: LogProtocol {
    /// What a `Ready` mark carries besides its number: the summary the host persists
    /// with it (Raft: the hard state).
    type Durable;
    /// The context a certificate is judged in beyond the constants (Raft: the id universe).
    type Ctx;

    /// A `Ready` mark: its number and its durable summary.
    spec fn ready_mark(m: Self::Mark) -> Option<(u64, Self::Durable)>;
    /// A `Persisted` mark: the number the host reports persisted.
    spec fn persisted_mark(m: Self::Mark) -> Option<u64>;
    /// The durable summary of a node that never handed out a `Ready`.
    spec fn init_durable() -> Self::Durable;
    /// The protocol's own conditions on a certificate: the shape of its log, and the
    /// agreement of its state with the durable summary.
    spec fn cert_local_ok(log: Seq<Entry<Self>>, view: Self::State, d: Self::Durable, c: Self::Consts, ctx: Self::Ctx) -> bool;

    /// The fresh node's certificate passes them.
    proof fn lemma_cert_local_empty(c: Self::Consts, ctx: Self::Ctx)
        ensures Self::cert_local_ok(Seq::<Entry<Self>>::empty(), Self::init(), Self::init_durable(), c, ctx);
}

/// A certificate: the log as of a `Ready`, its replayed state, the durable summary
/// the host persists with it, and the `Ready`'s number.
pub struct Cert<P: CertProtocol> {
    pub log: Seq<Entry<P>>,
    pub view: P::State,
    pub durable: P::Durable,
    pub number: u64,
}

impl<P: CertProtocol> Cert<P> {
    /// The certificate of a fresh node: the empty log, the initial state, the initial summary.
    pub open spec fn empty() -> Cert<P> {
        Cert { log: Seq::<Entry<P>>::empty(), view: P::init(), durable: P::init_durable(), number: 0 }
    }
}

// ---------------------------------------------------------------
// Marks
// ---------------------------------------------------------------

pub open spec fn is_ready_mark<P: CertProtocol>(e: Entry<P>) -> bool {
    crate::protocol::ghost_log_core::is_mark(e) && P::ready_mark(crate::protocol::ghost_log_core::mark_of(e)) is Some
}

pub open spec fn is_persisted_mark<P: CertProtocol>(e: Entry<P>) -> bool {
    crate::protocol::ghost_log_core::is_mark(e) && P::persisted_mark(crate::protocol::ghost_log_core::mark_of(e)) is Some
}

pub open spec fn mark_number<P: CertProtocol>(e: Entry<P>) -> u64 {
    if is_ready_mark::<P>(e) { P::ready_mark(crate::protocol::ghost_log_core::mark_of(e)).unwrap().0 }
    else if is_persisted_mark::<P>(e) { P::persisted_mark(crate::protocol::ghost_log_core::mark_of(e)).unwrap() }
    else { 0 }
}

pub open spec fn mark_durable<P: CertProtocol>(e: Entry<P>) -> P::Durable {
    if is_ready_mark::<P>(e) { P::ready_mark(crate::protocol::ghost_log_core::mark_of(e)).unwrap().1 } else { P::init_durable() }
}

/// The certificate at position `p` (a `Ready` mark): the log before it.
pub open spec fn cert_at<P: CertProtocol>(log: Seq<Entry<P>>, p: int) -> Cert<P> {
    Cert { log: log.take(p), view: replay::<P>(log.take(p)), durable: mark_durable::<P>(log[p]), number: mark_number::<P>(log[p]) }
}

/// The position of the last `Ready` mark, -1 if none.
pub open spec fn last_ready_pos<P: CertProtocol>(log: Seq<Entry<P>>) -> int
    decreases log.len(),
{
    if log.len() == 0 { -1 } else if is_ready_mark::<P>(log.last()) { log.len() - 1 } else { last_ready_pos::<P>(log.drop_last()) }
}

pub open spec fn has_ready<P: CertProtocol>(log: Seq<Entry<P>>) -> bool {
    last_ready_pos::<P>(log) >= 0
}

/// The last certificate handed out.
pub open spec fn last_cert<P: CertProtocol>(log: Seq<Entry<P>>) -> Cert<P> {
    cert_at::<P>(log, last_ready_pos::<P>(log))
}

/// A `Ready` mark a later `Persisted` mark covers.
pub open spec fn covered<P: CertProtocol>(log: Seq<Entry<P>>, p: int) -> bool {
    &&& 0 <= p < log.len() && is_ready_mark::<P>(log[p])
    &&& exists|q: int| p < q < log.len() && is_persisted_mark::<P>(#[trigger] log[q]) && mark_number::<P>(log[p]) <= mark_number::<P>(log[q])
}

/// The last covered `Ready` mark below `n`, -1 if none.
pub open spec fn durable_pos_upto<P: CertProtocol>(log: Seq<Entry<P>>, n: int) -> int
    decreases n,
{
    if n <= 0 { -1 } else if covered::<P>(log, n - 1) { n - 1 } else { durable_pos_upto::<P>(log, n - 1) }
}

pub open spec fn durable_pos<P: CertProtocol>(log: Seq<Entry<P>>) -> int {
    durable_pos_upto::<P>(log, log.len() as int)
}

/// The durable certificate: what a crash leaves, and what a restart resumes from.
pub open spec fn durable_cert<P: CertProtocol>(log: Seq<Entry<P>>) -> Cert<P> {
    if durable_pos::<P>(log) >= 0 { cert_at::<P>(log, durable_pos::<P>(log)) } else { Cert::<P>::empty() }
}

// ---------------------------------------------------------------
// What a certificate is
// ---------------------------------------------------------------

/// A certificate is a closed, refining (for `c`) log that replays to its recorded
/// state and passes the protocol's own conditions for the context `ctx`.
pub open spec fn cert_ok<P: CertProtocol>(k: Cert<P>, c: P::Consts, ctx: P::Ctx) -> bool {
    &&& fully_closed::<P>(k.log)
    &&& log_inv::<P>(k.log, c)
    &&& replay::<P>(k.log) == k.view
    &&& P::cert_local_ok(k.log, k.view, k.durable, c, ctx)
}

/// Every `Ready` mark of the log carries a certificate.
#[verifier::opaque]
pub open spec fn certs_ok<P: CertProtocol>(c: P::Consts, ctx: P::Ctx, log: Seq<Entry<P>>) -> bool {
    forall|p: int| 0 <= p < log.len() && is_ready_mark::<P>(#[trigger] log[p]) ==> cert_ok::<P>(cert_at::<P>(log, p), c, ctx)
}

// ---------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------

/// A certificate below the end is unchanged by a push.
pub proof fn lemma_cert_at_push<P: CertProtocol>(l: Seq<Entry<P>>, e: Entry<P>, p: int)
    requires 0 <= p < l.len(),
    ensures cert_at::<P>(l.push(e), p) == cert_at::<P>(l, p),
{
    assert(l.push(e).take(p) =~= l.take(p));
    assert(l.push(e)[p] == l[p]);
}

/// A push that is no `Ready` mark keeps the certificates (the automatic form:
/// what lets an invariant survive every ghost helper without a word in each).
pub broadcast proof fn lemma_certs_push_auto<P: CertProtocol>(c: P::Consts, ctx: P::Ctx, l: Seq<Entry<P>>, e: Entry<P>)
    requires certs_ok::<P>(c, ctx, l), !is_ready_mark::<P>(e),
    ensures #[trigger] certs_ok::<P>(c, ctx, l.push(e)),
{
    reveal(certs_ok);
    let l2 = l.push(e);
    assert forall|p: int| 0 <= p < l2.len() && is_ready_mark::<P>(#[trigger] l2[p]) implies cert_ok::<P>(cert_at::<P>(l2, p), c, ctx) by {
        assert(p < l.len()) by { if p == l.len() { assert(l2[p] == e); } }
        assert(l2[p] == l[p]);
        lemma_cert_at_push::<P>(l, e, p);
    }
}

/// Recording a `Ready` mark `e` (number `n`, summary `d`): the caller owes the
/// certificate of the log as it stands.
pub proof fn lemma_certs_push_ready<P: CertProtocol>(c: P::Consts, ctx: P::Ctx, l: Seq<Entry<P>>, e: Entry<P>, n: u64, d: P::Durable)
    requires
        crate::protocol::ghost_log_core::is_mark(e), P::ready_mark(crate::protocol::ghost_log_core::mark_of(e)) == Some((n, d)),
        certs_ok::<P>(c, ctx, l), cert_ok::<P>(Cert { log: l, view: replay::<P>(l), durable: d, number: n }, c, ctx),
    ensures
        certs_ok::<P>(c, ctx, l.push(e)),
        last_ready_pos::<P>(l.push(e)) == l.len(),
        last_cert::<P>(l.push(e)) == (Cert::<P> { log: l, view: replay::<P>(l), durable: d, number: n }),
{
    reveal(certs_ok);
    let l2 = l.push(e);
    assert(l2.take(l.len() as int) =~= l);
    assert(l2[l.len() as int] == e);
    assert(is_ready_mark::<P>(e) && mark_number::<P>(e) == n && mark_durable::<P>(e) == d);
    assert forall|p: int| 0 <= p < l2.len() && is_ready_mark::<P>(#[trigger] l2[p]) implies cert_ok::<P>(cert_at::<P>(l2, p), c, ctx) by {
        if p < l.len() { assert(l2[p] == l[p]); lemma_cert_at_push::<P>(l, e, p); }
        else { assert(cert_at::<P>(l2, p) == (Cert::<P> { log: l, view: replay::<P>(l), durable: d, number: n })); }
    }
    assert(l2.drop_last() =~= l);
}

/// The last `Ready` mark moves only when one is pushed.
pub proof fn lemma_last_ready_push<P: CertProtocol>(l: Seq<Entry<P>>, e: Entry<P>)
    requires !is_ready_mark::<P>(e),
    ensures last_ready_pos::<P>(l.push(e)) == last_ready_pos::<P>(l), has_ready::<P>(l) ==> last_cert::<P>(l.push(e)) == last_cert::<P>(l),
    decreases l.len(),
{
    assert(l.push(e).drop_last() =~= l);
    if has_ready::<P>(l) {
        lemma_last_ready_bounds::<P>(l);
        lemma_cert_at_push::<P>(l, e, last_ready_pos::<P>(l));
    }
}

pub proof fn lemma_last_ready_bounds<P: CertProtocol>(l: Seq<Entry<P>>)
    ensures -1 <= last_ready_pos::<P>(l) < l.len(), has_ready::<P>(l) ==> is_ready_mark::<P>(l[last_ready_pos::<P>(l)]),
    decreases l.len(),
{
    if l.len() > 0 && !is_ready_mark::<P>(l.last()) {
        lemma_last_ready_bounds::<P>(l.drop_last());
        if has_ready::<P>(l) { assert(l.drop_last()[last_ready_pos::<P>(l)] == l[last_ready_pos::<P>(l)]); }
    }
}

/// What every ghost operation but a `Ready` mark keeps: the last certificate
/// handed out (the frame a host-boundary contract needs).
pub open spec fn marks_kept<P: CertProtocol>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>) -> bool {
    &&& last_ready_pos::<P>(l2) == last_ready_pos::<P>(l)
    &&& has_ready::<P>(l) ==> last_cert::<P>(l2) == last_cert::<P>(l)
}

pub broadcast proof fn lemma_marks_kept_push_auto<P: CertProtocol>(l: Seq<Entry<P>>, e: Entry<P>)
    requires !is_ready_mark::<P>(e),
    ensures #[trigger] marks_kept::<P>(l, l.push(e)),
{
    lemma_last_ready_push::<P>(l, e);
}

pub proof fn lemma_marks_kept_grow<P: CertProtocol>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>)
    requires log_grows::<P>(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark::<P>(#[trigger] l2[k]),
    ensures marks_kept::<P>(l, l2),
    decreases l2.len() - l.len(),
{
    if l2.len() == l.len() {
        assert(l2.take(l.len() as int) =~= l2);
    } else {
        let l1 = l2.drop_last();
        assert(l1.take(l.len() as int) =~= l2.take(l.len() as int));
        assert forall|k: int| l.len() <= k < l1.len() implies !is_ready_mark::<P>(#[trigger] l1[k]) by { assert(l1[k] == l2[k]); }
        lemma_marks_kept_grow::<P>(l, l1);
        assert(l2 =~= l1.push(l2.last()));
        lemma_last_ready_push::<P>(l1, l2.last());
    }
}

pub proof fn lemma_marks_kept_drop_opener<P: CertProtocol>(l0: Seq<Entry<P>>, l: Seq<Entry<P>>)
    requires dangling_opener::<P>(l, l0),
    ensures marks_kept::<P>(l, l0),
{
    lemma_last_ready_push::<P>(l0, l.last());
}

/// A `Ready` mark at `k` puts the last one at or past `k`.
pub proof fn lemma_last_ready_ge<P: CertProtocol>(l: Seq<Entry<P>>, k: int)
    requires 0 <= k < l.len(), is_ready_mark::<P>(l[k]),
    ensures last_ready_pos::<P>(l) >= k,
    decreases l.len(),
{
    if k < l.len() - 1 && !is_ready_mark::<P>(l.last()) {
        lemma_last_ready_ge::<P>(l.drop_last(), k);
        assert(l.drop_last()[k] == l[k]);
    }
}

/// Growth that keeps the last certificate adds no `Ready` mark, so it keeps the
/// certificates: the frame a function that records no `Ready` gives.
pub proof fn lemma_certs_grow_kept<P: CertProtocol>(c: P::Consts, ctx: P::Ctx, l: Seq<Entry<P>>, l2: Seq<Entry<P>>)
    requires certs_ok::<P>(c, ctx, l), log_grows::<P>(l, l2), marks_kept::<P>(l, l2),
    ensures certs_ok::<P>(c, ctx, l2),
{
    lemma_last_ready_bounds::<P>(l);
    assert forall|k: int| l.len() <= k < l2.len() implies !is_ready_mark::<P>(#[trigger] l2[k]) by {
        if is_ready_mark::<P>(l2[k]) { lemma_last_ready_ge::<P>(l2, k); }
    }
    lemma_certs_grow::<P>(c, ctx, l, l2);
}

/// Any growth that adds no `Ready` mark keeps the certificates.
pub proof fn lemma_certs_grow<P: CertProtocol>(c: P::Consts, ctx: P::Ctx, l: Seq<Entry<P>>, l2: Seq<Entry<P>>)
    requires certs_ok::<P>(c, ctx, l), log_grows::<P>(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark::<P>(#[trigger] l2[k]),
    ensures certs_ok::<P>(c, ctx, l2),
{
    reveal(certs_ok);
    assert forall|p: int| 0 <= p < l2.len() && is_ready_mark::<P>(#[trigger] l2[p]) implies cert_ok::<P>(cert_at::<P>(l2, p), c, ctx) by {
        assert(p < l.len());
        assert(l2.take(l.len() as int)[p] == l[p]);
        assert(l2.take(p) =~= l.take(p));
        assert(cert_at::<P>(l2, p) == cert_at::<P>(l, p));
    }
}

/// Rolling a dangling opener back keeps them.
pub proof fn lemma_certs_drop_opener<P: CertProtocol>(c: P::Consts, ctx: P::Ctx, l0: Seq<Entry<P>>, l: Seq<Entry<P>>)
    requires certs_ok::<P>(c, ctx, l), dangling_opener::<P>(l, l0),
    ensures certs_ok::<P>(c, ctx, l0),
{
    reveal(certs_ok);
    assert forall|p: int| 0 <= p < l0.len() && is_ready_mark::<P>(#[trigger] l0[p]) implies cert_ok::<P>(cert_at::<P>(l0, p), c, ctx) by {
        assert(l[p] == l0[p]);
        assert(l.take(p) =~= l0.take(p));
        assert(cert_at::<P>(l, p) == cert_at::<P>(l0, p));
    }
}

/// A fresh node: the empty log carries no certificate yet, and its durable one is the empty certificate.
pub proof fn lemma_certs_empty<P: CertProtocol>(c: P::Consts, ctx: P::Ctx)
    ensures certs_ok::<P>(c, ctx, Seq::<Entry<P>>::empty()), cert_ok::<P>(Cert::<P>::empty(), c, ctx),
{
    reveal(certs_ok);
    lemma_empty_log_refines::<P>(c);
    P::lemma_cert_local_empty(c, ctx);
}

/// The certificates of a certified log's prefix at a `Ready` mark: what a restart hands the next incarnation.
pub proof fn lemma_certs_ok_at<P: CertProtocol>(c: P::Consts, ctx: P::Ctx, log: Seq<Entry<P>>, p: int)
    requires certs_ok::<P>(c, ctx, log), 0 <= p < log.len(), is_ready_mark::<P>(log[p]),
    ensures cert_ok::<P>(cert_at::<P>(log, p), c, ctx), certs_ok::<P>(c, ctx, log.take(p)),
{
    reveal(certs_ok);
    let lp = log.take(p);
    assert forall|q: int| 0 <= q < lp.len() && is_ready_mark::<P>(#[trigger] lp[q]) implies cert_ok::<P>(cert_at::<P>(lp, q), c, ctx) by {
        assert(lp[q] == log[q]);
        assert(lp.take(q) =~= log.take(q));
        assert(cert_at::<P>(lp, q) == cert_at::<P>(log, q));
    }
}

/// The durable certificate is one of the log's, or the empty one.
pub proof fn lemma_durable_cert_ok<P: CertProtocol>(c: P::Consts, ctx: P::Ctx, log: Seq<Entry<P>>)
    requires certs_ok::<P>(c, ctx, log),
    ensures cert_ok::<P>(durable_cert::<P>(log), c, ctx),
{
    lemma_durable_pos_bounds::<P>(log, log.len() as int);
    if durable_pos::<P>(log) >= 0 {
        lemma_certs_ok_at::<P>(c, ctx, log, durable_pos::<P>(log));
    } else {
        lemma_certs_empty::<P>(c, ctx);
    }
}

pub proof fn lemma_durable_pos_bounds<P: CertProtocol>(log: Seq<Entry<P>>, n: int)
    requires 0 <= n <= log.len(),
    ensures -1 <= durable_pos_upto::<P>(log, n) < n, durable_pos_upto::<P>(log, n) >= 0 ==> covered::<P>(log, durable_pos_upto::<P>(log, n)),
    decreases n,
{
    if n > 0 && !covered::<P>(log, n - 1) { lemma_durable_pos_bounds::<P>(log, n - 1); }
}

/// [B45] A covered `Ready` mark lies at or below the durable position.
pub proof fn lemma_durable_pos_ge<P: CertProtocol>(log: Seq<Entry<P>>, n: int, q: int)
    requires covered::<P>(log, q), q < n <= log.len(),
    ensures durable_pos_upto::<P>(log, n) >= q,
    decreases n,
{
    if !covered::<P>(log, n - 1) {
        lemma_durable_pos_ge::<P>(log, n - 1, q);
    }
}

/// [B45] Growth keeps a covered mark covered.
pub proof fn lemma_covered_grow<P: CertProtocol>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>, p: int)
    requires log_grows::<P>(l, l2), covered::<P>(l, p),
    ensures covered::<P>(l2, p),
{
    let q = choose|q: int| p < q < l.len() && is_persisted_mark::<P>(#[trigger] l[q]) && mark_number::<P>(l[p]) <= mark_number::<P>(l[q]);
    assert(l2.take(l.len() as int)[q] == l[q] && l2.take(l.len() as int)[p] == l[p]);
}

/// [B45] Growth that adds no `Ready` mark moves the durable position only forward, onto a mark of the old log.
pub proof fn lemma_durable_pos_grow<P: CertProtocol>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>)
    requires log_grows::<P>(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark::<P>(#[trigger] l2[k]),
    ensures
        durable_pos::<P>(l2) >= durable_pos::<P>(l),
        durable_pos::<P>(l2) < l.len(),
        durable_pos::<P>(l2) >= 0 ==> is_ready_mark::<P>(l[durable_pos::<P>(l2)]) && l2[durable_pos::<P>(l2)] == l[durable_pos::<P>(l2)],
{
    lemma_durable_pos_bounds::<P>(l, l.len() as int);
    lemma_durable_pos_bounds::<P>(l2, l2.len() as int);
    let d = durable_pos::<P>(l);
    let d2 = durable_pos::<P>(l2);
    if d >= 0 {
        lemma_covered_grow::<P>(l, l2, d);
        lemma_durable_pos_ge::<P>(l2, l2.len() as int, d);
    }
    if d2 >= 0 {
        assert(is_ready_mark::<P>(l2[d2]));
        assert(d2 < l.len());
        assert(l2.take(l.len() as int)[d2] == l[d2]);
    }
}

/// [B45] A push that is no mark keeps the durable position.
pub proof fn lemma_durable_pos_push_plain<P: CertProtocol>(l: Seq<Entry<P>>, e: Entry<P>)
    requires !is_ready_mark::<P>(e), !is_persisted_mark::<P>(e),
    ensures durable_pos::<P>(l.push(e)) == durable_pos::<P>(l),
{
    let l2 = l.push(e);
    assert forall|p: int| 0 <= p < l.len() implies (covered::<P>(l2, p) <==> covered::<P>(l, p)) by {
        if covered::<P>(l2, p) {
            let q = choose|q: int| p < q < l2.len() && is_persisted_mark::<P>(#[trigger] l2[q]) && mark_number::<P>(l2[p]) <= mark_number::<P>(l2[q]);
            assert(q < l.len());
            assert(l2[q] == l[q] && l2[p] == l[p]);
        }
        if covered::<P>(l, p) {
            let q = choose|q: int| p < q < l.len() && is_persisted_mark::<P>(#[trigger] l[q]) && mark_number::<P>(l[p]) <= mark_number::<P>(l[q]);
            assert(l2[q] == l[q] && l2[p] == l[p]);
        }
    }
    assert(!covered::<P>(l2, l.len() as int));
    lemma_durable_pos_upto_same::<P>(l, l2, l.len() as int);
}

/// Below `n`, two logs with the same covered marks have the same durable position.
proof fn lemma_durable_pos_upto_same<P: CertProtocol>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>, n: int)
    requires n <= l.len(), forall|p: int| 0 <= p < l.len() ==> (covered::<P>(l2, p) <==> covered::<P>(l, p)),
    ensures durable_pos_upto::<P>(l2, n) == durable_pos_upto::<P>(l, n),
    decreases n,
{
    if n > 0 && !covered::<P>(l, n - 1) {
        lemma_durable_pos_upto_same::<P>(l, l2, n - 1);
    }
}

/// A restart's log: the previous certificate, a `Ready` mark (number 0, summary
/// `d`) right after it covered by a `Persisted` mark, then entries that are no
/// `Ready` marks. Its durable certificate is the previous one, with summary `d`.
pub proof fn lemma_durable_pos_restart<P: CertProtocol>(prev: Seq<Entry<P>>, d: P::Durable, log: Seq<Entry<P>>)
    requires
        log.len() >= prev.len() + 2,
        log.take(prev.len() as int) == prev,
        is_ready_mark::<P>(log[prev.len() as int]), mark_number::<P>(log[prev.len() as int]) == 0, mark_durable::<P>(log[prev.len() as int]) == d,
        is_persisted_mark::<P>(log[prev.len() as int + 1]), !is_ready_mark::<P>(log[prev.len() as int + 1]),
        forall|k: int| prev.len() + 2 <= k < log.len() ==> !is_ready_mark::<P>(#[trigger] log[k]),
    ensures durable_pos::<P>(log) == prev.len(), durable_cert::<P>(log).log == prev, durable_cert::<P>(log).durable == d,
{
    let p = prev.len() as int;
    assert(covered::<P>(log, p)) by {
        assert(is_persisted_mark::<P>(log[p + 1]) && mark_number::<P>(log[p]) <= mark_number::<P>(log[p + 1]));
    }
    assert forall|k: int| p + 1 <= k < log.len() implies !is_ready_mark::<P>(#[trigger] log[k]) by {}
    lemma_durable_pos_upto_from::<P>(log, log.len() as int, p);
}

/// Below `n`, with `p` covered and no `Ready` mark in `(p, n)`, the last covered mark is `p`.
proof fn lemma_durable_pos_upto_from<P: CertProtocol>(log: Seq<Entry<P>>, n: int, p: int)
    requires covered::<P>(log, p), p < n <= log.len(), forall|k: int| p + 1 <= k < n ==> !is_ready_mark::<P>(#[trigger] log[k]),
    ensures durable_pos_upto::<P>(log, n) == p,
    decreases n,
{
    if n - 1 > p {
        assert(!covered::<P>(log, n - 1)) by { if covered::<P>(log, n - 1) { assert(is_ready_mark::<P>(log[n - 1])); } }
        lemma_durable_pos_upto_from::<P>(log, n - 1, p);
    }
}

} // verus!

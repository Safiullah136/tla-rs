//! [A11] The persistence bookkeeping of a node: the certificates handed to
//! the host with its Readies (`Raft::durable`, `Raft::pending`). `certs_ok_of`
//! is opaque so that the node's invariant proofs never unfold it: a push
//! keeps it by the broadcast lemma, the other log rewrites (a rollback, an
//! emission, the accept rewrite) and the host's persistence steps (`ready`,
//! `on_persist_ready`, a new leader's sweep) by explicit lemmas.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, fully_closed, log_inv, wf as log_wf, routed, replay, init_state};
use crate::protocol::Raft::ghost_log::{log_grows, lemma_log_grows_trans, lemma_log_grows_push, lemma_log_grows_refl};
use crate::protocol::Raft::ghost_log::{lemma_empty_log_refines, lemma_routed_empty, dangling_opener, lemma_log_grows_drop_opener};
use crate::ports::raftrs::rankidx::rank;
use crate::ports::raftrs::eraftpb::HardState;

verus! {

/// A certificate handed to the host with a Ready: the ghost log as of
/// `ready()`, its replayed state, the hard state that state persists as, and
/// the Ready's number (what `on_persist_ready` reports persisted).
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

/// The certificate before pending position `i`: the durable one at 0.
pub open spec fn cert_before_of(d: Cert, p: Seq<Cert>, i: int) -> Seq<GEntry> {
    if i == 0 { d.log } else { p[i - 1].log }
}

/// The persistence frontier: the last certificate handed out (the durable one
/// when none is pending).
pub open spec fn frontier_of(d: Cert, p: Seq<Cert>) -> Seq<GEntry> {
    cert_before_of(d, p, p.len() as int)
}

/// The persistence chain: the durable certificate, then every pending Ready's,
/// each a prefix of the next (Readies are persisted in order), and the log
/// above the last.
#[verifier::opaque]
pub open spec fn certs_ok_of(d: Cert, p: Seq<Cert>, c: LConstants, u: Set<u64>, log: Seq<GEntry>) -> bool {
    &&& cert_ok_of(d, c, u)
    &&& forall|i: int| 0 <= i < p.len() ==> cert_ok_of(#[trigger] p[i], c, u)
    &&& forall|i: int| 0 <= i < p.len() ==> log_grows(cert_before_of(d, p, i), (#[trigger] p[i]).log)
    &&& log_grows(frontier_of(d, p), log)
}

/// The frontier is a closed certificate's log.
pub proof fn lemma_frontier_closed(d: Cert, p: Seq<Cert>, c: LConstants, u: Set<u64>, log: Seq<GEntry>)
    requires certs_ok_of(d, p, c, u, log),
    ensures fully_closed(frontier_of(d, p)),
{
    reveal(certs_ok_of);
    if p.len() > 0 { assert(cert_ok_of(p[p.len() - 1], c, u)); }
}

/// A push keeps the chain (the automatic form: what lets `inv` survive every
/// ghost helper without a word in each).
pub broadcast proof fn lemma_certs_push_auto(d: Cert, p: Seq<Cert>, c: LConstants, u: Set<u64>, l: Seq<GEntry>, e: GEntry)
    requires certs_ok_of(d, p, c, u, l),
    ensures #[trigger] certs_ok_of(d, p, c, u, l.push(e)),
{
    reveal(certs_ok_of);
    lemma_log_grows_push(l, e);
    lemma_log_grows_trans(frontier_of(d, p), l, l.push(e));
}

/// Any growth of the log keeps the chain (an emission, the accept rewrite).
pub proof fn lemma_certs_grow(d: Cert, p: Seq<Cert>, c: LConstants, u: Set<u64>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires certs_ok_of(d, p, c, u, l), log_grows(l, l2),
    ensures certs_ok_of(d, p, c, u, l2),
{
    reveal(certs_ok_of);
    lemma_log_grows_trans(frontier_of(d, p), l, l2);
}

/// Rolling a dangling opener back keeps the chain (`settle`).
pub proof fn lemma_certs_drop_opener(d: Cert, p: Seq<Cert>, c: LConstants, u: Set<u64>, l0: Seq<GEntry>, l: Seq<GEntry>)
    requires certs_ok_of(d, p, c, u, l), dangling_opener(l, l0),
    ensures certs_ok_of(d, p, c, u, l0),
{
    lemma_frontier_closed(d, p, c, u, l);
    reveal(certs_ok_of);
    lemma_log_grows_drop_opener(frontier_of(d, p), l0, l);
}

/// A fresh node: the empty certificate, nothing pending, the empty log.
pub proof fn lemma_certs_empty(c: LConstants, u: Set<u64>)
    ensures certs_ok_of(Cert::empty(), Seq::<Cert>::empty(), c, u, Seq::<GEntry>::empty()),
{
    reveal(certs_ok_of);
    lemma_empty_log_refines(c);
    lemma_routed_empty();
    lemma_log_grows_refl(Seq::<GEntry>::empty());
}

/// The durable certificate is a prefix of every pending one.
pub proof fn lemma_cert_before_grows(d: Cert, p: Seq<Cert>, c: LConstants, u: Set<u64>, log: Seq<GEntry>, i: int)
    requires certs_ok_of(d, p, c, u, log), 0 <= i <= p.len(),
    ensures log_grows(d.log, cert_before_of(d, p, i)),
    decreases i,
{
    reveal(certs_ok_of);
    if i == 0 {
        lemma_log_grows_refl(d.log);
    } else {
        lemma_cert_before_grows(d, p, c, u, log, i - 1);
        lemma_log_grows_trans(d.log, cert_before_of(d, p, i - 1), p[i - 1].log);
    }
}

/// `ready()` hands out a certificate: the log as it stands, as a new pending one.
pub proof fn lemma_certs_push(d: Cert, p: Seq<Cert>, c: LConstants, u: Set<u64>, l: Seq<GEntry>, k: Cert)
    requires certs_ok_of(d, p, c, u, l), cert_ok_of(k, c, u), k.log == l,
    ensures certs_ok_of(d, p.push(k), c, u, l),
{
    reveal(certs_ok_of);
    let n = p.len() as int;
    let p2 = p.push(k);
    assert forall|i: int| 0 <= i < p2.len() implies cert_ok_of(#[trigger] p2[i], c, u) by {
        if i < n { assert(p2[i] == p[i]); } else { assert(p2[i] == k); }
    }
    assert forall|i: int| 0 <= i < p2.len() implies log_grows(cert_before_of(d, p2, i), (#[trigger] p2[i]).log) by {
        if i < n {
            assert(p2[i] == p[i]);
            if i > 0 { assert(p2[i - 1] == p[i - 1]); }
        } else {
            assert(p2[i] == k);
            if i > 0 { assert(p2[i - 1] == p[i - 1]); }
            assert(cert_before_of(d, p2, i) == frontier_of(d, p));
        }
    }
    assert(frontier_of(d, p2) == k.log);
    lemma_log_grows_refl(k.log);
}

/// The host reported a Ready persisted: its certificate becomes the durable one.
/// [A13 F3] The certificates a report "persisted up to `n`" retires: every pending one
/// numbered `n` or less, in order (a Ready's and then its LightReady's share a number).
pub open spec fn pop_upto(d: Cert, p: Seq<Cert>, n: u64) -> (Cert, Seq<Cert>)
    decreases p.len(),
{
    if p.len() > 0 && p[0].number <= n { pop_upto(p[0], p.drop_first(), n) } else { (d, p) }
}

/// [A13 F3] Retiring them keeps the chain.
pub proof fn lemma_certs_pop_upto(d: Cert, p: Seq<Cert>, c: LConstants, u: Set<u64>, l: Seq<GEntry>, n: u64)
    requires certs_ok_of(d, p, c, u, l),
    ensures certs_ok_of(pop_upto(d, p, n).0, pop_upto(d, p, n).1, c, u, l),
    decreases p.len(),
{
    if p.len() > 0 && p[0].number <= n {
        lemma_certs_pop_advance(d, p, c, u, l);
        lemma_certs_pop_upto(p[0], p.drop_first(), c, u, l, n);
    }
}

pub proof fn lemma_certs_pop_advance(d: Cert, p: Seq<Cert>, c: LConstants, u: Set<u64>, l: Seq<GEntry>)
    requires certs_ok_of(d, p, c, u, l), p.len() > 0,
    ensures certs_ok_of(p[0], p.drop_first(), c, u, l),
{
    reveal(certs_ok_of);
    let d2 = p[0];
    let p2 = p.drop_first();
    assert forall|i: int| 0 <= i < p2.len() implies cert_ok_of(#[trigger] p2[i], c, u) by {
        assert(p2[i] == p[i + 1]);
    }
    assert forall|i: int| 0 <= i < p2.len() implies log_grows(cert_before_of(d2, p2, i), (#[trigger] p2[i]).log) by {
        assert(p2[i] == p[i + 1]);
        if i > 0 { assert(p2[i - 1] == p[i]); }
        assert(cert_before_of(d2, p2, i) == cert_before_of(d, p, i + 1));
    }
    assert(frontier_of(d2, p2) == frontier_of(d, p));
}

/// A new leader drops its pending records (raft-rs: they carry no entries); the
/// durable certificate stays where it was.
pub proof fn lemma_certs_pop_all(d: Cert, p: Seq<Cert>, c: LConstants, u: Set<u64>, l: Seq<GEntry>)
    requires certs_ok_of(d, p, c, u, l),
    ensures certs_ok_of(d, Seq::<Cert>::empty(), c, u, l),
{
    lemma_cert_before_grows(d, p, c, u, l, p.len() as int);
    reveal(certs_ok_of);
    lemma_log_grows_trans(d.log, frontier_of(d, p), l);
}

} // verus!

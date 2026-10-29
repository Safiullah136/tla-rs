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
use crate::protocol::Raft::ghost_log::{Entry as GEntry, LMark, wf as log_wf, routed, replay};
use crate::protocol::Raft::ghost_log::{log_grows, lemma_routed_empty, dangling_opener};
use crate::ports::raftrs::surface::views::rank; // [A16]
use crate::ports::raftrs::eraftpb::HardState;

verus! {

// [A14 T1] Raft as an instance of the core's certificates (`protocol::ghost_log_certs`):
// a `Ready` mark carries the hard state and the Ready's number, a `Persisted` mark the
// number the host reports persisted; the Raft-specific conditions on a certificate are
// the log's shape (`wf`, `routed`) and the agreement of the replayed state with the hard
// state (its term, vote ranked in the universe, commit). Everything else below forwards
// to the core under the names the port has used since A11.

use crate::protocol::Raft::ghost_log::RaftP;
use crate::protocol::ghost_log_certs as core;

impl core::CertProtocol for RaftP {
    type Durable = HardState;
    type Ctx = Set<u64>;

    open spec fn ready_mark(m: LMark) -> Option<(u64, HardState)> {
        match m {
            LMark::Ready { number, term, vote, commit } => Some((number, HardState { term, vote, commit })),
            _ => None,
        }
    }
    open spec fn persisted_mark(m: LMark) -> Option<u64> {
        match m {
            LMark::Persisted(n) => Some(n),
            _ => None,
        }
    }
    open spec fn init_durable() -> HardState { HardState { term: 0, vote: 0, commit: 0 } }
    open spec fn cert_local_ok(log: Seq<GEntry>, view: LState, hs: HardState, c: LConstants, u: Set<u64>) -> bool {
        &&& log_wf(log)
        &&& routed(log)
        &&& view.current_term == hs.term as int
        &&& view.commit_index == hs.commit as int
        &&& view.has_voted == (hs.vote != 0)
        &&& view.voted_for == (if hs.vote == 0 { 0int } else { rank(u, hs.vote) })
    }
    proof fn lemma_cert_local_empty(c: LConstants, u: Set<u64>) {
        lemma_routed_empty();
    }
}

/// A certificate: the ghost log as of a Ready, its replayed state, the hard
/// state the host persists with it (`durable`), and the Ready's number (what
/// `on_persist_ready` reports persisted).
pub type Cert = core::Cert<RaftP>;

// ---------------------------------------------------------------
// Marks
// ---------------------------------------------------------------

pub open spec fn ready_mark_of(hs: HardState, number: u64) -> GEntry {
    GEntry::Mark(LMark::Ready { number, term: hs.term, vote: hs.vote, commit: hs.commit })
}

pub open spec fn persisted_mark_of(number: u64) -> GEntry {
    GEntry::Mark(LMark::Persisted(number))
}

pub open spec fn is_ready_mark(e: GEntry) -> bool { core::is_ready_mark::<RaftP>(e) }
pub open spec fn is_persisted_mark(e: GEntry) -> bool { core::is_persisted_mark::<RaftP>(e) }
pub open spec fn mark_number(e: GEntry) -> u64 { core::mark_number::<RaftP>(e) }
pub open spec fn mark_hs(e: GEntry) -> HardState { core::mark_durable::<RaftP>(e) }

/// The certificate at position `p` (a `Ready` mark): the log before it.
pub open spec fn cert_at(log: Seq<GEntry>, p: int) -> Cert { core::cert_at::<RaftP>(log, p) }
/// The position of the last `Ready` mark, -1 if none.
pub open spec fn last_ready_pos(log: Seq<GEntry>) -> int { core::last_ready_pos::<RaftP>(log) }
pub open spec fn has_ready(log: Seq<GEntry>) -> bool { core::has_ready::<RaftP>(log) }
/// The last certificate handed out.
pub open spec fn last_cert(log: Seq<GEntry>) -> Cert { core::last_cert::<RaftP>(log) }
/// A `Ready` mark a later `Persisted` mark covers.
pub open spec fn covered(log: Seq<GEntry>, p: int) -> bool { core::covered::<RaftP>(log, p) }
pub open spec fn durable_pos_upto(log: Seq<GEntry>, n: int) -> int { core::durable_pos_upto::<RaftP>(log, n) }
pub open spec fn durable_pos(log: Seq<GEntry>) -> int { core::durable_pos::<RaftP>(log) }
/// The durable certificate: what a crash leaves, and what a restart resumes from.
pub open spec fn durable_cert(log: Seq<GEntry>) -> Cert { core::durable_cert::<RaftP>(log) }

// ---------------------------------------------------------------
// What a certificate is
// ---------------------------------------------------------------

/// A certificate is a closed, refining (for `c`), well-formed, routed ghost log
/// that replays to its recorded state, whose term, vote (ranked in the universe
/// `u`) and commit index are the hard state the host persists with it.
pub open spec fn cert_ok_of(k: Cert, c: LConstants, u: Set<u64>) -> bool { core::cert_ok::<RaftP>(k, c, u) }

/// Every `Ready` mark of the log carries a certificate (opaque in the core).
pub open spec fn certs_ok_of(c: LConstants, u: Set<u64>, log: Seq<GEntry>) -> bool { core::certs_ok::<RaftP>(c, u, log) }

// ---------------------------------------------------------------
// Lemmas: one call into the core each
// ---------------------------------------------------------------

pub proof fn lemma_cert_at_push(l: Seq<GEntry>, e: GEntry, p: int)
    requires 0 <= p < l.len(),
    ensures cert_at(l.push(e), p) == cert_at(l, p),
{ core::lemma_cert_at_push::<RaftP>(l, e, p); }

/// A push that is no `Ready` mark keeps the certificates (the automatic form:
/// what lets `inv` survive every ghost helper without a word in each).
pub broadcast proof fn lemma_certs_push_auto(c: LConstants, u: Set<u64>, l: Seq<GEntry>, e: GEntry)
    requires certs_ok_of(c, u, l), !is_ready_mark(e),
    ensures #[trigger] certs_ok_of(c, u, l.push(e)),
{ core::lemma_certs_push_auto::<RaftP>(c, u, l, e); }

/// Recording a `Ready` mark: the caller owes the certificate of the log as it stands.
pub proof fn lemma_certs_push_ready(c: LConstants, u: Set<u64>, l: Seq<GEntry>, hs: HardState, n: u64)
    requires certs_ok_of(c, u, l), cert_ok_of(Cert { log: l, view: replay(l), durable: hs, number: n }, c, u),
    ensures
        certs_ok_of(c, u, l.push(ready_mark_of(hs, n))),
        last_ready_pos(l.push(ready_mark_of(hs, n))) == l.len(),
        last_cert(l.push(ready_mark_of(hs, n))) == (Cert { log: l, view: replay(l), durable: hs, number: n }),
{ core::lemma_certs_push_ready::<RaftP>(c, u, l, ready_mark_of(hs, n), n, hs); }

/// The last `Ready` mark moves only when one is pushed.
pub proof fn lemma_last_ready_push(l: Seq<GEntry>, e: GEntry)
    requires !is_ready_mark(e),
    ensures last_ready_pos(l.push(e)) == last_ready_pos(l), has_ready(l) ==> last_cert(l.push(e)) == last_cert(l),
{ core::lemma_last_ready_push::<RaftP>(l, e); }

pub proof fn lemma_last_ready_bounds(l: Seq<GEntry>)
    ensures -1 <= last_ready_pos(l) < l.len(), has_ready(l) ==> is_ready_mark(l[last_ready_pos(l)]),
{ core::lemma_last_ready_bounds::<RaftP>(l); }

/// [A14 H2] What every ghost operation but a `Ready` mark keeps: the last
/// certificate handed out (the frame the Ready and LightReady contracts need).
pub open spec fn marks_kept(l: Seq<GEntry>, l2: Seq<GEntry>) -> bool { core::marks_kept::<RaftP>(l, l2) }

pub broadcast proof fn lemma_marks_kept_push_auto(l: Seq<GEntry>, e: GEntry)
    requires !is_ready_mark(e),
    ensures #[trigger] marks_kept(l, l.push(e)),
{ core::lemma_marks_kept_push_auto::<RaftP>(l, e); }

pub proof fn lemma_marks_kept_grow(l: Seq<GEntry>, l2: Seq<GEntry>)
    requires log_grows(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark(#[trigger] l2[k]),
    ensures marks_kept(l, l2),
{ core::lemma_marks_kept_grow::<RaftP>(l, l2); }

pub proof fn lemma_marks_kept_drop_opener(l0: Seq<GEntry>, l: Seq<GEntry>)
    requires dangling_opener(l, l0),
    ensures marks_kept(l, l0),
{ core::lemma_marks_kept_drop_opener::<RaftP>(l0, l); }

/// A `Ready` mark at `k` puts the last one at or past `k`.
pub proof fn lemma_last_ready_ge(l: Seq<GEntry>, k: int)
    requires 0 <= k < l.len(), is_ready_mark(l[k]),
    ensures last_ready_pos(l) >= k,
{ core::lemma_last_ready_ge::<RaftP>(l, k); }

/// [A14 L3] Growth that keeps the last certificate adds no `Ready` mark, so it
/// keeps the certificates: the frame a function that records no Ready gives.
pub proof fn lemma_certs_grow_kept(c: LConstants, u: Set<u64>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires certs_ok_of(c, u, l), log_grows(l, l2), marks_kept(l, l2),
    ensures certs_ok_of(c, u, l2),
{ core::lemma_certs_grow_kept::<RaftP>(c, u, l, l2); }

/// Any growth that adds no `Ready` mark keeps the certificates (an emission, the
/// accept rewrite).
pub proof fn lemma_certs_grow(c: LConstants, u: Set<u64>, l: Seq<GEntry>, l2: Seq<GEntry>)
    requires certs_ok_of(c, u, l), log_grows(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark(#[trigger] l2[k]),
    ensures certs_ok_of(c, u, l2),
{ core::lemma_certs_grow::<RaftP>(c, u, l, l2); }

/// Rolling a dangling opener back keeps them (`settle`).
pub proof fn lemma_certs_drop_opener(c: LConstants, u: Set<u64>, l0: Seq<GEntry>, l: Seq<GEntry>)
    requires certs_ok_of(c, u, l), dangling_opener(l, l0),
    ensures certs_ok_of(c, u, l0),
{ core::lemma_certs_drop_opener::<RaftP>(c, u, l0, l); }

/// A fresh node: the empty log carries no certificate yet, and its durable one is the empty certificate.
pub proof fn lemma_certs_empty(c: LConstants, u: Set<u64>)
    ensures certs_ok_of(c, u, Seq::<GEntry>::empty()), cert_ok_of(Cert::empty(), c, u),
{ core::lemma_certs_empty::<RaftP>(c, u); }

/// The certificates of a certified log's prefix at a `Ready` mark: what a restart hands the next incarnation.
pub proof fn lemma_certs_ok_at(c: LConstants, u: Set<u64>, log: Seq<GEntry>, p: int)
    requires certs_ok_of(c, u, log), 0 <= p < log.len(), is_ready_mark(log[p]),
    ensures cert_ok_of(cert_at(log, p), c, u), certs_ok_of(c, u, log.take(p)),
{ core::lemma_certs_ok_at::<RaftP>(c, u, log, p); }

/// The durable certificate is one of the log's, or the empty one.
pub proof fn lemma_durable_cert_ok(c: LConstants, u: Set<u64>, log: Seq<GEntry>)
    requires certs_ok_of(c, u, log),
    ensures cert_ok_of(durable_cert(log), c, u),
{ core::lemma_durable_cert_ok::<RaftP>(c, u, log); }

pub proof fn lemma_durable_pos_bounds(log: Seq<GEntry>, n: int)
    requires 0 <= n <= log.len(),
    ensures -1 <= durable_pos_upto(log, n) < n, durable_pos_upto(log, n) >= 0 ==> covered(log, durable_pos_upto(log, n)),
{ core::lemma_durable_pos_bounds::<RaftP>(log, n); }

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
    ensures durable_pos(log) == prev.len(), durable_cert(log).log == prev, durable_cert(log).durable == hs,
{ core::lemma_durable_pos_restart::<RaftP>(prev, hs, log); }

} // verus!

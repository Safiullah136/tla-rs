//! [O10-9] The persistence certificates of an openraft node, as positions of its ghost log:
//! raft-rs's A11/A14-H2 pattern (`src/ports/raftrs/certs.rs`) at RaftOR. The Engine accepting
//! an io (a log io at an append, the vote's io at a vote) is recorded as a `Ready` mark carrying
//! the io's number and the durable summary the host persists by then (the spec's term, vote and
//! commit); `handle_local_io` reporting io `n` flushed is recorded as a `Persisted(n)` mark. The
//! certificate at a `Ready` mark is the log before it, with its replayed state; the durable
//! certificate is the one at the last `Ready` a later `Persisted` covers: what a crash leaves,
//! what a restart resumes from. openraft's io cursor (`IOProgress`: flushed ≤ submitted ≤
//! accepted, one sequence over log and vote ios) and its replies waiting for `IOFlushed` give the
//! discipline raft-rs states as B23: a message physically leaves only after the io accepted
//! before it has flushed, so the segments a crash discards sent nothing.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LMark, wf as log_wf, routed, replay};
use crate::protocol::RaftOR::ghost_log::{log_grows, lemma_routed_empty, dangling_opener};

verus! {

use crate::protocol::RaftOR::ghost_log::RaftOrP;
use crate::protocol::ghost_log_certs as core;

/// The durable summary a `Ready` mark carries: the spec's term, vote and commit index (what the
/// host has persisted by the io: the vote by its `SaveVote`, the committed index by `save_committed`).
pub struct LDurable {
    pub term: int,
    pub has_voted: bool,
    pub voted_for: int,
    pub commit: int,
}

impl core::CertProtocol for RaftOrP {
    type Durable = LDurable;
    type Ctx = ();   // the summary needs no node set: the spec's ids are ranks already

    open spec fn ready_mark(m: LMark) -> Option<(u64, LDurable)> {
        match m {
            LMark::Ready { number, term, has_voted, voted_for, commit } => Some((number, LDurable { term, has_voted, voted_for, commit })),
            _ => None,
        }
    }
    open spec fn persisted_mark(m: LMark) -> Option<u64> {
        match m {
            LMark::Persisted(n) => Some(n),
            _ => None,
        }
    }
    open spec fn init_durable() -> LDurable { LDurable { term: 0, has_voted: false, voted_for: 0, commit: 0 } }
    open spec fn cert_local_ok(log: Seq<Entry>, view: LState, d: LDurable, c: LConstants, u: ()) -> bool {
        &&& log_wf(log)
        &&& routed(log)
        &&& view.current_term == d.term
        &&& view.has_voted == d.has_voted
        &&& view.voted_for == d.voted_for
        &&& view.commit_index == d.commit
        // what a restart from the certificate needs of its state: the streams' sends (a resuming leader keeps
        // them), and the configuration is the log's (the cut rule, `conf_after_cut`, reads it off the log)
        &&& crate::ports::openraft::coupling::sends::sends_ok(log, c)
        &&& crate::protocol::RaftOR::raft::conf_loaded(view) ==> view_conf_ok(view, c)
    }
    proof fn lemma_cert_local_empty(c: LConstants, u: ()) {
        lemma_routed_empty();
    }
}

/// The view's configuration is its log's last configuration entry (the coupling's `mem_ok`, read off the view).
pub open spec fn view_conf_ok(v: LState, c: LConstants) -> bool {
    crate::ports::openraft::coupling::member::log_conf(c, v.log) == (v.config, v.outgoing, v.conf_index)
}

/// The durable summary of a view.
pub open spec fn durable_of(v: LState) -> LDurable {
    LDurable { term: v.current_term, has_voted: v.has_voted, voted_for: v.voted_for, commit: v.commit_index }
}

/// A certificate: the ghost log as of a Ready, its replayed state, the hard
/// state the host persists with it (`durable`), and the Ready's number (what
/// `on_persist_ready` reports persisted).
pub type Cert = core::Cert<RaftOrP>;

// ---------------------------------------------------------------
// Marks
// ---------------------------------------------------------------

pub open spec fn ready_mark_of(d: LDurable, number: u64) -> Entry {
    Entry::Mark(LMark::Ready { number, term: d.term, has_voted: d.has_voted, voted_for: d.voted_for, commit: d.commit })
}

pub open spec fn persisted_mark_of(number: u64) -> Entry {
    Entry::Mark(LMark::Persisted(number))
}

pub open spec fn is_ready_mark(e: Entry) -> bool { core::is_ready_mark::<RaftOrP>(e) }
pub open spec fn is_persisted_mark(e: Entry) -> bool { core::is_persisted_mark::<RaftOrP>(e) }
pub open spec fn mark_number(e: Entry) -> u64 { core::mark_number::<RaftOrP>(e) }
pub open spec fn mark_hs(e: Entry) -> LDurable { core::mark_durable::<RaftOrP>(e) }

/// The certificate at position `p` (a `Ready` mark): the log before it.
pub open spec fn cert_at(log: Seq<Entry>, p: int) -> Cert { core::cert_at::<RaftOrP>(log, p) }
/// The position of the last `Ready` mark, -1 if none.
pub open spec fn last_ready_pos(log: Seq<Entry>) -> int { core::last_ready_pos::<RaftOrP>(log) }
pub open spec fn has_ready(log: Seq<Entry>) -> bool { core::has_ready::<RaftOrP>(log) }
/// The last certificate handed out.
pub open spec fn last_cert(log: Seq<Entry>) -> Cert { core::last_cert::<RaftOrP>(log) }
/// A `Ready` mark a later `Persisted` mark covers.
pub open spec fn covered(log: Seq<Entry>, p: int) -> bool { core::covered::<RaftOrP>(log, p) }
pub open spec fn durable_pos_upto(log: Seq<Entry>, n: int) -> int { core::durable_pos_upto::<RaftOrP>(log, n) }
pub open spec fn durable_pos(log: Seq<Entry>) -> int { core::durable_pos::<RaftOrP>(log) }
/// The durable certificate: what a crash leaves, and what a restart resumes from.
pub open spec fn durable_cert(log: Seq<Entry>) -> Cert { core::durable_cert::<RaftOrP>(log) }

// ---------------------------------------------------------------
// What a certificate is
// ---------------------------------------------------------------

/// A certificate is a closed, refining (for `c`), well-formed, routed ghost log
/// that replays to its recorded state, whose term, vote and commit index are the
/// durable summary the host persists with it.
pub open spec fn cert_ok_of(k: Cert, c: LConstants) -> bool { core::cert_ok::<RaftOrP>(k, c, ()) }

/// Every `Ready` mark of the log carries a certificate (opaque in the core).
pub open spec fn certs_ok_of(c: LConstants, log: Seq<Entry>) -> bool { core::certs_ok::<RaftOrP>(c, (), log) }

// ---------------------------------------------------------------
// Lemmas: one call into the core each
// ---------------------------------------------------------------

pub proof fn lemma_cert_at_push(l: Seq<Entry>, e: Entry, p: int)
    requires 0 <= p < l.len(),
    ensures cert_at(l.push(e), p) == cert_at(l, p),
{ core::lemma_cert_at_push::<RaftOrP>(l, e, p); }

/// A push that is no `Ready` mark keeps the certificates (the automatic form:
/// what lets `inv` survive every ghost helper without a word in each).
pub broadcast proof fn lemma_certs_push_auto(c: LConstants, l: Seq<Entry>, e: Entry)
    requires certs_ok_of(c, l), !is_ready_mark(e),
    ensures #[trigger] certs_ok_of(c, l.push(e)),
{ core::lemma_certs_push_auto::<RaftOrP>(c, (), l, e); }

/// Recording a `Ready` mark: the caller owes the certificate of the log as it stands.
pub proof fn lemma_certs_push_ready(c: LConstants, l: Seq<Entry>, hs: LDurable, n: u64)
    requires certs_ok_of(c, l), cert_ok_of(Cert { log: l, view: replay(l), durable: hs, number: n }, c),
    ensures
        certs_ok_of(c, l.push(ready_mark_of(hs, n))),
        last_ready_pos(l.push(ready_mark_of(hs, n))) == l.len(),
        last_cert(l.push(ready_mark_of(hs, n))) == (Cert { log: l, view: replay(l), durable: hs, number: n }),
{ core::lemma_certs_push_ready::<RaftOrP>(c, (), l, ready_mark_of(hs, n), n, hs); }

/// The last `Ready` mark moves only when one is pushed.
pub proof fn lemma_last_ready_push(l: Seq<Entry>, e: Entry)
    requires !is_ready_mark(e),
    ensures last_ready_pos(l.push(e)) == last_ready_pos(l), has_ready(l) ==> last_cert(l.push(e)) == last_cert(l),
{ core::lemma_last_ready_push::<RaftOrP>(l, e); }

pub proof fn lemma_last_ready_bounds(l: Seq<Entry>)
    ensures -1 <= last_ready_pos(l) < l.len(), has_ready(l) ==> is_ready_mark(l[last_ready_pos(l)]),
{ core::lemma_last_ready_bounds::<RaftOrP>(l); }

/// [A14 H2] What every ghost operation but a `Ready` mark keeps: the last
/// certificate handed out (the frame the Ready and LightReady contracts need).
pub open spec fn marks_kept(l: Seq<Entry>, l2: Seq<Entry>) -> bool { core::marks_kept::<RaftOrP>(l, l2) }

pub broadcast proof fn lemma_marks_kept_push_auto(l: Seq<Entry>, e: Entry)
    requires !is_ready_mark(e),
    ensures #[trigger] marks_kept(l, l.push(e)),
{ core::lemma_marks_kept_push_auto::<RaftOrP>(l, e); }

pub proof fn lemma_marks_kept_grow(l: Seq<Entry>, l2: Seq<Entry>)
    requires log_grows(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark(#[trigger] l2[k]),
    ensures marks_kept(l, l2),
{ core::lemma_marks_kept_grow::<RaftOrP>(l, l2); }

pub proof fn lemma_marks_kept_drop_opener(l0: Seq<Entry>, l: Seq<Entry>)
    requires dangling_opener(l, l0),
    ensures marks_kept(l, l0),
{ core::lemma_marks_kept_drop_opener::<RaftOrP>(l0, l); }

/// A `Ready` mark at `k` puts the last one at or past `k`.
pub proof fn lemma_last_ready_ge(l: Seq<Entry>, k: int)
    requires 0 <= k < l.len(), is_ready_mark(l[k]),
    ensures last_ready_pos(l) >= k,
{ core::lemma_last_ready_ge::<RaftOrP>(l, k); }

/// [A14 L3] Growth that keeps the last certificate adds no `Ready` mark, so it
/// keeps the certificates: the frame a function that records no Ready gives.
pub proof fn lemma_certs_grow_kept(c: LConstants, l: Seq<Entry>, l2: Seq<Entry>)
    requires certs_ok_of(c, l), log_grows(l, l2), marks_kept(l, l2),
    ensures certs_ok_of(c, l2),
{ core::lemma_certs_grow_kept::<RaftOrP>(c, (), l, l2); }

/// Any growth that adds no `Ready` mark keeps the certificates (an emission, the
/// accept rewrite).
pub proof fn lemma_certs_grow(c: LConstants, l: Seq<Entry>, l2: Seq<Entry>)
    requires certs_ok_of(c, l), log_grows(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark(#[trigger] l2[k]),
    ensures certs_ok_of(c, l2),
{ core::lemma_certs_grow::<RaftOrP>(c, (), l, l2); }

/// [O10-9] Growth by entries that are no marks keeps the certificates: what every closed group
/// (`segment`), and so every recording of the coupling, gives.
pub proof fn lemma_certs_grow_no_mark(c: LConstants, l: Seq<Entry>, l2: Seq<Entry>)
    requires certs_ok_of(c, l), l.is_prefix_of(l2), forall|k: int| l.len() <= k < l2.len() ==> !crate::protocol::ghost_log_core::is_mark(#[trigger] l2[k]),
    ensures certs_ok_of(c, l2),
{
    assert(l2.take(l.len() as int) =~= l);
    assert(forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark(#[trigger] l2[k]));
    core::lemma_certs_grow::<RaftOrP>(c, (), l, l2);
}

/// Rolling a dangling opener back keeps them (`settle`).
pub proof fn lemma_certs_drop_opener(c: LConstants, l0: Seq<Entry>, l: Seq<Entry>)
    requires certs_ok_of(c, l), dangling_opener(l, l0),
    ensures certs_ok_of(c, l0),
{ core::lemma_certs_drop_opener::<RaftOrP>(c, (), l0, l); }

/// A fresh node: the empty log carries no certificate yet, and its durable one is the empty certificate.
pub proof fn lemma_certs_empty(c: LConstants)
    ensures certs_ok_of(c, Seq::<Entry>::empty()), cert_ok_of(Cert::empty(), c),
{ core::lemma_certs_empty::<RaftOrP>(c, ()); }

/// The certificates of a certified log's prefix at a `Ready` mark: what a restart hands the next incarnation.
pub proof fn lemma_certs_ok_at(c: LConstants, log: Seq<Entry>, p: int)
    requires certs_ok_of(c, log), 0 <= p < log.len(), is_ready_mark(log[p]),
    ensures cert_ok_of(cert_at(log, p), c), certs_ok_of(c, log.take(p)),
{ core::lemma_certs_ok_at::<RaftOrP>(c, (), log, p); }

/// The durable certificate is one of the log's, or the empty one.
pub proof fn lemma_durable_cert_ok(c: LConstants, log: Seq<Entry>)
    requires certs_ok_of(c, log),
    ensures cert_ok_of(durable_cert(log), c),
{ core::lemma_durable_cert_ok::<RaftOrP>(c, (), log); }

pub proof fn lemma_durable_pos_bounds(log: Seq<Entry>, n: int)
    requires 0 <= n <= log.len(),
    ensures -1 <= durable_pos_upto(log, n) < n, durable_pos_upto(log, n) >= 0 ==> covered(log, durable_pos_upto(log, n)),
{ core::lemma_durable_pos_bounds::<RaftOrP>(log, n); }

/// [A11] A restart's log: the previous certificate, a covered `Ready(0)` mark
/// right after it, then entries that are no `Ready` marks. Its durable
/// certificate is the previous one.
pub proof fn lemma_durable_pos_restart(prev: Seq<Entry>, hs: LDurable, log: Seq<Entry>)
    requires
        log.len() >= prev.len() + 2,
        log.take(prev.len() as int) == prev,
        log[prev.len() as int] == ready_mark_of(hs, 0),
        log[prev.len() as int + 1] == persisted_mark_of(0),
        forall|k: int| prev.len() + 2 <= k < log.len() ==> !is_ready_mark(#[trigger] log[k]),
    ensures durable_pos(log) == prev.len(), durable_cert(log).log == prev, durable_cert(log).durable == hs,
{ core::lemma_durable_pos_restart::<RaftOrP>(prev, hs, log); }

} // verus!

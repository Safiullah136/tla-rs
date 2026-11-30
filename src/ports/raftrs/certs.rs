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
use crate::protocol::Raft::ghost_log::{Entry as GEntry, LMark, wf as log_wf, routed, replay, ActionLabel, LogField, LogValue};
use crate::protocol::Raft::ghost_log::{log_grows, lemma_routed_empty, dangling_opener, seg_state};
use crate::protocol::Raft::crash::commit_quorum_plus;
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
        // [B45, M5] a node hands out a certificate only once it has loaded a configuration (the gate's
        // `voters-nonempty`; a restart's stored ConfState): what the crash composition's restart reads
        &&& (log.len() > 0 ==> (view.conf_index > 0 || view.config != Set::<int>::empty()))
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
    crate::protocol::ghost_log_core::mark_entry(LMark::Ready { number, term: hs.term, vote: hs.vote, commit: hs.commit })
}

pub open spec fn persisted_mark_of(number: u64) -> GEntry {
    crate::protocol::ghost_log_core::mark_entry(LMark::Persisted(number))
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

// ---------------------------------------------------------------
// [fix F10] (B45) The term and vote the Readies carried
// ---------------------------------------------------------------

/// Every `Ready` mark at or after `from` carries term `t` and vote `v`.
pub open spec fn tv_from(log: Seq<GEntry>, from: int, t: u64, v: u64) -> bool {
    forall|p: int| 0 <= p && from <= p < log.len() && is_ready_mark(#[trigger] log[p]) ==> mark_hs(log[p]).term == t && mark_hs(log[p]).vote == v
}

/// [fix f10'] What the node tracks of the Readies it handed out: `(t, v)` is the term and vote of the last one (0, 0
/// before any); with nothing pending, every Ready from the durable one on carries them, the durable certificate
/// included; with `Some(m)` pending, every Ready from the one numbered `m` (at `pos`) on carries them. A leader may
/// send early only with nothing pending: then a crash's store, whatever Ready it last persisted at or after the
/// durable one, holds the term and vote of the Ready whose messages left.
#[verifier::opaque]
pub open spec fn tv_log_ok(log: Seq<GEntry>, t: u64, v: u64, pend: Option<u64>, pos: int) -> bool {
    &&& has_ready(log) ==> mark_hs(log[last_ready_pos(log)]).term == t && mark_hs(log[last_ready_pos(log)]).vote == v
    &&& !has_ready(log) ==> t == 0 && v == 0
    &&& match pend {
        None => durable_cert(log).durable.term == t && durable_cert(log).durable.vote == v && tv_from(log, durable_pos(log), t, v),
        Some(m) => 0 <= pos < log.len() && is_ready_mark(log[pos]) && mark_number(log[pos]) == m && tv_from(log, pos, t, v),
    }
}

/// What an early send relies on: the last Ready's term and vote are the durable certificate's and every Ready's
/// from the durable one on.
pub open spec fn tv_early_ok(log: Seq<GEntry>) -> bool {
    let hs = mark_hs(log[last_ready_pos(log)]);
    &&& has_ready(log)
    &&& durable_cert(log).durable.term == hs.term && durable_cert(log).durable.vote == hs.vote
    &&& tv_from(log, durable_pos(log), hs.term, hs.vote)
}

pub proof fn lemma_tv_early(log: Seq<GEntry>, t: u64, v: u64, pos: int)
    requires tv_log_ok(log, t, v, None, pos), has_ready(log),
    ensures tv_early_ok(log),
{
    reveal(tv_log_ok);
}

/// The empty log.
pub proof fn lemma_tv_empty(pos: int)
    ensures tv_log_ok(Seq::<GEntry>::empty(), 0, 0, None, pos),
{
    reveal(tv_log_ok);
    let l = Seq::<GEntry>::empty();
    assert(last_ready_pos(l) == -1);
    assert(!has_ready(l));
    assert(durable_pos_upto(l, 0) == -1);
    assert(durable_pos(l) == -1);
    assert(durable_cert(l) == core::Cert::<RaftP>::empty());
    assert(<RaftP as core::CertProtocol>::init_durable() == (HardState { term: 0, vote: 0, commit: 0 }));
    assert(durable_cert(l).durable == (HardState { term: 0, vote: 0, commit: 0 }));
    assert(tv_from(l, -1, 0, 0));
}

/// The durable certificate of a log that grew with its durable position kept is the old one.
pub proof fn lemma_durable_cert_grow(l: Seq<GEntry>, l2: Seq<GEntry>)
    requires log_grows(l, l2), durable_pos(l2) == durable_pos(l),
    ensures durable_cert(l2) == durable_cert(l),
{
    let d = durable_pos(l);
    if d >= 0 {
        lemma_durable_pos_bounds(l, l.len() as int);
        assert(l2.take(l.len() as int)[d] == l[d]);
        assert(l2.take(d) =~= l.take(d)) by {
            assert forall|k: int| 0 <= k < d implies #[trigger] l2.take(d)[k] == l.take(d)[k] by {
                assert(l2.take(l.len() as int)[k] == l[k]);
            }
        }
    }
}

/// Growth without a `Ready` mark keeps it.
pub proof fn lemma_tv_grow(l: Seq<GEntry>, l2: Seq<GEntry>, t: u64, v: u64, pend: Option<u64>, pos: int)
    requires tv_log_ok(l, t, v, pend, pos), log_grows(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark(#[trigger] l2[k]),
    ensures tv_log_ok(l2, t, v, pend, pos),
{
    reveal(tv_log_ok);
    core::lemma_marks_kept_grow::<RaftP>(l, l2);
    lemma_last_ready_bounds(l);
    let r = last_ready_pos(l);
    assert(last_ready_pos(l2) == r);
    assert forall|p: int| 0 <= p < l.len() implies #[trigger] l2[p] == l[p] by {
        assert(l2.take(l.len() as int)[p] == l[p]);
    }
    assert forall|p: int| 0 <= p < l2.len() && is_ready_mark(#[trigger] l2[p]) implies p < l.len() by {
        if p >= l.len() { assert(!is_ready_mark(l2[p])); }
    }
    assert(has_ready(l2) == has_ready(l));
    if has_ready(l) { assert(l2[r] == l[r]); }
    match pend {
        None => {
            core::lemma_durable_pos_grow::<RaftP>(l, l2);
            lemma_durable_pos_bounds(l, l.len() as int);
            let d = durable_pos(l);
            let d2 = durable_pos(l2);
            assert(d <= d2);
            if d2 >= 0 {
                assert(is_ready_mark(l[d2]) && l2[d2] == l[d2]);
                assert(mark_hs(l[d2]).term == t && mark_hs(l[d2]).vote == v);
                assert(durable_cert(l2).durable == mark_hs(l2[d2]));
            } else {
                assert(d == -1);
                assert(durable_cert(l2) == core::Cert::<RaftP>::empty());
                assert(durable_cert(l) == core::Cert::<RaftP>::empty());
            }
            assert(tv_from(l2, d2, t, v)) by {
                assert forall|p: int| 0 <= p && d2 <= p < l2.len() && is_ready_mark(#[trigger] l2[p]) implies mark_hs(l2[p]).term == t && mark_hs(l2[p]).vote == v by {
                    assert(p < l.len() && l2[p] == l[p]);
                }
            }
        },
        Some(m) => {
            assert(l2[pos] == l[pos]);
            assert(tv_from(l2, pos, t, v)) by {
                assert forall|p: int| 0 <= p && pos <= p < l2.len() && is_ready_mark(#[trigger] l2[p]) implies mark_hs(l2[p]).term == t && mark_hs(l2[p]).vote == v by {
                    assert(p < l.len() && l2[p] == l[p]);
                }
            }
        },
    }
}

/// Growth that keeps the last certificate keeps it (the frame of a function that records no `Ready`).
pub proof fn lemma_tv_grow_kept(l: Seq<GEntry>, l2: Seq<GEntry>, t: u64, v: u64, pend: Option<u64>, pos: int)
    requires tv_log_ok(l, t, v, pend, pos), log_grows(l, l2), marks_kept(l, l2),
    ensures tv_log_ok(l2, t, v, pend, pos),
{
    lemma_last_ready_bounds(l);
    assert forall|k: int| l.len() <= k < l2.len() implies !is_ready_mark(#[trigger] l2[k]) by {
        if is_ready_mark(l2[k]) { core::lemma_last_ready_ge::<RaftP>(l2, k); }
    }
    lemma_tv_grow(l, l2, t, v, pend, pos);
}

/// A push that is no `Ready` mark keeps it.
pub proof fn lemma_tv_push_auto(l: Seq<GEntry>, e: GEntry, t: u64, v: u64, pend: Option<u64>, pos: int)
    requires tv_log_ok(l, t, v, pend, pos), !is_ready_mark(e),
    ensures tv_log_ok(l.push(e), t, v, pend, pos),
{
    crate::protocol::Raft::ghost_log::lemma_log_grows_push(l, e);
    assert forall|k: int| l.len() <= k < l.push(e).len() implies !is_ready_mark(#[trigger] l.push(e)[k]) by {
        assert(k == l.len() && l.push(e)[k] == e);
    }
    lemma_tv_grow(l, l.push(e), t, v, pend, pos);
}

/// Rolling back a pushed entry that is no mark keeps it.
pub proof fn lemma_tv_drop_plain(l0: Seq<GEntry>, e: GEntry, t: u64, v: u64, pend: Option<u64>, pos: int)
    requires tv_log_ok(l0.push(e), t, v, pend, pos), !is_ready_mark(e), !is_persisted_mark(e),
    ensures tv_log_ok(l0, t, v, pend, pos),
{
    reveal(tv_log_ok);
    let l = l0.push(e);
    if pend is Some { assert(l[l0.len() as int] == e); assert(pos < l0.len()); }
    lemma_last_ready_push(l0, e);
    lemma_last_ready_bounds(l0);
    core::lemma_durable_pos_push_plain::<RaftP>(l0, e);
    crate::protocol::Raft::ghost_log::lemma_log_grows_push(l0, e);
    lemma_durable_cert_grow(l0, l);
    assert forall|p: int| 0 <= p < l0.len() implies #[trigger] l0[p] == l[p] by {}
    let r = last_ready_pos(l0);
    if has_ready(l0) { assert(l[r] == l0[r]); }
    match pend {
        None => {
            let d = durable_pos(l0);
            assert(tv_from(l0, d, t, v)) by {
                assert forall|p: int| 0 <= p && d <= p < l0.len() && is_ready_mark(#[trigger] l0[p]) implies mark_hs(l0[p]).term == t && mark_hs(l0[p]).vote == v by {
                    assert(l[p] == l0[p]);
                }
            }
        },
        Some(m) => {
            assert(l[pos] == l0[pos]);
            assert(tv_from(l0, pos, t, v)) by {
                assert forall|p: int| 0 <= p && pos <= p < l0.len() && is_ready_mark(#[trigger] l0[p]) implies mark_hs(l0[p]).term == t && mark_hs(l0[p]).vote == v by {
                    assert(l[p] == l0[p]);
                }
            }
        },
    }
}

/// A `Ready` mark: the term and vote become its own; a change starts a pending run at the new mark.
pub proof fn lemma_tv_push_ready(l: Seq<GEntry>, hs: HardState, n: u64, t: u64, v: u64, pend: Option<u64>, pos: int)
    requires tv_log_ok(l, t, v, pend, pos),
    ensures ({
        let changed = hs.term != t || hs.vote != v;
        tv_log_ok(l.push(ready_mark_of(hs, n)), hs.term, hs.vote, if changed { Some(n) } else { pend }, if changed { l.len() as int } else { pos })
    }),
{
    reveal(tv_log_ok);
    let e = ready_mark_of(hs, n);
    let l2 = l.push(e);
    assert(is_ready_mark(e) && !is_persisted_mark(e) && mark_hs(e) == hs && mark_number(e) == n);
    assert(l2.last() == e);
    assert(last_ready_pos(l2) == l.len());
    assert(has_ready(l2));
    assert forall|p: int| 0 <= p < l.len() implies #[trigger] l2[p] == l[p] by {}
    crate::protocol::Raft::ghost_log::lemma_log_grows_push(l, e);
    if !(hs.term != t || hs.vote != v) {
        match pend {
            None => {
                // the durable position stays: the new mark is not covered, no mark covers more
                assert forall|p: int| 0 <= p < l.len() implies (covered(l2, p) <==> covered(l, p)) by {
                    if covered(l2, p) {
                        let q = choose|q: int| p < q < l2.len() && is_persisted_mark(#[trigger] l2[q]) && mark_number(l2[p]) <= mark_number(l2[q]);
                        assert(q < l.len());
                        assert(l2[q] == l[q] && l2[p] == l[p]);
                    }
                    if covered(l, p) {
                        let q = choose|q: int| p < q < l.len() && is_persisted_mark(#[trigger] l[q]) && mark_number(l[p]) <= mark_number(l[q]);
                        assert(l2[q] == l[q] && l2[p] == l[p]);
                    }
                }
                assert(!covered(l2, l.len() as int));
                lemma_durable_pos_same(l, l2);
                lemma_durable_cert_grow(l, l2);
                let d = durable_pos(l);
                assert(tv_from(l2, d, t, v)) by {
                    assert forall|p: int| 0 <= p && d <= p < l2.len() && is_ready_mark(#[trigger] l2[p]) implies mark_hs(l2[p]).term == t && mark_hs(l2[p]).vote == v by {
                        if p < l.len() { assert(l2[p] == l[p]); }
                    }
                }
            },
            Some(m) => {
                assert(l2[pos] == l[pos]);
                assert(tv_from(l2, pos, t, v)) by {
                    assert forall|p: int| 0 <= p && pos <= p < l2.len() && is_ready_mark(#[trigger] l2[p]) implies mark_hs(l2[p]).term == t && mark_hs(l2[p]).vote == v by {
                        if p < l.len() { assert(l2[p] == l[p]); }
                    }
                }
            },
        }
    } else {
        assert(tv_from(l2, l.len() as int, hs.term, hs.vote)) by {
            assert forall|p: int| l.len() <= p < l2.len() && is_ready_mark(#[trigger] l2[p]) implies mark_hs(l2[p]).term == hs.term && mark_hs(l2[p]).vote == hs.vote by {
                assert(p == l.len());
            }
        }
    }
}

/// Two logs, the second one entry longer, with the same covered marks below the first's length and the last entry
/// uncovered, have the same durable position.
proof fn lemma_durable_pos_same(l: Seq<GEntry>, l2: Seq<GEntry>)
    requires
        l2.len() == l.len() + 1,
        forall|p: int| 0 <= p < l.len() ==> (covered(l2, p) <==> covered(l, p)),
        !covered(l2, l.len() as int),
    ensures durable_pos(l2) == durable_pos(l),
{
    lemma_durable_pos_upto_same2(l, l2, l.len() as int);
}

proof fn lemma_durable_pos_upto_same2(l: Seq<GEntry>, l2: Seq<GEntry>, n: int)
    requires n <= l.len(), forall|p: int| 0 <= p < l.len() ==> (covered(l2, p) <==> covered(l, p)),
    ensures durable_pos_upto(l2, n) == durable_pos_upto(l, n),
    decreases n,
{
    if n > 0 && !covered(l, n - 1) {
        lemma_durable_pos_upto_same2(l, l2, n - 1);
    }
}

/// A `Persisted(n)` mark: a pending run whose first Ready is numbered at most `n` is now durable.
pub proof fn lemma_tv_push_persisted(l: Seq<GEntry>, n: u64, t: u64, v: u64, pend: Option<u64>, pos: int)
    requires tv_log_ok(l, t, v, pend, pos),
    ensures tv_log_ok(l.push(persisted_mark_of(n)), t, v, if (pend matches Some(m) && m <= n) { None } else { pend }, pos),
{
    let e = persisted_mark_of(n);
    let l2 = l.push(e);
    assert(!is_ready_mark(e));
    crate::protocol::Raft::ghost_log::lemma_log_grows_push(l, e);
    lemma_tv_grow(l, l2, t, v, pend, pos);
    if pend matches Some(m) && m <= n {
        reveal(tv_log_ok);
        assert(l2[pos] == l[pos]);
        assert(covered(l2, pos)) by {
            assert(is_persisted_mark(l2[l.len() as int]) && mark_number(l2[pos]) <= mark_number(l2[l.len() as int]));
        }
        core::lemma_durable_pos_ge::<RaftP>(l2, l2.len() as int, pos);
        lemma_durable_pos_bounds(l2, l2.len() as int);
        let d2 = durable_pos(l2);
        assert(is_ready_mark(l2[d2]));
        assert(durable_cert(l2).durable == mark_hs(l2[d2]));
    }
}

/// A restart's marks: `Ready(0)` with the stored hard state right after the previous certificate, covered by
/// `Persisted(0)`; the term and vote are the stored ones, nothing pending.
pub proof fn lemma_tv_restart(prev: Seq<GEntry>, hs: HardState)
    ensures tv_log_ok(prev.push(ready_mark_of(hs, 0)).push(persisted_mark_of(0)), hs.term, hs.vote, None, prev.len() as int),
{
    reveal(tv_log_ok);
    let l1 = prev.push(ready_mark_of(hs, 0));
    let l = l1.push(persisted_mark_of(0));
    assert(l1.last() == ready_mark_of(hs, 0));
    assert(last_ready_pos(l1) == prev.len());
    lemma_last_ready_push(l1, persisted_mark_of(0));
    assert(last_ready_pos(l) == prev.len());
    assert(l[prev.len() as int] == ready_mark_of(hs, 0));
    assert(l.take(prev.len() as int) =~= prev);
    lemma_durable_pos_restart(prev, hs, l);
    assert(tv_from(l, prev.len() as int, hs.term, hs.vote)) by {
        assert forall|p: int| prev.len() <= p < l.len() && is_ready_mark(#[trigger] l[p]) implies mark_hs(l[p]).term == hs.term && mark_hs(l[p]).vote == hs.vote by {
            if p == prev.len() + 1 { assert(l[p] == persisted_mark_of(0)); }
        }
    }
}

// ---------------------------------------------------------------
// [B45, T1] No append or snapshot to the node itself, and the bundle `certs_ok` carries
// ---------------------------------------------------------------

/// A send of an append or a snapshot to `me`.
pub open spec fn self_send(e: GEntry, me: int) -> bool {
    &&& e is Send
    &&& e->Send_0 == me
    &&& (e->Send_1 is AppendEntries || e->Send_1 is Snapshot)
}

/// [T1] The log records no append and no snapshot sent to `me` (raft-rs's leader skips itself, `leader_send_ok`):
/// what makes every send step of the node's history address another node (`subsumption::plus::plus_clean`).
pub open spec fn no_self_sends(log: Seq<GEntry>, me: int) -> bool {
    forall|k: int| 0 <= k < log.len() ==> !self_send(#[trigger] log[k], me)
}

/// [B45] The log facts the restart cut needs, as one opaque clause of `certs_ok` (one broadcast lemma keeps it). The
/// position of the pending Ready is read off the log (A14: no ghost field beside the log).
#[verifier::opaque]
pub open spec fn b45_log_ok(log: Seq<GEntry>, me: int, t: u64, v: u64, pend: Option<u64>) -> bool {
    &&& exists|pos: int| #[trigger] tv_log_ok(log, t, v, pend, pos)
    &&& no_self_sends(log, me)
}

pub proof fn lemma_b45_parts(log: Seq<GEntry>, me: int, t: u64, v: u64, pend: Option<u64>) -> (pos: int)
    requires b45_log_ok(log, me, t, v, pend),
    ensures tv_log_ok(log, t, v, pend, pos), no_self_sends(log, me),
{
    reveal(b45_log_ok);
    choose|pos: int| #[trigger] tv_log_ok(log, t, v, pend, pos)
}

pub proof fn lemma_b45_of_parts(log: Seq<GEntry>, me: int, t: u64, v: u64, pend: Option<u64>, pos: int)
    requires tv_log_ok(log, t, v, pend, pos), no_self_sends(log, me),
    ensures b45_log_ok(log, me, t, v, pend),
{
    reveal(b45_log_ok);
}

/// Growth without a `Ready` mark and without a send to `me` keeps it.
pub proof fn lemma_b45_grow(l: Seq<GEntry>, l2: Seq<GEntry>, me: int, t: u64, v: u64, pend: Option<u64>)
    requires
        b45_log_ok(l, me, t, v, pend), log_grows(l, l2),
        forall|k: int| l.len() <= k < l2.len() ==> !is_ready_mark(#[trigger] l2[k]) && !self_send(l2[k], me),
    ensures b45_log_ok(l2, me, t, v, pend),
{
    let pos = lemma_b45_parts(l, me, t, v, pend);
    lemma_tv_grow(l, l2, t, v, pend, pos);
    assert forall|k: int| 0 <= k < l2.len() implies !self_send(#[trigger] l2[k], me) by {
        if k < l.len() { assert(l2.take(l.len() as int)[k] == l[k]); }
    }
    lemma_b45_of_parts(l2, me, t, v, pend, pos);
}

/// A push that is no `Ready` mark and no send to `me` keeps it.
pub broadcast proof fn lemma_b45_push_auto(l: Seq<GEntry>, e: GEntry, me: int, t: u64, v: u64, pend: Option<u64>)
    requires b45_log_ok(l, me, t, v, pend), !is_ready_mark(e), !self_send(e, me),
    ensures #[trigger] b45_log_ok(l.push(e), me, t, v, pend),
{
    crate::protocol::Raft::ghost_log::lemma_log_grows_push(l, e);
    assert forall|k: int| l.len() <= k < l.push(e).len() implies !is_ready_mark(#[trigger] l.push(e)[k]) && !self_send(l.push(e)[k], me) by {
        assert(k == l.len() && l.push(e)[k] == e);
    }
    lemma_b45_grow(l, l.push(e), me, t, v, pend);
}

/// Rolling back a pushed entry that is no mark keeps it.
pub proof fn lemma_b45_drop_plain(l0: Seq<GEntry>, e: GEntry, me: int, t: u64, v: u64, pend: Option<u64>)
    requires b45_log_ok(l0.push(e), me, t, v, pend), !is_ready_mark(e), !is_persisted_mark(e),
    ensures b45_log_ok(l0, me, t, v, pend),
{
    let pos = lemma_b45_parts(l0.push(e), me, t, v, pend);
    lemma_tv_drop_plain(l0, e, t, v, pend, pos);
    assert forall|k: int| 0 <= k < l0.len() implies !self_send(#[trigger] l0[k], me) by {
        assert(l0.push(e)[k] == l0[k]);
    }
    lemma_b45_of_parts(l0, me, t, v, pend, pos);
}

/// Growth that keeps the last certificate and sends nothing to `me` keeps it.
pub proof fn lemma_b45_grow_kept(l: Seq<GEntry>, l2: Seq<GEntry>, me: int, t: u64, v: u64, pend: Option<u64>)
    requires b45_log_ok(l, me, t, v, pend), log_grows(l, l2), marks_kept(l, l2),
        forall|k: int| l.len() <= k < l2.len() ==> !self_send(#[trigger] l2[k], me),
    ensures b45_log_ok(l2, me, t, v, pend),
{
    lemma_last_ready_bounds(l);
    assert forall|k: int| l.len() <= k < l2.len() implies !is_ready_mark(#[trigger] l2[k]) && !self_send(l2[k], me) by {
        if is_ready_mark(l2[k]) { core::lemma_last_ready_ge::<RaftP>(l2, k); }
    }
    lemma_b45_grow(l, l2, me, t, v, pend);
}

pub proof fn lemma_b45_push_ready(l: Seq<GEntry>, hs: HardState, n: u64, me: int, t: u64, v: u64, pend: Option<u64>)
    requires b45_log_ok(l, me, t, v, pend),
    ensures ({
        let changed = hs.term != t || hs.vote != v;
        b45_log_ok(l.push(ready_mark_of(hs, n)), me, hs.term, hs.vote, if changed { Some(n) } else { pend })
    }),
{
    let pos = lemma_b45_parts(l, me, t, v, pend);
    lemma_tv_push_ready(l, hs, n, t, v, pend, pos);
    let l2 = l.push(ready_mark_of(hs, n));
    assert forall|k: int| 0 <= k < l2.len() implies !self_send(#[trigger] l2[k], me) by {
        if k < l.len() { assert(l2[k] == l[k]); }
    }
    let changed = hs.term != t || hs.vote != v;
    lemma_b45_of_parts(l2, me, hs.term, hs.vote, if changed { Some(n) } else { pend }, if changed { l.len() as int } else { pos });
}

pub proof fn lemma_b45_push_persisted(l: Seq<GEntry>, n: u64, me: int, t: u64, v: u64, pend: Option<u64>)
    requires b45_log_ok(l, me, t, v, pend),
    ensures b45_log_ok(l.push(persisted_mark_of(n)), me, t, v, if (pend matches Some(m) && m <= n) { None } else { pend }),
{
    let pos = lemma_b45_parts(l, me, t, v, pend);
    lemma_tv_push_persisted(l, n, t, v, pend, pos);
    let l2 = l.push(persisted_mark_of(n));
    assert forall|k: int| 0 <= k < l2.len() implies !self_send(#[trigger] l2[k], me) by {
        if k < l.len() { assert(l2[k] == l[k]); }
    }
    lemma_b45_of_parts(l2, me, t, v, if (pend matches Some(m) && m <= n) { None } else { pend }, pos);
}

pub proof fn lemma_b45_restart(prev: Seq<GEntry>, hs: HardState, me: int)
    requires no_self_sends(prev, me),
    ensures b45_log_ok(prev.push(ready_mark_of(hs, 0)).push(persisted_mark_of(0)), me, hs.term, hs.vote, None),
{
    lemma_tv_restart(prev, hs);
    let l = prev.push(ready_mark_of(hs, 0)).push(persisted_mark_of(0));
    assert forall|k: int| 0 <= k < l.len() implies !self_send(#[trigger] l[k], me) by {
        if k < prev.len() { assert(l[k] == prev[k]); }
    }
    lemma_b45_of_parts(l, me, hs.term, hs.vote, None, prev.len() as int);
}

pub proof fn lemma_b45_empty(me: int)
    ensures b45_log_ok(Seq::<GEntry>::empty(), me, 0, 0, None),
{
    lemma_tv_empty(0);
    lemma_b45_of_parts(Seq::<GEntry>::empty(), me, 0, 0, None, 0);
}

pub proof fn lemma_b45_early(log: Seq<GEntry>, me: int, t: u64, v: u64)
    requires b45_log_ok(log, me, t, v, None), has_ready(log),
    ensures tv_early_ok(log),
{
    let pos = lemma_b45_parts(log, me, t, v, None);
    lemma_tv_early(log, t, v, pos);
}

/// No send and no close recorded at or after position `n` (what a function that only writes fields leaves).
pub open spec fn no_sends_from(l: Seq<GEntry>, n: int) -> bool {
    forall|k: int| n <= k < l.len() ==> !((#[trigger] l[k]) is Send) && !(l[k] is Close)
}

pub proof fn lemma_no_sends_from_here(l: Seq<GEntry>)
    ensures no_sends_from(l, l.len() as int),
{
}

pub broadcast proof fn lemma_no_sends_from_push(l: Seq<GEntry>, e: GEntry, n: int)
    requires no_sends_from(l, n), !(e is Send), !(e is Close),
    ensures #[trigger] no_sends_from(l.push(e), n),
{
    assert forall|k: int| n <= k < l.push(e).len() implies !((#[trigger] l.push(e)[k]) is Send) && !(l.push(e)[k] is Close) by {
        if k < l.len() { assert(l.push(e)[k] == l[k]); }
    }
}

// ---------------------------------------------------------------
// [A11, B45 M5] The log a restart starts from
// ---------------------------------------------------------------

/// A restart's log (`RawNode::new_from_store`): the persisted certificate's log `prev`, a covered `Ready(0)` mark
/// with the stored hard state, and a step-aside segment.
pub open spec fn restart_log(prev: Seq<GEntry>, hs: HardState) -> Seq<GEntry> {
    prev.push(ready_mark_of(hs, 0))
        .push(persisted_mark_of(0))
        .push(GEntry::Tick)
        .push(GEntry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)))
        .push(GEntry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())))
        .push(GEntry::Set(LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())))
        .push(GEntry::Set(LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())))
        .push(GEntry::Close(ActionLabel::StepAside))
}

// ---------------------------------------------------------------
// [B45, R2' (c)] A Ready record and its mark
// ---------------------------------------------------------------

/// The log holds the `Ready` mark numbered `number` whose certificate's log ends at entry `idx`, of term `term`: what
/// a Ready record with entries `(idx, term)` stands for (`ready()` takes every unstable entry, which end at the last
/// index).
#[verifier::opaque]
pub open spec fn record_marked(log: Seq<GEntry>, number: u64, idx: u64, term: u64) -> bool {
    exists|q: int| #![trigger log[q]] 0 <= q < log.len() && is_ready_mark(log[q]) && mark_number(log[q]) == number
        && idx >= 1 && cert_at(log, q).view.log.len() == idx as int
        && cert_at(log, q).view.log[idx - 1].term == term as int
}

/// Growth keeps the mark where it was.
pub broadcast proof fn lemma_record_marked_grow(l: Seq<GEntry>, l2: Seq<GEntry>, number: u64, idx: u64, term: u64)
    requires record_marked(l, number, idx, term), log_grows(l, l2),
    ensures #![trigger record_marked(l, number, idx, term), log_grows(l, l2)] record_marked(l2, number, idx, term),
{
    reveal(record_marked);
    let q = choose|q: int| #![trigger l[q]] 0 <= q < l.len() && is_ready_mark(l[q]) && mark_number(l[q]) == number
        && idx >= 1 && cert_at(l, q).view.log.len() == idx as int
        && cert_at(l, q).view.log[idx - 1].term == term as int;
    assert(l2.take(l.len() as int)[q] == l[q]);
    assert(l2.take(q) =~= l.take(q)) by {
        assert forall|k: int| 0 <= k < q implies #[trigger] l2.take(q)[k] == l.take(q)[k] by {
            assert(l2.take(l.len() as int)[k] == l[k]);
        }
    }
    assert(l2[q] == l[q]);
    assert(cert_at(l2, q) == cert_at(l, q));
}

/// The mark just pushed for a Ready whose last entry is `(idx, term)`.
pub proof fn lemma_record_marked_push(l: Seq<GEntry>, hs: HardState, number: u64, view: LState, idx: u64, term: u64)
    requires
        replay(l) == view, idx >= 1, view.log.len() == idx as int, view.log[idx - 1].term == term as int,
    ensures record_marked(l.push(ready_mark_of(hs, number)), number, idx, term),
{
    reveal(record_marked);
    let l2 = l.push(ready_mark_of(hs, number));
    let q = l.len() as int;
    assert(l2.take(q) =~= l);
    assert(is_ready_mark(l2[q]) && mark_number(l2[q]) == number);
    assert(cert_at(l2, q).view == view);
}

// ---------------------------------------------------------------
// [B45, R2' (P3)] A leader's persisted index
// ---------------------------------------------------------------

/// The log closes a `BecomeLeader` segment at term `t` whose log has at least `p` entries: a leader's `persisted`
/// stands at most at its log at its election (raft-rs's `become_leader` asserts `persisted == last_index`).
#[verifier::opaque]
pub open spec fn lead_witness(log: Seq<GEntry>, p: u64, t: int) -> bool {
    exists|b: int| #![trigger log[b]] 0 <= b < log.len() && log[b] == GEntry::Close(ActionLabel::BecomeLeader)
        && replay(log.take(b + 1)).current_term == t && p as int <= replay(log.take(b + 1)).log.len()
}

/// A covered `Ready` mark whose certificate's log reaches `p`, with term `term` there: a persisted index the host
/// reported (`on_persist_entries` raises it to a popped record's last entry after checking the term).
#[verifier::opaque]
pub open spec fn persisted_witness(log: Seq<GEntry>, p: u64, term: int) -> bool {
    exists|q: int| #![trigger log[q]] covered(log, q) && 1 <= p && p as int <= cert_at(log, q).view.log.len()
        && cert_at(log, q).view.log[p - 1].term == term
}

#[verifier::opaque]
/// What a leader's persisted index `p` rests on, read off its log: its log at its election (term `t`), or a covered
/// certificate that agrees with the current log on the entry at `p` (term `tp`). M5 closes the second case with
/// RaftOR's log matching (b45.md §3c).
pub open spec fn persisted_ok_log(log: Seq<GEntry>, p: u64, t: int, tp: int) -> bool {
    lead_witness(log, p, t) || persisted_witness(log, p, tp)
}

/// Growth keeps both witnesses where they were.
pub broadcast proof fn lemma_persisted_ok_grow(l: Seq<GEntry>, l2: Seq<GEntry>, p: u64, t: int, tp: int)
    requires persisted_ok_log(l, p, t, tp), log_grows(l, l2),
    ensures #![trigger persisted_ok_log(l, p, t, tp), log_grows(l, l2)] persisted_ok_log(l2, p, t, tp),
{
    reveal(persisted_ok_log);
    if lead_witness(l, p, t) {
        reveal(lead_witness);
        let b = choose|b: int| #![trigger l[b]] 0 <= b < l.len() && l[b] == GEntry::Close(ActionLabel::BecomeLeader)
            && replay(l.take(b + 1)).current_term == t && p as int <= replay(l.take(b + 1)).log.len();
        assert(l2.take(l.len() as int)[b] == l[b]);
        assert(l2.take(b + 1) =~= l.take(b + 1)) by {
            assert forall|k: int| 0 <= k < b + 1 implies #[trigger] l2.take(b + 1)[k] == l.take(b + 1)[k] by {
                assert(l2.take(l.len() as int)[k] == l[k]);
            }
        }
        assert(l2[b] == l[b]);
    } else {
        lemma_persisted_witness_grow(l, l2, p, tp);
    }
}

/// A push keeps both witnesses.
pub broadcast proof fn lemma_persisted_ok_push_auto(l: Seq<GEntry>, e: GEntry, p: u64, t: int, tp: int)
    requires persisted_ok_log(l, p, t, tp),
    ensures #[trigger] persisted_ok_log(l.push(e), p, t, tp),
{
    crate::protocol::Raft::ghost_log::lemma_log_grows_push(l, e);
    lemma_persisted_ok_grow(l, l.push(e), p, t, tp);
}

/// Rolling back a pushed opener keeps both witnesses (a `Close` and the marks sit before it).
pub proof fn lemma_persisted_ok_drop_opener(l0: Seq<GEntry>, e: GEntry, p: u64, t: int, tp: int)
    requires persisted_ok_log(l0.push(e), p, t, tp), e is Recv || e is Tick,
    ensures persisted_ok_log(l0, p, t, tp),
{
    reveal(persisted_ok_log);
    let l = l0.push(e);
    if lead_witness(l, p, t) {
        reveal(lead_witness);
        let b = choose|b: int| #![trigger l[b]] 0 <= b < l.len() && l[b] == GEntry::Close(ActionLabel::BecomeLeader)
            && replay(l.take(b + 1)).current_term == t && p as int <= replay(l.take(b + 1)).log.len();
        assert(b < l0.len());
        assert(l.take(b + 1) =~= l0.take(b + 1));
        assert(l0[b] == l[b]);
    } else {
        reveal(persisted_witness);
        let q = choose|q: int| #![trigger l[q]] covered(l, q) && 1 <= p && p as int <= cert_at(l, q).view.log.len()
            && cert_at(l, q).view.log[p - 1].term == tp;
        assert(q < l0.len());
        let z = choose|z: int| q < z < l.len() && is_persisted_mark(#[trigger] l[z]) && mark_number(l[q]) <= mark_number(l[z]);
        assert(z < l0.len());
        assert(l0[z] == l[z] && l0[q] == l[q]);
        assert(covered(l0, q));
        assert(l.take(q) =~= l0.take(q));
        assert(cert_at(l0, q) == cert_at(l, q));
    }
}

/// Growth keeps a persisted witness.
pub proof fn lemma_persisted_witness_grow(l: Seq<GEntry>, l2: Seq<GEntry>, p: u64, term: int)
    requires persisted_witness(l, p, term), log_grows(l, l2),
    ensures persisted_witness(l2, p, term),
{
    reveal(persisted_witness);
    let q = choose|q: int| #![trigger l[q]] covered(l, q) && 1 <= p && p as int <= cert_at(l, q).view.log.len()
        && cert_at(l, q).view.log[p - 1].term == term;
    core::lemma_covered_grow::<RaftP>(l, l2, q);
    assert(l2.take(l.len() as int)[q] == l[q]);
    assert(l2.take(q) =~= l.take(q)) by {
        assert forall|k: int| 0 <= k < q implies #[trigger] l2.take(q)[k] == l.take(q)[k] by {
            assert(l2.take(l.len() as int)[k] == l[k]);
        }
    }
    assert(l2[q] == l[q]);
    assert(cert_at(l2, q) == cert_at(l, q));
}

/// The `BecomeLeader` close just pushed: the log there has at least `p` entries.
pub proof fn lemma_lead_witness_close(l: Seq<GEntry>, p: u64, t: int)
    requires
        replay(l.push(GEntry::Close(ActionLabel::BecomeLeader))).current_term == t,
        p as int <= replay(l.push(GEntry::Close(ActionLabel::BecomeLeader))).log.len(),
    ensures lead_witness(l.push(GEntry::Close(ActionLabel::BecomeLeader)), p, t),
{
    reveal(lead_witness);
    let l2 = l.push(GEntry::Close(ActionLabel::BecomeLeader));
    let b = l.len() as int;
    assert(l2.take(b + 1) =~= l2);
    assert(l2[b] == GEntry::Close(ActionLabel::BecomeLeader));
}

/// The host reported persisted a Ready numbered at least `nr`, whose record ends at `(idx, term)`: its mark is now
/// covered.
pub proof fn lemma_persisted_witness_report(l: Seq<GEntry>, number: u64, nr: u64, idx: u64, term: u64)
    requires record_marked(l, nr, idx, term), nr <= number,
    ensures persisted_witness(l.push(persisted_mark_of(number)), idx, term as int),
{
    reveal(record_marked);
    reveal(persisted_witness);
    let l2 = l.push(persisted_mark_of(number));
    let q = choose|q: int| #![trigger l[q]] 0 <= q < l.len() && is_ready_mark(l[q]) && mark_number(l[q]) == nr
        && idx >= 1 && cert_at(l, q).view.log.len() == idx as int
        && cert_at(l, q).view.log[idx - 1].term == term as int;
    assert(l2[q] == l[q]);
    assert(l2.take(q) =~= l.take(q));
    assert(cert_at(l2, q) == cert_at(l, q));
    let z = l.len() as int;
    assert(is_persisted_mark(l2[z]) && mark_number(l2[z]) == number);
    assert(q < z && mark_number(l2[q]) <= mark_number(l2[z]));
    assert(covered(l2, q));
}

// ---------------------------------------------------------------
// [B45, R2' (e)] A leader's commits, with what they counted it for
// ---------------------------------------------------------------

pub open spec fn is_commit_close(e: GEntry) -> bool {
    e matches GEntry::Close(ActionLabel::AdvanceCommitIndex { .. })
}

pub open spec fn commit_close_index(e: GEntry) -> int {
    match e {
        GEntry::Close(ActionLabel::AdvanceCommitIndex { new_commit_index }) => new_commit_index,
        _ => 0,
    }
}

/// A commit to `nci` from state `s` counts the node only up to a length its log `l` witnesses: one at or below the
/// commit index (the node is then not counted), or one `persisted_ok_log` holds of (Raft+'s commit guard, read off
/// the log: b45.md §3c).
pub open spec fn commit_witnessed(l: Seq<GEntry>, s: LState, c: LConstants, nci: int) -> bool {
    exists|d: u64| #![trigger commit_quorum_plus(s, c, nci, d as int)]
        commit_quorum_plus(s, c, nci, d as int)
        && (d as int <= s.commit_index
            || (d as int <= s.log.len() && persisted_ok_log(l, d, s.current_term, s.log[d - 1].term)))
}

/// Every `AdvanceCommitIndex` segment of the log is witnessed where it closed.
#[verifier::opaque]
pub open spec fn commits_ok(log: Seq<GEntry>, c: LConstants) -> bool {
    forall|k: int| #![trigger log[k]] 0 <= k < log.len() && is_commit_close(log[k]) ==>
        commit_witnessed(log.take(k), seg_state(log.take(k)), c, commit_close_index(log[k]))
}

pub proof fn lemma_commits_empty(c: LConstants)
    ensures commits_ok(Seq::<GEntry>::empty(), c),
{
    reveal(commits_ok);
}

/// A prefix keeps it.
pub proof fn lemma_commits_take(l: Seq<GEntry>, c: LConstants, n: int)
    requires commits_ok(l, c), 0 <= n <= l.len(),
    ensures commits_ok(l.take(n), c),
{
    reveal(commits_ok);
    let l2 = l.take(n);
    assert forall|k: int| #![trigger l2[k]] 0 <= k < l2.len() && is_commit_close(l2[k]) implies
        commit_witnessed(l2.take(k), seg_state(l2.take(k)), c, commit_close_index(l2[k])) by {
        assert(l2[k] == l[k]);
        assert(l2.take(k) =~= l.take(k));
    }
}

/// Growth by no commit close keeps it.
pub proof fn lemma_commits_grow(l: Seq<GEntry>, l2: Seq<GEntry>, c: LConstants)
    requires commits_ok(l, c), log_grows(l, l2), forall|k: int| l.len() <= k < l2.len() ==> !is_commit_close(#[trigger] l2[k]),
    ensures commits_ok(l2, c),
{
    reveal(commits_ok);
    assert forall|k: int| #![trigger l2[k]] 0 <= k < l2.len() && is_commit_close(l2[k]) implies
        commit_witnessed(l2.take(k), seg_state(l2.take(k)), c, commit_close_index(l2[k])) by {
        assert(k < l.len());
        assert(l2.take(l.len() as int)[k] == l[k]);
        assert(l2.take(k) =~= l.take(k)) by {
            assert forall|j: int| 0 <= j < k implies #[trigger] l2.take(k)[j] == l.take(k)[j] by {
                assert(l2.take(l.len() as int)[j] == l[j]);
            }
        }
    }
}

/// A push of anything but a commit close keeps it.
pub broadcast proof fn lemma_commits_push_auto(l: Seq<GEntry>, e: GEntry, c: LConstants)
    requires commits_ok(l, c), !is_commit_close(e),
    ensures #[trigger] commits_ok(l.push(e), c),
{
    crate::protocol::Raft::ghost_log::lemma_log_grows_push(l, e);
    assert forall|k: int| l.len() <= k < l.push(e).len() implies !is_commit_close(#[trigger] l.push(e)[k]) by {
        assert(l.push(e)[k] == e);
    }
    lemma_commits_grow(l, l.push(e), c);
}

/// A commit close pushed with its witness keeps it.
pub proof fn lemma_commits_push_close(l: Seq<GEntry>, c: LConstants, nci: int)
    requires commits_ok(l, c), commit_witnessed(l, seg_state(l), c, nci),
    ensures commits_ok(l.push(GEntry::Close(ActionLabel::AdvanceCommitIndex { new_commit_index: nci })), c),
{
    reveal(commits_ok);
    let l2 = l.push(GEntry::Close(ActionLabel::AdvanceCommitIndex { new_commit_index: nci }));
    assert forall|k: int| #![trigger l2[k]] 0 <= k < l2.len() && is_commit_close(l2[k]) implies
        commit_witnessed(l2.take(k), seg_state(l2.take(k)), c, commit_close_index(l2[k])) by {
        if k < l.len() {
            assert(l2[k] == l[k]);
            assert(l2.take(k) =~= l.take(k));
        } else {
            assert(l2.take(k) =~= l);
        }
    }
}

} // verus!

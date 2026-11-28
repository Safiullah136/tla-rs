//! [DL7-2, DL7-4] The writer's ghost log in the port (docs/ghost-log/delta-rs/roadmap.md §9): the commit loop is
//! one writer of the distributed spec (`protocol/Delta/dist.rs`). This module holds the abstraction from the port's
//! histories of bytes to the spec's, the step from the loop's guarantee (`lands`) to the spec's permission
//! (`guar`), and the two points at which the loop records: before a PUT (it learns the history it has read and
//! attempts: `wl_put`), and at its return (it learns and tells: `wl_finish`).
//!
//! `WLog` is the writer's log, behind its handle (`GLog`), with its receive record (the histories it learned; the
//! send record is `StoreView::puts`). It is passed beside the store's view.
use crate::ports::deltars::coupling::history::*;
use crate::ports::deltars::coupling::landing::*;
use crate::ports::deltars::coupling::views::{app_ids_of, protocols_of};
use crate::ports::deltars::coupling::store::{absent, mine_at, owner, grows_except, StoreView, SAns, rx_known, rx_grows}; // [DL8]
use crate::ports::deltars::shims::bytes::Bytes;
use crate::protocol::Delta::model;
use crate::protocol::Delta::dist::*;
use crate::protocol::Delta::dist_log::*;
use crate::protocol::ghost_log_core::{Entry, log_inv_from};
use crate::protocol::ghost_log_local::wf;
use crate::protocol::ghost_log_handle::GLog;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------
// The abstraction
// ---------------------------------------------------------------

/// A commit as the spec's store holds it: the spec commit of the bytes, and whether they hold no duplicate add.
pub open spec fn dc(b: Bytes) -> DCommit {
    DCommit { c: abs_commit(b), wf: unique_adds(decode(b)) }
}

pub open spec fn dc_fn() -> spec_fn(Bytes) -> DCommit {
    |b: Bytes| dc(b)
}

/// The spec's history of a history of bytes.
pub open spec fn dh(h: Seq<Bytes>) -> Seq<DCommit> {
    h.map_values(dc_fn())
}

/// A writer's constants: its node index, its transaction id, the data files its transaction adds.
pub open spec fn wconsts(i: int, me: int, K: TxnIn) -> DConsts {
    DConsts { store: false, me: i, id: me, files: add_ids(K.acts) }
}

pub proof fn lemma_dh_clog(h: Seq<Bytes>)
    ensures clog(dh(h)) == abs_log(h),
{
    assert(clog(dh(h)) =~= abs_log(h));
}

pub proof fn lemma_dh_take(h: Seq<Bytes>, v: int)
    requires 0 <= v <= h.len(),
    ensures dh(h.take(v)) == dh(h).take(v),
{
    assert(dh(h.take(v)) =~= dh(h).take(v));
}

/// The spec's rely of the abstracted history is the port's.
pub proof fn lemma_rely(h: Seq<Bytes>)
    requires rely_s(dh(h)),
    ensures rely(h),
{
    lemma_dh_clog(h);
    assert forall|k: int| 0 <= k < h.len() implies crate::protocol::Delta::live::entry_ok(abs_log(h), k) && unique_adds(decode(#[trigger] h[k])) by {
        assert(dh(h)[k].wf);
    }
    if h.len() > 0 {
        assert(dh(h)[0].c.proto is Some);
    }
}

/// THE PERMISSION FROM THE GUARANTEE: what the loop proves before a PUT (`lands`) is the spec's `guar` for the
/// writer, and the bytes are the request's commit.
pub proof fn lemma_guar(i: int, K: TxnIn, hv: Seq<Bytes>, b: Bytes)
    requires
        lands(K, hv, b),
        views_eq(decode(b), K.acts),
        K.app_ids == app_ids_of(K.acts).to_set(),
    ensures
        guar(wconsts(i, owner(b), K), dh(hv), abs_txn(K, hv), unique_adds(decode(b))),
        put_commit(owner(b), abs_txn(K, hv), unique_adds(decode(b))) == dc(b),
{
    let t = abs_txn(K, hv);
    let me = owner(b);
    lemma_abs_commit_txn(K, hv, b);
    assert(t.adds.dom() =~= add_ids(K.acts));
    if rely_s(dh(hv)) {
        lemma_rely(hv);
        lemma_dh_clog(hv);
        assert(abs_log(hv.push(b)) =~= abs_log(hv).push(abs_commit(b)));
        if hv.len() == 0 {
            assert(protocols_of(decode(b)).len() > 0);
            assert(t.proto is Some);
        }
    }
}

// ---------------------------------------------------------------
// The writer's log beside the store's view
// ---------------------------------------------------------------

/// The writer's log and its receive record, and the history of bytes it last learned.
pub struct WLog {
    pub log: Tracked<GLog<DeltaD>>,
    // [DL8] the receive record moved to the view (`StoreView::recvd`): the store's shims, which take the view, cross it
    pub hk: Ghost<Seq<Bytes>>,
    /// [A26, application out] What the writer told its application, as it crossed: the outcome the commit returns.
    /// An I/O record, extended by `wl_finish` only, at the return (`scripts/io_boundary_lint.py`).
    pub told: Tracked<crate::protocol::ghost_log_io::IoRec<model::Outcome>>,
}

impl WLog {
    /// A fresh writer's log: empty, bound to the writer's constants.
    pub fn new(Ghost(c): Ghost<DConsts>) -> (r: Self)
        requires !c.store,
        ensures wcert(r), wlog_ok(r.log@, c), wnode(r.log@) == init_node(), r.log@@ == Seq::<Entry<DeltaD>>::empty(), r.hk@ == Seq::<Bytes>::empty(),
            r.told@@ == Seq::<model::Outcome>::empty(),
    {
        let tracked g: GLog<DeltaD> = GLog::new(c);
        proof {
            GLog::<DeltaD>::lemma_spec_of(Seq::<Entry<DeltaD>>::empty(), c);
            g.lemma_ok();
        }
        let tracked told: crate::protocol::ghost_log_io::IoRec<model::Outcome> = crate::protocol::ghost_log_io::IoRec::new(); // [A26]
        WLog { log: Tracked(g), hk: Ghost(Seq::empty()), told: Tracked(told) }
    }
}

/// The writer's index among the spec's nodes.
pub open spec fn widx(wl: WLog) -> int {
    wl.log@.consts().me
}

/// What the handle guarantees of the log (`GLog::lemma_ok`), stated where the composition reads it: the log is
/// certified from its start state, well formed, and ends at a `Close`.
pub open spec fn wcert(wl: WLog) -> bool {
    &&& log_inv_from::<DeltaD>(wl.log@.start(), wl.log@@, wl.log@.consts())
    &&& wf::<DeltaD>(wl.log@@)
    &&& (wl.log@@.len() == 0 || wl.log@@.last() is Close)
}

/// A put as the request the spec's writer sends: the version is the length of the history below it.
pub open spec fn put_msg(i: int, p: (Seq<Bytes>, Bytes)) -> DMsg {
    DMsg::Put { from: i, v: p.0.len() as int, d: dc(p.1) }
}

/// [DL8] A store's answer as the spec's message to writer `i`: the store handed it the prefix it then knew.
pub open spec fn ans_msg(i: int, a: SAns) -> DMsg {
    DMsg::Hist { to: i, h: dh(a.known) }
}

/// [DL8] Every receipt in `rs` is the reading, for writer `i`, of one of the store's answers the receive record holds.
pub open spec fn answered(rs: Seq<DMsg>, i: int, sv: StoreView) -> bool {
    forall|j: int| #![trigger rs[j]] 0 <= j < rs.len() ==>
        exists|t: int| 0 <= t < sv.recvd@@.len() && rs[j] == #[trigger] ans_msg(i, sv.recvd@@[t])
}

/// [DL8] IOMatch's receive half: every receipt the log names is the reading of one of the store's answers the receive
/// record holds.
pub open spec fn recvs_answered(wl: WLog, sv: StoreView) -> bool {
    answered(recv_rec(wl.log@@), widx(wl), sv)
}

/// IOMATCH, both halves, between the log and the host's records: [DL8] every receipt the log names is the reading of
/// one of the store's answers (and the view is the last answer's), and the sends the log records are the puts the
/// store was handed (`StoreView::puts`, which the store's shim extends at every put), in order.
pub open spec fn io_ok(wl: WLog, sv: StoreView) -> bool {
    &&& rx_known(sv)
    &&& recvs_answered(wl, sv)
    &&& sent_rec(wl.log@@).len() == sv.puts@@.len()
    &&& forall|j: int| #![trigger sv.puts@@[j]] 0 <= j < sv.puts@@.len() ==> sent_rec(wl.log@@)[j] == put_msg(widx(wl), sv.puts@@[j])
}

// ---------------------------------------------------------------
// [StateMatch] The one format (theory/contract-framework.md §8.4; coupling.md §6): the writer keeps none of its
// node's state. What it learned, what it sent and what it told all crossed its I/O, so every field of the view is
// the replay's, every tie is `true`, and the clauses that tie the node to the loop are IOMatch's (`wl_io`).
// ---------------------------------------------------------------

/// The writer's node as the code holds it: nothing of it; every field is the replay's.
pub open spec fn wview(r: DNode) -> DNode {
    DNode {
        hist: r.hist,   // [replay]
        puts: r.puts,   // [replay]
        told: r.told,   // [replay]
    }
}

/// when: -; relation: true. reason: the code keeps no history of its own; the history the writer learned is tied to
/// the store's answers and to the bytes it learned by IOMatch (`wl_io`, `io_ok`). The loop's `read_snapshot` is a
/// prefix of the store's versions but can be older than what the writer learned, so it is not this field.
pub open spec fn tie_hist(s: DNode) -> bool { true }

/// when: -; relation: true. reason: the code keeps no list of its requests; they are tied to the put record by
/// IOMatch (`wl_io`, `io_ok`).
pub open spec fn tie_puts(s: DNode) -> bool { true }

/// when: -; relation: true. reason: what the writer told is its return value, tied by IOMatch (`wl_io` while the loop
/// runs: nothing told; `wl_finish` at the return).
pub open spec fn tie_told(s: DNode) -> bool { true }

/// The ties, together: none connects the node to executable state.
pub open spec fn replay_fields_inv(s: DNode) -> bool {
    &&& tie_hist(s)
    &&& tie_puts(s)
    &&& tie_told(s)
}

/// IOMATCH for the node's fields, while the loop runs: the writer has told nothing; its history is the bytes it last
/// learned, a prefix of the store's versions as the loop knows them; its requests are the put record's.
pub open spec fn wl_io(wl: WLog, sv: StoreView) -> bool {
    let n = wnode(wl.log@);
    &&& n.told is None
    &&& n.hist == dh(wl.hk@)
    &&& wl.hk@.len() <= sv.h@@.len()
    &&& forall|j: int| 0 <= j < wl.hk@.len() ==> #[trigger] sv.h@@[j] == wl.hk@[j]
    &&& n.puts.len() == sv.puts@@.len()
    &&& forall|j: int| #![trigger sv.puts@@[j]] 0 <= j < n.puts.len() ==> n.puts[j].hv == dh(sv.puts@@[j].0)
}

/// THE COUPLING between the writer's log and the loop's view of the store: the log is the writer's (LogRefines);
/// StateMatch, in the one format, empty (the view is the replay, no tie); IOMatch for the node's fields (`wl_io`)
/// and for the records (`io_ok`); the handle's guarantee.
pub open spec fn wl_coupled(wl: WLog, K: TxnIn, sv: StoreView) -> bool {
    let n = wnode(wl.log@);
    &&& wlog_ok(wl.log@, wconsts(widx(wl), sv.me@, K))
    &&& wview(n) == n
    &&& replay_fields_inv(n)
    &&& wl_io(wl, sv)
    &&& io_ok(wl, sv)
    &&& wcert(wl)
    &&& wl.told@@ == Seq::<model::Outcome>::empty()   // [A26] nothing told yet: nothing crossed to the application
}

/// THE SEND INTERFACE'S CONDITION (`shims/object_store.rs::put_opts`, `FileSystemCommitter::commit`): the request
/// for version `v` with the bytes `b` stands in the writer's log as the last segment's send.
pub open spec fn put_recorded(wl: WLog, v: int, b: Bytes) -> bool {
    sent_last(wl.log@@, DMsg::Put { from: widx(wl), v, d: dc(b) })
}

/// A fresh writer's log is coupled with a view that shows no put.
pub proof fn lemma_wl_fresh(wl: WLog, K: TxnIn, sv: StoreView)
    requires
        wlog_ok(wl.log@, wconsts(widx(wl), sv.me@, K)), wnode(wl.log@) == init_node(),
        wl.hk@ == Seq::<Bytes>::empty(), sv.puts@@.len() == 0,
        wl.log@@ == Seq::<Entry<DeltaD>>::empty(), rx_known(sv), wcert(wl),
        wl.told@@ == Seq::<model::Outcome>::empty(),
    ensures wl_coupled(wl, K, sv),
{
    assert(dh(wl.hk@) =~= init_node().hist);
    assert(recv_rec(wl.log@@) =~= Seq::<DMsg>::empty());
}

/// [DL8] The receive record grew: every receipt is still an answer's.
pub proof fn lemma_answered_grow(wl: WLog, a: StoreView, n: StoreView)
    requires recvs_answered(wl, a), a.recvd@@.is_prefix_of(n.recvd@@),
    ensures recvs_answered(wl, n),
{
    let rs = recv_rec(wl.log@@);
    assert forall|j: int| #![trigger rs[j]] 0 <= j < rs.len() implies
        exists|t: int| 0 <= t < n.recvd@@.len() && rs[j] == #[trigger] ans_msg(widx(wl), n.recvd@@[t]) by {
        let t = choose|t: int| 0 <= t < a.recvd@@.len() && rs[j] == #[trigger] ans_msg(widx(wl), a.recvd@@[t]);
        assert(n.recvd@@[t] == a.recvd@@[t]);
    }
}

/// [DL8] The same, as a broadcast for exits with no proof block (an `.await?` that returns the callee's error): the
/// receipts stay answered once the receive record grows.
pub broadcast proof fn lemma_answered_prefix(rs: Seq<DMsg>, i: int, a: StoreView, n: StoreView)
    requires answered(rs, i, a), rx_grows(a, n),
    ensures #![trigger answered(rs, i, n), rx_grows(a, n)] answered(rs, i, n),
{
    let ra = a.recvd@@;
    let rn = n.recvd@@;
    assert(ra.is_prefix_of(rn));
    assert(ra =~= rn.subrange(0, ra.len() as int));
    assert forall|j: int| #![trigger rs[j]] 0 <= j < rs.len() implies
        exists|t: int| 0 <= t < rn.len() && rs[j] == #[trigger] ans_msg(i, rn[t]) by {
        assert(exists|t: int| 0 <= t < ra.len() && rs[j] == #[trigger] ans_msg(i, ra[t]));
        let t = choose|t: int| 0 <= t < ra.len() && rs[j] == #[trigger] ans_msg(i, ra[t]);
        assert(rn.subrange(0, ra.len() as int)[t] == rn[t]);
        assert(rn[t] == ra[t]);
    }
}

/// [DL8] The log learned the view: the receipt is the last answer's reading.
pub proof fn lemma_answered_learn(wl0: WLog, wl1: WLog, sv: StoreView)
    requires recvs_answered(wl0, sv), rx_known(sv), widx(wl1) == widx(wl0),
        recv_rec(wl1.log@@) == recv_rec(wl0.log@@).push(DMsg::Hist { to: widx(wl0), h: dh(sv.h@@) }),
    ensures recvs_answered(wl1, sv),
{
    let r0 = recv_rec(wl0.log@@);
    let r1 = recv_rec(wl1.log@@);
    assert forall|j: int| #![trigger r1[j]] 0 <= j < r1.len() implies
        exists|t: int| 0 <= t < sv.recvd@@.len() && r1[j] == #[trigger] ans_msg(widx(wl1), sv.recvd@@[t]) by {
        if j < r0.len() {
            assert(r1[j] == r0[j]);
        } else {
            let t = sv.recvd@@.len() - 1;
            assert(ans_msg(widx(wl1), sv.recvd@@[t]) == r1[j]);
        }
    }
}

/// The store's view grew by others' versions: the coupling holds.
pub proof fn lemma_wl_grow(wl: WLog, K: TxnIn, a: StoreView, n: StoreView)
    requires wl_coupled(wl, K, a), grows_except(a, n, None), rx_grows(a, n),
    ensures wl_coupled(wl, K, n),
{
    lemma_answered_grow(wl, a, n); // [DL8]
    assert forall|j: int| 0 <= j < wl.hk@.len() implies #[trigger] n.h@@[j] == wl.hk@[j] by {
        assert(n.h@@[j] == a.h@@[j]);
    }
}

/// The request recorded by `wl_put` was handed to the store: the coupling holds over the grown view.
pub proof fn lemma_wl_push(wl: WLog, wl0: WLog, K: TxnIn, a: StoreView, n: StoreView, v: int, b: Bytes)
    requires
        wl_coupled(wl0, K, a), grows_except(a, n, Some((v, b))), rx_grows(a, n),
        0 <= v <= a.h@@.len(),
        wl.log@.consts() == wl0.log@.consts(), wl.log@.start() == wl0.log@.start(),
        wlog_ok(wl.log@, wl0.log@.consts()),
        wl.hk@ == a.h@@,
        wnode(wl.log@).told is None,
        wnode(wl.log@).hist == dh(a.h@@),
        wnode(wl.log@).puts.len() == wnode(wl0.log@).puts.len() + 1,
        forall|j: int| 0 <= j < wnode(wl0.log@).puts.len() ==> wnode(wl.log@).puts[j] == #[trigger] wnode(wl0.log@).puts[j],
        wnode(wl.log@).puts.last().hv == dh(a.h@@.take(v)),
        recvs_answered(wl, a), wcert(wl),
        wl.told@@ == Seq::<model::Outcome>::empty(), // [A26]
        sent_rec(wl.log@@) == sent_rec(wl0.log@@).push(DMsg::Put { from: widx(wl0), v, d: dc(b) }),
    ensures wl_coupled(wl, K, n),
{
    lemma_answered_grow(wl, a, n); // [DL8]
    assert forall|j: int| #![trigger n.puts@@[j]] 0 <= j < n.puts@@.len() implies sent_rec(wl.log@@)[j] == put_msg(widx(wl), n.puts@@[j]) by {
        if j < a.puts@@.len() {
            assert(n.puts@@[j] == a.puts@@[j]);
        }
    }
    assert forall|j: int| 0 <= j < wl.hk@.len() implies #[trigger] n.h@@[j] == wl.hk@[j] by {}
    assert forall|j: int| #![trigger n.puts@@[j]] 0 <= j < wnode(wl.log@).puts.len() implies wnode(wl.log@).puts[j].hv == dh(n.puts@@[j].0) by {
        if j < a.puts@@.len() {
            assert(n.puts@@[j] == a.puts@@[j]);
            assert(wnode(wl.log@).puts[j] == wnode(wl0.log@).puts[j]);
        }
    }
}

/// BEFORE A PUT: the writer learns the history the loop has read, then attempts: the request for version `v` with
/// the bytes `b` is certified (the loop's `lands`, the writer nowhere in the history, every earlier put lost) and
/// recorded. The send interface (`FileSystemCommitter::commit`, the store's `put_opts`) requires `sent_last`.
pub fn wl_put(wl: &mut WLog, Ghost(K): Ghost<TxnIn>, Ghost(sv): Ghost<StoreView>, Ghost(v): Ghost<int>, Ghost(b): Ghost<Bytes>)
    requires
        wl_coupled(*old(wl), K, sv),
        absent(sv.h@@, sv.me@),
        puts_lost(sv),
        0 <= v <= sv.h@@.len(),
        lands(K, sv.h@@.take(v), b),
        owner(b) == sv.me@,
        views_eq(decode(b), K.acts),
        K.app_ids == app_ids_of(K.acts).to_set(),
    ensures
        wl.log@.consts() == old(wl).log@.consts(), wl.log@.start() == old(wl).log@.start(),
        wlog_ok(wl.log@, old(wl).log@.consts()),
        old(wl).log@@.is_prefix_of(wl.log@@),
        put_recorded(*wl, v, b),
        wl.hk@ == sv.h@@,
        wnode(wl.log@).told is None,
        wl.told == old(wl).told, // [A26] nothing crosses to the application at a put
        wnode(wl.log@).hist == dh(sv.h@@),
        wnode(wl.log@).puts.len() == wnode(old(wl).log@).puts.len() + 1,
        forall|j: int| 0 <= j < wnode(old(wl).log@).puts.len() ==> wnode(wl.log@).puts[j] == #[trigger] wnode(old(wl).log@).puts[j],
        wnode(wl.log@).puts.last().hv == dh(sv.h@@.take(v)),
        recvs_answered(*wl, sv), wcert(*wl), // [DL8]
        sent_rec(wl.log@@) == sent_rec(old(wl).log@@).push(DMsg::Put { from: widx(*old(wl)), v, d: dc(b) }),
{
    let ghost c = wconsts(widx(*wl), sv.me@, K);
    let ghost n0 = wnode(wl.log@);
    let ghost hd = dh(sv.h@@);
    let ghost t = abs_txn(K, sv.h@@.take(v));
    let ghost wf = unique_adds(decode(b));
    proof {
        // the view it learns extends the one it had
        assert(n0.hist.is_prefix_of(hd)) by {
            assert forall|j: int| 0 <= j < n0.hist.len() implies n0.hist[j] == #[trigger] hd[j] by {
                assert(sv.h@@[j] == wl.hk@[j]);
            }
        }
        let w0 = *wl;
        wl_learn(wl.log.borrow_mut(), hd);
        lemma_answered_learn(w0, *wl, sv); // [DL8] the receipt is the last answer's reading
        let w1 = *wl;
        let n1 = wnode(wl.log@);
        // the writer is nowhere in the history, and every earlier request is lost
        assert(absent_s(hd, c.id)) by {
            assert forall|k: int| 0 <= k < hd.len() implies (#[trigger] hd[k]).c.txn != c.id by {
                assert(owner(sv.h@@[k]) != sv.me@);
            }
        }
        assert forall|j: int| 0 <= j < n1.puts.len() implies (#[trigger] n1.puts[j]).hv.len() < n1.hist.len() by {
            assert(put_lost(sv, j));
            assert(n1.puts[j].hv == dh(sv.puts@@[j].0));
        }
        lemma_guar(widx(*wl), K, sv.h@@.take(v), b);
        lemma_dh_take(sv.h@@, v);
        wl_attempt(wl.log.borrow_mut(), v, t, wf);
        assert(wnode(wl.log@).puts.last() == PutRec { hv: hd.take(v), known: hd, t, wf });
        assert(recv_rec(wl.log@@) == recv_rec(w1.log@@)); // [DL8] the attempt receives nothing
        assert forall|j: int| 0 <= j < n0.puts.len() implies wnode(wl.log@).puts[j] == #[trigger] n0.puts[j] by {}
        wl.log.borrow().lemma_ok();
    }
    wl.hk = Ghost(sv.h@@);
}

/// AT THE RETURN: the writer learns the history the loop ends with, and tells its application what the loop
/// reports: `Committed(v)` when the history shows its commit at `v` and nowhere else; `Conflict` when it is in no
/// version and every put is lost; otherwise it does not know.
pub fn wl_finish(wl: &mut WLog, Ghost(K): Ghost<TxnIn>, Ghost(sv): Ghost<StoreView>, Ghost(o): Ghost<model::Outcome>)
    requires
        wl_coupled(*old(wl), K, sv),
        o matches model::Outcome::Committed(v) ==> mine_at(sv.h@@, sv.me@, v),
        o is Conflict ==> absent(sv.h@@, sv.me@) && puts_lost(sv),
    ensures
        wl_done(*wl, K, sv, o),
        wl.log@.consts() == old(wl).log@.consts(), wl.log@.start() == old(wl).log@.start(),
        old(wl).log@@.is_prefix_of(wl.log@@),
{
    let ghost c = wconsts(widx(*wl), sv.me@, K);
    let ghost n0 = wnode(wl.log@);
    let ghost hd = dh(sv.h@@);
    proof {
        assert(n0.hist.is_prefix_of(hd)) by {
            assert forall|j: int| 0 <= j < n0.hist.len() implies n0.hist[j] == #[trigger] hd[j] by {
                assert(sv.h@@[j] == wl.hk@[j]);
            }
        }
        let l0 = wl.log@@;
        let w0 = *wl;
        wl_learn(wl.log.borrow_mut(), hd);
        lemma_answered_learn(w0, *wl, sv); // [DL8] the receipt is the last answer's reading
        let w1 = *wl;
        let n1 = wnode(wl.log@);
        let l1 = wl.log@@;
        match o {
            model::Outcome::Committed(v) => {},
            model::Outcome::Conflict => {
                assert(absent_s(hd, c.id)) by {
                    assert forall|k: int| 0 <= k < hd.len() implies (#[trigger] hd[k]).c.txn != c.id by {
                        assert(owner(sv.h@@[k]) != sv.me@);
                    }
                }
                assert forall|j: int| 0 <= j < n1.puts.len() implies (#[trigger] n1.puts[j]).hv.len() < n1.hist.len() by {
                    assert(put_lost(sv, j));
                    assert(n1.puts[j].hv == dh(sv.puts@@[j].0));
                }
            },
            model::Outcome::Unknown => {},
        }
        wl_tell(wl.log.borrow_mut(), o);
        wl.told.borrow_mut().cross(seq![o]); // [A26] the outcome crosses to the application with the return
        assert(Seq::<model::Outcome>::empty() + seq![o] =~= seq![o]);
        assert(recv_rec(wl.log@@) == recv_rec(w1.log@@)); // [DL8] the telling receives nothing
        wl.log.borrow().lemma_ok();
        assert(l0.is_prefix_of(wl.log@@)) by {
            assert forall|k: int| 0 <= k < l0.len() implies #[trigger] l0[k] == wl.log@@[k] by { assert(l0[k] == l1[k]); }
        }
    }
    wl.hk = Ghost(sv.h@@);
}

/// What the writer's log says when the loop has returned: it told `o`, its view is the loop's history, its
/// requests are the loop's puts.
pub open spec fn wl_done(wl: WLog, K: TxnIn, sv: StoreView, o: model::Outcome) -> bool {
    let n = wnode(wl.log@);
    &&& wlog_ok(wl.log@, wconsts(widx(wl), sv.me@, K))
    &&& n.told == Some(o)
    &&& n.hist == dh(sv.h@@)
    &&& n.puts.len() == sv.puts@@.len()
    &&& forall|j: int| #![trigger sv.puts@@[j]] 0 <= j < n.puts.len() ==> n.puts[j].hv == dh(sv.puts@@[j].0)
    &&& io_ok(wl, sv)
    &&& wcert(wl)
    &&& told_step(wl)
}

/// [A26, application out] IOMatch of the application channel over the commit, against the log: the record of what
/// crossed to the application is exactly what the log says the writer told (equal: one outcome at the return, none
/// before it).
pub open spec fn told_step(wl: WLog) -> bool {
    wl.told@@ == (match wnode(wl.log@).told { Some(o) => seq![o], None => Seq::<model::Outcome>::empty() })
}

// ---------------------------------------------------------------
// [IOMatch at the step, against the log; theory/contract-framework.md §8.6] The case has one step, a commit
// (`PreparedCommit::into_future_entry`): it makes the two records and the log, empty, and returns them. So what
// the records gained in the call is the records, and what the log gained is the log.
// ---------------------------------------------------------------

/// How the log reads a put the store was handed: the request the spec's writer `i` sends.
pub open spec fn put_view(i: int) -> spec_fn((Seq<Bytes>, Bytes)) -> DMsg {
    |p: (Seq<Bytes>, Bytes)| put_msg(i, p)
}

/// How the log reads an answer of the store: an entry is a receipt (`None`), and it reads the answer `x` when the
/// message it names is `x`'s reading for writer `i`.
pub open spec fn rx_reads(i: int) -> spec_fn(Entry<DeltaD>, Option<SAns>) -> bool {
    |e: Entry<DeltaD>, a: Option<SAns>| recv_of()(e) is Some && (a matches Some(x) ==> recv_of()(e) == Some(ans_msg(i, x)))
}

/// [IOMatch at the step] Over one commit, from records and a log that began empty:
/// - what crossed: the send record gained its puts, the receive record the store's answers;
/// - send, *equal*: the puts, read as the writer's requests, are the messages the log records as sent, in order;
/// - receive, *among*: every receipt of the log reads an answer the store gave in this call. (Among, not equal:
///   the writer reads the store more often than the spec's writer learns from it.)
#[verifier::opaque]
pub open spec fn io_step(wl: WLog, sv: StoreView) -> bool {
    &&& crate::protocol::ghost_log_io::sent_gains(Seq::<(Seq<Bytes>, Bytes)>::empty(), sv.puts@@, sv.puts@@)
    &&& crate::protocol::ghost_log_io::recvd_gains(Seq::<SAns>::empty(), sv.recvd@@, sv.recvd@@)
    &&& crate::protocol::ghost_log_io::sent_equal(Seq::<(Seq<Bytes>, Bytes)>::empty(), sv.puts@@, put_view(widx(wl)), sent_rec(wl.log@@))
    &&& crate::protocol::ghost_log_io::recvd_among(Seq::<SAns>::empty(), sv.recvd@@, 0, wl.log@@, rx_reads(widx(wl)))
}

/// The step's statement is the invariant's at the return (`io_ok`), the records having begun empty.
pub proof fn lemma_io_step(wl: WLog, sv: StoreView)
    requires io_ok(wl, sv),
    ensures io_step(wl, sv),
{
    reveal(io_step);
    let i = widx(wl);
    let ps = sv.puts@@;
    let rs = sv.recvd@@;
    let l = wl.log@@;
    let e0 = Seq::<(Seq<Bytes>, Bytes)>::empty();
    let a0 = Seq::<SAns>::empty();
    assert(e0 + ps =~= ps);
    assert(a0 + rs =~= rs);
    crate::protocol::ghost_log_io::lemma_gain_of(e0, ps, ps);
    crate::protocol::ghost_log_io::lemma_gain_of(a0, rs, rs);
    assert(ps.map_values(put_view(i)) =~= sent_rec(l)) by {
        assert forall|j: int| 0 <= j < ps.len() implies #[trigger] ps.map_values(put_view(i))[j] == sent_rec(l)[j] by {
            assert(sent_rec(l)[j] == put_msg(i, ps[j]));
        }
    }
    assert forall|q: int| 0 <= q < l.len() && rx_reads(i)(#[trigger] l[q], None) implies
        exists|t: int| 0 <= t < rs.len() && rx_reads(i)(l[q], Some(#[trigger] rs[t])) by {
        crate::protocol::ghost_log_exec::lemma_picks_has::<DeltaD, DMsg>(l, recv_of(), q);
        let j = choose|j: int| 0 <= j < recv_rec(l).len() && #[trigger] recv_rec(l)[j] == recv_of()(l[q])->Some_0;
        let t = choose|t: int| 0 <= t < rs.len() && recv_rec(l)[j] == #[trigger] ans_msg(i, rs[t]);
        assert(rx_reads(i)(l[q], Some(rs[t])));
    }
}

} // verus!

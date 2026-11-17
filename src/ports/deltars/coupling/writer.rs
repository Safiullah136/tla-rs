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
use crate::ports::deltars::coupling::store::{absent, mine_at, owner, grows_except, StoreView};
use crate::ports::deltars::shims::bytes::Bytes;
use crate::protocol::Delta::model;
use crate::protocol::Delta::dist::*;
use crate::protocol::Delta::dist_log::*;
use crate::protocol::ghost_log_core::{Entry, log_inv_from};
use crate::protocol::ghost_log_local::wf;
use crate::protocol::ghost_log_handle::{GLog, GHist};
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
    pub recvd: Tracked<GHist<DMsg>>,
    pub hk: Ghost<Seq<Bytes>>,
}

impl WLog {
    /// A fresh writer's log: empty, bound to the writer's constants.
    pub fn new(Ghost(c): Ghost<DConsts>) -> (r: Self)
        requires !c.store,
        ensures wcert(r), wlog_ok(r.log@, c), wnode(r.log@) == init_node(), r.log@@ == Seq::<Entry<DeltaD>>::empty(), r.recvd@@ == Seq::<DMsg>::empty(), r.hk@ == Seq::<Bytes>::empty(),
    {
        let tracked g: GLog<DeltaD> = GLog::new(c);
        let tracked h: GHist<DMsg> = GHist::new(Seq::empty());
        proof {
            GLog::<DeltaD>::lemma_spec_of(Seq::<Entry<DeltaD>>::empty(), c);
            g.lemma_ok();
        }
        WLog { log: Tracked(g), recvd: Tracked(h), hk: Ghost(Seq::empty()) }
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

/// IOMATCH, both halves, between the log and the host's records: the receive record is the receipts the log
/// names, and the sends the log records are the puts the store was handed (`StoreView::puts`, which the store's
/// shim extends at every put), in order.
pub open spec fn io_ok(wl: WLog, sv: StoreView) -> bool {
    &&& wl.recvd@@ == recv_rec(wl.log@@)
    &&& sent_rec(wl.log@@).len() == sv.puts@@.len()
    &&& forall|j: int| #![trigger sv.puts@@[j]] 0 <= j < sv.puts@@.len() ==> sent_rec(wl.log@@)[j] == put_msg(widx(wl), sv.puts@@[j])
}

/// THE COUPLING between the writer's log and the loop's view of the store: the log is the writer's, it has told
/// nothing, its view is the history it last learned (a prefix of the one the loop knows), and its requests are the
/// loop's puts.
pub open spec fn wl_coupled(wl: WLog, K: TxnIn, sv: StoreView) -> bool {
    let n = wnode(wl.log@);
    &&& wlog_ok(wl.log@, wconsts(widx(wl), sv.me@, K))
    &&& n.told is None
    &&& n.hist == dh(wl.hk@)
    &&& wl.hk@.len() <= sv.h@@.len()
    &&& forall|j: int| 0 <= j < wl.hk@.len() ==> #[trigger] sv.h@@[j] == wl.hk@[j]
    &&& n.puts.len() == sv.puts@@.len()
    &&& forall|j: int| #![trigger sv.puts@@[j]] 0 <= j < n.puts.len() ==> n.puts[j].hv == dh(sv.puts@@[j].0)
    &&& io_ok(wl, sv)
    &&& wcert(wl)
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
        wl.log@@ == Seq::<Entry<DeltaD>>::empty(), wl.recvd@@ == Seq::<DMsg>::empty(), wcert(wl),
    ensures wl_coupled(wl, K, sv),
{
    assert(dh(wl.hk@) =~= init_node().hist);
}

/// The store's view grew by others' versions: the coupling holds.
pub proof fn lemma_wl_grow(wl: WLog, K: TxnIn, a: StoreView, n: StoreView)
    requires wl_coupled(wl, K, a), grows_except(a, n, None),
    ensures wl_coupled(wl, K, n),
{
    assert forall|j: int| 0 <= j < wl.hk@.len() implies #[trigger] n.h@@[j] == wl.hk@[j] by {
        assert(n.h@@[j] == a.h@@[j]);
    }
}

/// The request recorded by `wl_put` was handed to the store: the coupling holds over the grown view.
pub proof fn lemma_wl_push(wl: WLog, wl0: WLog, K: TxnIn, a: StoreView, n: StoreView, v: int, b: Bytes)
    requires
        wl_coupled(wl0, K, a), grows_except(a, n, Some((v, b))),
        0 <= v <= a.h@@.len(),
        wl.log@.consts() == wl0.log@.consts(), wl.log@.start() == wl0.log@.start(),
        wlog_ok(wl.log@, wl0.log@.consts()),
        wl.hk@ == a.h@@,
        wnode(wl.log@).told is None,
        wnode(wl.log@).hist == dh(a.h@@),
        wnode(wl.log@).puts.len() == wnode(wl0.log@).puts.len() + 1,
        forall|j: int| 0 <= j < wnode(wl0.log@).puts.len() ==> wnode(wl.log@).puts[j] == #[trigger] wnode(wl0.log@).puts[j],
        wnode(wl.log@).puts.last().hv == dh(a.h@@.take(v)),
        wl.recvd@@ == recv_rec(wl.log@@), wcert(wl),
        sent_rec(wl.log@@) == sent_rec(wl0.log@@).push(DMsg::Put { from: widx(wl0), v, d: dc(b) }),
    ensures wl_coupled(wl, K, n),
{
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
        wnode(wl.log@).hist == dh(sv.h@@),
        wnode(wl.log@).puts.len() == wnode(old(wl).log@).puts.len() + 1,
        forall|j: int| 0 <= j < wnode(old(wl).log@).puts.len() ==> wnode(wl.log@).puts[j] == #[trigger] wnode(old(wl).log@).puts[j],
        wnode(wl.log@).puts.last().hv == dh(sv.h@@.take(v)),
        wl.recvd@@ == recv_rec(wl.log@@), wcert(*wl),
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
        wl_learn(wl.log.borrow_mut(), wl.recvd.borrow_mut(), hd);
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
        wl_learn(wl.log.borrow_mut(), wl.recvd.borrow_mut(), hd);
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
}

} // verus!

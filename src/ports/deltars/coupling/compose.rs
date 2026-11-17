//! [DL2 step 3c] The composition at the store (docs/ghost-log/delta-rs/coupling.md §4): the store's history, written
//! by verified writers, is the log of a run of the spec, and what the writers reported agrees with it.
//!
//! Each writer is read at its return through `into_future_body`'s postcondition (`writer_ok`): its put record (every
//! put carries the guarantee `lands`; at most the last can land; after a conflict verdict none can) and its report.
//! The world (`world_ok`, gate class 2) is closed: every version is the bytes of some writer's put, every writer's
//! view is a prefix of the store's history, transaction ids are fresh, and so are data file paths.
//!
//! `theorem_store` proves, in this order:
//! - owners are distinct (P1): a writer's two versions would include an earlier put, which another writer's version
//!   took (the D1 fix's part: no put is retried while the transaction may already be in the history);
//! - the rely of every prefix, by induction over versions: version v's writer guarantees v under the rely of the
//!   versions below, and a landed version removes only live files (P5b) and adds fresh ones;
//! - so every version is landed, and `theorem_compose` gives the run;
//! - the reports: `Committed(v)` names the writer's version; after `Conflict` the writer is in no version, a put
//!   delayed in the network included.
//!
//! [DL7, 2026-11-17] The case's end-to-end theorem is now `dist_bridge.rs::theorem_exec_delta`: the writers' ghost
//! logs and the store's, composed by the library into a behavior of the distributed spec. There the closed world
//! (`world_ok`) is not a premise: the store is one certified node and the network's premises are P1 to P3. This
//! module stays: the loop's postcondition still gives `writer_ok`, and `theorem_store` is the direct argument.
use crate::ports::deltars::coupling::history::*;
use crate::ports::deltars::coupling::landing::*;
use crate::ports::deltars::coupling::store::{mine_at, owner, StoreView};
use crate::ports::deltars::shims::bytes::Bytes;
use crate::protocol::Delta::compose::*;
use crate::protocol::Delta::live::*;
use crate::protocol::Delta::model;
use crate::protocol::Delta::ghost_log::{DeltaP, glog, theorem_glog};
use crate::protocol::ghost_log_core::{log_inv, fully_closed, is_behavior, trace_of, replay};
use vstd::prelude::*;

verus! {

/// One writer's run, read at its return.
pub struct WriterRun {
    pub me: int,
    /// Its fixed inputs (`PreparedCommit::txn_in` of the history it started from).
    pub k: TxnIn,
    /// Its view of the store when `into_future_body` returned.
    pub sv: StoreView,
    /// What it told its application: `Committed(v)`, `Conflict` (a definitive error) or `Unknown`.
    pub report: model::Outcome,
}

/// `into_future_body`'s postcondition, as the composition reads it.
pub open spec fn writer_ok(w: WriterRun) -> bool {
    &&& w.sv.me@ == w.me
    &&& puts_ok(w.k, w.sv)
    &&& forall|i: int| #![trigger w.sv.puts@@[i]] 0 <= i < w.sv.puts@@.len() - 1 ==> put_lost(w.sv, i)
    &&& match w.report {
        model::Outcome::Committed(v) => w.sv.puts@@.len() > 0 && w.sv.puts@@.last().0.len() == v && mine_at(w.sv.h@@, w.me, v),
        model::Outcome::Conflict => puts_lost(w.sv),
        model::Outcome::Unknown => true,
    }
}

/// Writer `w`'s put `i` is version v of `h`.
pub open spec fn put_at(ws: Seq<WriterRun>, h: Seq<Bytes>, v: int, w: int, i: int) -> bool {
    &&& 0 <= w < ws.len()
    &&& 0 <= i < ws[w].sv.puts@@.len()
    &&& ws[w].sv.puts@@[i].0.len() == v
    &&& ws[w].sv.puts@@[i].1 == h[v]
}

/// The closed world (gate class 2): the store's versions are the writers' puts (`src[v]` names version v's writer
/// and put), their views are prefixes of the store's history, transaction ids and data file paths are fresh.
pub open spec fn world_ok(h: Seq<Bytes>, ws: Seq<WriterRun>, src: Seq<(int, int)>) -> bool {
    &&& forall|w: int, j: int| 0 <= w < ws.len() && 0 <= j < ws[w].sv.h@@.len() ==> j < h.len() && #[trigger] ws[w].sv.h@@[j] == h[j]
    &&& forall|a: int, b: int| 0 <= a < ws.len() && 0 <= b < ws.len() && #[trigger] ws[a].me == #[trigger] ws[b].me ==> a == b
    &&& src.len() == h.len()
    &&& forall|v: int| 0 <= v < h.len() ==> put_at(ws, h, v, (#[trigger] src[v]).0, src[v].1)
    &&& adds_fresh(abs_log(h))
}

/// The put that made version v: its prefix is the history below v, and it carries its writer's guarantee.
pub proof fn lemma_version_put(h: Seq<Bytes>, ws: Seq<WriterRun>, src: Seq<(int, int)>, v: int) -> (r: (int, int))
    requires
        world_ok(h, ws, src),
        forall|w: int| 0 <= w < ws.len() ==> #[trigger] writer_ok(ws[w]),
        0 <= v < h.len(),
    ensures
        put_at(ws, h, v, r.0, r.1),
        ws[r.0].sv.puts@@[r.1].0 == h.take(v),
        lands(ws[r.0].k, h.take(v), h[v]),
        owner(h[v]) == ws[r.0].me,
{
    let (w, i) = src[v];
    assert(put_at(ws, h, v, w, i));
    assert(writer_ok(ws[w]));
    let (hv, b) = ws[w].sv.puts@@[i];
    assert forall|j: int| 0 <= j < hv.len() implies #[trigger] hv[j] == h.take(v)[j] by {
        assert(ws[w].sv.h@@[j] == hv[j]);
        assert(ws[w].sv.h@@[j] == h[j]);
    }
    assert(hv =~= h.take(v));
    (w, i)
}

/// P1 at the store: a transaction is in at most one version.
pub proof fn lemma_owners_distinct(h: Seq<Bytes>, ws: Seq<WriterRun>, src: Seq<(int, int)>)
    requires
        world_ok(h, ws, src),
        forall|w: int| 0 <= w < ws.len() ==> #[trigger] writer_ok(ws[w]),
    ensures
        owners_distinct(abs_log(h)),
{
    let log = abs_log(h);
    assert forall|v1: int, v2: int| #![trigger log[v1], log[v2]] 0 <= v1 < log.len() && 0 <= v2 < log.len() && log[v1].txn == log[v2].txn implies v1 == v2 by {
        let (w1, i1) = lemma_version_put(h, ws, src, v1);
        let (w2, i2) = lemma_version_put(h, ws, src, v2);
        assert(owner(h[v1]) == log[v1].txn && owner(h[v2]) == log[v2].txn);
        assert(ws[w1].me == ws[w2].me);
        assert(w1 == w2);
        let sv = ws[w1].sv;
        assert(writer_ok(ws[w1]));
        if i1 < i2 {
            assert(put_lost(sv, i1));
            assert(sv.h@@[v1] == h[v1]);
        } else if i2 < i1 {
            assert(put_lost(sv, i2));
            assert(sv.h@@[v2] == h[v2]);
        }
    }
}

/// `entry_ok` of version k in a prefix holds in the whole log.
pub proof fn lemma_entry_ok_untake(log: Seq<model::Commit>, m: int, k: int)
    requires
        0 <= k < m <= log.len(),
        entry_ok(log.take(m), k),
    ensures
        entry_ok(log, k),
{
    lemma_live_take(log, m, k);
    assert(log.take(m)[k] == log[k]);
    assert forall|f: int, j: int| 0 <= j < k && #[trigger] log[k].adds.contains_key(f) implies !(#[trigger] log[j]).adds.contains_key(f) by {
        assert(log.take(m)[j] == log[j]);
    }
}

/// `landed` reads only the versions up to k.
pub proof fn lemma_landed_extend(l1: Seq<model::Commit>, l2: Seq<model::Commit>, k: int, t: model::Txn)
    requires
        landed(l1, k, t),
        l1.len() <= l2.len(),
        l1 == l2.take(l1.len() as int),
    ensures
        landed(l2, k, t),
{
    assert(l1[k] == l2[k]);
    assert(l1.take(k) =~= l2.take(k));
}

/// Version j of `log` is some transaction's landed commit.
pub open spec fn is_landed(log: Seq<model::Commit>, j: int) -> bool {
    exists|t: model::Txn| #[trigger] landed(log, j, t)
}

/// The rely holds of every prefix of the store's history.
pub proof fn lemma_rely_prefix(h: Seq<Bytes>, ws: Seq<WriterRun>, src: Seq<(int, int)>, v: int)
    requires
        world_ok(h, ws, src),
        forall|w: int| 0 <= w < ws.len() ==> #[trigger] writer_ok(ws[w]),
        0 <= v <= h.len(),
    ensures
        rely(h.take(v)),
        forall|j: int| 0 <= j < v ==> #[trigger] is_landed(abs_log(h), j),
    decreases v,
{
    if v == 0 {
        assert(h.take(0) =~= Seq::<Bytes>::empty());
    } else {
        let u = v - 1;
        lemma_rely_prefix(h, ws, src, u);
        let (w, i) = lemma_version_put(h, ws, src, u);
        let hu = h.take(u);
        let hv = h.take(v);
        assert(hu.push(h[u]) =~= hv);
        // version u's writer's guarantee, under the rely of the versions below
        let t = abs_txn(ws[w].k, hu);
        assert(landed(abs_log(hv), u, t));
        let lv = abs_log(hv);
        // the rely of the prefix up to v
        assert(abs_log(hu) =~= lv.take(u));
        assert forall|k: int| 0 <= k < hv.len() implies entry_ok(lv, k) && unique_adds(decode(#[trigger] hv[k])) by {
            if k < u {
                assert(hu[k] == hv[k]);
                assert(entry_ok(abs_log(hu), k));
                lemma_entry_ok_untake(lv, u, k);
            } else {
                lemma_landed_removes_live(lv, u, t);
                assert forall|f: int, j: int| 0 <= j < u && #[trigger] lv[u].adds.contains_key(f) implies !(#[trigger] lv[j]).adds.contains_key(f) by {
                    assert(lv[j] == abs_log(h)[j] && lv[u] == abs_log(h)[u]);
                }
            }
        }
        if u > 0 {
            assert(hv[0] == hu[0]);
        }
        // landed in the whole log
        assert(abs_log(hv) =~= abs_log(h).take(v));
        lemma_landed_extend(abs_log(hv), abs_log(h), u, t);
        assert forall|j: int| 0 <= j < v implies #[trigger] is_landed(abs_log(h), j) by {
            if j == u {
                assert(landed(abs_log(h), u, t));
            }
        }
    }
}

/// The spec transactions of the versions.
pub open spec fn txns_of(h: Seq<Bytes>) -> Seq<model::Txn> {
    Seq::new(h.len(), |v: int| choose|t: model::Txn| landed(abs_log(h), v, t))
}

/// The composition at the store: the store's history is the log of a behaviour of the spec (P1, P2, P4, P5 hold of
/// it, `safety.rs`), and what every writer reported agrees with the history.
pub proof fn theorem_store(h: Seq<Bytes>, ws: Seq<WriterRun>, src: Seq<(int, int)>)
    requires
        world_ok(h, ws, src),
        forall|w: int| 0 <= w < ws.len() ==> #[trigger] writer_ok(ws[w]),
    ensures
        is_run(run_of(abs_log(h), txns_of(h), h.len() as int)),
        run_of(abs_log(h), txns_of(h), h.len() as int).last().log == abs_log(h),
        crate::protocol::Delta::safety::inv(run_of(abs_log(h), txns_of(h), h.len() as int).last()),
        // LogRefines through the shared core: the table's ghost log is certified and fully closed, its trace is a
        // behaviour of the spec, and it replays to the store's history
        log_inv::<DeltaP>(glog(abs_log(h), txns_of(h), h.len() as int), ()),
        fully_closed::<DeltaP>(glog(abs_log(h), txns_of(h), h.len() as int)),
        is_behavior::<DeltaP>(trace_of::<DeltaP>(glog(abs_log(h), txns_of(h), h.len() as int)), ()),
        replay::<DeltaP>(glog(abs_log(h), txns_of(h), h.len() as int)).log == abs_log(h),
        forall|w: int| 0 <= w < ws.len() ==> match (#[trigger] ws[w]).report {
            model::Outcome::Committed(v) => 0 <= v < h.len() && abs_log(h)[v].txn == ws[w].me,
            model::Outcome::Conflict => forall|v: int| 0 <= v < h.len() ==> (#[trigger] abs_log(h)[v]).txn != ws[w].me,
            model::Outcome::Unknown => true,
        },
{
    let log = abs_log(h);
    let ts = txns_of(h);
    lemma_owners_distinct(h, ws, src);
    lemma_rely_prefix(h, ws, src, h.len() as int);
    assert forall|j: int| 0 <= j < log.len() implies #[trigger] landed(log, j, ts[j]) by {
        assert(is_landed(log, j));
    }
    theorem_compose(log, ts);
    theorem_glog(log, ts);
    // the reports
    assert forall|w: int| 0 <= w < ws.len() implies match (#[trigger] ws[w]).report {
        model::Outcome::Committed(v) => 0 <= v < h.len() && abs_log(h)[v].txn == ws[w].me,
        model::Outcome::Conflict => forall|v: int| 0 <= v < h.len() ==> (#[trigger] abs_log(h)[v]).txn != ws[w].me,
        model::Outcome::Unknown => true,
    } by {
        assert(writer_ok(ws[w]));
        let sv = ws[w].sv;
        match ws[w].report {
            model::Outcome::Committed(v) => {
                assert(sv.h@@[v] == h[v]);
            },
            model::Outcome::Conflict => {
                assert forall|v: int| 0 <= v < h.len() implies (#[trigger] abs_log(h)[v]).txn != ws[w].me by {
                    let (w2, i) = lemma_version_put(h, ws, src, v);
                    if owner(h[v]) == ws[w].me {
                        assert(ws[w2].me == ws[w].me);
                        assert(w2 == w);
                        assert(put_lost(sv, i));
                        assert(sv.h@@[v] == h[v]);
                    }
                }
            },
            model::Outcome::Unknown => {},
        }
    }
}

} // verus!

//! [DL7-1, DL7-5] The distributed Delta protocol on the shared composition (docs/ghost-log/delta-rs/roadmap.md §9):
//! every action of a node keeps the distributed invariant (`dist::dinv_s`), so the certified logs of the store
//! and the writers, interleaved by a schedule under which every message consumed had been sent, form a behavior of
//! the distributed model (`ghost_log_compose`, `ghost_log_run`), and the store's log at every point of it is the log
//! of a run of the abstract model (`compose::theorem_compose`: every version is a `commit` of the model, with its
//! conflict check against the whole log below it).
use vstd::prelude::*;
use super::model::*;
use super::safety::inv;
use super::compose::{landed, owners_distinct, adds_fresh, lemma_landed_removes_live, is_run, run_of, theorem_compose};
use super::live::entry_ok;
use super::dist::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry};
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_run::RunProtocol;

verus! {

// ---------------------------------------------------------------
// Frames
// ---------------------------------------------------------------

/// A step that sends nothing leaves the network as it was.
proof fn lemma_no_sends(net: Set<DMsg>)
    ensures net.union(Seq::<DMsg>::empty().to_set()) == net,
{
    assert(Seq::<DMsg>::empty().to_set() =~= Set::<DMsg>::empty());
    assert(net.union(Set::<DMsg>::empty()) =~= net);
}

/// A step that sends one message adds it.
proof fn lemma_one_send(net: Set<DMsg>, m: DMsg)
    ensures net.union(seq![m].to_set()) == net.insert(m),
{
    assert(seq![m].to_set() =~= set![m]) by {
        assert forall|x: DMsg| #[trigger] seq![m].to_set().contains(x) <==> set![m].contains(x) by {
            if seq![m].contains(x) { let k = choose|k: int| 0 <= k < seq![m].len() && seq![m][k] == x; }
            if x == m { assert(seq![m][0] == m); }
        }
    }
    assert(net.union(set![m]) =~= net.insert(m));
}

/// Distinct writers have distinct transaction ids.
proof fn lemma_ids(cfg: DCfg, a: int, b: int)
    requires dcfg_ok(cfg), 1 <= a < nn(cfg), 1 <= b < nn(cfg), idw(cfg, a) == idw(cfg, b),
    ensures a == b,
{
    assert(cfg.ids[a - 1] == cfg.ids[b - 1]);
}

/// A version of the store's log belongs to the writer whose request it is.
proof fn lemma_owner(cfg: DCfg, ds: DState, k: int) -> (r: (int, int))
    requires dcfg_ok(cfg), dinv_s(cfg, ds), 0 <= k < store_log(ds).len(),
    ensures src_at(cfg, ds, k, r.0, r.1), store_log(ds)[k].c.txn == idw(cfg, r.0),
        put_ok(cfg, ds, r.0, r.1),
        store_log(ds)[k].c.adds == ds.nodes[r.0].puts[r.1].t.adds,
{
    assert(has_src(cfg, ds, k));
    let (i, j) = choose|i: int, j: int| #[trigger] src_at(cfg, ds, k, i, j);
    assert(put_ok(cfg, ds, i, j));
    (i, j)
}

// ---------------------------------------------------------------
// The store lands a request
// ---------------------------------------------------------------

/// THE LANDING STEP: the request was certified against a prefix of the log of its own length, so against the log;
/// under the log's rely its commit is landed, and its writer has no other version.
pub proof fn lemma_land(cfg: DCfg, ds: DState, from: int, v: int, d: DCommit)
    requires
        dcfg_ok(cfg), dinv_s(cfg, ds),
        ds.net.contains(DMsg::Put { from, v, d }),
        v == store_log(ds).len(),
    ensures
        dinv_s(cfg, dstep_s(cfg, ds, 0, DNode { hist: store_log(ds).push(d), ..ds.nodes[0] }, Seq::<DMsg>::empty())),
{
    let s = store_log(ds);
    let s2 = s.push(d);
    let post = DNode { hist: s2, ..ds.nodes[0] };
    let ds2 = dstep_s(cfg, ds, 0, post, Seq::<DMsg>::empty());
    lemma_no_sends(ds.net);
    assert(ds2.net == ds.net);
    assert(store_log(ds2) == s2);
    assert forall|i: int| 1 <= i < nn(cfg) implies #[trigger] ds2.nodes[i] == ds.nodes[i] by {}

    // the request, and what its writer certified
    assert(msg_ok(cfg, ds, DMsg::Put { from, v, d }));
    let j = choose|j: int| #[trigger] put_is(cfg, ds, from, j, v, d);
    let p = ds.nodes[from].puts[j];
    assert(put_ok(cfg, ds, from, j));
    assert(p.hv.is_prefix_of(s));
    lemma_prefix_eq(p.hv, s);
    let id = idw(cfg, from);
    let t = p.t;
    let c = commit_of(id, t);
    assert(d == DCommit { c, wf: p.wf });
    lemma_clog_push(s, d);
    let l = clog(s);
    let l2 = clog(s2);
    assert(l2 == l.push(c));
    assert(landed(l2, s.len() as int, t));
    assert(l2.take(s.len() as int) =~= l);

    // the writer owns no earlier version
    assert forall|k: int| 0 <= k < s.len() implies (#[trigger] s[k]).c.txn != id by {
        if s[k].c.txn == id {
            let (i2, j2) = lemma_owner(cfg, ds, k);
            lemma_ids(cfg, i2, from);
            let p2 = ds.nodes[from].puts[j2];
            assert(p2.hv.len() == k);
            if j2 < j {
                // the later request's writer knew version k, and saw it another's
                assert(k < p.known.len());
                assert(p.known[k] == s[k]);
                assert(absent_s(p.known, id));
            } else if j < j2 {
                // the later request's writer knew this request's version taken: the log is longer than it
                assert(put_ok(cfg, ds, from, j2));
                assert(ds.nodes[from].puts[j].hv.len() < p2.known.len());
                assert(p2.known.len() <= s.len());
            }
        }
    }
    assert(owners_distinct(l2)) by {
        assert forall|a: int, b: int| #![trigger l2[a], l2[b]] 0 <= a < l2.len() && 0 <= b < l2.len() && l2[a].txn == l2[b].txn implies a == b by {
            if a < s.len() && b < s.len() {
                assert(l[a].txn == l[b].txn);
            } else if a < s.len() {
                assert(s[a].c.txn != id);
            } else if b < s.len() {
                assert(s[b].c.txn != id);
            }
        }
    }
    assert(adds_fresh(l2)) by {
        assert forall|a: int, b: int, f: int| 0 <= a < b < l2.len() && #[trigger] l2[a].adds.contains_key(f) implies !(#[trigger] l2[b]).adds.contains_key(f) by {
            if b < s.len() {
                assert(l[a].adds.contains_key(f));
                assert(!l[b].adds.contains_key(f));
            } else {
                // version a is another writer's: its files are not this writer's
                let (i3, j3) = lemma_owner(cfg, ds, a);
                assert(s[a].c.txn != id);
                assert(i3 != from);
                let t3 = ds.nodes[i3].puts[j3].t;
                assert(t3.adds.dom().contains(f));
                assert(cfg.files[i3 - 1].contains(f));
                if c.adds.contains_key(f) {
                    assert(t.adds.dom().contains(f));
                    assert(cfg.files[from - 1].contains(f));
                }
            }
        }
    }
    // the rely of the new log
    assert(rely_s(s2)) by {
        assert forall|k: int| 0 <= k < s2.len() implies entry_ok(l2, k) && (#[trigger] s2[k]).wf by {
            if k < s.len() {
                assert(s2[k] == s[k]);
                lemma_entry_ok_untake(l2, s.len() as int, k);
            } else {
                lemma_landed_removes_live(l2, k, t);
            }
        }
        if s.len() > 0 { assert(s2[0] == s[0]); }
    }
    assert forall|k: int| 0 <= k < s2.len() implies #[trigger] is_landed(l2, k) by {
        if k < s.len() {
            assert(is_landed(l, k));
            let tk = choose|tk: Txn| #[trigger] landed(l, k, tk);
            lemma_landed_extend(l, l2, k, tk);
        }
    }
    // the views, the network, the requests, the sources
    assert forall|i: int| 1 <= i < nn(cfg) implies (#[trigger] ds2.nodes[i]).hist.is_prefix_of(s2) by {
        assert(ds.nodes[i].hist.is_prefix_of(s));
    }
    assert forall|m: DMsg| #[trigger] ds2.net.contains(m) implies msg_ok(cfg, ds2, m) by {
        assert(msg_ok(cfg, ds, m));
        match m {
            DMsg::Hist { to, h } => {},
            DMsg::Put { from: f2, v: v2, d: d2 } => {
                let j2 = choose|j2: int| #[trigger] put_is(cfg, ds, f2, j2, v2, d2);
                assert(put_is(cfg, ds2, f2, j2, v2, d2));
            },
        }
    }
    assert forall|i: int, j2: int| 1 <= i < nn(cfg) && 0 <= j2 < ds2.nodes[i].puts.len() implies #[trigger] put_ok(cfg, ds2, i, j2) by {
        assert(put_ok(cfg, ds, i, j2));
    }
    assert forall|k: int| 0 <= k < s2.len() implies #[trigger] has_src(cfg, ds2, k) by {
        if k < s.len() {
            let (i2, j2) = lemma_owner(cfg, ds, k);
            assert(s2.take(k) =~= s.take(k));
            assert(src_at(cfg, ds2, k, i2, j2));
        } else {
            assert(s2.take(k) =~= s);
            assert(src_at(cfg, ds2, k, from, j));
        }
    }
    assert forall|i: int| 1 <= i < nn(cfg) implies #[trigger] told_ok(cfg, ds2, i) by {
        assert(told_ok(cfg, ds, i));
        match ds.nodes[i].told {
            Some(Outcome::Committed(vv)) => { assert(s2[vv] == s[vv]); },
            Some(Outcome::Conflict) => {
                if i == from {
                    assert(ds.nodes[i].puts[j].hv.len() < s.len());
                } else {
                    if id == idw(cfg, i) { lemma_ids(cfg, i, from); }
                    assert forall|k: int| 0 <= k < s2.len() implies (#[trigger] s2[k]).c.txn != idw(cfg, i) by {
                        if k < s.len() { assert(s2[k] == s[k]); }
                    }
                }
            },
            _ => {},
        }
    }
}

// ---------------------------------------------------------------
// The steps that change no log
// ---------------------------------------------------------------

/// The store refuses a request, or hands out a prefix of its log.
pub proof fn lemma_store_quiet(cfg: DCfg, ds: DState, sent: Seq<DMsg>, to: int, n: int)
    requires
        dcfg_ok(cfg), dinv_s(cfg, ds),
        sent == Seq::<DMsg>::empty() || (0 <= n <= store_log(ds).len() && sent == seq![DMsg::Hist { to, h: store_log(ds).take(n) }]),
    ensures
        dinv_s(cfg, dstep_s(cfg, ds, 0, ds.nodes[0], sent)),
{
    let s = store_log(ds);
    let ds2 = dstep_s(cfg, ds, 0, ds.nodes[0], sent);
    assert(ds2.nodes =~= ds.nodes);
    if sent == Seq::<DMsg>::empty() {
        lemma_no_sends(ds.net);
    } else {
        lemma_one_send(ds.net, DMsg::Hist { to, h: s.take(n) });
    }
    assert forall|m: DMsg| #[trigger] ds2.net.contains(m) implies msg_ok(cfg, ds2, m) by {
        if ds.net.contains(m) {
            assert(msg_ok(cfg, ds, m));
            match m {
                DMsg::Hist { to, h } => {},
                DMsg::Put { from: f2, v: v2, d: d2 } => {
                    let j2 = choose|j2: int| #[trigger] put_is(cfg, ds, f2, j2, v2, d2);
                    assert(put_is(cfg, ds2, f2, j2, v2, d2));
                },
            }
        }
    }
    assert forall|i: int, j2: int| 1 <= i < nn(cfg) && 0 <= j2 < ds2.nodes[i].puts.len() implies #[trigger] put_ok(cfg, ds2, i, j2) by {
        assert(put_ok(cfg, ds, i, j2));
    }
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] has_src(cfg, ds2, k) by {
        let (i2, j2) = lemma_owner(cfg, ds, k);
        assert(src_at(cfg, ds2, k, i2, j2));
    }
    assert forall|i: int| 1 <= i < nn(cfg) implies #[trigger] told_ok(cfg, ds2, i) by {
        assert(told_ok(cfg, ds, i));
    }
}

/// A writer's step that keeps its requests: it learns a history, or tells its application.
pub proof fn lemma_writer_quiet(cfg: DCfg, ds: DState, i: int, post: DNode)
    requires
        dcfg_ok(cfg), dinv_s(cfg, ds), 1 <= i < nn(cfg),
        post.puts == ds.nodes[i].puts,
        post.hist.is_prefix_of(store_log(ds)),
        post.told == ds.nodes[i].told || (ds.nodes[i].told is None && post.told is Some
            && tell_ok(consts_of(cfg, i), ds.nodes[i], post.told->Some_0) && post.hist == ds.nodes[i].hist),
    ensures
        dinv_s(cfg, dstep_s(cfg, ds, i, post, Seq::<DMsg>::empty())),
{
    let s = store_log(ds);
    let ds2 = dstep_s(cfg, ds, i, post, Seq::<DMsg>::empty());
    lemma_no_sends(ds.net);
    assert(store_log(ds2) == s);
    assert forall|x: int| 1 <= x < nn(cfg) implies (#[trigger] ds2.nodes[x]).hist.is_prefix_of(s) by {
        if x != i { assert(ds2.nodes[x] == ds.nodes[x]); assert(ds.nodes[x].hist.is_prefix_of(s)); }
    }
    assert forall|m: DMsg| #[trigger] ds2.net.contains(m) implies msg_ok(cfg, ds2, m) by {
        assert(msg_ok(cfg, ds, m));
        match m {
            DMsg::Hist { to, h } => {},
            DMsg::Put { from: f2, v: v2, d: d2 } => {
                let j2 = choose|j2: int| #[trigger] put_is(cfg, ds, f2, j2, v2, d2);
                assert(ds2.nodes[f2].puts == ds.nodes[f2].puts);
                assert(put_is(cfg, ds2, f2, j2, v2, d2));
            },
        }
    }
    assert forall|x: int, j2: int| 1 <= x < nn(cfg) && 0 <= j2 < ds2.nodes[x].puts.len() implies #[trigger] put_ok(cfg, ds2, x, j2) by {
        assert(ds2.nodes[x].puts == ds.nodes[x].puts);
        assert(put_ok(cfg, ds, x, j2));
    }
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] has_src(cfg, ds2, k) by {
        let (i2, j2) = lemma_owner(cfg, ds, k);
        assert(ds2.nodes[i2].puts == ds.nodes[i2].puts);
        assert(src_at(cfg, ds2, k, i2, j2));
    }
    assert forall|x: int| 1 <= x < nn(cfg) implies #[trigger] told_ok(cfg, ds2, x) by {
        assert(told_ok(cfg, ds, x));
        if x == i && post.told != ds.nodes[i].told {
            let id = idw(cfg, i);
            let h = ds.nodes[i].hist;
            assert(h.is_prefix_of(s));
            match post.told {
                Some(Outcome::Committed(v)) => { assert(s[v] == h[v]); },
                Some(Outcome::Conflict) => {
                    // a version beyond the view would be a request of this writer for a version beyond the view
                    assert forall|k: int| 0 <= k < s.len() implies (#[trigger] s[k]).c.txn != id by {
                        if k < h.len() {
                            assert(s[k] == h[k]);
                        } else if s[k].c.txn == id {
                            let (i2, j2) = lemma_owner(cfg, ds, k);
                            lemma_ids(cfg, i2, i);
                            assert(ds.nodes[i].puts[j2].hv.len() == k);
                        }
                    }
                },
                _ => {},
            }
        } else {
            assert(ds2.nodes[x].told == ds.nodes[x].told && ds2.nodes[x].puts == ds.nodes[x].puts);
        }
    }
}

/// A writer sends a request it certified.
pub proof fn lemma_attempt(cfg: DCfg, ds: DState, i: int, v: int, t: Txn, wf: bool)
    requires
        dcfg_ok(cfg), dinv_s(cfg, ds), 1 <= i < nn(cfg),
        node_step(consts_of(cfg, i), ds.nodes[i], DNode { puts: ds.nodes[i].puts.push(PutRec { hv: ds.nodes[i].hist.take(v), known: ds.nodes[i].hist, t, wf }), ..ds.nodes[i] },
            DLabel::Attempt { v, t, wf }, seq![DMsg::Put { from: i, v, d: put_commit(idw(cfg, i), t, wf) }]),
    ensures
        dinv_s(cfg, dstep_s(cfg, ds, i, DNode { puts: ds.nodes[i].puts.push(PutRec { hv: ds.nodes[i].hist.take(v), known: ds.nodes[i].hist, t, wf }), ..ds.nodes[i] },
            seq![DMsg::Put { from: i, v, d: put_commit(idw(cfg, i), t, wf) }])),
{
    let s = store_log(ds);
    let n0 = ds.nodes[i];
    let pr = PutRec { hv: n0.hist.take(v), known: n0.hist, t, wf };
    let post = DNode { puts: n0.puts.push(pr), ..n0 };
    let msg = DMsg::Put { from: i, v, d: put_commit(idw(cfg, i), t, wf) };
    let ds2 = dstep_s(cfg, ds, i, post, seq![msg]);
    lemma_one_send(ds.net, msg);
    let jn = n0.puts.len() as int;
    assert(store_log(ds2) == s);
    assert forall|x: int| 1 <= x < nn(cfg) implies (#[trigger] ds2.nodes[x]).hist.is_prefix_of(s) by {
        assert(ds.nodes[x].hist.is_prefix_of(s));
    }
    assert forall|m: DMsg| #[trigger] ds2.net.contains(m) implies msg_ok(cfg, ds2, m) by {
        if ds.net.contains(m) {
            assert(msg_ok(cfg, ds, m));
            match m {
                DMsg::Hist { to, h } => {},
                DMsg::Put { from: f2, v: v2, d: d2 } => {
                    let j2 = choose|j2: int| #[trigger] put_is(cfg, ds, f2, j2, v2, d2);
                    if f2 == i { assert(post.puts[j2] == n0.puts[j2]); }
                    assert(put_is(cfg, ds2, f2, j2, v2, d2));
                },
            }
        } else {
            assert(m == msg);
            assert(ds2.nodes[i] == post);
            assert(post.puts[jn] == pr);
            let v0 = v;
            let d0 = put_commit(idw(cfg, i), t, wf);
            assert(ds2.nodes[i].puts[jn] == pr);
            assert(put_is(cfg, ds2, i, jn, v0, d0));
            assert(exists|j: int| #[trigger] put_is(cfg, ds2, i, j, v0, d0));
            assert(msg == DMsg::Put { from: i, v: v0, d: d0 });
            assert(has_put(cfg, ds2, i, v0, d0));
            assert(msg_ok(cfg, ds2, msg));
        }
    }
    assert forall|x: int, j2: int| 1 <= x < nn(cfg) && 0 <= j2 < ds2.nodes[x].puts.len() implies #[trigger] put_ok(cfg, ds2, x, j2) by {
        if x == i {
            if j2 < jn {
                assert(put_ok(cfg, ds, i, j2));
                assert(post.puts[j2] == n0.puts[j2]);
                assert forall|j3: int| 0 <= j3 < j2 implies (#[trigger] ds2.nodes[i].puts[j3]).hv.len() < post.puts[j2].known.len() by {
                    assert(post.puts[j3] == n0.puts[j3]);
                }
            } else {
                assert(post.puts[jn] == pr);
                assert(n0.hist.is_prefix_of(s));
                assert forall|j3: int| 0 <= j3 < j2 implies (#[trigger] ds2.nodes[i].puts[j3]).hv.len() < pr.known.len() by {
                    assert(post.puts[j3] == n0.puts[j3]);
                }
            }
        } else {
            assert(put_ok(cfg, ds, x, j2));
        }
    }
    assert forall|k: int| 0 <= k < s.len() implies #[trigger] has_src(cfg, ds2, k) by {
        let (i2, j2) = lemma_owner(cfg, ds, k);
        if i2 == i { assert(post.puts[j2] == n0.puts[j2]); }
        assert(src_at(cfg, ds2, k, i2, j2));
    }
    assert forall|x: int| 1 <= x < nn(cfg) implies #[trigger] told_ok(cfg, ds2, x) by {
        assert(told_ok(cfg, ds, x));
    }
}

// ---------------------------------------------------------------
// One step
// ---------------------------------------------------------------

/// THE STEP LEMMA: an action of a node, whose triggering message (if it has one) is in the network, keeps the
/// distributed invariant.
pub proof fn lemma_dstep(cfg: DCfg, ds: DState, i: int, post: DNode, label: DLabel, sent: Seq<DMsg>)
    requires
        dcfg_ok(cfg), dinv_s(cfg, ds), 0 <= i < nn(cfg),
        node_step(consts_of(cfg, i), ds.nodes[i], post, label, sent),
        match label {
            DLabel::Land { from, v, d } => ds.net.contains(DMsg::Put { from, v, d }),
            DLabel::Refuse { from, v, d } => ds.net.contains(DMsg::Put { from, v, d }),
            DLabel::Learn { to, h } => ds.net.contains(DMsg::Hist { to, h }),
            _ => true,
        },
    ensures
        dinv_s(cfg, dstep_s(cfg, ds, i, post, sent)),
        dnext_s(cfg, ds, dstep_s(cfg, ds, i, post, sent)),
{
    let ds2 = dstep_s(cfg, ds, i, post, sent);
    assert(ds2.nodes[i] == post);
    assert(node_step(consts_of(cfg, i), ds.nodes[i], ds2.nodes[i], label, sent));
    match label {
        DLabel::Land { from, v, d } => { lemma_land(cfg, ds, from, v, d); },
        DLabel::Refuse { from, v, d } => { lemma_store_quiet(cfg, ds, sent, 0, 0); },
        DLabel::Serve { to, n } => { lemma_store_quiet(cfg, ds, sent, to, n); },
        DLabel::Learn { to, h } => {
            assert(msg_ok(cfg, ds, DMsg::Hist { to, h }));
            lemma_writer_quiet(cfg, ds, i, post);
        },
        DLabel::Attempt { v, t, wf } => { lemma_attempt(cfg, ds, i, v, t, wf); },
        DLabel::Tell { o } => {
            assert(ds.nodes[i].hist.is_prefix_of(store_log(ds)));
            lemma_writer_quiet(cfg, ds, i, post);
        },
    }
}

// ---------------------------------------------------------------
// The library's composition and run theorem
// ---------------------------------------------------------------

pub open spec fn dinit_s(cfg: DCfg) -> DState {
    DState { nodes: Seq::new(nn(cfg) as nat, |i: int| init_node()), net: Set::empty() }
}

/// The message a segment consumes: its trigger's.
pub open spec fn trig_msg(e: Option<Entry<DeltaD>>) -> Option<DMsg> {
    match e {
        Some(Entry::Recv(_, m)) => Some(m),
        _ => None,
    }
}

impl ComposeProtocol for DeltaD {
    type Cfg = DCfg;
    type DState = DState;

    open spec fn n(cfg: DCfg) -> int { nn(cfg) }
    open spec fn cfg_ok(cfg: DCfg) -> bool { dcfg_ok(cfg) }
    open spec fn consts(cfg: DCfg, i: int) -> DConsts { consts_of(cfg, i) }
    open spec fn init_of(cfg: DCfg, i: int) -> DNode { init_node() }
    open spec fn node_of(ds: DState, i: int) -> DNode { ds.nodes[i] }
    open spec fn dinit(cfg: DCfg) -> DState { dinit_s(cfg) }
    open spec fn dstep(cfg: DCfg, ds: DState, i: int, log: Seq<Entry<Self>>, k: int) -> DState {
        dstep_s(cfg, ds, i, gc::seg_post_from::<DeltaD>(init_node(), log, k), gc::seg_sent::<DeltaD>(log, k))
    }
    open spec fn dnext(cfg: DCfg, ds: DState, ds_: DState) -> bool { dnext_s(cfg, ds, ds_) }
    open spec fn dinv(cfg: DCfg, ds: DState) -> bool { dinv_s(cfg, ds) }
    /// What the network guarantees before the segment runs: the message it consumes was sent.
    open spec fn admits(cfg: DCfg, ds: DState, i: int, log: Seq<Entry<Self>>, k: int) -> bool {
        trig_msg(gc::seg_trig::<DeltaD>(log, k)) matches Some(m) ==> ds.net.contains(m)
    }

    proof fn lemma_init(cfg: DCfg) {
        let ds = dinit_s(cfg);
        assert(store_log(ds) == Seq::<DCommit>::empty());
        assert(clog(store_log(ds)) =~= Seq::<Commit>::empty());
        assert forall|i: int| 1 <= i < nn(cfg) implies #[trigger] told_ok(cfg, ds, i) by {}
    }

    proof fn lemma_step(cfg: DCfg, ds: DState, i: int, log: Seq<Entry<Self>>, k: int) {
        gc::lemma_seg_facts::<DeltaD>(init_node(), log, consts_of(cfg, i), k);
        let label = gc::seg_label::<DeltaD>(log, k);
        let post = gc::seg_post_from::<DeltaD>(init_node(), log, k);
        let sent = gc::seg_sent::<DeltaD>(log, k);
        lemma_dstep(cfg, ds, i, post, label, sent);
    }
}

impl RunProtocol for DeltaD {
    type Pkt = DMsg;

    open spec fn consumed(cfg: DCfg, i: int, log: Seq<Entry<Self>>, k: int) -> Option<DMsg> {
        trig_msg(gc::seg_trig::<DeltaD>(log, k))
    }
    open spec fn emits(cfg: DCfg, j: int, log: Seq<Entry<Self>>, k: int, p: DMsg) -> bool {
        gc::seg_sent::<DeltaD>(log, k).contains(p)
    }
    open spec fn in_net(cfg: DCfg, ds: DState, p: DMsg) -> bool { ds.net.contains(p) }
    open spec fn node_scope(cfg: DCfg, i: int, log: Seq<Entry<Self>>) -> bool { true }

    proof fn lemma_emits_in_net(cfg: DCfg, ds: DState, j: int, log: Seq<Entry<Self>>, k: int, p: DMsg) {
        assert(gc::seg_sent::<DeltaD>(log, k).to_set().contains(p));
    }

    proof fn lemma_in_net_kept(cfg: DCfg, ds: DState, j: int, log: Seq<Entry<Self>>, k: int, p: DMsg) {
    }

    proof fn lemma_admits(cfg: DCfg, ds: DState, i: int, log: Seq<Entry<Self>>, k: int) {
    }
}

// ---------------------------------------------------------------
// Safety: the store's log is a run of the abstract model
// ---------------------------------------------------------------

/// The transaction each version landed as.
pub open spec fn txns_at(l: Seq<Commit>) -> Seq<Txn> {
    Seq::new(l.len(), |k: int| choose|t: Txn| #[trigger] landed(l, k, t))
}

/// The table's ghost log of the history `l` (`ghost_log.rs`: one `Prepare` and one `Commit` segment per version)
/// refines the abstract spec.
pub open spec fn table_refines(l: Seq<Commit>) -> bool {
    let g = crate::protocol::Delta::ghost_log::glog(l, txns_at(l), l.len() as int);
    &&& crate::protocol::ghost_log_core::log_inv::<crate::protocol::Delta::ghost_log::DeltaP>(g, ())
    &&& crate::protocol::ghost_log_core::fully_closed::<crate::protocol::Delta::ghost_log::DeltaP>(g)
    &&& crate::protocol::ghost_log_core::is_behavior::<crate::protocol::Delta::ghost_log::DeltaP>(crate::protocol::ghost_log_core::trace_of::<crate::protocol::Delta::ghost_log::DeltaP>(g), ())
    &&& crate::protocol::ghost_log_core::replay::<crate::protocol::Delta::ghost_log::DeltaP>(g).log == l
}

/// THE SAFETY THEOREM OF THE DISTRIBUTED SPEC: in every state that satisfies the distributed invariant, the store's
/// log is the log of a run of the abstract model (`model.rs`: every version a `commit`, its conflict check against
/// the whole log below it), the model's invariant holds there (P1, P2, P4, P5; `safety.rs`), and what every writer
/// told its application agrees with the log.
pub proof fn theorem_dist_safety(cfg: DCfg, ds: DState)
    requires dcfg_ok(cfg), dinv_s(cfg, ds),
    ensures
        is_run(run_of(clog(store_log(ds)), txns_at(clog(store_log(ds))), store_log(ds).len() as int)),
        run_of(clog(store_log(ds)), txns_at(clog(store_log(ds))), store_log(ds).len() as int).last().log == clog(store_log(ds)),
        inv(run_of(clog(store_log(ds)), txns_at(clog(store_log(ds))), store_log(ds).len() as int).last()),
        // LogRefines through the shared core: the table's ghost log of the store's history is certified and fully
        // closed, its trace is a behaviour of the abstract spec, and it replays to the store's log
        table_refines(clog(store_log(ds))),
        forall|i: int| 1 <= i < nn(cfg) ==> match (#[trigger] ds.nodes[i]).told {
            Some(Outcome::Committed(v)) => 0 <= v < store_log(ds).len() && clog(store_log(ds))[v].txn == idw(cfg, i),
            Some(Outcome::Conflict) => forall|k: int| 0 <= k < store_log(ds).len() ==> (#[trigger] clog(store_log(ds))[k]).txn != idw(cfg, i),
            _ => true,
        },
{
    let s = store_log(ds);
    let l = clog(s);
    let ts = txns_at(l);
    assert forall|j: int| 0 <= j < l.len() implies #[trigger] landed(l, j, ts[j]) by {
        assert(is_landed(l, j));
    }
    theorem_compose(l, ts);
    crate::protocol::Delta::ghost_log::theorem_glog(l, ts);
    assert forall|i: int| 1 <= i < nn(cfg) implies match (#[trigger] ds.nodes[i]).told {
        Some(Outcome::Committed(v)) => 0 <= v < s.len() && l[v].txn == idw(cfg, i),
        Some(Outcome::Conflict) => forall|k: int| 0 <= k < s.len() ==> (#[trigger] l[k]).txn != idw(cfg, i),
        _ => true,
    } by {
        assert(told_ok(cfg, ds, i));
    }
}

} // verus!

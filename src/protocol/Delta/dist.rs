//! [DL7-1] The Delta commit protocol as a distributed protocol (docs/ghost-log/delta-rs/roadmap.md §9): the store
//! and the writers as nodes that exchange messages, on the shared library (`ghost_log_core`, `ghost_log_local`,
//! `ghost_log_compose`).
//!
//! Node 0 is the store: its state is the table's log. A writer sends it a PUT request for the version after the
//! history the writer knows; the store lands it if that version is its next one and refuses it otherwise
//! (put-if-absent). The store hands a reader a prefix of its log. Nodes 1.. are the writers, one transaction each.
//! A writer learns histories (its view grows by prefix), attempts (sends a PUT request), and tells its application.
//!
//! What a writer certifies before it sends a request is `guar`: under the rely of the history it knows, its commit
//! lands there as the model's `commit` (`compose::landed`: the conflict rules, against every version it has not
//! read). It is the writer's permission for the one message of its `Attempt`. The safety argument is that of the
//! former store-level composition (`theorem_store`, removed 2026-11-17), as the distributed invariant (`dinv`): a
//! request lands only when the store's log is the
//! history it was certified against, so every version is landed, owners are distinct (a writer attempts again only
//! when its view shows every earlier request lost), and what a writer told its application agrees with the log.
//!
//! A commit carries, beside the model's `Commit`, one bit the model does not see: its encoding is well-formed
//! (the port: the bytes hold no duplicate add). The rely asks it of every version; a writer guarantees it of its own.
use vstd::prelude::*;
use super::model::*;
use super::compose::{landed, owners_distinct, adds_fresh, lemma_landed_removes_live};
use super::live::{entry_ok, lemma_live_take};
use crate::protocol::ghost_log_core::{LogProtocol, Entry};
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_run::RunProtocol;

verus! {

// ---------------------------------------------------------------
// Types
// ---------------------------------------------------------------

/// A commit as the store holds it: the model's commit, and whether its encoding is well-formed.
pub struct DCommit {
    pub c: Commit,
    pub wf: bool,
}

/// A PUT request a writer issued: the history below its version (the request's version is its length), the whole
/// history the writer knew then (`hv` is a prefix of it: a writer may ask for a version it already knows taken, and
/// loses), its transaction as it stood against `hv`, and its encoding's well-formedness.
pub struct PutRec {
    pub hv: Seq<DCommit>,
    pub known: Seq<DCommit>,
    pub t: Txn,
    pub wf: bool,
}

/// A node: the store (its log in `hist`) or a writer (the history it has learned, its requests, what it told).
pub struct DNode {
    pub hist: Seq<DCommit>,
    pub puts: Seq<PutRec>,
    pub told: Option<Outcome>,
}

pub enum DMsg {
    /// Writer `from` asks the store to make `d` version `v`.
    Put { from: int, v: int, d: DCommit },
    /// The store hands writer `to` a prefix of its log.
    Hist { to: int, h: Seq<DCommit> },
}

pub enum DLabel {
    /// The store: the request is for its next version.
    Land { from: int, v: int, d: DCommit },
    /// The store: the version exists (put-if-absent refuses).
    Refuse { from: int, v: int, d: DCommit },
    /// The store hands `to` the first `n` versions.
    Serve { to: int, n: int },
    /// A writer learns a history.
    Learn { to: int, h: Seq<DCommit> },
    /// A writer sends a request for version `v`, at most the one after its view.
    Attempt { v: int, t: Txn, wf: bool },
    /// A writer tells its application.
    Tell { o: Outcome },
}

pub enum DField {
    Node(DNode),
}

/// A node's constants: whether it is the store; its index; a writer's transaction id and the data files it wrote.
pub struct DConsts {
    pub store: bool,
    pub me: int,
    pub id: int,
    pub files: Set<int>,
}

pub open spec fn init_node() -> DNode {
    DNode { hist: Seq::empty(), puts: Seq::empty(), told: None }
}

// ---------------------------------------------------------------
// The rely and the guarantee
// ---------------------------------------------------------------

pub open spec fn dc_c() -> spec_fn(DCommit) -> Commit {
    |d: DCommit| d.c
}

/// The model's log of a history.
pub open spec fn clog(h: Seq<DCommit>) -> Seq<Commit> {
    h.map_values(dc_c())
}

/// What a writer relies on of the history below its version: every version removes live files, adds fresh ones
/// and is well-formed, and version 0 defines the protocol.
pub open spec fn rely_s(h: Seq<DCommit>) -> bool {
    &&& forall|k: int| 0 <= k < h.len() ==> entry_ok(clog(h), k) && (#[trigger] h[k]).wf
    &&& (h.len() > 0 ==> h[0].c.proto is Some)
}

/// No version of `h` is transaction `id`'s.
pub open spec fn absent_s(h: Seq<DCommit>, id: int) -> bool {
    forall|k: int| 0 <= k < h.len() ==> (#[trigger] h[k]).c.txn != id
}

/// The commit a request carries.
pub open spec fn put_commit(id: int, t: Txn, wf: bool) -> DCommit {
    DCommit { c: commit_of(id, t), wf }
}

/// THE WRITER'S GUARANTEE (its permission to send): the files it adds are its own, and under the rely of the
/// history `hv` its commit lands at the next version as the model's `commit`.
pub open spec fn guar(c: DConsts, hv: Seq<DCommit>, t: Txn, wf: bool) -> bool {
    &&& t.adds.dom().subset_of(c.files)
    &&& rely_s(hv) ==> {
        &&& landed(clog(hv).push(commit_of(c.id, t)), hv.len() as int, t)
        &&& wf
        &&& (hv.len() == 0 ==> t.proto is Some)
    }
}

/// What a writer may tell: `Committed(v)` when its view shows its commit at `v`; `Conflict` when its view shows
/// none of its commits and every request it sent lost (the version taken); anything else it does not know.
pub open spec fn tell_ok(c: DConsts, s: DNode, o: Outcome) -> bool {
    match o {
        Outcome::Committed(v) => 0 <= v < s.hist.len() && s.hist[v].c.txn == c.id,
        Outcome::Conflict => absent_s(s.hist, c.id) && forall|j: int| 0 <= j < s.puts.len() ==> (#[trigger] s.puts[j]).hv.len() < s.hist.len(),
        Outcome::Unknown => true,
    }
}

// ---------------------------------------------------------------
// The actions of one node
// ---------------------------------------------------------------

pub open spec fn node_step(c: DConsts, s: DNode, s_: DNode, label: DLabel, sent: Seq<DMsg>) -> bool {
    match label {
        DLabel::Land { from, v, d } => {
            &&& c.store
            &&& v == s.hist.len()
            &&& s_ == (DNode { hist: s.hist.push(d), ..s })
            &&& sent == Seq::<DMsg>::empty()
        },
        DLabel::Refuse { from, v, d } => {
            &&& c.store
            &&& v != s.hist.len()
            &&& s_ == s
            &&& sent == Seq::<DMsg>::empty()
        },
        DLabel::Serve { to, n } => {
            &&& c.store
            &&& 0 <= n <= s.hist.len()
            &&& s_ == s
            &&& sent == seq![DMsg::Hist { to, h: s.hist.take(n) }]
        },
        DLabel::Learn { to, h } => {
            &&& !c.store
            &&& to == c.me
            &&& s.hist.is_prefix_of(h)
            &&& s_ == (DNode { hist: h, ..s })
            &&& sent == Seq::<DMsg>::empty()
        },
        DLabel::Attempt { v, t, wf } => {
            &&& !c.store
            &&& 0 <= v <= s.hist.len()
            &&& s.told is None
            // D1's fix: no request while the transaction may be in the history (its view shows it nowhere, and
            // every earlier request lost)
            &&& absent_s(s.hist, c.id)
            &&& forall|j: int| 0 <= j < s.puts.len() ==> (#[trigger] s.puts[j]).hv.len() < s.hist.len()
            &&& guar(c, s.hist.take(v), t, wf)
            &&& s_ == (DNode { puts: s.puts.push(PutRec { hv: s.hist.take(v), known: s.hist, t, wf }), ..s })
            &&& sent == seq![DMsg::Put { from: c.me, v, d: put_commit(c.id, t, wf) }]
        },
        DLabel::Tell { o } => {
            &&& !c.store
            &&& s.told is None
            &&& tell_ok(c, s, o)
            &&& s_ == (DNode { told: Some(o), ..s })
            &&& sent == Seq::<DMsg>::empty()
        },
    }
}

/// The node log's protocol.
pub struct DeltaD;

impl LogProtocol for DeltaD {
    type State = DNode;
    type Field = DField;
    type Value = ();
    type Label = DLabel;
    type Msg = DMsg;
    type Consts = DConsts;
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }

    open spec fn init() -> DNode { init_node() }
    open spec fn apply(s: DNode, f: DField, v: ()) -> DNode { match f { DField::Node(n) => n } }
    open spec fn enabled(s: DNode, e: Entry<Self>) -> bool { true }
    open spec fn action_holds(label: DLabel, s: DNode, s_: DNode, c: DConsts, sent: Seq<DMsg>) -> bool {
        node_step(c, s, s_, label, sent)
    }
    open spec fn init_ok(s: DNode, c: DConsts) -> bool { s == init_node() }
    open spec fn next(s: DNode, s_: DNode, c: DConsts) -> bool {
        exists|label: DLabel, sent: Seq<DMsg>| #[trigger] node_step(c, s, s_, label, sent)
    }

    proof fn lemma_init_ok(c: DConsts) {
    }

    proof fn lemma_action_next(label: DLabel, s: DNode, s_: DNode, c: DConsts, sent: Seq<DMsg>) {
        assert(node_step(c, s, s_, label, sent));
    }
}

impl LocalInv for DeltaD {
    /// A store's `Land` / `Refuse` and a writer's `Learn` are triggered by the message they name; the rest are
    /// spontaneous.
    open spec fn label_compatible(label: DLabel, trigger: Option<Entry<Self>>) -> bool {
        match label {
            DLabel::Land { from, v, d } => trigger == Some(Entry::<Self>::Recv(from, DMsg::Put { from, v, d })),
            DLabel::Refuse { from, v, d } => trigger == Some(Entry::<Self>::Recv(from, DMsg::Put { from, v, d })),
            DLabel::Learn { to, h } => trigger == Some(Entry::<Self>::Recv(0, DMsg::Hist { to, h })),
            _ => trigger == Some(Entry::<Self>::Tick),
        }
    }
    open spec fn dst_ok(label: DLabel, trigger: Option<Entry<Self>>, dst: int) -> bool { true }
}

// ---------------------------------------------------------------
// The distributed model
// ---------------------------------------------------------------

/// The run's configuration: one transaction id and one set of data files per writer.
pub struct DCfg {
    pub ids: Seq<int>,
    pub files: Seq<Set<int>>,
}

pub struct DState {
    pub nodes: Seq<DNode>,
    pub net: Set<DMsg>,
}

pub open spec fn nn(cfg: DCfg) -> int { cfg.ids.len() as int + 1 }

pub open spec fn consts_of(cfg: DCfg, i: int) -> DConsts {
    if i == 0 {
        DConsts { store: true, me: 0, id: 0, files: Set::empty() }
    } else {
        DConsts { store: false, me: i, id: cfg.ids[i - 1], files: cfg.files[i - 1] }
    }
}

pub open spec fn idw(cfg: DCfg, i: int) -> int { consts_of(cfg, i).id }

/// Transaction ids are distinct, and so are the data files of distinct writers (the host's fresh ids and paths).
pub open spec fn dcfg_ok(cfg: DCfg) -> bool {
    &&& cfg.files.len() == cfg.ids.len()
    &&& forall|a: int, b: int| #![trigger cfg.ids[a], cfg.ids[b]] 0 <= a < cfg.ids.len() && 0 <= b < cfg.ids.len() && cfg.ids[a] == cfg.ids[b] ==> a == b
    &&& forall|a: int, b: int, f: int| #![trigger cfg.files[a].contains(f), cfg.files[b]] 0 <= a < cfg.ids.len() && 0 <= b < cfg.ids.len() && a != b
            && cfg.files[a].contains(f) ==> !cfg.files[b].contains(f)
}

pub open spec fn store_log(ds: DState) -> Seq<DCommit> { ds.nodes[0].hist }

/// Request `j` of writer `i` is for version `v` with commit `d`.
pub open spec fn put_is(cfg: DCfg, ds: DState, i: int, j: int, v: int, d: DCommit) -> bool {
    &&& 0 <= j < ds.nodes[i].puts.len()
    &&& ds.nodes[i].puts[j].hv.len() == v
    &&& d == put_commit(idw(cfg, i), ds.nodes[i].puts[j].t, ds.nodes[i].puts[j].wf)
}

/// Writer `from` issued a request for version `v` with commit `d`.
pub open spec fn has_put(cfg: DCfg, ds: DState, from: int, v: int, d: DCommit) -> bool {
    &&& 1 <= from < nn(cfg)
    &&& exists|j: int| #[trigger] put_is(cfg, ds, from, j, v, d)
}

pub open spec fn msg_ok(cfg: DCfg, ds: DState, m: DMsg) -> bool {
    match m {
        DMsg::Hist { to, h } => h.is_prefix_of(store_log(ds)),
        DMsg::Put { from, v, d } => has_put(cfg, ds, from, v, d),
    }
}

/// Request `j` of writer `i`: certified against a prefix of what the writer knew, itself a prefix of the store's
/// log that showed the writer nowhere and every earlier request of its lost.
pub open spec fn put_ok(cfg: DCfg, ds: DState, i: int, j: int) -> bool {
    let p = ds.nodes[i].puts[j];
    &&& p.known.is_prefix_of(store_log(ds))
    &&& p.hv.is_prefix_of(p.known)
    &&& guar(consts_of(cfg, i), p.hv, p.t, p.wf)
    &&& absent_s(p.known, idw(cfg, i))
    &&& forall|j2: int| 0 <= j2 < j ==> (#[trigger] ds.nodes[i].puts[j2]).hv.len() < p.known.len()
}

/// Version `k` of the store's log is request `j` of writer `i`.
pub open spec fn src_at(cfg: DCfg, ds: DState, k: int, i: int, j: int) -> bool {
    &&& 1 <= i < nn(cfg)
    &&& 0 <= j < ds.nodes[i].puts.len()
    &&& ds.nodes[i].puts[j].hv == store_log(ds).take(k)
    &&& store_log(ds)[k] == put_commit(idw(cfg, i), ds.nodes[i].puts[j].t, ds.nodes[i].puts[j].wf)
}

pub open spec fn has_src(cfg: DCfg, ds: DState, k: int) -> bool {
    exists|i: int, j: int| #[trigger] src_at(cfg, ds, k, i, j)
}

pub open spec fn is_landed(log: Seq<Commit>, k: int) -> bool {
    exists|t: Txn| #[trigger] landed(log, k, t)
}

pub open spec fn told_ok(cfg: DCfg, ds: DState, i: int) -> bool {
    let s = store_log(ds);
    match ds.nodes[i].told {
        Some(Outcome::Committed(v)) => 0 <= v < s.len() && s[v].c.txn == idw(cfg, i),
        Some(Outcome::Conflict) => absent_s(s, idw(cfg, i))
            && forall|j: int| 0 <= j < ds.nodes[i].puts.len() ==> (#[trigger] ds.nodes[i].puts[j]).hv.len() < s.len(),
        _ => true,
    }
}

/// THE DISTRIBUTED INVARIANT.
pub open spec fn dinv_s(cfg: DCfg, ds: DState) -> bool {
    let s = store_log(ds);
    &&& ds.nodes.len() == nn(cfg)
    // a writer's view is a prefix of the store's log
    &&& forall|i: int| 1 <= i < nn(cfg) ==> (#[trigger] ds.nodes[i]).hist.is_prefix_of(s)
    // the network holds prefixes of the log and requests their writers issued
    &&& forall|m: DMsg| #[trigger] ds.net.contains(m) ==> msg_ok(cfg, ds, m)
    &&& forall|i: int, j: int| 1 <= i < nn(cfg) && 0 <= j < ds.nodes[i].puts.len() ==> #[trigger] put_ok(cfg, ds, i, j)
    // every version is some writer's request
    &&& forall|k: int| 0 <= k < s.len() ==> #[trigger] has_src(cfg, ds, k)
    // the log: the rely of every prefix, distinct owners, fresh adds, every version landed
    &&& rely_s(s)
    &&& owners_distinct(clog(s))
    &&& adds_fresh(clog(s))
    &&& forall|k: int| 0 <= k < s.len() ==> #[trigger] is_landed(clog(s), k)
    // what the writers told
    &&& forall|i: int| 1 <= i < nn(cfg) ==> #[trigger] told_ok(cfg, ds, i)
}

pub open spec fn dstep_s(cfg: DCfg, ds: DState, i: int, post: DNode, sent: Seq<DMsg>) -> DState {
    DState { nodes: ds.nodes.update(i, post), net: ds.net.union(sent.to_set()) }
}

/// One step of the distributed model: one node takes one of its actions; a triggered action's message is in the
/// network; the network gains what the action sent.
pub open spec fn dnext_s(cfg: DCfg, ds: DState, ds_: DState) -> bool {
    exists|i: int, label: DLabel, sent: Seq<DMsg>| #![trigger node_step(consts_of(cfg, i), ds.nodes[i], ds_.nodes[i], label, sent)]
        0 <= i < nn(cfg) && node_step(consts_of(cfg, i), ds.nodes[i], ds_.nodes[i], label, sent)
        && ds_ == dstep_s(cfg, ds, i, ds_.nodes[i], sent)
        && (match label {
            DLabel::Land { from, v, d } => ds.net.contains(DMsg::Put { from, v, d }),
            DLabel::Refuse { from, v, d } => ds.net.contains(DMsg::Put { from, v, d }),
            DLabel::Learn { to, h } => ds.net.contains(DMsg::Hist { to, h }),
            _ => true,
        })
}

// ---------------------------------------------------------------
// Lemmas about the log
// ---------------------------------------------------------------

pub proof fn lemma_clog_push(h: Seq<DCommit>, d: DCommit)
    ensures clog(h.push(d)) == clog(h).push(d.c),
{
    assert(clog(h.push(d)) =~= clog(h).push(d.c));
}

pub proof fn lemma_clog_take(h: Seq<DCommit>, k: int)
    requires 0 <= k <= h.len(),
    ensures clog(h.take(k)) == clog(h).take(k),
{
    assert(clog(h.take(k)) =~= clog(h).take(k));
}

/// `entry_ok` of version k of a prefix holds in the log.
pub proof fn lemma_entry_ok_untake(log: Seq<Commit>, m: int, k: int)
    requires 0 <= k < m <= log.len(), entry_ok(log.take(m), k),
    ensures entry_ok(log, k),
{
    lemma_live_take(log, m, k);
    assert(log.take(m)[k] == log[k]);
    assert forall|f: int, j: int| 0 <= j < k && #[trigger] log[k].adds.contains_key(f) implies !(#[trigger] log[j]).adds.contains_key(f) by {
        assert(log.take(m)[j] == log[j]);
    }
}

/// `landed` reads only the versions up to k.
pub proof fn lemma_landed_extend(l1: Seq<Commit>, l2: Seq<Commit>, k: int, t: Txn)
    requires landed(l1, k, t), l1.len() <= l2.len(), l1 == l2.take(l1.len() as int),
    ensures landed(l2, k, t),
{
    assert(l1[k] == l2[k]);
    assert(l1.take(k) =~= l2.take(k));
}

/// A prefix of a prefix.
pub proof fn lemma_prefix_push(a: Seq<DCommit>, s: Seq<DCommit>, d: DCommit)
    requires a.is_prefix_of(s),
    ensures a.is_prefix_of(s.push(d)),
{
}

/// Two prefixes of one sequence with the same length are equal.
pub proof fn lemma_prefix_eq(a: Seq<DCommit>, s: Seq<DCommit>)
    requires a.is_prefix_of(s), a.len() == s.len(),
    ensures a == s,
{
    assert(a =~= s);
}

} // verus!

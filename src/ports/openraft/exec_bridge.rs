//! [A20-7] openraft as an instance of the run model (`protocol/ghost_log_exec.rs`), the specification side: the wire
//! a node hands out or is handed, as the composition sees it.
//!
//! A wire is one spec component with its two ends, `(src, dst, msg)`: openraft's physical messages are read by the
//! port as views (`coupling/view.rs`; one AppendEntries request is several components, `follow::batch_map`), and
//! every per-step fact of the port is already about those views. So the bridge is stated over them:
//!
//! - a `Recv` record reads a wire when it is that wire's sender and message;
//! - a wire handed out by node `j` is recorded when `j` is its sender and the log holds a `Send` of its message to
//!   its destination (a `RequestVote` and a `CommitInfo` are broadcast: their recorded destination is free);
//! - the bridge: the packet a consuming segment read is emitted by the closed segment of the sender that holds the
//!   `Send`: by the recorded destination for a direct send (a read answer by its origin), and through the
//!   broadcast labels for `RequestVote` and `CommitInfo` (`lemma_bcast_kinds`).
//!
//! Port-owned. Declared from `ports/mod.rs`, as `compose_bridge.rs` is.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::membership::*;
use crate::protocol::RaftOR::ghost_log::{Entry as GEntry, RaftOrP, ActionLabel, action_holds};
use crate::protocol::RaftOR::ghost_log_compose::{RaftCfg, seg_label, seg_sent, seg_trig, seg_recv, seg_pkt, seg_pkts,
    dir_pkts, bcast_pkts, pkt_dst};
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_core as gk;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::ExecBridge;
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::coupling::rank::rank;
use crate::protocol::RaftOR::ghost_log_compose::{raft_cfg, certs_ok, node_cert, lemma_certs_ok, theorem_run_safety,
    sched_ok, causal, ds_at, count, nsegs};
use crate::protocol::RaftOR::refinement_proof::invariants::RaftSafetyInvariant;
use crate::protocol::ghost_log_crash as gz;   // [O13-4] the run model with restarts
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::coupling::restart::restart_cert;
use crate::ports::openraft::coupling::keep::out_claims_durable;
use crate::ports::openraft::coupling::kept::{out_at, outs_stay, lemma_out_cert, keep_pos, reads_at, residue_none, lemma_keep_pos, theorem_out_kept};
use crate::ports::openraft::coupling::segment::recvs_in;

verus! {


/// [A20-7] One spec component on the wire, with its two ends.
pub struct OrWire {
    pub src: int,
    pub dst: int,
    pub msg: LRaftMessage,
}

/// The components the model broadcasts: their recorded destination is free.
pub open spec fn bcast_kind(m: LRaftMessage) -> bool {
    m is RequestVote || m is CommitInfo
}

/// A `Send` of `m` in `l` that reaches `dst`: to it, or a broadcast component.
pub open spec fn recorded_to(l: Seq<GEntry>, dst: int, m: LRaftMessage) -> bool {
    exists|t: int| #![trigger l[t]] 0 <= t < l.len() && l[t] is Send && l[t]->Send_1 == m && (bcast_kind(m) || pkt_dst(l[t]->Send_0, m) == dst)
}

/// `recorded_to` survives the log's growth.
pub proof fn lemma_recorded_to_grows(l: Seq<GEntry>, l2: Seq<GEntry>, dst: int, m: LRaftMessage)
    requires recorded_to(l, dst, m), l.is_prefix_of(l2),
    ensures recorded_to(l2, dst, m),
{
    let t = choose|t: int| #![trigger l[t]] 0 <= t < l.len() && l[t] is Send && l[t]->Send_1 == m && (bcast_kind(m) || pkt_dst(l[t]->Send_0, m) == dst);
    assert(l2[t] == l[t]);
}

/// [A20-7] The port's destination-aware record (`sends::sent_to`, what a recording and the reply steps ensure) is
/// the bridge's: a send to `d` reaches `d` (a read answer its origin).
pub proof fn lemma_sent_to_recorded(l: Seq<GEntry>, d: int, m: LRaftMessage)
    requires crate::ports::openraft::coupling::sends::sent_to(l, d, m),
    ensures recorded_to(l, pkt_dst(d, m), m),
{
    let k = choose|k: int| #![trigger l[k]] 0 <= k < l.len() && l[k] == GEntry::Send(d, m);
    assert(l[k] is Send && l[k]->Send_1 == m && pkt_dst(l[k]->Send_0, m) == pkt_dst(d, m));
}

/// [A20-7] What a step states of a message it hands out (`sends::sent_from`: a send in the step's own suffix of the
/// view) is the bridge's record.
pub proof fn lemma_sent_from_recorded(l: Seq<GEntry>, lo: int, d: int, m: LRaftMessage)
    requires crate::ports::openraft::coupling::sends::sent_from(l, lo, d, m), 0 <= lo,
    ensures recorded_to(l, pkt_dst(d, m), m),
{
    crate::ports::openraft::coupling::sends::lemma_sent_from_to(l, lo, d, m);
    lemma_sent_to_recorded(l, d, m);
}

/// [A20-7] The port's E1 (`gstate::recorded`, what `wire_ok` keeps of every queued vote request) is the bridge's for
/// a broadcast component, to any destination.
pub proof fn lemma_recorded_bcast(l: Seq<GEntry>, m: LRaftMessage, dst: int)
    requires crate::ports::openraft::coupling::gstate::recorded(l, m), bcast_kind(m),
    ensures recorded_to(l, dst, m),
{
    let k = choose|k: int| #![trigger l[k]] 0 <= k < l.len() && l[k] is Send && l[k]->Send_1 == m;
    assert(l[k] is Send && l[k]->Send_1 == m);
}

/// [A20-7] A vote request in the output queue is recorded, to every destination (`wire_ok`, a clause of the
/// invariant; a `RequestVote` is a broadcast component).
pub(crate) proof fn lemma_queued_vote_recorded(e: Engine, i: int, dst: int)
    requires e.inv(), 0 <= i < e.output.commands@.len(), e.output.commands@[i] is SendVote,
    ensures recorded_to(e.state.glog(), dst, crate::ports::openraft::coupling::view::vote_req_view(e.state.universe(), e.output.commands@[i]->SendVote_vote_req)),
{
    assert(e.wire_ok());
    assert(crate::ports::openraft::coupling::view::cmd_ok(e.state.universe(), e.state.glog(), e.output.commands@[i]));
    lemma_recorded_bcast(e.state.glog(), crate::ports::openraft::coupling::view::vote_req_view(e.state.universe(), e.output.commands@[i]->SendVote_vote_req), dst);
}

/// [A20-7] A stream's request (`replication/stream_protocol.rs`, `next_request`'s IOMatch `stream_sent`): every
/// component the follower may read it as is recorded at the leader, to the target.
pub(crate) proof fn lemma_stream_recorded(e: Engine, v: crate::ports::openraft::type_config::alias::VoteOf, target: u64, seg: crate::ports::openraft::raft::message::LogSegment, t: int)
    requires crate::ports::openraft::coupling::stream::stream_sent(e, v, target, seg),
    ensures
        recorded_to(e.state.glog(), rank(e.state.universe(), target), crate::ports::openraft::coupling::follow::first_comp(e.state.universe(), v, seg)),
        recorded_to(e.state.glog(), rank(e.state.universe(), target), crate::ports::openraft::coupling::follow::empty_comp(e.state.universe(), v, seg)),
        0 <= t < seg.entries.len() && seg.entries@[t].log_id.index >= 1 ==>
            recorded_to(e.state.glog(), rank(e.state.universe(), target), crate::ports::openraft::coupling::follow::ent_comp(e.state.universe(), v, seg, t)),
{
    let u = e.state.universe();
    let f = rank(u, target);
    let l = e.state.glog();
    lemma_sent_to_recorded(l, f, crate::ports::openraft::coupling::follow::first_comp(u, v, seg));
    lemma_sent_to_recorded(l, f, crate::ports::openraft::coupling::follow::empty_comp(u, v, seg));
    if 0 <= t < seg.entries.len() && seg.entries@[t].log_id.index >= 1 {
        lemma_sent_to_recorded(l, f, crate::ports::openraft::coupling::follow::ent_comp(u, v, seg, t));
    }
}

// A heartbeat worker's request (`coupling/heartbeat.rs`, `hb_sent`) is a `sent_to` as well: `lemma_sent_to_recorded`
// applies to it as it stands (its event type is private to the port).

// ---------------------------------------------------------------
// Which actions broadcast
// ---------------------------------------------------------------

/// The read answers are read answers.
pub proof fn lemma_read_responses_kind(term: int, popped: Seq<LReadReq>, x: int)
    requires 0 <= x < read_responses(term, popped).len(),
    ensures read_responses(term, popped)[x] is ReadIndexResp,
    decreases popped.len(),
{
    if popped.len() > 0 {
        let r = read_responses(term, popped.drop_last());
        if x < r.len() {
            lemma_read_responses_kind(term, popped.drop_last(), x);
        }
    }
}

/// [A20-7] Only a Timeout sends a `RequestVote`, only a ShareCommit a `CommitInfo`: an action whose sends hold one
/// is one of the two broadcasts.
pub proof fn lemma_bcast_kinds(label: ActionLabel, s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>, x: int)
    requires
        action_holds(label, s, s_, c, sent),
        0 <= x < sent.len(),
        bcast_kind(sent[x]),
    ensures label is Timeout || label is ShareCommit,
{
    match label {
        ActionLabel::ReadAnswer { ctx } => {
            let k = read_pos(s.pending_reads, ctx);
            lemma_read_responses_kind(s.current_term, s.pending_reads.take(k + 1), x);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------
// Packets of a segment
// ---------------------------------------------------------------

/// A `Send` in `[lo, hi)` is a direct packet, routed by its recorded destination.
pub proof fn lemma_dir_pkts_has(i: int, log: Seq<GEntry>, lo: int, hi: int, t: int, d: int, m: LRaftMessage)
    requires lo <= t < hi, log[t] == GEntry::Send(d, m),
    ensures dir_pkts(i, log, lo, hi).contains(LRaftPacket { src: i, dst: pkt_dst(d, m), msg: m }),
    decreases hi - lo,
{
    if t < hi - 1 {
        lemma_dir_pkts_has(i, log, lo, hi - 1, t, d, m);
    }
}

/// A sent message is broadcast to every server.
pub proof fn lemma_bcast_pkts_has(i: int, n: int, sent: Seq<LRaftMessage>, x: int, dst: int)
    requires 0 <= x < sent.len(), 0 <= dst < n,
    ensures bcast_pkts(i, n, sent).contains(LRaftPacket { src: i, dst: dst, msg: sent[x] }),
    decreases sent.len(),
{
    let p = LRaftPacket { src: i, dst: dst, msg: sent[x] };
    let f = |j: int| LRaftPacket { src: i, dst: j, msg: sent.last() };
    if x == sent.len() - 1 {
        assert(Set::<int>::range(0, n).contains(dst));
        assert(Set::<int>::range(0, n).map(f).contains(f(dst)));
        assert(f(dst) == p);
    } else {
        lemma_bcast_pkts_has(i, n, sent.drop_last(), x, dst);
        assert(sent.drop_last()[x] == sent[x]);
    }
}

// ---------------------------------------------------------------
// The bridge
// ---------------------------------------------------------------

/// [A20-7] The run model's view of openraft's wires.
pub struct OpenraftWire {}

impl ExecBridge<RaftOrP> for OpenraftWire {
    type Wire = OrWire;

    open spec fn reads(&self, cfg: RaftCfg, i: int, e: GEntry, w: OrWire) -> bool {
        e == GEntry::Recv(w.src, w.msg)
    }

    open spec fn recorded(&self, cfg: RaftCfg, j: int, l: Seq<GEntry>, w: OrWire) -> bool {
        w.src == j && recorded_to(l, w.dst, w.msg)
    }

    open spec fn dst(&self, cfg: RaftCfg, w: OrWire) -> int {
        w.dst
    }

    open spec fn is_rcv(&self, e: GEntry) -> bool { e is Recv }

    open spec fn rcv_pos(&self, cfg: RaftCfg, log: Seq<GEntry>, k: int) -> int { crate::protocol::ghost_log_exec::trig_pos::<RaftOrP>(log, k) }

    open spec fn at_close(&self) -> bool { false }

    proof fn lemma_consumed_pos(&self, cfg: RaftCfg, i: int, log: Seq<GEntry>, k: int) {
        gx::lemma_first_pos::<RaftOrP>(log, k);
        let hi = gc::seg_hi::<RaftOrP>(log, k);
        gx::lemma_opener_pos::<RaftOrP>(log, hi - 1);
        assert(seg_recv(log, k) is Some);
        assert(seg_trig(log, k) == gk::group_trigger::<RaftOrP>(log, hi - 1));
    }

    proof fn lemma_bridge(&self, cfg: RaftCfg, i: int, li: Seq<GEntry>, k: int, j: int, lj: Seq<GEntry>, h: int, w: OrWire) {
        // The packet the segment consumes is its trigger's.
        gx::lemma_first_pos::<RaftOrP>(li, k);
        let q = gx::trig_pos::<RaftOrP>(li, k);
        gx::lemma_opener_pos::<RaftOrP>(li, gc::seg_hi::<RaftOrP>(li, k) - 1);
        assert(seg_trig(li, k) == Option::Some(li[q]));
        let m = w.msg;
        let p = seg_pkt(li, k, i);
        assert(p == LRaftPacket { src: j, dst: i, msg: m });
        assert(RaftOrP::consumed(cfg, i, li, k) == Option::Some(p));
        // `j` recorded it below `h`.
        let lt = lj.take(h);
        let t = choose|t: int| #![trigger lt[t]] 0 <= t < lt.len() && lt[t] is Send && lt[t]->Send_1 == m && (bcast_kind(m) || pkt_dst(lt[t]->Send_0, m) == w.dst);
        let d = lt[t]->Send_0;
        assert(lj[t] == GEntry::Send(d, m));
        // The closed segment of `j` holding it.
        let k1 = gx::lemma_seg_containing::<RaftOrP>(lj, t);
        let lo = gc::seg_lo::<RaftOrP>(lj, k1);
        let hi = gc::seg_hi::<RaftOrP>(lj, k1);
        gc::lemma_seg_facts::<RaftOrP>(RaftOrP::init_of(cfg, j), lj, RaftOrP::consts(cfg, j), k1);
        gx::lemma_send_between::<RaftOrP>(lj, lo, hi, t);
        let sent = seg_sent(lj, k1);
        assert(sent == gk::sends_between::<RaftOrP>(lj, lo, hi));
        let y = choose|y: int| 0 <= y < sent.len() && sent[y] == m;
        if seg_label(lj, k1) is Timeout || seg_label(lj, k1) is ShareCommit {
            lemma_bcast_pkts_has(j, cfg.n, sent, y, i);
            assert(seg_pkts(j, cfg.n, lj, k1) == bcast_pkts(j, cfg.n, sent));
        } else {
            if bcast_kind(m) {
                lemma_bcast_kinds(seg_label(lj, k1), gc::seg_pre_from::<RaftOrP>(RaftOrP::init_of(cfg, j), lj, k1),
                    gc::seg_post_from::<RaftOrP>(RaftOrP::init_of(cfg, j), lj, k1), RaftOrP::consts(cfg, j), sent, y);
            }
            assert(pkt_dst(d, m) == i);
            lemma_dir_pkts_has(j, lj, lo, hi, t, d, m);
            assert(seg_pkts(j, cfg.n, lj, k1) == dir_pkts(j, lj, lo, hi));
        }
        assert(RaftOrP::emits(cfg, j, lj, k1, p));
        assert(!gk::is_mark::<RaftOrP>(lj[t]));
        assert(RaftOrP::consumed(cfg, i, li, k)->Some_0 == p);
        assert(0 <= k1 < gc::nsegs::<RaftOrP>(lj) && gc::seg_lo::<RaftOrP>(lj, k1) <= t < gc::seg_hi::<RaftOrP>(lj, k1) && t < h
            && !gk::is_mark::<RaftOrP>(lj[t]) && RaftOrP::emits(cfg, j, lj, k1, RaftOrP::consumed(cfg, i, li, k)->Some_0));
    }
}

// ---------------------------------------------------------------
// [A20-7] openraft runs
// ---------------------------------------------------------------

/// A message with its other end: the sender of one handed in, the destination of one handed out.
pub type Io = (int, LRaftMessage);

/// Every `Recv` of `l` at or past `lo` reads one of the sequence `ins`.
pub open spec fn recvs_seq(l: Seq<GEntry>, lo: int, ins: Seq<Io>) -> bool {
    forall|q: int| lo <= q < l.len() && (#[trigger] l[q]) is Recv ==>
        exists|t: int| 0 <= t < ins.len() && #[trigger] ins[t] == (l[q]->Recv_0, l[q]->Recv_1)
}

/// Every one of `outs` is recorded in `l`, to its destination.
pub open spec fn outs_recorded(l: Seq<GEntry>, outs: Seq<Io>) -> bool {
    forall|x: int| 0 <= x < outs.len() ==> recorded_to(l, (#[trigger] outs[x]).0, outs[x].1)
}

/// One call of an Engine step, handed `ins` and handing out `outs`: the invariant after it, the view only grows,
/// every new `Recv` reads one of `ins` (IOMatch's receive half), every one of `outs` is recorded (its send half).
/// The pre-state is read through its view, universe, id and constants only, which the host's draining of the output
/// queue between two calls leaves alone.
pub(crate) open spec fn or_call(a: Engine, b: Engine, ins: Seq<Io>, outs: Seq<Io>) -> bool {
    &&& b.inv()
    &&& a.state.glog().is_prefix_of(b.state.glog())
    &&& recvs_seq(b.state.glog(), a.state.glog().len() as int, ins)
    &&& outs_recorded(b.state.glog(), outs)
    &&& b.state.universe() == a.state.universe()
    &&& b.state.gc() == a.state.gc()
}

/// [A20-7] One call as its step contract states it (`coupling/gstate.rs`): the invariant, the growth with every new
/// receipt among `allowed` (the readings of what the step was handed), and what it handed out recorded.
pub(crate) open spec fn or_step(a: Engine, b: Engine, allowed: Set<Io>, outs: Seq<Io>) -> bool {
    &&& b.inv()
    &&& crate::ports::openraft::raft_state::RaftState::log_grows_in(&a.state, &b.state, allowed)
    &&& outs_recorded(b.state.glog(), outs)
}

/// The receipts of `l` at or past `lo`, in order.
pub open spec fn new_recvs(l: Seq<GEntry>, lo: int) -> Seq<Io>
    decreases l.len(),
{
    if l.len() <= lo || l.len() == 0 { Seq::<Io>::empty() } else {
        let r = new_recvs(l.drop_last(), lo);
        match l.last() { GEntry::Recv(src, m) => r.push((src, m)), _ => r }
    }
}

/// They are read, and each is one of `allowed` when the log's receipts past `lo` are.
pub proof fn lemma_new_recvs(l: Seq<GEntry>, lo: int, allowed: Set<Io>)
    requires 0 <= lo, crate::ports::openraft::coupling::segment::recvs_in(l, lo, allowed),
    ensures
        recvs_seq(l, lo, new_recvs(l, lo)),
        forall|t: int| 0 <= t < new_recvs(l, lo).len() ==> allowed.contains(#[trigger] new_recvs(l, lo)[t]),
    decreases l.len(),
{
    if l.len() <= lo || l.len() == 0 {
    } else {
        let d = l.drop_last();
        let r = new_recvs(d, lo);
        let n = new_recvs(l, lo);
        assert forall|q: int| lo <= q < d.len() && (#[trigger] d[q]) is Recv implies allowed.contains((d[q]->Recv_0, d[q]->Recv_1)) by { assert(d[q] == l[q]); }
        lemma_new_recvs(d, lo, allowed);
        assert forall|q: int| lo <= q < l.len() && (#[trigger] l[q]) is Recv implies
            exists|t: int| 0 <= t < n.len() && #[trigger] n[t] == (l[q]->Recv_0, l[q]->Recv_1) by {
            if q < d.len() {
                assert(d[q] == l[q]);
                let t = choose|t: int| 0 <= t < r.len() && #[trigger] r[t] == (d[q]->Recv_0, d[q]->Recv_1);
                assert(n[t] == r[t]);
            } else {
                assert(l[q] == l.last());
                assert(n[r.len() as int] == (l[q]->Recv_0, l[q]->Recv_1));
            }
        }
        assert forall|t: int| 0 <= t < n.len() implies allowed.contains(#[trigger] n[t]) by {
            if t < r.len() { assert(n[t] == r[t]); } else { assert(l[l.len() - 1] == l.last()); }
        }
    }
}

/// [A20-7] A step's contract is the run model's call: the receipts it recorded are the messages it was handed, each
/// a reading of `allowed`.
pub(crate) proof fn lemma_step_or_call(a: Engine, b: Engine, allowed: Set<Io>, outs: Seq<Io>)
    requires or_step(a, b, allowed, outs),
    ensures
        or_call(a, b, new_recvs(b.state.glog(), a.state.glog().len() as int), outs),
        forall|t: int| 0 <= t < new_recvs(b.state.glog(), a.state.glog().len() as int).len() ==>
            allowed.contains(#[trigger] new_recvs(b.state.glog(), a.state.glog().len() as int)[t]),
{
    lemma_new_recvs(b.state.glog(), a.state.glog().len() as int, allowed);
}

/// A fresh node: the invariant, and a log without a receipt.
pub(crate) open spec fn or_fresh(a: Engine) -> bool {
    &&& a.inv()
    &&& recvs_seq(a.state.glog(), 0, Seq::<Io>::empty())
}

/// The first `c` calls' records, in order.
pub open spec fn cat(xs: Seq<Seq<Io>>, c: int) -> Seq<Io>
    decreases c,
{
    if c <= 0 { Seq::<Io>::empty() } else { cat(xs, c - 1) + xs[c - 1] }
}

pub open spec fn wires_in(i: int, s: Seq<Io>) -> Seq<OrWire> {
    Seq::new(s.len(), |x: int| OrWire { src: s[x].0, dst: i, msg: s[x].1 })
}

pub open spec fn wires_out(i: int, s: Seq<Io>) -> Seq<OrWire> {
    Seq::new(s.len(), |x: int| OrWire { src: i, dst: s[x].0, msg: s[x].1 })
}

/// Node `i`'s run as the run model sees it: its Engine at the call boundaries, what each call was handed and handed
/// out, and the calls' times.
pub(crate) open spec fn or_run(i: int, st: Seq<Engine>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>) -> gx::NodeRun<RaftOrP, OrWire> {
    gx::NodeRun {
        logs: Seq::new(st.len(), |c: int| st[c].state.glog()),
        sent: Seq::new(st.len(), |c: int| wires_out(i, cat(outs, c))),
        recvd: Seq::new(st.len(), |c: int| wires_in(i, cat(ins, c))),
        ts: ts,
        te: te,
    }
}

pub(crate) open spec fn or_runs(sts: Seq<Seq<Engine>>, ins: Seq<Seq<Seq<Io>>>, outs: Seq<Seq<Seq<Io>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> Seq<gx::NodeRun<RaftOrP, OrWire>> {
    Seq::new(sts.len(), |i: int| or_run(i, sts[i], ins[i], outs[i], ts[i], te[i]))
}

/// Node `i`'s run in the universe `u` with the initial configuration `cfg0`: a fresh node whose id has rank `i`,
/// each call a step, one call at a time (P1).
pub(crate) open spec fn or_run_ok(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len() && ins.len() == ts.len() && outs.len() == ts.len()
    &&& or_fresh(st[0])
    &&& st[0].state.universe() == u
    &&& rank(u, st[0].config.id) == i
    &&& st[0].state.gc().init_config == cfg0
    &&& forall|c: int| 0 <= c < ts.len() ==> #[trigger] or_call(st[c], st[c + 1], ins[c], outs[c])
    &&& gx::timing_ok(or_run(i, st, ins, outs, ts, te))
}

/// What a node's calls keep, and what its log holds at each boundary: every receipt reads a message handed in by
/// then, every message handed out by then is recorded.
pub(crate) proof fn lemma_or_kept(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>, c: int)
    requires or_run_ok(u, cfg0, i, st, ins, outs, ts, te), 0 <= c < st.len(),
    ensures
        st[c].inv(),
        st[c].state.universe() == u,
        st[c].state.gc() == st[0].state.gc(),
        recvs_seq(st[c].state.glog(), 0, cat(ins, c)),
        outs_recorded(st[c].state.glog(), cat(outs, c)),
    decreases c,
{
    hide(Engine::coupled);   // [StateMatch 1b] not needed here
    if c > 0 {
        lemma_or_kept(u, cfg0, i, st, ins, outs, ts, te, c - 1);
        let c1 = c - 1;
        assert(or_call(st[c1], st[c1 + 1], ins[c1], outs[c1]));
        assert(c1 + 1 == c);
        let l0 = st[c1].state.glog();
        let l = st[c].state.glog();
        let i0 = cat(ins, c1);
        let o0 = cat(outs, c1);
        assert(cat(ins, c) == i0 + ins[c1]);
        assert(cat(outs, c) == o0 + outs[c1]);
        assert forall|q: int| 0 <= q < l.len() && (#[trigger] l[q]) is Recv implies
            exists|t: int| 0 <= t < cat(ins, c).len() && #[trigger] cat(ins, c)[t] == (l[q]->Recv_0, l[q]->Recv_1) by {
            if q < l0.len() {
                assert(l[q] == l0[q]);
                let t = choose|t: int| 0 <= t < i0.len() && #[trigger] i0[t] == (l0[q]->Recv_0, l0[q]->Recv_1);
                assert(cat(ins, c)[t] == i0[t]);
            } else {
                let t = choose|t: int| 0 <= t < ins[c1].len() && #[trigger] ins[c1][t] == (l[q]->Recv_0, l[q]->Recv_1);
                assert(cat(ins, c)[i0.len() + t] == ins[c1][t]);
            }
        }
        assert forall|x: int| 0 <= x < cat(outs, c).len() implies recorded_to(l, (#[trigger] cat(outs, c)[x]).0, cat(outs, c)[x].1) by {
            if x < o0.len() {
                assert(cat(outs, c)[x] == o0[x]);
                lemma_recorded_to_grows(l0, l, o0[x].0, o0[x].1);
            } else {
                assert(cat(outs, c)[x] == outs[c1][x - o0.len()]);
            }
        }
    } else {
        assert(cat(outs, 0).len() == 0);
    }
}

/// The steps and the fresh node give the run model's per-call guarantees.
pub(crate) proof fn lemma_or_node_ok(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>)
    requires or_run_ok(u, cfg0, i, st, ins, outs, ts, te),
    ensures gx::node_ok::<RaftOrP, OpenraftWire>(OpenraftWire {}, raft_cfg(u.len() as int, cfg0), i, or_run(i, st, ins, outs, ts, te)),
{
    let r = or_run(i, st, ins, outs, ts, te);
    let b = OpenraftWire {};
    let cfg = raft_cfg(u.len() as int, cfg0);
    assert(gx::shape_ok(r));
    assert(cat(ins, 0).len() == 0);
    assert(r.recvd[0].len() == 0);
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies #[trigger] gx::call_ok(r, c) by {
        assert(or_call(st[c], st[c + 1], ins[c], outs[c]));
        let l0 = st[c].state.glog();
        let l = st[c + 1].state.glog();
        assert(l.take(l0.len() as int) =~= l0);
        assert(cat(ins, c + 1) == cat(ins, c) + ins[c]);
        assert(cat(outs, c + 1) == cat(outs, c) + outs[c]);
        assert(r.sent[c + 1].take(r.sent[c].len() as int) =~= r.sent[c]);
        assert(r.recvd[c + 1].take(r.recvd[c].len() as int) =~= r.recvd[c]);
    }
    assert forall|c: int| 0 <= c <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<RaftOrP, OpenraftWire>(b, cfg, i, r, c) by {
        lemma_or_kept(u, cfg0, i, st, ins, outs, ts, te, c);
        let l = st[c].state.glog();
        assert(r.logs[c] == l);
        assert forall|x: int| 0 <= x < r.sent[c].len() implies b.recorded(cfg, i, l, #[trigger] r.sent[c][x]) by {
            assert(recorded_to(l, cat(outs, c)[x].0, cat(outs, c)[x].1));
        }
        assert forall|q: int| 0 <= q < l.len() && (#[trigger] l[q]) is Recv implies
            exists|t: int| 0 <= t < r.recvd[c].len() && b.reads(cfg, i, l[q], #[trigger] r.recvd[c][t]) by {
            let t = choose|t: int| 0 <= t < cat(ins, c).len() && #[trigger] cat(ins, c)[t] == (l[q]->Recv_0, l[q]->Recv_1);
            assert(b.reads(cfg, i, l[q], r.recvd[c][t]));
        }
    }
}

/// [A20-7] openraft, end to end, for every run without a restart: fresh Engines of one universe and one initial
/// configuration, each call a step (`or_call`), under P1-P3 (`timing_ok` per node, `net_ok` across them), have a
/// schedule that runs every segment of their sequential views once, and the distributed safety invariant holds after
/// every step of it.
pub(crate) proof fn theorem_exec_openraft(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, ins: Seq<Seq<Seq<Io>>>, outs: Seq<Seq<Seq<Io>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        0 < u.len(),
        sts.len() == u.len(), ins.len() == u.len(), outs.len() == u.len(), ts.len() == u.len(), te.len() == u.len(),
        forall|i: int| 0 <= i < u.len() ==> or_run_ok(u, cfg0, i, #[trigger] sts[i], ins[i], outs[i], ts[i], te[i]),
        gx::net_ok::<RaftOrP, OpenraftWire>(OpenraftWire {}, raft_cfg(u.len() as int, cfg0), or_runs(sts, ins, outs, ts, te)),
    ensures
        sched_ok(gx::finals(or_runs(sts, ins, outs, ts, te)), u.len() as int, cfg0, sched),
        causal(gx::finals(or_runs(sts, ins, outs, ts, te)), u.len() as int, cfg0, sched),
        forall|i: int| 0 <= i < u.len() ==> #[trigger] count(sched, i, sched.len() as int) == nsegs(gx::finals(or_runs(sts, ins, outs, ts, te))[i]),
        forall|k: int| 0 <= k <= sched.len() ==>
            RaftSafetyInvariant(#[trigger] ds_at(gx::finals(or_runs(sts, ins, outs, ts, te)), u.len() as int, cfg0, sched, k)),
{
    let runs = or_runs(sts, ins, outs, ts, te);
    let b = OpenraftWire {};
    let n = u.len() as int;
    let cfg = raft_cfg(n, cfg0);
    let logs = gx::finals(runs);
    // The certificates: every node's invariant at its last boundary.
    assert forall|i: int| 0 <= i < n implies node_cert(#[trigger] logs[i], n, cfg0, i) by {
        let st = sts[i];
        assert(or_run_ok(u, cfg0, i, st, ins[i], outs[i], ts[i], te[i]));
        lemma_or_kept(u, cfg0, i, st, ins[i], outs[i], ts[i], te[i], st.len() - 1);
        let s = st[st.len() - 1];
        s.lemma_node_cert();
        st[0].lemma_node_cert();
        assert(s.state.gc().my_id == st[0].state.gc().my_id);   // the constants stay, so does the rank
        assert(logs[i] == gx::final_log(runs[i]));
        assert(logs[i] == s.state.glog());
    }
    assert(or_run_ok(u, cfg0, 0, sts[0], ins[0], outs[0], ts[0], te[0]));
    assert(sts[0][0].universe_ok());
    vstd::set_lib::lemma_int_range(0, n);
    assert(certs_ok(logs, n, cfg0));
    lemma_certs_ok(logs, n, cfg0);
    // The run model.
    assert forall|i: int| 0 <= i < runs.len() implies gx::node_ok::<RaftOrP, OpenraftWire>(b, cfg, i, #[trigger] runs[i]) by {
        lemma_or_node_ok(u, cfg0, i, sts[i], ins[i], outs[i], ts[i], te[i]);
    }
    assert forall|i: int| 0 <= i < runs.len() implies gx::timing_ok(#[trigger] runs[i]) by {
        assert(or_run_ok(u, cfg0, i, sts[i], ins[i], outs[i], ts[i], te[i]));
    }
    assert forall|i: int| 0 <= i < runs.len() implies RaftOrP::node_scope(cfg, i, #[trigger] gx::final_log(runs[i])) by {}
    assert(gx::exec_ok::<RaftOrP, OpenraftWire>(b, cfg, runs));
    gx::theorem_exec_run_ok::<RaftOrP, OpenraftWire>(b, cfg, runs);
    theorem_run_safety(logs, n, cfg0, gx::exec_stamp(runs))
}

// ---------------------------------------------------------------
// [O13-4] openraft runs with restarts
// ---------------------------------------------------------------

/// One call of a node's run: an Engine step, or a restart from the io the store holds flushed.
pub enum OrKind {
    Step,
    Restart(Option<IOId>),
}

/// [O13-4] A restart, between the crashed Engine `a` (as its last call left it) and the restarted one `b`: what
/// `ghost_restart` ensures (the invariant; the view continues the certificate `restart_cert(a's ghost log, io)` and
/// records no receipt past it; the new certified log continues it too; the universe and the constants stay), and
/// the rows at the crash: (R1) an open ticket that claims durability and whose sends are out is covered by `io`,
/// and the residue row by position.
pub(crate) open spec fn or_restart(a: Engine, b: Engine, io: Option<IOId>) -> bool {
    let k0 = a.state.gs.tl@@;
    &&& b.inv()
    &&& b.state.universe() == a.state.universe()
    &&& b.state.gc() == a.state.gc()
    &&& out_claims_durable(k0, io)
    &&& residue_none(k0, io)
    &&& restart_cert(k0, io).is_prefix_of(b.state.glog())
    &&& restart_cert(k0, io).is_prefix_of(b.state.gcert())
    &&& recvs_in(b.state.glog(), restart_cert(k0, io).len() as int, Set::empty())
}

/// [O13-4] `ghost_restart`'s contract is the run's restart: the Engine `e0` rebuilt from storage with the node's
/// universe and constants meets `restart_ok` against the crashed Engine's ghost log, and `b` is what the restart
/// leaves (as a former leader, with its vote demoted).
pub(crate) proof fn lemma_restart_or(a: Engine, e0: Engine, b: Engine, io: Option<IOId>, n: int)
    requires
        e0.restart_ok(a.state.gs.tl@@, io, n),
        residue_none(a.state.gs.tl@@, io),
        e0.state.gs.universe == a.state.gs.universe && e0.state.gs.c == a.state.gs.c,
        b.inv(),
        restart_cert(a.state.gs.tl@@, io).is_prefix_of(b.state.glog()),
        restart_cert(a.state.gs.tl@@, io).is_prefix_of(b.state.gcert()),
        recvs_in(b.state.glog(), restart_cert(a.state.gs.tl@@, io).len() as int, Set::empty()),
        b.state.gs.universe == e0.state.gs.universe && b.state.gs.c == e0.state.gs.c,
    ensures or_restart(a, b, io),
{
}

/// [O13-6] A step's contract gives the call of a run with restarts: `or_call`, and every out position of the view
/// stays out (`raw_grows`, a clause of the step contract's growth).
pub(crate) proof fn lemma_step_or_ccall(a: Engine, b: Engine, allowed: Set<Io>, outs: Seq<Io>)
    requires or_step(a, b, allowed, outs),
    ensures or_ccall(a, b, OrKind::Step, new_recvs(b.state.glog(), a.state.glog().len() as int), outs),
{
    lemma_step_or_call(a, b, allowed, outs);
}

/// One call: a step handed `ins` and handing out `outs`, which keeps every out position out; or a restart, which
/// is handed nothing and hands out nothing.
pub(crate) open spec fn or_ccall(a: Engine, b: Engine, k: OrKind, ins: Seq<Io>, outs: Seq<Io>) -> bool {
    match k {
        OrKind::Step => or_call(a, b, ins, outs) && outs_stay(a.state.gs.tl@@, b.state.gs.tl@@),
        OrKind::Restart(io) => or_restart(a, b, io) && ins.len() == 0 && outs.len() == 0,
    }
}

/// The positions of its view a call keeps: all of them, or the restart's certificate.
pub(crate) open spec fn or_keep(a: Engine, k: OrKind) -> Seq<int> {
    match k {
        OrKind::Step => gz::all_pos(a.state.glog().len() as int),
        OrKind::Restart(io) => keep_pos(a.state.gs.tl@@, io),
    }
}

/// Node `i`'s run with restarts as the run model sees it.
pub(crate) open spec fn or_crun(i: int, st: Seq<Engine>, ks: Seq<OrKind>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>) -> gz::CrashRun<RaftOrP, OrWire> {
    gz::CrashRun {
        r: or_run(i, st, ins, outs, ts, te),
        keep: Seq::new(ts.len(), |c: int| or_keep(st[c], ks[c])),
    }
}

pub(crate) open spec fn or_cruns(sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>, ins: Seq<Seq<Seq<Io>>>, outs: Seq<Seq<Seq<Io>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> Seq<gz::CrashRun<RaftOrP, OrWire>> {
    Seq::new(sts.len(), |i: int| or_crun(i, sts[i], kss[i], ins[i], outs[i], ts[i], te[i]))
}

/// Node `i`'s run with restarts: a fresh node whose id has rank `i`, each call a step or a restart, one call at a
/// time (P1).
pub(crate) open spec fn or_crun_ok(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, ks: Seq<OrKind>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len() && ins.len() == ts.len() && outs.len() == ts.len() && ks.len() == ts.len()
    &&& or_fresh(st[0])
    &&& st[0].state.universe() == u
    &&& rank(u, st[0].config.id) == i
    &&& st[0].state.gc().init_config == cfg0
    &&& forall|c: int| 0 <= c < ts.len() ==> #[trigger] or_ccall(st[c], st[c + 1], ks[c], ins[c], outs[c])
    &&& gx::timing_ok(or_run(i, st, ins, outs, ts, te))
}

/// What a node's calls keep across restarts: the invariant, the universe, the constants, and every receipt of the
/// view reads a message handed in by then (a restart keeps receipts of the crashed view and records none).
pub(crate) proof fn lemma_orc_kept(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, ks: Seq<OrKind>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>, c: int)
    requires or_crun_ok(u, cfg0, i, st, ks, ins, outs, ts, te), 0 <= c < st.len(),
    ensures
        st[c].inv(),
        st[c].state.universe() == u,
        st[c].state.gc() == st[0].state.gc(),
        recvs_seq(st[c].state.glog(), 0, cat(ins, c)),
    decreases c,
{
    hide(Engine::coupled);   // [A24, phase 2, step 3] as `lemma_or_kept`: not needed here (the records' entries grew the context)
    if c > 0 {
        lemma_orc_kept(u, cfg0, i, st, ks, ins, outs, ts, te, c - 1);
        let c1 = c - 1;
        assert(or_ccall(st[c1], st[c1 + 1], ks[c1], ins[c1], outs[c1]));
        assert(c1 + 1 == c);
        let l0 = st[c1].state.glog();
        let l = st[c].state.glog();
        let i0 = cat(ins, c1);
        assert(cat(ins, c) == i0 + ins[c1]);
        match ks[c1] {
            OrKind::Step => {
                assert forall|q: int| 0 <= q < l.len() && (#[trigger] l[q]) is Recv implies
                    exists|t: int| 0 <= t < cat(ins, c).len() && #[trigger] cat(ins, c)[t] == (l[q]->Recv_0, l[q]->Recv_1) by {
                    if q < l0.len() {
                        assert(l[q] == l0[q]);
                        let t = choose|t: int| 0 <= t < i0.len() && #[trigger] i0[t] == (l0[q]->Recv_0, l0[q]->Recv_1);
                        assert(cat(ins, c)[t] == i0[t]);
                    } else {
                        let t = choose|t: int| 0 <= t < ins[c1].len() && #[trigger] ins[c1][t] == (l[q]->Recv_0, l[q]->Recv_1);
                        assert(cat(ins, c)[i0.len() + t] == ins[c1][t]);
                    }
                }
            }
            OrKind::Restart(io) => {
                let k0 = st[c1].state.gs.tl@@;
                let kl = restart_cert(k0, io);
                let kp = keep_pos(k0, io);
                lemma_keep_pos(k0, io);
                assert(reads_at(kl, kp, l0));
                assert forall|q: int| 0 <= q < l.len() && (#[trigger] l[q]) is Recv implies
                    exists|t: int| 0 <= t < cat(ins, c).len() && #[trigger] cat(ins, c)[t] == (l[q]->Recv_0, l[q]->Recv_1) by {
                    if q < kl.len() {
                        assert(l[q] == kl[q]);
                        assert(kl[q] == l0[kp[q]]);
                        let t = choose|t: int| 0 <= t < i0.len() && #[trigger] i0[t] == (l0[kp[q]]->Recv_0, l0[kp[q]]->Recv_1);
                        assert(cat(ins, c)[t] == i0[t]);
                    } else {
                        assert(Set::<Io>::empty().contains((l[q]->Recv_0, l[q]->Recv_1)));
                    }
                }
            }
        }
    }
}

/// The calls give the run model's per-call guarantees: what each call keeps, the records' growth, the receive half.
pub(crate) proof fn lemma_orc_node_ok(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, ks: Seq<OrKind>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>)
    requires or_crun_ok(u, cfg0, i, st, ks, ins, outs, ts, te),
    ensures gz::cnode_ok::<RaftOrP, OpenraftWire>(OpenraftWire {}, raft_cfg(u.len() as int, cfg0), i, or_crun(i, st, ks, ins, outs, ts, te)),
{
    let x = or_crun(i, st, ks, ins, outs, ts, te);
    let r = x.r;
    let b = OpenraftWire {};
    let cfg = raft_cfg(u.len() as int, cfg0);
    assert(gx::shape_ok(r));
    assert(cat(ins, 0).len() == 0);
    assert(r.recvd[0].len() == 0);
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies gz::kept_ok::<RaftOrP>(r.logs[c], r.logs[c + 1], #[trigger] x.keep[c]) by {
        assert(or_ccall(st[c], st[c + 1], ks[c], ins[c], outs[c]));
        let l0 = st[c].state.glog();
        let l = st[c + 1].state.glog();
        match ks[c] {
            OrKind::Step => { gz::lemma_kept_all::<RaftOrP>(l0, l); }
            OrKind::Restart(io) => {
                let k0 = st[c].state.gs.tl@@;
                let kl = restart_cert(k0, io);
                let kp = keep_pos(k0, io);
                lemma_keep_pos(k0, io);
                assert(reads_at(kl, kp, l0));
                assert forall|y: int| 0 <= y < kp.len() implies 0 <= #[trigger] kp[y] < l0.len() && l[y] == l0[kp[y]] by {
                    assert(l[y] == kl[y]);
                }
            }
        }
    }
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies gx::grows(#[trigger] r.sent[c], r.sent[c + 1]) by {
        assert(cat(outs, c + 1) == cat(outs, c) + outs[c]);
        assert(r.sent[c + 1].take(r.sent[c].len() as int) =~= r.sent[c]);
    }
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies gx::grows(#[trigger] r.recvd[c], r.recvd[c + 1]) by {
        assert(cat(ins, c + 1) == cat(ins, c) + ins[c]);
        assert(r.recvd[c + 1].take(r.recvd[c].len() as int) =~= r.recvd[c]);
    }
    assert forall|c: int| 0 <= c <= gx::ncalls(r) implies gx::recvs_read::<RaftOrP, OpenraftWire>(b, cfg, i, #[trigger] r.logs[c], r.recvd[c]) by {
        lemma_orc_kept(u, cfg0, i, st, ks, ins, outs, ts, te, c);
        let l = st[c].state.glog();
        assert(r.logs[c] == l);
        assert forall|q: int| 0 <= q < l.len() && (#[trigger] l[q]) is Recv implies
            exists|t: int| 0 <= t < r.recvd[c].len() && b.reads(cfg, i, l[q], #[trigger] r.recvd[c][t]) by {
            let t = choose|t: int| 0 <= t < cat(ins, c).len() && #[trigger] cat(ins, c)[t] == (l[q]->Recv_0, l[q]->Recv_1);
            assert(b.reads(cfg, i, l[q], r.recvd[c][t]));
        }
    }
}

/// Position `p` of `l` holds a `Send` of the wire's message that reaches its destination.
pub open spec fn sends_wire(l: Seq<GEntry>, p: int, w: OrWire) -> bool {
    0 <= p < l.len() && l[p] is Send && l[p]->Send_1 == w.msg && (bcast_kind(w.msg) || pkt_dst(l[p]->Send_0, w.msg) == w.dst)
}

/// [O13-4, O13-6] (R0) The wire `w`, handed out by call `c2`, left the node: at some boundary after that call (when
/// the host sent it) it stood in the view at a position that was out (in the certified log, or in an open ticket
/// whose sends are recorded) and born no later than call `c2`. The host sends a message a step handed out for
/// sending at once after the step, and a held reply only after the flush report that released its ticket; a
/// message that never left its node is not handed to anyone.
pub(crate) open spec fn or_left(i: int, st: Seq<Engine>, ks: Seq<OrKind>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>, c2: int, w: OrWire) -> bool {
    exists|c1: int, p: int| #![trigger out_at(st[c1].state.gs.tl@@, p)]
        c2 < c1 <= ts.len() && gz::born(or_crun(i, st, ks, ins, outs, ts, te), c1, p) <= c2 && out_at(st[c1].state.gs.tl@@, p) && sends_wire(st[c1].state.glog(), p, w)
}

/// A restart keeps an out position that holds a send of the wire: the restarted view holds it at the place the
/// certificate gives it (`theorem_out_kept`, with R1 and the residue row of `or_restart`), in its certified log.
pub(crate) proof fn lemma_restart_keeps(a: Engine, b: Engine, io: Option<IOId>, p1: int, w: OrWire) -> (y: int)
    requires
        a.inv(), or_restart(a, b, io),
        out_at(a.state.gs.tl@@, p1), sends_wire(a.state.glog(), p1, w),
    ensures
        0 <= y < keep_pos(a.state.gs.tl@@, io).len(),
        keep_pos(a.state.gs.tl@@, io)[y] == p1,
        sends_wire(b.state.glog(), y, w),
        out_at(b.state.gs.tl@@, y),   // [O13-6] what a restart keeps is certified in the new incarnation
{
    let k0 = a.state.gs.tl@@;
    let l1 = a.state.glog();
    let l = b.state.glog();
    assert(a.state.log_ok());
    theorem_out_kept(k0, a.state.gc(), io, p1);
    let kp = keep_pos(k0, io);
    let kl = restart_cert(k0, io);
    let y = choose|y: int| 0 <= y < kp.len() && kp[y] == p1;
    lemma_keep_pos(k0, io);
    assert(reads_at(kl, kp, l1));
    assert(l[y] == kl[y]);
    assert(kl[y] == l1[kp[y]]);
    lemma_out_cert(b.state.gs.tl@@, y);
    y
}

/// A wire that stands at an out position at boundary `c1` stands at an out position at every later boundary, born
/// no later: a step keeps the position and keeps it out (`outs_stay`), a restart keeps every out position that
/// holds a send (`theorem_out_kept`) in the new incarnation's certified log.
pub(crate) proof fn lemma_or_reach(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, ks: Seq<OrKind>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>, c2: int, w: OrWire, c1: int, p0: int, d: int) -> (p: int)
    requires
        or_crun_ok(u, cfg0, i, st, ks, ins, outs, ts, te),
        0 <= c1 <= d <= ts.len(),
        gz::born(or_crun(i, st, ks, ins, outs, ts, te), c1, p0) <= c2,
        out_at(st[c1].state.gs.tl@@, p0),
        sends_wire(st[c1].state.glog(), p0, w),
    ensures
        gz::born(or_crun(i, st, ks, ins, outs, ts, te), d, p) <= c2,
        out_at(st[d].state.gs.tl@@, p),
        sends_wire(st[d].state.glog(), p, w),
    decreases d,
{
    hide(Engine::coupled);   // [StateMatch 1b] not needed here
    let x = or_crun(i, st, ks, ins, outs, ts, te);
    if d == c1 {
        p0
    } else {
        let d1 = d - 1;
        let l = st[d].state.glog();
        let l1 = st[d1].state.glog();
        assert(x.r.logs[d1] == l1);
        assert(or_ccall(st[d1], st[d1 + 1], ks[d1], ins[d1], outs[d1]));
        assert(x.keep[d1] == or_keep(st[d1], ks[d1]));
        let p1 = lemma_or_reach(u, cfg0, i, st, ks, ins, outs, ts, te, c2, w, c1, p0, d1);
        match ks[d1] {
            OrKind::Step => {
                assert(l[p1] == l1[p1]);
                gz::lemma_born_step(x, d1, p1);
                p1
            }
            OrKind::Restart(io) => {
                lemma_orc_kept(u, cfg0, i, st, ks, ins, outs, ts, te, d1);
                let y = lemma_restart_keeps(st[d1], st[d], io, p1, w);
                assert(gz::born(x, d, y) == gz::born(x, d1, x.keep[d1][y]));
                y
            }
        }
    }
}

/// The exposure rule for a wire that left its node: it is recorded in the node's final view among the entries
/// born no later than the call that handed it out.
pub(crate) proof fn lemma_or_exposed(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, ks: Seq<OrKind>, ins: Seq<Seq<Io>>, outs: Seq<Seq<Io>>, ts: Seq<int>, te: Seq<int>, c2: int, x0: int)
    requires
        or_crun_ok(u, cfg0, i, st, ks, ins, outs, ts, te),
        gx::handed_out(or_run(i, st, ins, outs, ts, te), c2, x0),
        or_left(i, st, ks, ins, outs, ts, te, c2, or_run(i, st, ins, outs, ts, te).sent[c2 + 1][x0]),
    ensures
        gz::exposed::<RaftOrP, OpenraftWire>(OpenraftWire {}, raft_cfg(u.len() as int, cfg0), i, or_crun(i, st, ks, ins, outs, ts, te), c2,
            or_run(i, st, ins, outs, ts, te).sent[c2 + 1][x0]),
{
    let x = or_crun(i, st, ks, ins, outs, ts, te);
    let r = x.r;
    let b = OpenraftWire {};
    let cfg = raft_cfg(u.len() as int, cfg0);
    let w = r.sent[c2 + 1][x0];
    assert(w.src == i);
    let n = ts.len() as int;
    let (c1, p0) = choose|c1: int, p0: int| #![trigger out_at(st[c1].state.gs.tl@@, p0)]
        c2 < c1 <= ts.len() && gz::born(x, c1, p0) <= c2 && out_at(st[c1].state.gs.tl@@, p0) && sends_wire(st[c1].state.glog(), p0, w);
    let p = lemma_or_reach(u, cfg0, i, st, ks, ins, outs, ts, te, c2, w, c1, p0, n);
    let lf = gx::final_log(r);
    assert(lf == st[n].state.glog());
    let h = p + 1;
    let lt = lf.take(h);
    assert(lt[p] == lf[p]);
    assert(recorded_to(lt, w.dst, w.msg));
    assert(b.recorded(cfg, i, lt, w));
    assert(gz::birth(x, h - 1) <= c2);
}

/// [O13-4] P2 and P3 for a run with restarts: every message handed to a call of node `i` is addressed to `i`; a
/// call of some node had handed it out and returned before the receiving call began; and it had left that node
/// through an out position (R0, `or_left`).
pub(crate) open spec fn or_cnet_ok(sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>, ins: Seq<Seq<Seq<Io>>>, outs: Seq<Seq<Seq<Io>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    let xs = or_cruns(sts, kss, ins, outs, ts, te);
    forall|i: int, c: int, t: int| 0 <= i < xs.len() && #[trigger] gx::handed_in(xs[i].r, c, t) ==>
        xs[i].r.recvd[c + 1][t].dst == i
        && exists|j: int, c2: int, x0: int| 0 <= j < xs.len() && #[trigger] gx::handed_out(xs[j].r, c2, x0)
            && xs[j].r.sent[c2 + 1][x0] == xs[i].r.recvd[c + 1][t]
            && xs[j].r.te[c2] < xs[i].r.ts[c]
            && or_left(j, sts[j], kss[j], ins[j], outs[j], ts[j], te[j], c2, xs[i].r.recvd[c + 1][t])
}

/// The premises of the crash theorem: the shapes, every node's run, and the network.
pub(crate) open spec fn or_crash_ok(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>, ins: Seq<Seq<Seq<Io>>>, outs: Seq<Seq<Seq<Io>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    &&& 0 < u.len()
    &&& sts.len() == u.len() && kss.len() == u.len() && ins.len() == u.len() && outs.len() == u.len() && ts.len() == u.len() && te.len() == u.len()
    &&& forall|i: int| 0 <= i < u.len() ==> or_crun_ok(u, cfg0, i, #[trigger] sts[i], kss[i], ins[i], outs[i], ts[i], te[i])
    &&& or_cnet_ok(sts, kss, ins, outs, ts, te)
}

/// The certificates: every node's invariant at its last boundary certifies its final view.
pub(crate) proof fn lemma_orc_certs(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>, ins: Seq<Seq<Seq<Io>>>, outs: Seq<Seq<Seq<Io>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>)
    requires or_crash_ok(u, cfg0, sts, kss, ins, outs, ts, te),
    ensures certs_ok(gz::cfinals(or_cruns(sts, kss, ins, outs, ts, te)), u.len() as int, cfg0),
{
    let xs = or_cruns(sts, kss, ins, outs, ts, te);
    let n = u.len() as int;
    let logs = gz::cfinals(xs);
    assert forall|i: int| 0 <= i < n implies node_cert(#[trigger] logs[i], n, cfg0, i) by {
        let st = sts[i];
        assert(or_crun_ok(u, cfg0, i, st, kss[i], ins[i], outs[i], ts[i], te[i]));
        lemma_orc_kept(u, cfg0, i, st, kss[i], ins[i], outs[i], ts[i], te[i], st.len() - 1);
        let s = st[st.len() - 1];
        s.lemma_node_cert();
        st[0].lemma_node_cert();
        assert(s.state.gc().my_id == st[0].state.gc().my_id);   // the constants stay, so does the rank
        assert(logs[i] == gx::final_log(xs[i].r));
        assert(logs[i] == s.state.glog());
    }
    assert(or_crun_ok(u, cfg0, 0, sts[0], kss[0], ins[0], outs[0], ts[0], te[0]));
    assert(sts[0][0].universe_ok());
    vstd::set_lib::lemma_int_range(0, n);
}

/// P2, P3 and the exposure rule at one message handed in.
pub(crate) proof fn lemma_orc_net_at(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>, ins: Seq<Seq<Seq<Io>>>, outs: Seq<Seq<Seq<Io>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, i: int, c: int, t: int)
    requires
        or_crash_ok(u, cfg0, sts, kss, ins, outs, ts, te),
        0 <= i < u.len(),
        gx::handed_in(or_cruns(sts, kss, ins, outs, ts, te)[i].r, c, t),
    ensures ({
        let xs = or_cruns(sts, kss, ins, outs, ts, te);
        let b = OpenraftWire {};
        let cfg = raft_cfg(u.len() as int, cfg0);
        &&& b.dst(cfg, xs[i].r.recvd[c + 1][t]) == i
        &&& exists|j: int, c2: int, x0: int| 0 <= j < xs.len() && #[trigger] gx::handed_out(xs[j].r, c2, x0)
            && xs[j].r.sent[c2 + 1][x0] == xs[i].r.recvd[c + 1][t]
            && xs[j].r.te[c2] < xs[i].r.ts[c]
            && gz::exposed::<RaftOrP, OpenraftWire>(b, cfg, j, xs[j], c2, xs[i].r.recvd[c + 1][t])
    }),
{
    let xs = or_cruns(sts, kss, ins, outs, ts, te);
    let w = xs[i].r.recvd[c + 1][t];
    let (j, c2, x0) = choose|j: int, c2: int, x0: int| 0 <= j < xs.len() && #[trigger] gx::handed_out(xs[j].r, c2, x0)
        && xs[j].r.sent[c2 + 1][x0] == w && xs[j].r.te[c2] < xs[i].r.ts[c]
        && or_left(j, sts[j], kss[j], ins[j], outs[j], ts[j], te[j], c2, w);
    assert(or_crun_ok(u, cfg0, j, sts[j], kss[j], ins[j], outs[j], ts[j], te[j]));
    lemma_or_exposed(u, cfg0, j, sts[j], kss[j], ins[j], outs[j], ts[j], te[j], c2, x0);
}

/// The run model's premises: each node's per-call guarantees, P1, and the network with the exposure rule.
pub(crate) proof fn lemma_orc_exec_ok(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>, ins: Seq<Seq<Seq<Io>>>, outs: Seq<Seq<Seq<Io>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>)
    requires or_crash_ok(u, cfg0, sts, kss, ins, outs, ts, te),
    ensures gz::cexec_ok::<RaftOrP, OpenraftWire>(OpenraftWire {}, raft_cfg(u.len() as int, cfg0), or_cruns(sts, kss, ins, outs, ts, te)),
{
    let xs = or_cruns(sts, kss, ins, outs, ts, te);
    let b = OpenraftWire {};
    let n = u.len() as int;
    let cfg = raft_cfg(n, cfg0);
    assert forall|i: int| 0 <= i < xs.len() implies gz::cnode_ok::<RaftOrP, OpenraftWire>(b, cfg, i, #[trigger] xs[i]) by {
        lemma_orc_node_ok(u, cfg0, i, sts[i], kss[i], ins[i], outs[i], ts[i], te[i]);
    }
    assert forall|i: int| 0 <= i < xs.len() implies gx::timing_ok((#[trigger] xs[i]).r) by {
        assert(or_crun_ok(u, cfg0, i, sts[i], kss[i], ins[i], outs[i], ts[i], te[i]));
    }
    assert forall|i: int| 0 <= i < xs.len() implies RaftOrP::node_scope(cfg, i, gx::final_log((#[trigger] xs[i]).r)) by {}
    assert forall|i: int, c: int, t: int| 0 <= i < xs.len() && #[trigger] gx::handed_in(xs[i].r, c, t) implies
        b.dst(cfg, xs[i].r.recvd[c + 1][t]) == i
        && exists|j: int, c2: int, x0: int| 0 <= j < xs.len() && #[trigger] gx::handed_out(xs[j].r, c2, x0)
            && xs[j].r.sent[c2 + 1][x0] == xs[i].r.recvd[c + 1][t]
            && xs[j].r.te[c2] < xs[i].r.ts[c]
            && gz::exposed::<RaftOrP, OpenraftWire>(b, cfg, j, xs[j], c2, xs[i].r.recvd[c + 1][t]) by {
        lemma_orc_net_at(u, cfg0, sts, kss, ins, outs, ts, te, i, c, t);
    }
}

/// [O13-4] openraft, end to end, for runs with restarts: fresh Engines of one universe and one initial
/// configuration, each call a step (`or_call`) or a restart (`or_restart`), under P1-P3 and R0 (`timing_ok` per
/// node, `or_cnet_ok` across them), have a schedule that runs every segment of their final sequential views once,
/// and the distributed safety invariant holds after every step of it. A final view holds what the restarts kept
/// (the certificates of the crashed incarnations), each restart's `LFlush` and `LRestart`, and the last
/// incarnation's own segments.
pub(crate) proof fn theorem_exec_openraft_crash(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>, ins: Seq<Seq<Seq<Io>>>, outs: Seq<Seq<Seq<Io>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        or_crash_ok(u, cfg0, sts, kss, ins, outs, ts, te),
    ensures
        sched_ok(gz::cfinals(or_cruns(sts, kss, ins, outs, ts, te)), u.len() as int, cfg0, sched),
        causal(gz::cfinals(or_cruns(sts, kss, ins, outs, ts, te)), u.len() as int, cfg0, sched),
        forall|i: int| 0 <= i < u.len() ==> #[trigger] count(sched, i, sched.len() as int) == nsegs(gz::cfinals(or_cruns(sts, kss, ins, outs, ts, te))[i]),
        forall|k: int| 0 <= k <= sched.len() ==>
            RaftSafetyInvariant(#[trigger] ds_at(gz::cfinals(or_cruns(sts, kss, ins, outs, ts, te)), u.len() as int, cfg0, sched, k)),
{
    let xs = or_cruns(sts, kss, ins, outs, ts, te);
    let n = u.len() as int;
    let logs = gz::cfinals(xs);
    lemma_orc_certs(u, cfg0, sts, kss, ins, outs, ts, te);
    lemma_certs_ok(logs, n, cfg0);
    lemma_orc_exec_ok(u, cfg0, sts, kss, ins, outs, ts, te);
    gz::theorem_crash_run_ok::<RaftOrP, OpenraftWire>(OpenraftWire {}, raft_cfg(n, cfg0), xs);
    theorem_run_safety(logs, n, cfg0, gz::cexec_stamp(xs))
}

// ---------------------------------------------------------------
// [A24] openraft runs over the send records
// ---------------------------------------------------------------
//
// The theorems above take what each call handed out as a sequence of their caller's choosing (`outs`). Here it is
// read off the record the code keeps: the Engine's own `EngineOutput::gsent` (vote requests and replies, heartbeats;
// crossed by `hand_out`, `handle_vote_req`, `broadcast_heartbeat` only, `scripts/io_boundary_lint.py`), and what the
// replication streams sent during the call (`StreamProtocol::gsent`, crossed by `next_request`). A stream is its own
// task with its own record; that its requests are recorded in the node's view by the end of the call they leave in
// is the host's row (K row 57: a stream reads an Engine state the core has reached), stated here as `sw`'s clause.

/// What the call from `a` to `b` handed out through the Engine: its record's gain.
pub(crate) open spec fn rec_out(a: Engine, b: Engine) -> Seq<Io> {
    crate::ports::openraft::coupling::wire::proj(rec_tout(a, b))
}

/// [A24, phase 2, step 3] The same, each component with its physical message.
pub(crate) open spec fn rec_tout(a: Engine, b: Engine) -> Seq<crate::ports::openraft::coupling::wire::TIo> {
    b.output.gsent@@.skip(a.output.gsent@@.len() as int)
}

/// [A24] One call of an Engine step over the records: it states its send record's gain and that the log holds it
/// (`Engine::sent_step`), and that every receipt it wrote is one of the messages its receive record gained
/// (`Engine::recv_step`, phase 2); the streams sent `sw` meanwhile.
pub(crate) open spec fn or_rec_call(a: Engine, b: Engine, sw: Seq<crate::ports::openraft::coupling::wire::TIo>) -> bool {
    &&& b.inv()
    &&& a.state.glog().is_prefix_of(b.state.glog())
    &&& Engine::sent_step(a, b)   // NEGATIVE CONTROL: no recv_step
    &&& outs_recorded(b.state.glog(), crate::ports::openraft::coupling::wire::proj(sw))
    &&& crate::ports::openraft::coupling::wire::closed(a.state.universe(), a.state.gc().my_id, sw)   // [step 3] the streams' requests, each with every payload reading (`next_request`)
    &&& b.state.universe() == a.state.universe()
    &&& b.state.gc() == a.state.gc()
}

/// The records' gains are what the step states it was handed and handed out, so the call is the run model's.
pub(crate) proof fn lemma_rec_call(a: Engine, b: Engine, sw: Seq<crate::ports::openraft::coupling::wire::TIo>)
    requires or_rec_call(a, b, sw),
    ensures or_call(a, b, crate::ports::openraft::coupling::wire::proj(Engine::rx_of(a, b)), rec_out(a, b) + crate::ports::openraft::coupling::wire::proj(sw)),
{
    crate::ports::openraft::coupling::recv::lemma_recv_step_all();
    Engine::lemma_sent_step_parts(a, b);
    let tws = choose|ws: Seq<crate::ports::openraft::coupling::wire::TIo>| #![trigger crate::protocol::ghost_log_io::sent_gains(a.output.gsent@@, b.output.gsent@@, ws)]
        crate::protocol::ghost_log_io::sent_gains(a.output.gsent@@, b.output.gsent@@, ws) && outs_recorded(b.state.glog(), crate::ports::openraft::coupling::wire::proj(ws))
        && crate::ports::openraft::coupling::wire::closed(a.state.universe(), a.state.gc().my_id, ws);
    assert(rec_tout(a, b) =~= tws);
    let ws = crate::ports::openraft::coupling::wire::proj(tws);
    let pw = crate::ports::openraft::coupling::wire::proj(sw);
    let o = rec_out(a, b) + pw;
    assert forall|x: int| 0 <= x < o.len() implies recorded_to(b.state.glog(), (#[trigger] o[x]).0, o[x].1) by {
        if x < ws.len() { assert(o[x] == ws[x]); } else { assert(o[x] == pw[x - ws.len()]); }
    }
}

/// What each call of a node was handed: the receive record's gain (phase 2).
pub(crate) open spec fn rec_ins(st: Seq<Engine>, n: nat) -> Seq<Seq<Io>> {
    Seq::new(n, |c: int| crate::ports::openraft::coupling::wire::proj(Engine::rx_of(st[c], st[c + 1])))
}

pub(crate) open spec fn rec_inss(sts: Seq<Seq<Engine>>, ts: Seq<Seq<int>>) -> Seq<Seq<Seq<Io>>> {
    Seq::new(sts.len(), |i: int| rec_ins(sts[i], ts[i].len()))
}

/// What each call of a node handed out: the Engine record's gain, then the streams' requests.
pub(crate) open spec fn rec_outs(st: Seq<Engine>, sw: Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>) -> Seq<Seq<Io>> {
    Seq::new(sw.len(), |c: int| rec_out(st[c], st[c + 1]) + crate::ports::openraft::coupling::wire::proj(sw[c]))
}

pub(crate) open spec fn rec_outss(sts: Seq<Seq<Engine>>, sws: Seq<Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>>) -> Seq<Seq<Seq<Io>>> {
    Seq::new(sts.len(), |i: int| rec_outs(sts[i], sws[i]))
}

/// Node `i`'s run over the records: `or_run_ok` with each call's sends read off the records.
pub(crate) open spec fn or_rec_run_ok(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, sw: Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len() && sw.len() == ts.len()
    &&& or_fresh(st[0])
    &&& st[0].state.universe() == u
    &&& rank(u, st[0].config.id) == i
    &&& st[0].state.gc().init_config == cfg0
    &&& forall|c: int| 0 <= c < ts.len() ==> #[trigger] or_rec_call(st[c], st[c + 1], sw[c])
    &&& gx::timing_ok(or_run(i, st, rec_ins(st, ts.len()), rec_outs(st, sw), ts, te))
}

/// [A24] openraft, end to end, for every run without a restart, with what each node sent read off its records
/// (`theorem_exec_openraft` at `outs := rec_outss(sts, sws)`).
pub(crate) proof fn theorem_exec_openraft_rec(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, sws: Seq<Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        0 < u.len(),
        sts.len() == u.len(), sws.len() == u.len(), ts.len() == u.len(), te.len() == u.len(),
        forall|i: int| 0 <= i < u.len() ==> or_rec_run_ok(u, cfg0, i, #[trigger] sts[i], sws[i], ts[i], te[i]),
        gx::net_ok::<RaftOrP, OpenraftWire>(OpenraftWire {}, raft_cfg(u.len() as int, cfg0), or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te)),
    ensures
        sched_ok(gx::finals(or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te)), u.len() as int, cfg0, sched),
        causal(gx::finals(or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te)), u.len() as int, cfg0, sched),
        forall|i: int| 0 <= i < u.len() ==> #[trigger] count(sched, i, sched.len() as int) == nsegs(gx::finals(or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te))[i]),
        forall|k: int| 0 <= k <= sched.len() ==>
            RaftSafetyInvariant(#[trigger] ds_at(gx::finals(or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te)), u.len() as int, cfg0, sched, k)),
{
    let outs = rec_outss(sts, sws);
    let ins = rec_inss(sts, ts);
    assert forall|i: int| 0 <= i < u.len() implies or_run_ok(u, cfg0, i, #[trigger] sts[i], ins[i], outs[i], ts[i], te[i]) by {
        let st = sts[i];
        assert(or_rec_run_ok(u, cfg0, i, st, sws[i], ts[i], te[i]));
        assert(outs[i] == rec_outs(st, sws[i]));
        assert(ins[i] == rec_ins(st, ts[i].len()));
        assert forall|c: int| 0 <= c < ts[i].len() implies #[trigger] or_call(st[c], st[c + 1], ins[i][c], outs[i][c]) by {
            assert(or_rec_call(st[c], st[c + 1], sws[i][c]));
            lemma_rec_call(st[c], st[c + 1], sws[i][c]);
        }
    }
    theorem_exec_openraft(u, cfg0, sts, ins, outs, ts, te)
}

/// [A24] One call of a run with restarts over the records. A restart is handed nothing and hands nothing out; the
/// restarted Engine's records start anew (`EngineOutput::default`).
pub(crate) open spec fn or_rec_ccall(a: Engine, b: Engine, k: OrKind, sw: Seq<crate::ports::openraft::coupling::wire::TIo>) -> bool {
    match k {
        OrKind::Step => or_rec_call(a, b, sw) && outs_stay(a.state.gs.tl@@, b.state.gs.tl@@),
        OrKind::Restart(io) => or_restart(a, b, io) && sw.len() == 0,
    }
}

pub(crate) open spec fn rec_cin(a: Engine, b: Engine, k: OrKind) -> Seq<Io> {
    match k {
        OrKind::Step => crate::ports::openraft::coupling::wire::proj(Engine::rx_of(a, b)),
        OrKind::Restart(io) => Seq::<Io>::empty(),
    }
}

pub(crate) open spec fn rec_cins(st: Seq<Engine>, ks: Seq<OrKind>) -> Seq<Seq<Io>> {
    Seq::new(ks.len(), |c: int| rec_cin(st[c], st[c + 1], ks[c]))
}

pub(crate) open spec fn rec_cinss(sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>) -> Seq<Seq<Seq<Io>>> {
    Seq::new(sts.len(), |i: int| rec_cins(sts[i], kss[i]))
}

pub(crate) open spec fn rec_cout(a: Engine, b: Engine, k: OrKind, sw: Seq<crate::ports::openraft::coupling::wire::TIo>) -> Seq<Io> {
    match k {
        OrKind::Step => rec_out(a, b) + crate::ports::openraft::coupling::wire::proj(sw),
        OrKind::Restart(io) => Seq::<Io>::empty(),
    }
}

pub(crate) open spec fn rec_couts(st: Seq<Engine>, ks: Seq<OrKind>, sw: Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>) -> Seq<Seq<Io>> {
    Seq::new(sw.len(), |c: int| rec_cout(st[c], st[c + 1], ks[c], sw[c]))
}

pub(crate) open spec fn rec_coutss(sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>, sws: Seq<Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>>) -> Seq<Seq<Seq<Io>>> {
    Seq::new(sts.len(), |i: int| rec_couts(sts[i], kss[i], sws[i]))
}

/// Node `i`'s run with restarts over the records.
pub(crate) open spec fn or_rec_crun_ok(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, ks: Seq<OrKind>, sw: Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len() && sw.len() == ts.len() && ks.len() == ts.len()
    &&& or_fresh(st[0])
    &&& st[0].state.universe() == u
    &&& rank(u, st[0].config.id) == i
    &&& st[0].state.gc().init_config == cfg0
    &&& forall|c: int| 0 <= c < ts.len() ==> #[trigger] or_rec_ccall(st[c], st[c + 1], ks[c], sw[c])
    &&& gx::timing_ok(or_run(i, st, rec_cins(st, ks), rec_couts(st, ks, sw), ts, te))
}

/// The premises of the crash theorem over the records.
pub(crate) open spec fn or_rec_crash_ok(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>, sws: Seq<Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    &&& 0 < u.len()
    &&& sts.len() == u.len() && kss.len() == u.len() && sws.len() == u.len() && ts.len() == u.len() && te.len() == u.len()
    &&& forall|i: int| 0 <= i < u.len() ==> or_rec_crun_ok(u, cfg0, i, #[trigger] sts[i], kss[i], sws[i], ts[i], te[i])
    &&& or_cnet_ok(sts, kss, rec_cinss(sts, kss), rec_coutss(sts, kss, sws), ts, te)
}

/// [A24] openraft, end to end, for runs with restarts, with what each node was handed and handed out read off its
/// records (`theorem_exec_openraft_crash` at `ins := rec_cinss(sts, kss)`, `outs := rec_coutss(sts, kss, sws)`).
pub(crate) proof fn theorem_exec_openraft_crash_rec(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, kss: Seq<Seq<OrKind>>, sws: Seq<Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        or_rec_crash_ok(u, cfg0, sts, kss, sws, ts, te),
    ensures
        sched_ok(gz::cfinals(or_cruns(sts, kss, rec_cinss(sts, kss), rec_coutss(sts, kss, sws), ts, te)), u.len() as int, cfg0, sched),
        causal(gz::cfinals(or_cruns(sts, kss, rec_cinss(sts, kss), rec_coutss(sts, kss, sws), ts, te)), u.len() as int, cfg0, sched),
        forall|i: int| 0 <= i < u.len() ==> #[trigger] count(sched, i, sched.len() as int) == nsegs(gz::cfinals(or_cruns(sts, kss, rec_cinss(sts, kss), rec_coutss(sts, kss, sws), ts, te))[i]),
        forall|k: int| 0 <= k <= sched.len() ==>
            RaftSafetyInvariant(#[trigger] ds_at(gz::cfinals(or_cruns(sts, kss, rec_cinss(sts, kss), rec_coutss(sts, kss, sws), ts, te)), u.len() as int, cfg0, sched, k)),
{
    let outs = rec_coutss(sts, kss, sws);
    let ins = rec_cinss(sts, kss);
    assert forall|i: int| 0 <= i < u.len() implies or_crun_ok(u, cfg0, i, #[trigger] sts[i], kss[i], ins[i], outs[i], ts[i], te[i]) by {
        let st = sts[i];
        assert(or_rec_crun_ok(u, cfg0, i, st, kss[i], sws[i], ts[i], te[i]));
        assert(outs[i] == rec_couts(st, kss[i], sws[i]));
        assert(ins[i] == rec_cins(st, kss[i]));
        assert forall|c: int| 0 <= c < ts[i].len() implies #[trigger] or_ccall(st[c], st[c + 1], kss[i][c], ins[i][c], outs[i][c]) by {
            assert(or_rec_ccall(st[c], st[c + 1], kss[i][c], sws[i][c]));
            if kss[i][c] is Step { lemma_rec_call(st[c], st[c + 1], sws[i][c]); }
        }
    }
    theorem_exec_openraft_crash(u, cfg0, sts, kss, ins, outs, ts, te)
}

// ---------------------------------------------------------------
// [A24, phase 2, step 3] The network premise on physical messages
// ---------------------------------------------------------------
//
// `theorem_exec_openraft_rec` assumes `net_ok` on components: every component a node read was handed out to it as
// that component. Here that is a theorem. Each record entry carries the physical message it belongs to
// (`coupling/wire.rs`): a sender's gain holds every payload reading of each message it hands out (`closed`, part of
// `sent_step` and of the streams' premise), and a receiver's reading of a physical message is one of its payload
// readings (`read_ok`, part of `recv_step`). So it is enough that the network delivers physical messages unchanged
// and authenticated (`pnet_ok`), plus, for the readings that depend on the receiver's state (tagged `Ann(row)`), the
// named rows (`ann_ok`).

/// What call `c` of a node was handed, each reading with its physical message.
pub(crate) open spec fn trx(st: Seq<Engine>, c: int) -> Seq<crate::ports::openraft::coupling::wire::TIo> {
    Engine::rx_of(st[c], st[c + 1])
}

/// What call `c` handed out: the Engine's gain, then the streams' requests.
pub(crate) open spec fn ttx(st: Seq<Engine>, sw: Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>, c: int) -> Seq<crate::ports::openraft::coupling::wire::TIo> {
    rec_tout(st[c], st[c + 1]) + sw[c]
}

/// Call `c2` of node `j` handed out an entry `f` accepts, to node `i`, and returned before call `c` of `i` began.
pub(crate) open spec fn sent_before(sts: Seq<Seq<Engine>>, sws: Seq<Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, i: int, c: int, j: int, f: spec_fn(crate::ports::openraft::coupling::wire::TIo) -> bool) -> bool {
    exists|c2: int, k2: int| #![trigger ttx(sts[j], sws[j], c2)[k2]]
        0 <= c2 < ts[j].len() && 0 <= k2 < ttx(sts[j], sws[j], c2).len()
        && ttx(sts[j], sws[j], c2)[k2].0 == i && f(ttx(sts[j], sws[j], c2)[k2])
        && te[j][c2] < ts[i][c]
}

/// P2/P3 on physical messages: a physical message a call of node `i` was handed from `src` was handed out to `i`, the
/// same message, by a call of node `src` that returned before.
pub(crate) open spec fn pnet_ok(sts: Seq<Seq<Engine>>, sws: Seq<Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    forall|i: int, c: int, k: int| #![trigger trx(sts[i], c)[k]]
        0 <= i < sts.len() && 0 <= c < ts[i].len() && 0 <= k < trx(sts[i], c).len() && !(trx(sts[i], c)[k].2 is Ann) ==>
            0 <= trx(sts[i], c)[k].0 < sts.len()
            && sent_before(sts, sws, ts, te, i, c, trx(sts[i], c)[k].0, |w: crate::ports::openraft::coupling::wire::TIo| w.2 == trx(sts[i], c)[k].2)
}

/// The named rows (`PMsg::Ann`): a reading that depends on the receiver's state (a learned commit share's term, B row
/// 39; a read context, K row 36; a stream's or a heartbeat's acknowledgement, K rows 34 and 49; a refusal's higher
/// vote, K row 44; a snapshot, built and sent by host code, K row 47) is a component its sender handed out to it.
pub(crate) open spec fn ann_ok(sts: Seq<Seq<Engine>>, sws: Seq<Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    forall|i: int, c: int, k: int| #![trigger trx(sts[i], c)[k]]
        0 <= i < sts.len() && 0 <= c < ts[i].len() && 0 <= k < trx(sts[i], c).len() && trx(sts[i], c)[k].2 is Ann ==>
            0 <= trx(sts[i], c)[k].0 < sts.len()
            && sent_before(sts, sws, ts, te, i, c, trx(sts[i], c)[k].0, |w: crate::ports::openraft::coupling::wire::TIo| w.1 == trx(sts[i], c)[k].1)
}

/// A node's run over the records is a run of the model, with its sends and receipts read off the records.
pub(crate) proof fn lemma_rec_run_ok(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, sw: Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>, ts: Seq<int>, te: Seq<int>)
    requires or_rec_run_ok(u, cfg0, i, st, sw, ts, te),
    ensures or_run_ok(u, cfg0, i, st, rec_ins(st, ts.len()), rec_outs(st, sw), ts, te),
{
    let ins = rec_ins(st, ts.len());
    let outs = rec_outs(st, sw);
    assert forall|c: int| 0 <= c < ts.len() implies #[trigger] or_call(st[c], st[c + 1], ins[c], outs[c]) by {
        assert(or_rec_call(st[c], st[c + 1], sw[c]));
        lemma_rec_call(st[c], st[c + 1], sw[c]);
    }
}

/// Along a node's run, its universe is `u` and its own rank is `i`.
pub(crate) proof fn lemma_rec_consts(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, sw: Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>, ts: Seq<int>, te: Seq<int>, c: int)
    requires or_rec_run_ok(u, cfg0, i, st, sw, ts, te), 0 <= c < st.len(),
    ensures st[c].state.universe() == u, st[c].state.gc().my_id == i,
{
    lemma_rec_run_ok(u, cfg0, i, st, sw, ts, te);
    lemma_or_kept(u, cfg0, i, st, rec_ins(st, ts.len()), rec_outs(st, sw), ts, te, c);
    st[0].lemma_node_cert();
}

/// What a call handed out holds every payload reading of each physical message in it.
pub(crate) proof fn lemma_ttx_closed(u: Set<u64>, cfg0: Set<int>, j: int, st: Seq<Engine>, sw: Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>, ts: Seq<int>, te: Seq<int>, c: int)
    requires or_rec_run_ok(u, cfg0, j, st, sw, ts, te), 0 <= c < ts.len(),
    ensures crate::ports::openraft::coupling::wire::closed(u, j, ttx(st, sw, c)),
{
    assert(or_rec_call(st[c], st[c + 1], sw[c]));
    Engine::lemma_sent_step_parts(st[c], st[c + 1]);
    let tws = choose|ws: Seq<crate::ports::openraft::coupling::wire::TIo>| #![trigger crate::protocol::ghost_log_io::sent_gains(st[c].output.gsent@@, st[c + 1].output.gsent@@, ws)]
        crate::protocol::ghost_log_io::sent_gains(st[c].output.gsent@@, st[c + 1].output.gsent@@, ws) && outs_recorded(st[c + 1].state.glog(), crate::ports::openraft::coupling::wire::proj(ws))
        && crate::ports::openraft::coupling::wire::closed(st[c].state.universe(), st[c].state.gc().my_id, ws);
    assert(rec_tout(st[c], st[c + 1]) =~= tws);
    lemma_rec_consts(u, cfg0, j, st, sw, ts, te, c);
    crate::ports::openraft::coupling::wire::lemma_closed_add(u, j, tws, sw[c]);
}

/// A reading a call was handed is one of its physical message's payload readings, or a row's.
pub(crate) proof fn lemma_trx_read(u: Set<u64>, cfg0: Set<int>, i: int, st: Seq<Engine>, sw: Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>, ts: Seq<int>, te: Seq<int>, c: int)
    requires or_rec_run_ok(u, cfg0, i, st, sw, ts, te), 0 <= c < ts.len(),
    ensures crate::ports::openraft::coupling::wire::read_ok(u, trx(st, c)),
{
    assert(or_rec_call(st[c], st[c + 1], sw[c]));
    crate::ports::openraft::coupling::recv::lemma_recv_step_all();
    lemma_rec_consts(u, cfg0, i, st, sw, ts, te, c);
}

/// One handed-in component of the run model was handed out to its receiver, as that component, before.
pub(crate) proof fn lemma_pnet_one(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, sws: Seq<Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, i: int, c: int, t: int)
    requires
        sts.len() == u.len(), sws.len() == u.len(), ts.len() == u.len(), te.len() == u.len(),
        forall|i: int| 0 <= i < u.len() ==> or_rec_run_ok(u, cfg0, i, #[trigger] sts[i], sws[i], ts[i], te[i]),
        pnet_ok(sts, sws, ts, te), ann_ok(sts, sws, ts, te),
        0 <= i < u.len(),
        gx::handed_in(or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te)[i], c, t),
    ensures ({
        let runs = or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te);
        &&& runs[i].recvd[c + 1][t].dst == i
        &&& exists|j: int, c2: int, x0: int| 0 <= j < runs.len() && #[trigger] gx::handed_out(runs[j], c2, x0)
            && runs[j].sent[c2 + 1][x0] == runs[i].recvd[c + 1][t]
            && runs[j].te[c2] < runs[i].ts[c]
    }),
{
    let ins = rec_inss(sts, ts);
    let outs = rec_outss(sts, sws);
    let runs = or_runs(sts, ins, outs, ts, te);
    let st = sts[i];
    assert(or_rec_run_ok(u, cfg0, i, st, sws[i], ts[i], te[i]));
    let r = runs[i];
    assert(r == or_run(i, st, ins[i], outs[i], ts[i], te[i]));
    assert(ins[i] == rec_ins(st, ts[i].len()));
    let a0 = cat(ins[i], c);
    assert(cat(ins[i], c + 1) == a0 + ins[i][c]);
    let k = t - a0.len();
    assert(ins[i][c] == crate::ports::openraft::coupling::wire::proj(trx(st, c)));
    let wt = trx(st, c)[k];
    let w = r.recvd[c + 1][t];
    assert((a0 + ins[i][c])[t] == ins[i][c][k]);
    assert(w == OrWire { src: wt.0, dst: i, msg: wt.1 });
    let j = wt.0;
    // the sender's call, and the entry in what it handed out
    let (c2, k2) = if wt.2 is Ann {
        assert(sent_before(sts, sws, ts, te, i, c, j, |x: crate::ports::openraft::coupling::wire::TIo| x.1 == wt.1));
        choose|c2: int, k2: int| #![trigger ttx(sts[j], sws[j], c2)[k2]]
            0 <= c2 < ts[j].len() && 0 <= k2 < ttx(sts[j], sws[j], c2).len()
            && ttx(sts[j], sws[j], c2)[k2].0 == i && ttx(sts[j], sws[j], c2)[k2].1 == wt.1 && te[j][c2] < ts[i][c]
    } else {
        assert(sent_before(sts, sws, ts, te, i, c, j, |x: crate::ports::openraft::coupling::wire::TIo| x.2 == wt.2));
        let (c2, k1) = choose|c2: int, k1: int| #![trigger ttx(sts[j], sws[j], c2)[k1]]
            0 <= c2 < ts[j].len() && 0 <= k1 < ttx(sts[j], sws[j], c2).len()
            && ttx(sts[j], sws[j], c2)[k1].0 == i && ttx(sts[j], sws[j], c2)[k1].2 == wt.2 && te[j][c2] < ts[i][c];
        let tx = ttx(sts[j], sws[j], c2);
        assert(or_rec_run_ok(u, cfg0, j, sts[j], sws[j], ts[j], te[j]));
        lemma_trx_read(u, cfg0, i, st, sws[i], ts[i], te[i], c);
        assert(crate::ports::openraft::coupling::wire::pread(u, j, wt.2, wt.1));
        lemma_ttx_closed(u, cfg0, j, sts[j], sws[j], ts[j], te[j], c2);
        assert(crate::ports::openraft::coupling::wire::pread(u, j, tx[k1].2, wt.1));
        assert(tx.contains((tx[k1].0, wt.1, tx[k1].2)));
        let k2 = choose|k2: int| #![trigger tx[k2]] 0 <= k2 < tx.len() && tx[k2] == (i, wt.1, wt.2);
        (c2, k2)
    };
    // its place in the run model's record of node j
    let tx = ttx(sts[j], sws[j], c2);
    assert(outs[j] == rec_outs(sts[j], sws[j]));
    crate::ports::openraft::coupling::wire::lemma_proj_add(rec_tout(sts[j][c2], sts[j][c2 + 1]), sws[j][c2]);
    assert(outs[j][c2] == crate::ports::openraft::coupling::wire::proj(tx));
    let oj = outs[j];
    let b0 = cat(oj, c2);
    assert(cat(oj, c2 + 1) == b0 + oj[c2]);
    let x0 = b0.len() + k2;
    assert((b0 + oj[c2])[x0] == oj[c2][k2]);
    assert(runs[j] == or_run(j, sts[j], ins[j], oj, ts[j], te[j]));
    assert(runs[j].sent[c2 + 1][x0] == OrWire { src: j, dst: i, msg: wt.1 });
    assert(gx::handed_out(runs[j], c2, x0));
}

/// [A24, phase 2, step 3] openraft, end to end, for every run without a restart: the network premise is on physical
/// messages (`pnet_ok`), with the named rows for the readings that depend on the receiver's state (`ann_ok`); the
/// component premise of `theorem_exec_openraft_rec` is a theorem.
pub(crate) proof fn theorem_exec_openraft_pnet(u: Set<u64>, cfg0: Set<int>, sts: Seq<Seq<Engine>>, sws: Seq<Seq<Seq<crate::ports::openraft::coupling::wire::TIo>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        0 < u.len(),
        sts.len() == u.len(), sws.len() == u.len(), ts.len() == u.len(), te.len() == u.len(),
        forall|i: int| 0 <= i < u.len() ==> or_rec_run_ok(u, cfg0, i, #[trigger] sts[i], sws[i], ts[i], te[i]),
        pnet_ok(sts, sws, ts, te),
        ann_ok(sts, sws, ts, te),
    ensures
        sched_ok(gx::finals(or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te)), u.len() as int, cfg0, sched),
        causal(gx::finals(or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te)), u.len() as int, cfg0, sched),
        forall|k: int| 0 <= k <= sched.len() ==>
            RaftSafetyInvariant(#[trigger] ds_at(gx::finals(or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te)), u.len() as int, cfg0, sched, k)),
{
    let runs = or_runs(sts, rec_inss(sts, ts), rec_outss(sts, sws), ts, te);
    let b = OpenraftWire {};
    let cfg = raft_cfg(u.len() as int, cfg0);
    assert forall|i: int, c: int, t: int| 0 <= i < runs.len() && #[trigger] gx::handed_in(runs[i], c, t) implies
        b.dst(cfg, runs[i].recvd[c + 1][t]) == i
        && exists|j: int, c2: int, x0: int| 0 <= j < runs.len() && #[trigger] gx::handed_out(runs[j], c2, x0)
            && runs[j].sent[c2 + 1][x0] == runs[i].recvd[c + 1][t]
            && runs[j].te[c2] < runs[i].ts[c] by {
        lemma_pnet_one(u, cfg0, sts, sws, ts, te, i, c, t);
    }
    assert(gx::net_ok::<RaftOrP, OpenraftWire>(b, cfg, runs));
    theorem_exec_openraft_rec(u, cfg0, sts, sws, ts, te)
}

} // verus!

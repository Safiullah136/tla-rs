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

} // verus!

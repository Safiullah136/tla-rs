//! [A20-3] raft-rs as an instance of the run model (`protocol/ghost_log_exec.rs`): the wire messages its hosts
//! carry (`Message`) against the composition's packets (`LRaftPacket`).
//!
//! - A `Recv` record reads a modeled message by its sender and one of its readings (`recv_reads`); every reading is
//!   a component (`lemma_reading_is_comp`).
//! - A handed-out message is recorded when it names its sender and every component has a `Send` (`sent_from`,
//!   `sent_ok`); it goes to the rank of its `to`.
//! - The bridge: the component a consuming segment read has a `Send` in the sender's log below the boundary, inside
//!   a closed segment that emits the packet: by the recorded destination for a direct send (a read answer by its
//!   origin), and through the broadcast labels for `RequestVote` and `CommitInfo` (`lemma_bcast_kinds`), the only
//!   components whose recorded destination is free.
//!
//! Port-owned. Kept out of `raftrs/mod.rs` (declared from `ports/mod.rs`), as `compose_bridge.rs` is.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, ActionLabel, action_holds};
use crate::protocol::Raft::ghost_log_compose::{RaftCfg, seg_label, seg_sent, seg_trig, seg_recv, seg_pkt, seg_pkts,
    dir_pkts, bcast_pkts, pkt_dst};
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_core as gk;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::ExecBridge;
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::ports::raftrs::eraftpb::{Message, MessageType};
use crate::ports::raftrs::coupling::{rank, lemma_comps_recorded_at};
use crate::ports::raftrs::surface::bindings::{recv_reads, recv_modeled, comps_recorded_in, comp_recorded_in, ci_carrier};
use crate::ports::raftrs::surface::views::{msg_view_count, msg_view_at, ci_view};
use crate::ports::raftrs::surface::views_gen::msg_view;
use crate::ports::raftrs::surface::scope_gen::modeled_msg_type;
use crate::ports::raftrs::surface::bindings::{no_recvs, sent_ok, sent_from, recvd_ok};
use crate::ports::raftrs::surface::views::idx_view;
use crate::ports::raftrs::raw_node::RawNode;
use crate::ports::raftrs::storage::Storage;
use crate::protocol::Raft::ghost_log_compose::{raft_cfg, cfg0_ok, certs_ok, node_cert, lemma_certs_ok, theorem_run_safety,
    sched_ok, causal, ds_at, count, nsegs};
use crate::protocol::Raft::refinement_proof::invariants::RaftSafetyInvariant;

verus! {

// ---------------------------------------------------------------
// Readings are components
// ---------------------------------------------------------------

/// [A20-3] What a `Recv` reads of a modeled message is one of its components.
pub proof fn lemma_reading_is_comp(u: Set<u64>, e: GEntry, w: Message)
    requires recv_modeled(w), recv_reads(u, e, w),
    ensures exists|x: int| 0 <= x < msg_view_count(w) && e->Recv_1 == #[trigger] msg_view_at(u, w, x),
{
    if e->Recv_1 == msg_view(u, w) {
        assert(msg_view_count(w) >= 1);
        assert(msg_view_at(u, w, 0) == msg_view(u, w));
    } else if ci_carrier(w.msg_type) && e->Recv_1 == ci_view(w) {
        if w.msg_type == MessageType::MsgRequestVote || w.msg_type == MessageType::MsgRequestVoteResponse {
            assert(msg_view_at(u, w, 1) == ci_view(w));
        } else {
            assert(msg_view(u, w) == ci_view(w));
            assert(msg_view_at(u, w, 0) == msg_view(u, w));
        }
    }
}

/// [A20-3] A component read as a read answer names its message's destination as the origin.
pub proof fn lemma_comp_origin(u: Set<u64>, w: Message, x: int)
    requires 0 <= x < msg_view_count(w), msg_view_at(u, w, x) is ReadIndexResp,
    ensures msg_view_at(u, w, x)->ReadIndexResp_origin == rank(u, w.to),
{
}

/// [A20-3] A component whose recorded destination is free is a `RequestVote` or a `CommitInfo`.
pub proof fn lemma_free_comp_kind(u: Set<u64>, w: Message, x: int)
    requires 0 <= x < msg_view_count(w), w.msg_type == MessageType::MsgRequestVote || w.msg_type == MessageType::MsgRequestPreVote,
    ensures msg_view_at(u, w, x) is RequestVote || msg_view_at(u, w, x) is CommitInfo,
{
}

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

/// [A20-3] Only a Timeout sends a `RequestVote`, only a ShareCommit a `CommitInfo`: an action whose sends hold one
/// is one of the two broadcasts.
pub proof fn lemma_bcast_kinds(label: ActionLabel, s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>, x: int)
    requires
        action_holds(label, s, s_, c, sent),
        0 <= x < sent.len(),
        sent[x] is RequestVote || sent[x] is CommitInfo,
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

/// [A20-3] The run model's view of raft-rs's wire messages, over the static universe of ids `u`.
pub struct RaftRsWire {
    pub u: Set<u64>,
}

impl ExecBridge<RaftP> for RaftRsWire {
    type Wire = Message;

    open spec fn reads(&self, cfg: RaftCfg, i: int, e: GEntry, w: Message) -> bool {
        recv_modeled(w) && recv_reads(self.u, e, w)
    }

    open spec fn recorded(&self, cfg: RaftCfg, j: int, l: Seq<GEntry>, w: Message) -> bool {
        modeled_msg_type(w.msg_type) ==> rank(self.u, w.from) == j && comps_recorded_in(l, self.u, w, msg_view_count(w))
    }

    open spec fn dst(&self, cfg: RaftCfg, w: Message) -> int {
        rank(self.u, w.to)
    }

    open spec fn is_rcv(&self, e: GEntry) -> bool { e is Recv }

    open spec fn rcv_pos(&self, cfg: RaftCfg, log: Seq<GEntry>, k: int) -> int { crate::protocol::ghost_log_exec::trig_pos::<RaftP>(log, k) }

    open spec fn at_close(&self) -> bool { false }

    proof fn lemma_consumed_pos(&self, cfg: RaftCfg, i: int, log: Seq<GEntry>, k: int) {
        gx::lemma_first_pos::<RaftP>(log, k);
        let hi = gc::seg_hi::<RaftP>(log, k);
        gx::lemma_opener_pos::<RaftP>(log, hi - 1);
        assert(seg_recv(log, k) is Some);
        assert(seg_trig(log, k) == gk::group_trigger::<RaftP>(log, hi - 1));
    }

    proof fn lemma_bridge(&self, cfg: RaftCfg, i: int, li: Seq<GEntry>, k: int, j: int, lj: Seq<GEntry>, h: int, w: Message) {
        let u = self.u;
        // The packet the segment consumes is its trigger's.
        gx::lemma_first_pos::<RaftP>(li, k);
        let q = gx::trig_pos::<RaftP>(li, k);
        gx::lemma_opener_pos::<RaftP>(li, gc::seg_hi::<RaftP>(li, k) - 1);
        assert(seg_trig(li, k) == Option::Some(li[q]));
        let src = li[q]->Recv_0;
        let m = li[q]->Recv_1;
        let p = seg_pkt(li, k, i);
        assert(p == LRaftPacket { src: src, dst: i, msg: m });
        assert(RaftP::consumed(cfg, i, li, k) == Option::Some(p));
        // It reads a component of `w`, which `j` recorded below `h`.
        assert(recv_modeled(w) && recv_reads(u, li[q], w));
        assert(modeled_msg_type(w.msg_type));
        assert(src == j);
        lemma_reading_is_comp(u, li[q], w);
        let x = choose|x: int| 0 <= x < msg_view_count(w) && m == #[trigger] msg_view_at(u, w, x);
        let lt = lj.take(h);
        lemma_comps_recorded_at(lt, u, w, msg_view_count(w), x);
        assert(comp_recorded_in(lt, u, w, x));
        let (t, d) = choose|t: int, d: int| 0 <= t < lt.len()
            && lt[t] == GEntry::Send(d, msg_view_at(u, w, x))
            && ((w.msg_type == MessageType::MsgRequestVote || w.msg_type == MessageType::MsgRequestPreVote) || d == rank(u, w.to));
        assert(lj[t] == GEntry::Send(d, m));
        // The closed segment of `j` holding it.
        let k1 = gx::lemma_seg_containing::<RaftP>(lj, t);
        let lo = gc::seg_lo::<RaftP>(lj, k1);
        let hi = gc::seg_hi::<RaftP>(lj, k1);
        gc::lemma_seg_facts::<RaftP>(RaftP::init_of(cfg, j), lj, RaftP::consts(cfg, j), k1);
        gx::lemma_send_between::<RaftP>(lj, lo, hi, t);
        let sent = seg_sent(lj, k1);
        assert(sent == gk::sends_between::<RaftP>(lj, lo, hi));
        let y = choose|y: int| 0 <= y < sent.len() && sent[y] == m;
        if seg_label(lj, k1) is Timeout || seg_label(lj, k1) is ShareCommit {
            lemma_bcast_pkts_has(j, cfg.n, sent, y, i);
            assert(seg_pkts(j, cfg.n, lj, k1) == bcast_pkts(j, cfg.n, sent));
        } else {
            // a direct send: its recorded destination is `w`'s, or the read answer's origin
            if w.msg_type == MessageType::MsgRequestVote || w.msg_type == MessageType::MsgRequestPreVote {
                lemma_free_comp_kind(u, w, x);
                lemma_bcast_kinds(seg_label(lj, k1), gc::seg_pre_from::<RaftP>(RaftP::init_of(cfg, j), lj, k1),
                    gc::seg_post_from::<RaftP>(RaftP::init_of(cfg, j), lj, k1), RaftP::consts(cfg, j), sent, y);
            }
            assert(d == rank(u, w.to));
            if m is ReadIndexResp {
                lemma_comp_origin(u, w, x);
            }
            assert(pkt_dst(d, m) == i);
            lemma_dir_pkts_has(j, lj, lo, hi, t, d, m);
            assert(seg_pkts(j, cfg.n, lj, k1) == dir_pkts(j, lj, lo, hi));
        }
        assert(RaftP::emits(cfg, j, lj, k1, p));
        assert(!gk::is_mark::<RaftP>(lj[t]));
        assert(RaftP::consumed(cfg, i, li, k)->Some_0 == p);
        assert(0 <= k1 < gc::nsegs::<RaftP>(lj) && gc::seg_lo::<RaftP>(lj, k1) <= t < gc::seg_hi::<RaftP>(lj, k1) && t < h
            && !gk::is_mark::<RaftP>(lj[t]) && RaftP::emits(cfg, j, lj, k1, RaftP::consumed(cfg, i, li, k)->Some_0));
    }
}


// ---------------------------------------------------------------
// [A20-4] raft-rs runs
// ---------------------------------------------------------------

/// One call of a `RawNode`: what the step template (`surface/step.rs`) ensures of every wrapped method.
pub open spec fn rn_call<T: Storage>(a: RawNode<T>, b: RawNode<T>) -> bool {
    &&& b.wf()
    &&& crate::protocol::Raft::ghost_log::log_grows(a.raft.log@@, b.raft.log@@)
    &&& gx::grows(a.sent@@, b.sent@@)
    &&& gx::grows(a.recvd@@, b.recvd@@)
    &&& b.recv_base@ == a.recv_base@
    &&& b.raft.c == a.raft.c
    &&& b.raft.universe() == a.raft.universe()
}

/// A fresh node: what `RawNode::new_gated` ensures.
pub open spec fn rn_fresh<T: Storage>(a: RawNode<T>) -> bool {
    &&& a.wf()
    &&& a.sent@@.len() == 0 && a.recvd@@.len() == 0
    &&& a.recv_base@ == a.raft.log@@.len()
    &&& no_recvs(Seq::<GEntry>::empty(), a.raft.log@@)
}

/// A node's run as the run model sees it: its states at the call boundaries, and the calls' times.
pub open spec fn rn_run<T: Storage>(st: Seq<RawNode<T>>, ts: Seq<int>, te: Seq<int>) -> gx::NodeRun<RaftP, Message> {
    gx::NodeRun {
        logs: Seq::new(st.len(), |c: int| st[c].raft.log@@),
        sent: Seq::new(st.len(), |c: int| st[c].sent@@),
        recvd: Seq::new(st.len(), |c: int| st[c].recvd@@),
        ts: ts,
        te: te,
    }
}

pub open spec fn rn_runs<T: Storage>(sts: Seq<Seq<RawNode<T>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> Seq<gx::NodeRun<RaftP, Message>> {
    Seq::new(sts.len(), |i: int| rn_run(sts[i], ts[i], te[i]))
}

/// Node `i`'s run in the universe `u`: a fresh node whose id has rank `i`, each call a wrapped step, one call at a
/// time (P1).
pub open spec fn rn_run_ok<T: Storage>(u: Set<u64>, i: int, st: Seq<RawNode<T>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len()
    &&& rn_fresh(st[0])
    &&& st[0].raft.universe() == u
    &&& rank(u, st[0].raft.r.id) == i
    &&& forall|c: int| 0 <= c < ts.len() ==> #[trigger] rn_call(st[c], st[c + 1])
    &&& gx::timing_ok(rn_run(st, ts, te))
}

pub open spec fn rs_cfg(u: Set<u64>) -> RaftCfg {
    raft_cfg(u.len() as int, idx_view(u, u))
}

/// What a node's calls keep: its invariant, universe, id and receive base, and the growth of its log.
pub proof fn lemma_rn_kept<T: Storage>(u: Set<u64>, i: int, st: Seq<RawNode<T>>, ts: Seq<int>, te: Seq<int>, c: int)
    requires rn_run_ok(u, i, st, ts, te), 0 <= c < st.len(),
    ensures
        st[c].wf(),
        st[c].raft.universe() == u,
        st[c].raft.c == st[0].raft.c,
        st[c].recv_base@ == st[0].recv_base@,
        crate::protocol::Raft::ghost_log::log_grows(st[0].raft.log@@, st[c].raft.log@@),
    decreases c,
{
    if c == 0 {
        gk::lemma_log_grows_refl::<RaftP>(st[0].raft.log@@);
    } else {
        lemma_rn_kept(u, i, st, ts, te, c - 1);
        let c1 = c - 1;
        assert(rn_call(st[c1], st[c1 + 1]));
        assert(c1 + 1 == c);
        gk::lemma_log_grows_trans::<RaftP>(st[0].raft.log@@, st[c - 1].raft.log@@, st[c].raft.log@@);
    }
}

/// The step template and the fresh node give the run model's per-call guarantees.
pub proof fn lemma_rn_node_ok<T: Storage>(u: Set<u64>, i: int, st: Seq<RawNode<T>>, ts: Seq<int>, te: Seq<int>)
    requires rn_run_ok(u, i, st, ts, te),
    ensures gx::node_ok::<RaftP, RaftRsWire>(RaftRsWire { u: u }, rs_cfg(u), i, rn_run(st, ts, te)),
{
    let r = rn_run(st, ts, te);
    let b = RaftRsWire { u: u };
    let cfg = rs_cfg(u);
    assert(gx::shape_ok(r));
    assert(r.recvd[0].len() == 0);
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies #[trigger] gx::call_ok(r, c) by {
        assert(rn_call(st[c], st[c + 1]));
    }
    assert forall|c: int| 0 <= c <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<RaftP, RaftRsWire>(b, cfg, i, r, c) by {
        lemma_rn_kept(u, i, st, ts, te, c);
        let s = st[c];
        assert(r.logs[c] == s.raft.log@@ && r.sent[c] == s.sent@@ && r.recvd[c] == s.recvd@@);
        // the node's rank is `i` (its constants, which every call keeps)
        st[0].raft.lemma_node_cert();
        assert(s.raft.c@.my_id == i);
        assert(sent_ok(s.sent@@, u, s.raft.log@@) && sent_from(s.sent@@, u, i));
        assert forall|x: int| 0 <= x < s.sent@@.len() implies b.recorded(cfg, i, s.raft.log@@, #[trigger] s.sent@@[x]) by {}
        assert(recvd_ok(s.recvd@@, s.recv_base@, u, s.raft.log@@));
        assert forall|q: int| 0 <= q < s.raft.log@@.len() && (#[trigger] s.raft.log@@[q]) is Recv implies
            exists|t: int| 0 <= t < s.recvd@@.len() && b.reads(cfg, i, s.raft.log@@[q], #[trigger] s.recvd@@[t]) by {
            if q < st[0].recv_base@ {
                // the fresh node's log holds no receipt
                gk::lemma_log_grows_keeps::<RaftP>(st[0].raft.log@@, s.raft.log@@, q);
                reveal(no_recvs);
                assert(!(st[0].raft.log@@[q] is Recv));
            } else {
                let t = choose|t: int| 0 <= t < s.recvd@@.len() && recv_modeled(s.recvd@@[t]) && #[trigger] recv_reads(u, s.raft.log@@[q], s.recvd@@[t]);
                assert(b.reads(cfg, i, s.raft.log@@[q], s.recvd@@[t]));
            }
        }
    }
}

/// [A20-4] raft-rs, end to end, for every run: fresh nodes of one universe, each call a wrapped step, under P1-P3
/// (`timing_ok` per node, `net_ok` across them), have a schedule that runs every closed segment once, and the
/// distributed safety invariant holds after every step of it. Neither `run_ok` nor any premise over a schedule is
/// left: what is trusted is P1-P3 and that each call is one of the wrapped methods.
pub proof fn theorem_exec_raftrs<T: Storage>(u: Set<u64>, sts: Seq<Seq<RawNode<T>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        0 < u.len() <= u64::MAX,
        cfg0_ok(u.len() as int, idx_view(u, u)),
        sts.len() == u.len(), ts.len() == u.len(), te.len() == u.len(),
        forall|i: int| 0 <= i < u.len() ==> rn_run_ok(u, i, #[trigger] sts[i], ts[i], te[i]),
        gx::net_ok::<RaftP, RaftRsWire>(RaftRsWire { u: u }, rs_cfg(u), rn_runs(sts, ts, te)),
    ensures
        certs_ok(gx::finals(rn_runs(sts, ts, te)), u.len() as int, idx_view(u, u)), // [A26-1] the certificates the schedule is built from
        sched_ok(gx::finals(rn_runs(sts, ts, te)), u.len() as int, idx_view(u, u), sched),
        causal(gx::finals(rn_runs(sts, ts, te)), u.len() as int, idx_view(u, u), sched),
        forall|i: int| 0 <= i < u.len() ==> #[trigger] count(sched, i, sched.len() as int) == nsegs(gx::finals(rn_runs(sts, ts, te))[i]),
        forall|k: int| 0 <= k <= sched.len() ==>
            RaftSafetyInvariant(#[trigger] ds_at(gx::finals(rn_runs(sts, ts, te)), u.len() as int, idx_view(u, u), sched, k)),
{
    let runs = rn_runs(sts, ts, te);
    let b = RaftRsWire { u: u };
    let cfg = rs_cfg(u);
    let n = u.len() as int;
    let cfg0 = idx_view(u, u);
    let logs = gx::finals(runs);
    // The certificates: every node's invariant at its last boundary.
    assert forall|i: int| 0 <= i < n implies node_cert(#[trigger] logs[i], n, cfg0, i) by {
        let st = sts[i];
        assert(rn_run_ok(u, i, st, ts[i], te[i]));
        lemma_rn_kept(u, i, st, ts[i], te[i], st.len() - 1);
        let s = st[st.len() - 1];
        s.raft.lemma_node_cert();
        st[0].raft.lemma_node_cert();
        assert(rank(u, s.raft.r.id) == s.raft.c@.my_id);
        assert(s.raft.c@.my_id == i);
        assert(logs[i] == gx::final_log(runs[i]));
        assert(logs[i] == s.raft.log@@);
    }
    assert(certs_ok(logs, n, cfg0));
    lemma_certs_ok(logs, n, cfg0);
    // The run model.
    assert forall|i: int| 0 <= i < runs.len() implies gx::node_ok::<RaftP, RaftRsWire>(b, cfg, i, #[trigger] runs[i]) by {
        lemma_rn_node_ok(u, i, sts[i], ts[i], te[i]);
    }
    assert forall|i: int| 0 <= i < runs.len() implies gx::timing_ok(#[trigger] runs[i]) by {
        assert(rn_run_ok(u, i, sts[i], ts[i], te[i]));
    }
    assert forall|i: int| 0 <= i < runs.len() implies RaftP::node_scope(cfg, i, #[trigger] gx::final_log(runs[i])) by {}
    assert(gx::exec_ok::<RaftP, RaftRsWire>(b, cfg, runs));
    assert(cfg == raft_cfg(n, cfg0));
    gx::theorem_exec_run_ok::<RaftP, RaftRsWire>(b, cfg, runs);
    theorem_run_safety(logs, n, cfg0, gx::exec_stamp(runs))
}

} // verus!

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

    proof fn lemma_consumed_trig(&self, cfg: RaftCfg, i: int, log: Seq<GEntry>, k: int) {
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

} // verus!

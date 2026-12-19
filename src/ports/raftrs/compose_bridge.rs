//! [A4] The bridge from the port's invariant to the composition theorem's
//! per-node certificate. Kept out of `raftrs/mod.rs` (declared from
//! `ports/mod.rs`) so that the bench harness, which maps the port's module
//! tree but not `refinement_proof/`, does not pull the distributed model in.

use vstd::prelude::*;
use crate::ports::raftrs::coupling::{rank, idx_view};
use crate::ports::raftrs::Raft;
use crate::ports::raftrs::storage::Storage;
use crate::protocol::Raft::ghost_log_compose::{cluster_c, node_cert};
use crate::protocol::Raft::ghost_log::{Entry as GEntry, boundaries, group_trigger, replay};
use crate::protocol::Raft::ghost_log_compose::{certs_ok, sched_ok, causal, ds_at, ds_step, ds_props, lemma_ds_at_props, count,
    seg_lo, seg_hi, seg_pre, seg_post, seg_trig, seg_recv, seg_pkt, seg_label, spontaneous, nsegs, theorem_compose_safety,
    lemma_boundaries_adjacent, lemma_count_scheduled, lemma_ready_reads_monotone, theorem_run_safety, raft_cfg};
use crate::protocol::Raft::ghost_log::RaftP;
use crate::protocol::Raft::refinement_proof::state_machine::{RaftDistributedState, LReadyRead, ready_of, ready_read_of};
use crate::protocol::Raft::refinement_proof::read_invariants::{ReadyReadsOk, ReadRespsOk, ReadsWellFormed, pending_read_ok, ReadInvariants};
use crate::protocol::Raft::refinement_proof::log_invariants::LogInvariants;
use crate::protocol::Raft::refinement_proof::invariants::RaftSafetyInvariant;
use crate::protocol::Raft::read_index::{read_ctxs, read_pos, lemma_read_ctxs_contains};
use crate::protocol::Raft::types::*;
use crate::ports::raftrs::outputs::{read_out_at, local_read_seg, taken_read_seg, seg_upto, read_answer_msg};

verus! {

impl<T: Storage> Raft<T> {
    /// At any handler boundary the node's ghost log is a certificate for
    /// `theorem_compose`: the cluster size is the voter count and this
    /// node's server index is its rank among the voters (the canonical
    /// bijection every node computes from the same configuration).
    pub proof fn lemma_node_cert(&self)
        requires self.inv(),
        ensures
            self.c@ == cluster_c(self.universe().len() as int, idx_view(self.universe(), self.universe()), rank(self.universe(), self.r.id)),
            node_cert(self.log@@, self.universe().len() as int, idx_view(self.universe(), self.universe()), rank(self.universe(), self.r.id)),
    {
    }
}

/// The read invariants, out of the safety invariant (one unfolding, kept apart).
proof fn lemma_safety_reads(ds: RaftDistributedState)
    requires RaftSafetyInvariant(ds),
    ensures ReadsWellFormed(ds), ReadRespsOk(ds), ReadyReadsOk(ds),
{
    assert(LogInvariants(ds));
    assert(ReadInvariants(ds));
}

/// The read invariants at step `k` (the safety invariant, unfolded once, apart).
proof fn lemma_reads_at(logs: Seq<Seq<GEntry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int)
    requires certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched), 0 <= k <= sched.len(),
    ensures
        ReadsWellFormed(ds_at(logs, n, cfg0, sched, k)), ReadRespsOk(ds_at(logs, n, cfg0, sched, k)),
        ReadyReadsOk(ds_at(logs, n, cfg0, sched, k)),
{
    theorem_compose_safety(logs, n, cfg0, sched, k);
    lemma_safety_reads(ds_at(logs, n, cfg0, sched, k));
}

/// The step at `k1` runs segment `k0` of node `i`, from the state `ds_props` gives.
proof fn lemma_step_runs_segment(logs: Seq<Seq<GEntry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k1: int, i: int, k0: int)
    requires
        certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched),
        0 <= k1 < sched.len(), sched[k1] == i, count(sched, i, k1) == k0,
    ensures
        0 <= k0 < nsegs(logs[i]),
        ds_at(logs, n, cfg0, sched, k1).num_servers == n,
        ds_at(logs, n, cfg0, sched, k1).server_states[i] == seg_pre(logs[i], k0),
        ds_at(logs, n, cfg0, sched, k1 + 1).ready_reads == ds_at(logs, n, cfg0, sched, k1).ready_reads.union(
            ready_of(ds_at(logs, n, cfg0, sched, k1), i, seg_pre(logs[i], k0), seg_post(logs[i], k0))),
{
    let ds = ds_at(logs, n, cfg0, sched, k1);
    // `sched_ok` at k1: the segment exists
    assert(0 <= sched[k1] < n && count(sched, sched[k1], k1) < nsegs(logs[sched[k1]]));
    crate::protocol::Raft::ghost_log_compose::lemma_count_nonneg(sched, i, k1);
    lemma_ds_at_props(logs, n, cfg0, sched, k1);
    assert(ds_props(logs, n, cfg0, sched, k1, ds));
    crate::protocol::Raft::ghost_log_compose::lemma_ds_props_node(logs, n, cfg0, sched, k1, ds, i); // [A14 T6] the fold invariant is the library's
    assert(ds.server_states[i] == replay(logs[i].take(seg_lo(logs[i], count(sched, i, k1)))));
    assert(ds_at(logs, n, cfg0, sched, k1 + 1) == ds_step(ds, logs, n, cfg0, i, k0));
    crate::protocol::Raft::ghost_log_compose::lemma_ds_step_ready_reads(ds, logs, n, cfg0, i, k0);
}

/// A segment that served a read a leader held records it in `ready_of`, with the
/// read's index (the context is unique in the queue: `ReadsWellFormed`).
proof fn lemma_local_read_recorded(ds: RaftDistributedState, i: int, log: Seq<GEntry>, k0: int, ctx: int, index: int)
    requires
        ReadsWellFormed(ds), 0 <= i < ds.num_servers,
        0 <= k0 < nsegs(log),
        ds.server_states[i] == seg_pre(log, k0),
        local_read_seg(log, k0, ctx, index),
    ensures
        exists|e: LReadyRead| #[trigger] ready_of(ds, i, seg_pre(log, k0), seg_post(log, k0)).contains(e)
            && e.tag == ctx && e.index == index,
{
    let s = seg_pre(log, k0);
    let s_ = seg_post(log, k0);
    let b = boundaries(log);
    assert(seg_lo(log, k0) == b[k0] && seg_hi(log, k0) == b[k0 + 1]);
    assert(s.role is Leader);
    // [fix F9] the read carries the requester's context as its tag and is answered under its own
    let j = choose|j: int| 0 <= j < s.pending_reads.len() && (#[trigger] s.pending_reads[j]).tag == ctx
        && s.pending_reads[j].read_index == index && !s.pending_reads[j].has_origin
        && s_.served_ctxs.contains(s.pending_reads[j].ctx);
    let rc = s.pending_reads[j].ctx;
    assert(ds.server_states[i].pending_reads[j] == s.pending_reads[j]);
    assert(pending_read_ok(ds, i, s, j));
    assert(!s.served_ctxs.contains(rc));
    lemma_read_ctxs_contains(s.pending_reads, rc);
    assert(read_ctxs(s.pending_reads).contains(rc));
    let jp = read_pos(s.pending_reads, rc);
    assert(0 <= jp < s.pending_reads.len() && s.pending_reads[jp].ctx == rc);
    assert(jp == j);
    let e = ready_read_of(ds, i, s, rc);
    assert(e.tag == ctx && e.index == index);
    let ctxs = s_.served_ctxs.filter(|c: int| !s.served_ctxs.contains(c));
    assert(ctxs.contains(rc));
    assert(ready_of(ds, i, s, s_).contains(e));
}

/// A segment that received a read answer (a receive in the composition's sense)
/// received a packet of the network, which `ReadRespsOk` ties to a ready read.
proof fn lemma_taken_read_recorded(logs: Seq<Seq<GEntry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k1: int, i: int, k0: int, ctx: int, index: int)
    requires
        causal(logs, n, cfg0, sched), 0 <= k1 < sched.len(), sched[k1] == i, count(sched, i, k1) == k0,
        0 <= k0 < nsegs(logs[i]),
        ReadRespsOk(ds_at(logs, n, cfg0, sched, k1)),
        taken_read_seg(logs[i], k0, ctx, index),
        crate::protocol::Raft::ghost_log::wf(logs[i]),
    ensures
        exists|e: LReadyRead| #[trigger] ds_at(logs, n, cfg0, sched, k1).ready_reads.contains(e)
            && e.tag == ctx && e.index == index,
{
    let log = logs[i];
    let ds = ds_at(logs, n, cfg0, sched, k1);
    let b = boundaries(log);
    lemma_boundaries_adjacent(log, k0);
    assert(seg_hi(log, k0) == b[k0 + 1]);
    assert(seg_upto(log, k0) == b[k0 + 1] - 1);
    let trig = group_trigger(log, seg_hi(log, k0) - 1);
    assert(seg_trig(log, k0) == trig);
    assert(trig is Some && trig.unwrap() is Recv);
    let src = trig.unwrap()->Recv_0;
    let m = trig.unwrap()->Recv_1;
    assert(read_answer_msg(m, ctx, index));
    // W2: a read answer's receipt is closed by no spontaneous label
    crate::protocol::Raft::ghost_log_compose::lemma_read_answer_not_spontaneous(log, k0);
    assert(seg_recv(log, k0) == Some(src));
    assert(seg_recv(logs[sched[k1]], count(sched, sched[k1], k1)) is Some);
    let p = seg_pkt(log, k0, i);
    assert(p == (LRaftPacket { src, dst: i, msg: m }));
    assert(ds.network.contains(p));
    assert(p.msg is ReadIndexResp);
    let e = choose|e: LReadyRead| #![trigger ds.ready_reads.contains(e)] ds.ready_reads.contains(e)
        && e.term == p.msg->ReadIndexResp_term && e.tag == p.msg->ReadIndexResp_ctx && e.index == p.msg->ReadIndexResp_index;
    assert(e.tag == ctx && e.index == index);
}

/// [A13 F2] Every read output a node hands its host names a read the cluster
/// completed. With the witness (segment `k0` of node `i`'s log, `read_out_at`) run by
/// step `k` of the schedule, the distributed state at `k` records a ready read with
/// this context ([fix F9] the read's tag) and index, and (`ReadyReadsOk`: `ReadsLinearizable`) nothing beyond
/// that index was committed anywhere when the read was requested. A received
/// answer's segment is a receive in the composition's sense by W2 of the ghost log's
/// `wf`: no spontaneous label closes a group a read answer opened (`label_compatible`).
#[verifier::rlimit(20)]
pub proof fn theorem_read_output(logs: Seq<Seq<GEntry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int, i: int, k0: int, ctx: int, index: int)
    requires
        certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched),
        0 <= k <= sched.len(), 0 <= i < n,
        read_out_at(logs[i], k0, ctx, index),
        k0 < count(sched, i, k),
    ensures
        exists|e: LReadyRead| #[trigger] ds_at(logs, n, cfg0, sched, k).ready_reads.contains(e)
            && e.tag == ctx && e.index == index && e.snap <= e.index,
{
    let log = logs[i];
    lemma_count_scheduled(sched, i, k, k0);
    let k1 = choose|k1: int| 0 <= k1 < k && #[trigger] sched[k1] == i && count(sched, i, k1) == k0;
    let ds = ds_at(logs, n, cfg0, sched, k1);
    let ds2 = ds_at(logs, n, cfg0, sched, k1 + 1);
    lemma_step_runs_segment(logs, n, cfg0, sched, k1, i, k0);
    lemma_reads_at(logs, n, cfg0, sched, k1);
    if local_read_seg(log, k0, ctx, index) {
        lemma_local_read_recorded(ds, i, log, k0, ctx, index);
        let e = choose|e: LReadyRead| #[trigger] ready_of(ds, i, seg_pre(log, k0), seg_post(log, k0)).contains(e)
            && e.tag == ctx && e.index == index;
        assert(ds2.ready_reads.contains(e));
    } else {
        assert(crate::protocol::Raft::ghost_log_compose::node_cert(log, n, cfg0, i));
        lemma_taken_read_recorded(logs, n, cfg0, sched, k1, i, k0, ctx, index);
        let e = choose|e: LReadyRead| #[trigger] ds.ready_reads.contains(e) && e.tag == ctx && e.index == index;
        assert(ds2.ready_reads.contains(e));
    }
    let e = choose|e: LReadyRead| #[trigger] ds2.ready_reads.contains(e) && e.tag == ctx && e.index == index;
    lemma_ready_reads_monotone(logs, n, cfg0, sched, k1 + 1, k);
    assert(ds_at(logs, n, cfg0, sched, k).ready_reads.contains(e));
    lemma_reads_at(logs, n, cfg0, sched, k);
    assert(e.snap <= e.index);
}

/// [A18-3] The read-output theorem for every run: in a run that meets the per-packet contracts
/// (`ghost_log_run::run_ok`), a read answer node `i` hands out was committed anywhere when the read was
/// requested. The schedule is the run theorem's, and the read is in the model's ready reads at its end.
pub proof fn theorem_run_read_output(logs: Seq<Seq<GEntry>>, n: int, cfg0: Set<int>, stamp: Seq<Seq<int>>, i: int, k0: int, ctx: int, index: int) -> (sched: Seq<int>)
    requires
        certs_ok(logs, n, cfg0),
        crate::protocol::ghost_log_run::run_ok::<RaftP>(raft_cfg(n, cfg0), logs, stamp),
        0 <= i < n,
        0 <= k0 < nsegs(logs[i]),
        read_out_at(logs[i], k0, ctx, index),
    ensures
        sched_ok(logs, n, cfg0, sched),
        causal(logs, n, cfg0, sched),
        exists|e: LReadyRead| #[trigger] ds_at(logs, n, cfg0, sched, sched.len() as int).ready_reads.contains(e)
            && e.tag == ctx && e.index == index && e.snap <= e.index,
{
    let sched = theorem_run_safety(logs, n, cfg0, stamp);
    assert(count(sched, i, sched.len() as int) == nsegs(logs[i]));
    theorem_read_output(logs, n, cfg0, sched, sched.len() as int, i, k0, ctx, index);
    sched
}

} // verus!

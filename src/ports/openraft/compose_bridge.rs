//! [O5] The bridge from the openraft port's coupling invariant to the composition theorem of the RaftOR spec
//! (`protocol::RaftOR::ghost_log_compose`, the raft-rs A4 theorem on the copy). Declared from `ports/mod.rs`, next to
//! raft-rs's bridge, so the port's own module tree does not pull the distributed model in.
//!
//! An Engine that holds `inv` at a handler boundary certifies its ghost log (`lemma_node_cert`): the constants are
//! the cluster's (the static universe as the index space, the initial configuration a non-empty subset of it ([O8-4];
//! every node, before membership changes), this node's rank as its index), and the
//! log is closed, well formed, routed and refines step by step. N such Engines over one universe, interleaved by any
//! schedule under which every received message had been sent, form a behavior of the distributed model, which keeps
//! the cluster's safety invariant (`theorem_openraft_safety`).

use vstd::prelude::*;
use crate::ports::openraft::coupling::rank::rank;
use crate::ports::openraft::engine::Engine;
use crate::protocol::RaftOR::ghost_log::{Entry, boundaries, replay};
use crate::protocol::RaftOR::ghost_log_compose::{cluster_c, node_cert, certs_ok, sched_ok, causal, ds_at, ds_step, ds_props,
    lemma_ds_at_props, count, seg_lo, seg_hi, seg_pre, seg_post, nsegs, theorem_compose_safety, lemma_count_scheduled,
    lemma_ready_reads_monotone};
use crate::protocol::RaftOR::refinement_proof::invariants::RaftSafetyInvariant;
use crate::protocol::RaftOR::refinement_proof::state_machine::{RaftDistributedState, LReadyRead, ready_of, ready_read_of};
use crate::protocol::RaftOR::refinement_proof::read_invariants::{ReadyReadsOk, ReadRespsOk, ReadsWellFormed, pending_read_ok, ReadInvariants};
use crate::protocol::RaftOR::refinement_proof::log_invariants::LogInvariants;
use crate::protocol::RaftOR::read_index::{read_ctxs, read_pos, lemma_read_ctxs_contains};
use crate::ports::openraft::coupling::read::local_read_seg;

verus! {

impl Engine {
    /// [O5, O10-13] At any handler boundary the Engine's *certified* log (the closed tickets, `gcert`) is a
    /// certificate for the composition theorem: the cluster size is the universe's, the initial configuration the
    /// node's constants' ([O8-4]; `initialize`'s membership, K2), and this node's server index its rank. The
    /// sequential view (`glog`) is one too, but the composition reads the certified logs: their sends are exactly
    /// the messages the node sent.
    pub(crate) proof fn lemma_node_cert(&self)
        requires self.inv(),
        ensures
            self.state.gc() == cluster_c(self.state.universe().len() as int, self.state.gc().init_config, rank(self.state.universe(), self.config.id)),
            node_cert(self.state.gcert(), self.state.universe().len() as int, self.state.gc().init_config, rank(self.state.universe(), self.config.id)),
            node_cert(self.state.glog(), self.state.universe().len() as int, self.state.gc().init_config, rank(self.state.universe(), self.config.id)),
    {
        crate::protocol::ghost_log_tickets_bridge::lemma_cert_log_ok::<crate::protocol::RaftOR::ghost_log::RaftOrP>(
            crate::protocol::RaftOR::ghost_log::init_state(), self.state.gs.tl@@.hist, self.state.gs.tl@@.book, self.state.gc());
    }

    /// The entry theorem at a handler boundary, for one node (`ghost_log_core::theorem_log_refines`, through
    /// `RaftOR::ghost_log::theorem_log_refines`): the certified log, and the sequential view (every open ticket as if
    /// closed, with all its sends), each read at its boundaries, is a behavior of the node's RaftOR specification
    /// (`LInit`, then one `LNextAtomic` per segment). The composition theorem states more (the cluster's interleavings);
    /// this is the single-node reading of the same certificates (`lemma_node_cert`).
    pub(crate) proof fn theorem_node_refines(&self)
        requires self.inv(),
        ensures
            crate::protocol::RaftOR::ghost_log::is_behavior(crate::protocol::RaftOR::ghost_log::trace_of(self.state.gcert()), self.state.gc()),
            crate::protocol::RaftOR::ghost_log::is_behavior(crate::protocol::RaftOR::ghost_log::trace_of(self.state.glog()), self.state.gc()),
    {
        self.lemma_node_cert();
        crate::protocol::RaftOR::ghost_log::theorem_log_refines(self.state.gcert(), self.state.gc());
        crate::protocol::RaftOR::ghost_log::theorem_log_refines(self.state.glog(), self.state.gc());
    }
}

/// [O5] A cluster of Engines: node `i` is the universe's `i`-th node by rank, each holds the invariant, and all share
/// the initial configuration `cfg0` ([O8-4]; K1: the same universe and initial membership at every node).
pub(crate) open spec fn cluster_ok(es: Seq<Engine>, u: Set<u64>, cfg0: Set<int>) -> bool {
    &&& es.len() == u.len()
    &&& forall|i: int| #![trigger es[i]] 0 <= i < es.len() ==>
            es[i].inv() && es[i].state.universe() == u && rank(u, es[i].config.id) == i && es[i].state.gc().init_config == cfg0
}

/// [O5, O10-13] The cluster's certified logs (the closed tickets of every node).
pub(crate) open spec fn glogs(es: Seq<Engine>) -> Seq<Seq<Entry>> {
    es.map_values(|e: Engine| e.state.gcert())
}

/// [O5] Cluster safety for the openraft port: the distributed safety invariant holds after every step of every causal
/// schedule of the Engines' ghost logs.
pub(crate) proof fn theorem_openraft_safety(es: Seq<Engine>, u: Set<u64>, cfg0: Set<int>, sched: Seq<int>, k: int)
    requires
        cluster_ok(es, u, cfg0),
        u.len() > 0,
        sched_ok(glogs(es), u.len() as int, cfg0, sched),
        causal(glogs(es), u.len() as int, cfg0, sched),
        0 <= k <= sched.len(),
    ensures
        RaftSafetyInvariant(ds_at(glogs(es), u.len() as int, cfg0, sched, k)),
{
    let n = u.len() as int;
    let logs = glogs(es);
    assert forall|i: int| 0 <= i < n implies node_cert(#[trigger] logs[i], n, cfg0, i) by {
        es[i].lemma_node_cert();
    }
    assert(es[0].universe_ok());
    vstd::set_lib::lemma_int_range(0, n);
    assert(certs_ok(logs, n, cfg0));   // [O8-4] `cfg0_ok`: a non-empty subset of the index space (`universe_ok`)
    theorem_compose_safety(logs, n, cfg0, sched, k);
}

// ---------------------------------------------------------------
// [O5] The read outputs (raft-rs A13 F2's local half: openraft's reads are the leader's own)
// ---------------------------------------------------------------

/// The read invariants, out of the safety invariant (one unfolding, kept apart).
proof fn lemma_safety_reads(ds: RaftDistributedState)
    requires RaftSafetyInvariant(ds),
    ensures ReadsWellFormed(ds), ReadRespsOk(ds), ReadyReadsOk(ds),
{
    assert(LogInvariants(ds));
    assert(ReadInvariants(ds));
}

/// The read invariants at step `k`.
proof fn lemma_reads_at(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int)
    requires certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched), 0 <= k <= sched.len(),
    ensures
        ReadsWellFormed(ds_at(logs, n, cfg0, sched, k)), ReadRespsOk(ds_at(logs, n, cfg0, sched, k)),
        ReadyReadsOk(ds_at(logs, n, cfg0, sched, k)),
{
    theorem_compose_safety(logs, n, cfg0, sched, k);
    lemma_safety_reads(ds_at(logs, n, cfg0, sched, k));
}

/// The step at `k1` runs segment `k0` of node `i`, from the state `ds_props` gives.
proof fn lemma_step_runs_segment(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k1: int, i: int, k0: int)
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
    assert(0 <= sched[k1] < n && count(sched, sched[k1], k1) < nsegs(logs[sched[k1]]));
    crate::protocol::RaftOR::ghost_log_compose::lemma_count_nonneg(sched, i, k1);
    lemma_ds_at_props(logs, n, cfg0, sched, k1);
    assert(ds_props(logs, n, cfg0, sched, k1, ds));
    crate::protocol::RaftOR::ghost_log_compose::lemma_ds_props_node(logs, n, cfg0, sched, k1, ds, i); // [A14 T6] the fold invariant is the library's
    assert(ds.server_states[i] == replay(logs[i].take(seg_lo(logs[i], count(sched, i, k1)))));
    assert(ds_at(logs, n, cfg0, sched, k1 + 1) == ds_step(ds, logs, n, cfg0, i, k0));
    crate::protocol::RaftOR::ghost_log_compose::lemma_ds_step_ready_reads(ds, logs, n, cfg0, i, k0);
}

/// A segment that answered a read the leader held records it in `ready_of`, with the read's index.
proof fn lemma_local_read_recorded(ds: RaftDistributedState, i: int, log: Seq<Entry>, k0: int, ctx: int, index: int)
    requires
        ReadsWellFormed(ds), 0 <= i < ds.num_servers,
        0 <= k0 < nsegs(log),
        ds.server_states[i] == seg_pre(log, k0),
        local_read_seg(log, k0, ctx, index),
    ensures
        exists|e: LReadyRead| #[trigger] ready_of(ds, i, seg_pre(log, k0), seg_post(log, k0)).contains(e)
            && e.ctx == ctx && e.index == index,
{
    let s = seg_pre(log, k0);
    let s_ = seg_post(log, k0);
    let b = boundaries(log);
    assert(seg_lo(log, k0) == b[k0] && seg_hi(log, k0) == b[k0 + 1]);
    assert(s.role is Leader);
    let j = choose|j: int| 0 <= j < s.pending_reads.len() && (#[trigger] s.pending_reads[j]).ctx == ctx
        && s.pending_reads[j].read_index == index && !s.pending_reads[j].has_origin;
    assert(ds.server_states[i].pending_reads[j] == s.pending_reads[j]);
    assert(pending_read_ok(ds, i, s, j));
    assert(!s.served_ctxs.contains(ctx));
    assert(s_.served_ctxs.contains(ctx));
    lemma_read_ctxs_contains(s.pending_reads, ctx);
    assert(read_ctxs(s.pending_reads).contains(ctx));
    let jp = read_pos(s.pending_reads, ctx);
    assert(0 <= jp < s.pending_reads.len() && s.pending_reads[jp].ctx == ctx);
    assert(jp == j);
    let e = ready_read_of(ds, i, s, ctx);
    assert(e.ctx == ctx && e.index == index);
    let ctxs = s_.served_ctxs.filter(|c: int| !s.served_ctxs.contains(c));
    assert(ctxs.contains(ctx));
    assert(ready_of(ds, i, s, s_).contains(e));
}

/// [O5] Every read the openraft leader answers names a read the cluster completed: with the answering segment (`k0`
/// of node `i`) run by step `k` of the schedule, the distributed state at `k` records a ready read with this context
/// and index, and nothing beyond that index was committed anywhere when the read was requested (`ReadyReadsOk`).
#[verifier::rlimit(20)]
pub proof fn theorem_openraft_read_output(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int, i: int, k0: int, ctx: int, index: int)
    requires
        certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched),
        0 <= k <= sched.len(), 0 <= i < n,
        local_read_seg(logs[i], k0, ctx, index),
        k0 < count(sched, i, k),
    ensures
        exists|e: LReadyRead| #[trigger] ds_at(logs, n, cfg0, sched, k).ready_reads.contains(e)
            && e.ctx == ctx && e.index == index && e.snap <= e.index,
{
    let log = logs[i];
    lemma_count_scheduled(sched, i, k, k0);
    let k1 = choose|k1: int| 0 <= k1 < k && #[trigger] sched[k1] == i && count(sched, i, k1) == k0;
    let ds = ds_at(logs, n, cfg0, sched, k1);
    let ds2 = ds_at(logs, n, cfg0, sched, k1 + 1);
    lemma_step_runs_segment(logs, n, cfg0, sched, k1, i, k0);
    lemma_reads_at(logs, n, cfg0, sched, k1);
    lemma_local_read_recorded(ds, i, log, k0, ctx, index);
    let e = choose|e: LReadyRead| #[trigger] ready_of(ds, i, seg_pre(log, k0), seg_post(log, k0)).contains(e)
        && e.ctx == ctx && e.index == index;
    assert(ds2.ready_reads.contains(e));
    lemma_ready_reads_monotone(logs, n, cfg0, sched, k1 + 1, k);
    assert(ds_at(logs, n, cfg0, sched, k).ready_reads.contains(e));
    lemma_reads_at(logs, n, cfg0, sched, k);
    assert(e.snap <= e.index);
}

/// [A18-5] The read-output theorem for every run: in a run that meets the per-packet contracts
/// (`ghost_log_run::run_ok`), a read the openraft leader answers names a read the cluster completed; the
/// schedule is the run theorem's, and the read is in the model's ready reads at its end.
pub proof fn theorem_run_openraft_read_output(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, stamp: Seq<Seq<int>>, i: int, k0: int, ctx: int, index: int) -> (sched: Seq<int>)
    requires
        certs_ok(logs, n, cfg0),
        crate::protocol::ghost_log_run::run_ok::<crate::protocol::RaftOR::ghost_log::RaftOrP>(
            crate::protocol::RaftOR::ghost_log_compose::raft_cfg(n, cfg0), logs, stamp),
        0 <= i < n,
        0 <= k0 < crate::protocol::RaftOR::ghost_log_compose::nsegs(logs[i]),
        local_read_seg(logs[i], k0, ctx, index),
    ensures
        sched_ok(logs, n, cfg0, sched),
        causal(logs, n, cfg0, sched),
        exists|e: LReadyRead| #[trigger] ds_at(logs, n, cfg0, sched, sched.len() as int).ready_reads.contains(e)
            && e.ctx == ctx && e.index == index && e.snap <= e.index,
{
    let sched = crate::protocol::RaftOR::ghost_log_compose::theorem_run_safety(logs, n, cfg0, stamp);
    assert(count(sched, i, sched.len() as int) == crate::protocol::RaftOR::ghost_log_compose::nsegs(logs[i]));
    theorem_openraft_read_output(logs, n, cfg0, sched, sched.len() as int, i, k0, ctx, index);
    sched
}

} // verus!

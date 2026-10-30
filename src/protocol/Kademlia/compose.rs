//! [K4] Composition (docs/ghost-log/libp2p/roadmap.md K4): N certified ghost logs, interleaved by a schedule under
//! which every consumed packet had been sent (and, with `Config::delta`, is consumed in time), form a behavior of
//! the distributed model (`dist.rs`). The distributed theorems of the spec
//! (`lifetime.rs`, `binding.rs`, `lookup.rs`, `global.rs`) then hold of the nodes the logs certify: for the port,
//! of N `Behaviour`s whose `inv` holds at every entry point boundary (`inv` contains `log_inv` and `fully_closed`).
//!
//! [A14 T6] The segments, the schedule, the fold of segments into distributed states and its invariant are the
//! library's (`protocol::ghost_log_compose`), over the node logs, which are the core's records
//! (`ghost_log.rs`); this module is Kademlia's instance (`impl ComposeProtocol for KadNodeP`): the model's state,
//! one segment as one node step at the node's own clock reading, the environment premise (the consumed packet in the
//! network, in time), and the lemma that a certified segment is such a step. The behavior the spec's distributed
//! theorems consume (`behavior_of`, `steps_of`: one model step per schedule entry) is built on the library's fold
//! and segment facts. The names the port uses are kept.
//!
//! [A18-4] The model has no global clock, so the schedule needs no relation between the nodes' clocks; the run
//! theorem (`theorem_run`, the library's) builds it from a run whose packets meet the per-packet contracts.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::dist::*;
use super::ghost_log::*;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_run as gr;
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::ghost_log_core::replay_from;
pub use crate::protocol::ghost_log_compose::count;

verus! {

// ---------------------------------------------------------------------------------------------------
// Segments: the library's views
// ---------------------------------------------------------------------------------------------------

pub open spec fn nsegs(log: Seq<Entry>) -> int { gc::nsegs::<KadNodeP>(log) }

pub open spec fn seg_lo(log: Seq<Entry>, k: int) -> int { gc::seg_lo::<KadNodeP>(log, k) }

pub open spec fn seg_hi(log: Seq<Entry>, k: int) -> int { gc::seg_hi::<KadNodeP>(log, k) }

/// The label of segment `k`: the step it closes as, with the clock reading and the packet consumed of its `Open`.
pub open spec fn seg_label(log: Seq<Entry>, k: int) -> KadLabel { gc::seg_label::<KadNodeP>(log, k) }

/// The clock reading of segment `k`.
pub open spec fn seg_now(log: Seq<Entry>, k: int) -> nat { seg_label(log, k).now }

/// The packet segment `k` consumes, if any.
pub open spec fn seg_recv(log: Seq<Entry>, k: int) -> Option<Packet> { seg_label(log, k).recv }

/// The spec step segment `k` closes as.
pub open spec fn seg_step(log: Seq<Entry>, k: int) -> Step { seg_label(log, k).step }

/// The packets segment `k` sends.
pub open spec fn seg_sent(log: Seq<Entry>, k: int) -> Set<Packet> { gc::seg_sent::<KadNodeP>(log, k).to_set() }

/// The node's state before and after segment `k`.
pub open spec fn seg_pre(id: PeerId, log: Seq<Entry>, k: int) -> Node { gc::seg_pre_from::<KadNodeP>(init_node(id), log, k) }

pub open spec fn seg_post(id: PeerId, log: Seq<Entry>, k: int) -> Node { gc::seg_post_from::<KadNodeP>(init_node(id), log, k) }

/// Segment `k` of a certified log is the spec step its label names (the library's segment facts, in the model's terms).
pub proof fn lemma_seg(c: Config, id: PeerId, log: Seq<Entry>, k: int)
    requires log_inv(c, id, log), fully_closed(log), 0 <= k < nsegs(log),
    ensures
        node_step(c, seg_now(log, k), seg_pre(id, log, k), seg_post(id, log, k), seg_recv(log, k), seg_sent(log, k),
            seg_step(log, k)),
{
    gc::lemma_seg_facts::<KadNodeP>(init_node(id), log, c, k);
}

// ---------------------------------------------------------------------------------------------------
// Kademlia as an instance of the library's composition
// ---------------------------------------------------------------------------------------------------

impl ComposeProtocol for KadNodeP {
    type Cfg = Config;
    type DState = DState;

    open spec fn n(c: Config) -> int { c.n as int }
    open spec fn cfg_ok(c: Config) -> bool { true }
    open spec fn consts(c: Config, i: int) -> Config { c }
    open spec fn init_of(c: Config, i: int) -> Node { init_node(i as nat) }
    open spec fn node_of(ds: DState, i: int) -> Node { ds.nodes[i] }
    open spec fn dinit(c: Config) -> DState { ds_init(c) }
    /// Node `i` runs segment `k`: the node moves to its state after the segment, the network gains its packets.
    open spec fn dstep(c: Config, ds: DState, i: int, log: Seq<Entry>, k: int) -> DState {
        DState {
            nodes: ds.nodes.update(i, gc::seg_post_from::<KadNodeP>(init_node(i as nat), log, k)),
            net: ds.net + gc::seg_sent::<KadNodeP>(log, k).to_set(),
        }
    }
    /// One node's step.
    open spec fn dnext(c: Config, ds: DState, ds_: DState) -> bool {
        exists|p: nat, now: nat, step: Step, recv: Option<Packet>, sent: Set<Packet>|
            #[trigger] next(c, ds, ds_, DStep::Node { p, now, step, recv, sent })
    }
    open spec fn dinv(c: Config, ds: DState) -> bool { ds.nodes.len() == c.n }
    /// What the environment guarantees before the segment runs: the packet it consumes, if any, is in the network,
    /// in time.
    open spec fn admits(c: Config, ds: DState, i: int, log: Seq<Entry>, k: int) -> bool {
        let label = gc::seg_label::<KadNodeP>(log, k);
        match label.recv { Some(pkt) => ds.net.contains(pkt) && timely(c, label.now, pkt), None => true }
    }

    proof fn lemma_init(c: Config) {
        let ds = ds_init(c);
        assert forall|i: int| 0 <= i < c.n implies #[trigger] ds.nodes[i] == init_node(i as nat) by {}
    }

    proof fn lemma_step(c: Config, ds: DState, i: int, log: Seq<Entry>, k: int) {
        gc::lemma_seg_facts::<KadNodeP>(init_node(i as nat), log, c, k);
        let label = gc::seg_label::<KadNodeP>(log, k);
        let pre = gc::seg_pre_from::<KadNodeP>(init_node(i as nat), log, k);
        let post = gc::seg_post_from::<KadNodeP>(init_node(i as nat), log, k);
        let sent = gc::seg_sent::<KadNodeP>(log, k).to_set();
        let ds_ = Self::dstep(c, ds, i, log, k);
        assert(node_step(c, label.now, pre, post, label.recv, sent, label.step));
        assert(next(c, ds, ds_, DStep::Node { p: i as nat, now: label.now, step: label.step, recv: label.recv, sent }));
        assert forall|j: int| 0 <= j < c.n && j != i implies #[trigger] ds_.nodes[j] == ds.nodes[j] by {}
    }
}

// ---------------------------------------------------------------------------------------------------
// The schedule and the fold: the port's names
// ---------------------------------------------------------------------------------------------------

/// What a verified node certifies: its log satisfies `log_inv` with its index as its identity, and it is fully
/// closed (every entry point closes its segments). N such logs, one per node of the model.
pub open spec fn certs_ok(c: Config, logs: Seq<Seq<Entry>>) -> bool {
    &&& logs.len() == c.n
    &&& forall|i: int| 0 <= i < c.n ==> log_inv(c, i as nat, #[trigger] logs[i]) && fully_closed(logs[i])
}

/// The clock reading of the `k`-th scheduled segment.
pub open spec fn now_at(logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> nat {
    seg_now(logs[sched[k]], count(sched, sched[k], k))
}

/// Every entry names a node with a segment left to run.
pub open spec fn sched_ok(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==> 0 <= #[trigger] sched[k] < c.n
        && count(sched, sched[k], k) < nsegs(logs[sched[k]])
}

pub open spec fn ds_init(c: Config) -> DState {
    DState { nodes: Seq::new(c.n, |i: int| init_node(i as nat)), net: Set::empty() }
}

/// The distributed state after the first `k` schedule entries (the library's fold).
pub open spec fn ds_at(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> DState {
    gc::ds_at::<KadNodeP>(c, logs, sched, k)
}

/// The environment: a segment that consumes a packet runs after the packet was sent, in time.
pub open spec fn causal(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==> match #[trigger] seg_recv(logs[sched[k]], count(sched, sched[k], k)) {
        Some(pkt) => ds_at(c, logs, sched, k).net.contains(pkt) && timely(c, now_at(logs, sched, k), pkt),
        None => true,
    }
}

/// Each schedule entry is one step of the model: the node runs its segment at its own reading.
pub open spec fn behavior_of(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<DState> {
    Seq::new((sched.len() + 1) as nat, |m: int| ds_at(c, logs, sched, m))
}

pub open spec fn steps_of(logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<DStep> {
    Seq::new(sched.len(), |k: int| {
        let i = sched[k];
        let j = count(sched, i, k);
        DStep::Node { p: i as nat, now: seg_now(logs[i], j), step: seg_step(logs[i], j), recv: seg_recv(logs[i], j),
            sent: seg_sent(logs[i], j) }
    })
}

pub proof fn lemma_count_bounds(sched: Seq<int>, i: int, k: int)
    requires 0 <= k <= sched.len(),
    ensures 0 <= count(sched, i, k) <= k,
    decreases k,
{
    if k > 0 { lemma_count_bounds(sched, i, k - 1); }
}

// ---------------------------------------------------------------------------------------------------
// The bridges to the library's premises
// ---------------------------------------------------------------------------------------------------

/// The port's certificates are the library's.
pub proof fn lemma_certs_ok(c: Config, logs: Seq<Seq<Entry>>)
    requires certs_ok(c, logs),
    ensures gc::certs_ok::<KadNodeP>(c, logs),
{
    assert forall|i: int| 0 <= i < c.n implies
        gc::node_cert_from::<KadNodeP>(init_node(i as nat), #[trigger] logs[i], c) by {
        assert(log_inv(c, i as nat, logs[i]) && fully_closed(logs[i]));
    }
}

pub proof fn lemma_sched_ok(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires logs.len() == c.n, sched_ok(c, logs, sched),
    ensures gc::sched_ok::<KadNodeP>(c, logs, sched),
{
    assert forall|k: int| 0 <= k < sched.len() implies
        0 <= #[trigger] sched[k] < c.n as int && count(sched, sched[k], k) < gc::nsegs::<KadNodeP>(logs[sched[k]]) by {
        assert(0 <= sched[k] < c.n && count(sched, sched[k], k) < nsegs(logs[sched[k]]));
    }
}

/// The port's schedule and causality premises are the library's `causal` (one premise per segment, over the fold).
pub proof fn lemma_causal(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires logs.len() == c.n, sched_ok(c, logs, sched), causal(c, logs, sched),
    ensures gc::causal::<KadNodeP>(c, logs, sched),
{
    assert forall|k: int| 0 <= k < sched.len() implies
        KadNodeP::admits(c, gc::ds_at::<KadNodeP>(c, logs, sched, k), #[trigger] sched[k], logs[sched[k]], count(sched, sched[k], k)) by {
        let i = sched[k];
        let j = count(sched, i, k);
        assert(0 <= sched[k] < c.n && count(sched, sched[k], k) < nsegs(logs[sched[k]]));
        let ds = ds_at(c, logs, sched, k);
        match seg_recv(logs[i], j) {
            Some(pkt) => { assert(ds.net.contains(pkt) && timely(c, now_at(logs, sched, k), pkt)); },
            None => {},
        }
    }
}

/// What the fold keeps: every node is its log replayed to the start of the segment it runs next.
pub open spec fn ds_props(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> bool {
    let d = ds_at(c, logs, sched, k);
    &&& d.nodes.len() == c.n
    &&& forall|i: int| 0 <= i < c.n ==> #[trigger] d.nodes[i] == seg_pre(i as nat, logs[i], count(sched, i, k))
}

pub proof fn lemma_ds_props(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires certs_ok(c, logs), sched_ok(c, logs, sched), causal(c, logs, sched), 0 <= k <= sched.len(),
    ensures ds_props(c, logs, sched, k),
{
    lemma_certs_ok(c, logs);
    lemma_sched_ok(c, logs, sched);
    lemma_causal(c, logs, sched);
    gc::lemma_ds_at_props::<KadNodeP>(c, logs, sched, k);
    let d = ds_at(c, logs, sched, k);
    assert forall|i: int| 0 <= i < c.n implies #[trigger] d.nodes[i] == seg_pre(i as nat, logs[i], count(sched, i, k)) by {
        assert(KadNodeP::node_of(d, i) == d.nodes[i]);
    }
}

// ---------------------------------------------------------------------------------------------------
// The behavior: one model step per schedule entry
// ---------------------------------------------------------------------------------------------------

/// The node step of schedule entry `k`.
#[verifier::spinoff_prover]
proof fn lemma_node_next(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires certs_ok(c, logs), sched_ok(c, logs, sched), causal(c, logs, sched), 0 <= k < sched.len(),
    ensures next(c, behavior_of(c, logs, sched)[k], behavior_of(c, logs, sched)[k + 1], steps_of(logs, sched)[k]),
{
    let b = behavior_of(c, logs, sched);
    let st = steps_of(logs, sched);
    lemma_ds_props(c, logs, sched, k);
    lemma_ds_props(c, logs, sched, k + 1);
    let d = ds_at(c, logs, sched, k);
    let i = sched[k];
    let j = count(sched, i, k);
    lemma_count_bounds(sched, i, k);
    assert(b[k] == d);
    assert(b[k + 1] == ds_at(c, logs, sched, k + 1));
    assert(st[k] == (DStep::Node { p: i as nat, now: seg_now(logs[i], j), step: seg_step(logs[i], j),
        recv: seg_recv(logs[i], j), sent: seg_sent(logs[i], j) }));
    assert(0 <= sched[k] < c.n && count(sched, sched[k], k) < nsegs(logs[sched[k]]));
    assert(log_inv(c, i as nat, logs[i]) && fully_closed(logs[i]));
    lemma_seg(c, i as nat, logs[i], j);
    assert(d.nodes[i] == seg_pre(i as nat, logs[i], j));
    // the fold's next state is the library's step on this segment
    assert(ds_at(c, logs, sched, k + 1) == KadNodeP::dstep(c, d, i, logs[i], j));
    assert(ds_at(c, logs, sched, k + 1).nodes == d.nodes.update(i, seg_post(i as nat, logs[i], j)));
    assert(ds_at(c, logs, sched, k + 1).net == d.net + seg_sent(logs[i], j));
}

/// THE COMPOSITION THEOREM: N certified ghost logs, interleaved by a schedule under which every consumed packet had
/// been sent, in time, form a behavior of the distributed Kademlia model.
#[verifier::spinoff_prover]
pub proof fn theorem_compose(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires certs_ok(c, logs), sched_ok(c, logs, sched), causal(c, logs, sched),
    ensures is_behavior(c, behavior_of(c, logs, sched), steps_of(logs, sched)),
{
    let b = behavior_of(c, logs, sched);
    let st = steps_of(logs, sched);
    lemma_ds_props(c, logs, sched, 0);
    assert(b[0] == ds_init(c));
    assert(init(c, b[0])) by {
        assert forall|i: int| 0 <= i < c.n implies #[trigger] b[0].nodes[i] == init_node(i as nat) by {}
    }
    assert forall|m: int| 0 <= m < st.len() implies #[trigger] next(c, b[m], b[m + 1], st[m]) by {
        lemma_node_next(c, logs, sched, m);
    }
}

/// The library's theorem, at Kademlia: one `dnext` per schedule entry.
pub proof fn theorem_compose_coarse(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires certs_ok(c, logs), sched_ok(c, logs, sched), causal(c, logs, sched),
    ensures
        forall|k: int| 0 <= k < sched.len() ==>
            KadNodeP::dnext(c, #[trigger] ds_at(c, logs, sched, k), ds_at(c, logs, sched, k + 1)),
{
    lemma_certs_ok(c, logs);
    lemma_sched_ok(c, logs, sched);
    lemma_causal(c, logs, sched);
    gc::theorem_compose::<KadNodeP>(c, logs, sched);
    let gb = gc::behavior_of::<KadNodeP>(c, logs, sched);
    assert forall|k: int| 0 <= k < sched.len() implies
        KadNodeP::dnext(c, #[trigger] ds_at(c, logs, sched, k), ds_at(c, logs, sched, k + 1)) by {
        assert(gb[k] == ds_at(c, logs, sched, k));
        assert(gb[k + 1] == ds_at(c, logs, sched, k + 1));
    }
}

// ---------------------------------------------------------------------------------------------------
// The distributed theorems, of the composed nodes
// ---------------------------------------------------------------------------------------------------

/// Response binding, of the composed nodes: every record a node reports for a query has the query's key and arrived
/// in the network as the reply of the peer the query asked, on the stream of that request.
#[verifier::spinoff_prover]
pub proof fn theorem_compose_response_binding(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int, n: int, j: int)
    requires certs_ok(c, logs), sched_ok(c, logs, sched), causal(c, logs, sched), 0 <= k <= sched.len(),
        0 <= n < c.n, 0 <= j < ds_at(c, logs, sched, k).nodes[n].outputs.len(),
        ds_at(c, logs, sched, k).nodes[n].outputs[j] is Found,
    ensures ({
        let s = ds_at(c, logs, sched, k).nodes[n];
        match s.outputs[j] {
            Output::Found { query, from, seq, record } => {
                &&& s.queries.contains_key(query) && s.queries[query].kind == (QueryKind::Get { key: record.key })
                &&& s.issued.contains_key(seq) && s.issued[seq].query == query && s.issued[seq].peer == from
                &&& exists|w: WireRecord, cl: Seq<PeerId>, t: nat| #[trigger] ds_at(c, logs, sched, k).net.contains(Packet {
                        src: from, dst: n as nat, rpc: RpcId { requester: n as nat, seq },
                        body: Body::GetValueResp { record: Some(w), closer: cl }, sent_at: t })
                        && w.key == record.key && w.value == record.value
            },
            _ => false,
        }
    }),
{
    theorem_compose(c, logs, sched);
    let b = behavior_of(c, logs, sched);
    assert(b[k] == ds_at(c, logs, sched, k));
    lemma_ds_props(c, logs, sched, k);
    super::binding::theorem_response_binding(c, b, steps_of(logs, sched), k, n, j);
}

/// Finite lifetimes stay finite, of the composed nodes: no store holds an originated record without a deadline, and
/// no record in flight that was originated travels without a lifetime.
#[verifier::spinoff_prover]
pub proof fn theorem_compose_finite(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires certs_ok(c, logs), sched_ok(c, logs, sched), causal(c, logs, sched), 0 <= k <= sched.len(),
    ensures
        forall|n: int, key: Key| 0 <= n < ds_at(c, logs, sched, k).nodes.len()
            && #[trigger] ds_at(c, logs, sched, k).nodes[n].store.contains_key(key)
            && ds_at(c, logs, sched, k).nodes[n].store[key].origin.is_some()
            ==> ds_at(c, logs, sched, k).nodes[n].store[key].expires.is_some(),
{
    theorem_compose(c, logs, sched);
    let b = behavior_of(c, logs, sched);
    assert(b[k] == ds_at(c, logs, sched, k));
    super::lifetime::theorem_finite_stays_finite(c, b, steps_of(logs, sched), k);
}

// ---------------------------------------------------------------------------------------------------
// [A18-4] The run theorem's instance
// ---------------------------------------------------------------------------------------------------

/// Every packet the node consumed was consumed in time (C4: the receiver's reading at the receipt is at most the
/// sender's reading at the sending plus `delta`; nothing when `delta` is absent).
pub open spec fn timely_log(c: Config, log: Seq<Entry>) -> bool {
    forall|k: int| 0 <= k < nsegs(log) ==> match #[trigger] seg_recv(log, k) {
        Some(pkt) => timely(c, seg_now(log, k), pkt),
        None => true,
    }
}

impl RunProtocol for KadNodeP {
    type Pkt = Packet;

    open spec fn consumed(c: Config, i: int, log: Seq<Entry>, k: int) -> Option<Packet> {
        gc::seg_label::<KadNodeP>(log, k).recv
    }
    open spec fn emits(c: Config, j: int, log: Seq<Entry>, k: int, p: Packet) -> bool {
        gc::seg_sent::<KadNodeP>(log, k).to_set().contains(p)
    }
    open spec fn in_net(c: Config, ds: DState, p: Packet) -> bool { ds.net.contains(p) }
    open spec fn node_scope(c: Config, i: int, log: Seq<Entry>) -> bool { timely_log(c, log) }

    proof fn lemma_emits_in_net(c: Config, ds: DState, j: int, log: Seq<Entry>, k: int, p: Packet) {
    }

    proof fn lemma_in_net_kept(c: Config, ds: DState, j: int, log: Seq<Entry>, k: int, p: Packet) {
    }

    proof fn lemma_admits(c: Config, ds: DState, i: int, log: Seq<Entry>, k: int) {
        assert(match seg_recv(log, k) { Some(pkt) => timely(c, seg_now(log, k), pkt), None => true });
    }
}

/// [A18-4] THE RUN THEOREM AT KADEMLIA: N certified logs of a run in which every node runs one segment at a time,
/// every packet a segment consumed was emitted to its node by a segment that began earlier, and every packet was
/// consumed in time (`ghost_log_run::run_ok` with `timely_log` as the scope) have a schedule that runs every closed
/// segment once and forms a behavior of the distributed model; the spec's distributed theorems hold of it.
pub proof fn theorem_run(c: Config, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires certs_ok(c, logs), gr::run_ok::<KadNodeP>(c, logs, stamp),
    ensures
        sched_ok(c, logs, sched),
        causal(c, logs, sched),
        forall|i: int| 0 <= i < c.n ==> #[trigger] count(sched, i, sched.len() as int) == nsegs(logs[i]),
        is_behavior(c, behavior_of(c, logs, sched), steps_of(logs, sched)),
{
    lemma_certs_ok(c, logs);
    let sched = gr::theorem_run::<KadNodeP>(c, logs, stamp);
    assert forall|k: int| 0 <= k < sched.len() implies
        0 <= #[trigger] sched[k] < c.n && count(sched, sched[k], k) < nsegs(logs[sched[k]]) by {
        assert(0 <= sched[k] < c.n as int && count(sched, sched[k], k) < gc::nsegs::<KadNodeP>(logs[sched[k]]));
    }
    assert(sched_ok(c, logs, sched));
    assert forall|k: int| 0 <= k < sched.len() implies match #[trigger] seg_recv(logs[sched[k]], count(sched, sched[k], k)) {
        Some(pkt) => ds_at(c, logs, sched, k).net.contains(pkt) && timely(c, now_at(logs, sched, k), pkt),
        None => true,
    } by {
        assert(KadNodeP::admits(c, gc::ds_at::<KadNodeP>(c, logs, sched, k), sched[k], logs[sched[k]], count(sched, sched[k], k)));
    }
    assert(causal(c, logs, sched));
    theorem_compose(c, logs, sched);
    sched
}

} // verus!

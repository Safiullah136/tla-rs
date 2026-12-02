//! [DS] The distributed specification of the TiKV case, in one place (docs/ghost-log/tikv/dist-spec.md).
//!
//! The case has three layers, as every case of the method has:
//!
//! ```text
//!   the code (src/ports/tikv)
//!       |  the node's ghost log: every closed segment is one node action
//!       v
//!   THE DISTRIBUTED SPEC (this file): n stores and one environment node, each with its own state and its own actions
//!       |  theorem_dist_refines
//!       v
//!   the global transaction model (model.rs), whose safety is proved in safety.rs
//! ```
//!
//! Nothing here is new mathematics: the definitions name what `ghost_log.rs` and `compose.rs` already hold
//! (`Proj`, `local_cert`, `ev_ok`, `global`), and the theorems are their composition lemma read as a refinement between
//! two state machines. What the file adds is the middle layer as a specification one can read on its own:
//!
//! * **nodes**: stores `0..cfg.n`, and the environment node `cfg.n` (the TSO, PD and the clients);
//! * **a node's state**: `NodeState` (`Proj`): a store holds the records of the keys it hosts and the status of the
//!   transactions whose primary it hosts; the environment node holds the clock, the snapshots, the commit tickets;
//! * **a node's action**: `node_action`: a guard over the node's own state and the request's evidence, and an effect on
//!   the node's own state. Which node runs which action: `runs`;
//! * **the system's step**: `dist_step`: one node takes one action, the others do not move, and the evidence the action
//!   took as given is true of the system (`ev_ok`).
//!
//! **Evidence stands where messages stand in a message-passing specification.** A store's action is the handling of a
//! request; what the request tells the store about the rest of the system (the transaction was begun, the TSO issued
//! this commit timestamp, the primary committed) is its evidence (`Ev`). A message-passing specification would say
//! "the request was sent, and what a sent request says is true"; this one says the second half directly, as a premise
//! of the step (`ev_ok`). That is the one place where `dist_step` reads more than the acting node's state, and it is
//! what a run must discharge: `run.rs` does it for the classic commit path (every fact a request carries was made by an
//! earlier step); elsewhere it is the drivers' premise (dist-spec.md §5).
use vstd::prelude::*;
use super::model::*;
use super::safety::theorem_safety;
use super::ghost_log::*;
use super::compose::*;
use crate::protocol::ghost_log_core::LogProtocol;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;

verus! {

// ---------------------------------------------------------------------------------------------------
// One node
// ---------------------------------------------------------------------------------------------------

/// A node's state: its projection of the transaction model's state.
pub type NodeState = Proj;

/// Every node starts empty.
pub open spec fn node_init() -> NodeState { proj_init() }

/// Node `i` is a store.
pub open spec fn is_store(cfg: TCfg, i: int) -> bool { 0 <= i < cfg.n }

/// The node that runs action `a`: the environment node for the TSO's, PD's and the clients' actions; for a store's
/// action, the home of its key or of its transaction's primary.
pub open spec fn runs(cfg: TCfg, a: Action) -> int {
    if env_action(a) { cfg.n } else { action_home(cfg, a) }
}

/// ONE ACTION OF NODE `i`: action `a` with the evidence `ev` takes the node from `s` to `s_`. The guard reads `s`, `ev`
/// and the configuration; the effect writes `s` alone.
pub open spec fn node_action(cfg: TCfg, i: int, s: NodeState, s_: NodeState, a: Action, ev: Ev) -> bool {
    local_cert(cfg, i, s, s_, TLabel { action: a, ev })
}

/// A node's next-state relation.
pub open spec fn node_next(cfg: TCfg, i: int, s: NodeState, s_: NodeState) -> bool {
    exists|a: Action, ev: Ev| #[trigger] node_action(cfg, i, s, s_, a, ev)
}

/// The node specification is what a node's ghost log is certified against: the log protocol's `next` is `node_next`.
pub proof fn lemma_node_next_is_log_next(cfg: TCfg, i: int, s: NodeState, s_: NodeState)
    ensures node_next(cfg, i, s, s_) == TikvP::next(s, s_, (cfg, i)),
{
    if node_next(cfg, i, s, s_) {
        let (a, ev) = choose|a: Action, ev: Ev| #[trigger] node_action(cfg, i, s, s_, a, ev);
        let c = (cfg, i);
        assert(local_cert(c.0, c.1, s, s_, TLabel { action: a, ev }));
        assert(TikvP::next(s, s_, c));
    }
    if TikvP::next(s, s_, (cfg, i)) {
        let c = (cfg, i);
        let label = choose|label: TLabel| #[trigger] local_cert(c.0, c.1, s, s_, label);
        assert(TLabel { action: label.action, ev: label.ev } == label);
        assert(node_action(cfg, i, s, s_, label.action, label.ev));
        assert(node_next(cfg, i, s, s_));
    }
}

/// An action is taken by the node that runs it, and by no other.
pub proof fn lemma_action_at_its_node(cfg: TCfg, i: int, s: NodeState, s_: NodeState, a: Action, ev: Ev)
    requires 0 <= i <= cfg.n, node_action(cfg, i, s, s_, a, ev),
    ensures i == runs(cfg, a),
{
}

// ---------------------------------------------------------------------------------------------------
// The system
// ---------------------------------------------------------------------------------------------------

/// The system's state: one `NodeState` per store, and the environment node's.
pub type DistState = DState;

pub open spec fn dist_init(cfg: TCfg) -> DistState { ds_init(cfg) }

/// One step of the system, labelled: node `i` takes action `a` with the evidence `ev`.
pub struct DistLabel {
    pub node: int,
    pub action: Action,
    pub ev: Ev,
}

/// ONE STEP OF THE SYSTEM: node `l.node` takes `l.action` on its own state, no other node moves, and the evidence the
/// action took as given is true of the system before the step.
pub open spec fn dist_step(cfg: TCfg, ds: DistState, ds_: DistState, l: DistLabel) -> bool {
    &&& 0 <= l.node <= cfg.n
    &&& node_action(cfg, l.node, node_at(ds, l.node), node_at(ds_, l.node), l.action, l.ev)
    &&& ds_ == update_node(ds, l.node, node_at(ds_, l.node))
    &&& ev_ok(cfg, global(cfg, ds), TLabel { action: l.action, ev: l.ev })
}

pub open spec fn dist_next(cfg: TCfg, ds: DistState, ds_: DistState) -> bool {
    exists|l: DistLabel| #[trigger] dist_step(cfg, ds, ds_, l)
}

/// A finite behaviour of the distributed specification.
pub open spec fn dist_behavior(cfg: TCfg, states: Seq<DistState>, labels: Seq<DistLabel>) -> bool {
    &&& states.len() == labels.len() + 1
    &&& states[0] == dist_init(cfg)
    &&& forall|k: int| 0 <= k < labels.len() ==> dist_step(cfg, states[k], states[k + 1], #[trigger] labels[k])
}

/// The refinement mapping to the transaction model: the nodes' states glued together (`compose.rs::global`).
pub open spec fn abs(cfg: TCfg, ds: DistState) -> State { global(cfg, ds) }

/// The invariant the refinement carries: the partition (a node holds only what is its own, and the five facts across
/// nodes of `compose.rs::partition_ok`) and the transaction model's invariant of the mapped state.
pub open spec fn dist_inv(cfg: TCfg, ds: DistState) -> bool {
    partition_ok(cfg, ds) && inv(cfg.c, abs(cfg, ds))
}

// ---------------------------------------------------------------------------------------------------
// The distributed specification refines the transaction model
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_dist_init(cfg: TCfg)
    requires tcfg_ok(cfg),
    ensures abs(cfg, dist_init(cfg)) == initial(), dist_inv(cfg, dist_init(cfg)),
{
    TikvP::lemma_init(cfg);
    lemma_global_init(cfg);
}

/// ONE STEP: a step of the distributed specification is the same action of the transaction model on the mapped
/// states, and the invariant is kept.
pub proof fn theorem_dist_step(cfg: TCfg, ds: DistState, ds_: DistState, l: DistLabel)
    requires tcfg_ok(cfg), dist_inv(cfg, ds), dist_step(cfg, ds, ds_, l),
    ensures step(cfg.c, abs(cfg, ds), abs(cfg, ds_), l.action), dist_inv(cfg, ds_),
{
    let label = TLabel { action: l.action, ev: l.ev };
    lemma_compose_action(cfg, ds, l.node, label, node_at(ds_, l.node));
    super::safety::step_safe(cfg.c, global(cfg, ds), l.action);
}

/// The invariant along a behaviour.
pub proof fn lemma_dist_inv_at(cfg: TCfg, states: Seq<DistState>, labels: Seq<DistLabel>, k: int)
    requires tcfg_ok(cfg), dist_behavior(cfg, states, labels), 0 <= k <= labels.len(),
    ensures dist_inv(cfg, states[k]),
    decreases k,
{
    if k == 0 {
        lemma_dist_init(cfg);
    } else {
        lemma_dist_inv_at(cfg, states, labels, k - 1);
        theorem_dist_step(cfg, states[k - 1], states[k], labels[k - 1]);
    }
}

/// The transaction model's view of a behaviour: its states mapped, its labels' actions.
pub open spec fn abs_states(cfg: TCfg, states: Seq<DistState>) -> Seq<State> {
    Seq::new(states.len(), |k: int| abs(cfg, states[k]))
}

pub open spec fn abs_actions(labels: Seq<DistLabel>) -> Seq<Action> {
    Seq::new(labels.len(), |k: int| labels[k].action)
}

/// THE REFINEMENT: every behaviour of the distributed specification is, state by state and action by action, a
/// behaviour of the transaction model; so the model's safety invariant (atomic commitment and the snapshot reads,
/// `safety.rs`) holds at every state of it.
pub proof fn theorem_dist_refines(cfg: TCfg, states: Seq<DistState>, labels: Seq<DistLabel>)
    requires tcfg_ok(cfg), dist_behavior(cfg, states, labels),
    ensures
        behavior(cfg.c, abs_states(cfg, states), abs_actions(labels)),
        forall|k: int| 0 <= k < states.len() ==> inv(cfg.c, #[trigger] abs_states(cfg, states)[k]),
{
    let ss = abs_states(cfg, states);
    let aa = abs_actions(labels);
    lemma_dist_init(cfg);
    assert(ss[0] == initial());
    assert forall|k: int| 0 <= k < aa.len() implies step(cfg.c, ss[k], ss[k + 1], aa[k]) by {
        lemma_dist_inv_at(cfg, states, labels, k);
        theorem_dist_step(cfg, states[k], states[k + 1], labels[k]);
    }
    assert forall|k: int| 0 <= k < states.len() implies inv(cfg.c, #[trigger] ss[k]) by {
        theorem_safety(cfg.c, ss, aa, k);
    }
}

// ---------------------------------------------------------------------------------------------------
// The nodes' logs form a behaviour of the distributed specification
// ---------------------------------------------------------------------------------------------------

/// The step the `k`-th schedule entry takes: the scheduled node, and the label of the segment it runs.
pub open spec fn log_label(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> DistLabel {
    let l = gc::seg_label::<TikvP>(logs[sched[k]], gc::count(sched, sched[k], k));
    DistLabel { node: sched[k], action: l.action, ev: l.ev }
}

pub open spec fn log_states(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<DistState> {
    Seq::new((sched.len() + 1) as nat, |k: int| gc::ds_at::<TikvP>(cfg, logs, sched, k))
}

pub open spec fn log_labels(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<DistLabel> {
    Seq::new(sched.len() as nat, |k: int| log_label(cfg, logs, sched, k))
}

/// One scheduled segment is one step of the distributed specification.
proof fn lemma_log_step(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires
        gc::certs_ok::<TikvP>(cfg, logs), gc::sched_ok::<TikvP>(cfg, logs, sched), gc::causal::<TikvP>(cfg, logs, sched),
        0 <= k < sched.len(),
    ensures
        dist_step(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, k), gc::ds_at::<TikvP>(cfg, logs, sched, k + 1), log_label(cfg, logs, sched, k)),
{
    let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
    let ds_ = gc::ds_at::<TikvP>(cfg, logs, sched, k + 1);
    let i = sched[k];
    let seg = gc::count(sched, i, k);
    let log = logs[i];
    assert(0 <= sched[k] < TikvP::n(cfg) && gc::count(sched, sched[k], k) < gc::nsegs::<TikvP>(logs[sched[k]]));
    gc::lemma_count_nonneg(sched, i, k);
    gc::lemma_ds_at_props::<TikvP>(cfg, logs, sched, k);
    assert(gc::ds_props::<TikvP>(cfg, logs, sched, k, ds));
    assert(gc::node_cert_from::<TikvP>(TikvP::init_of(cfg, i), log, TikvP::consts(cfg, i)));
    let label = gc::seg_label::<TikvP>(log, seg);
    let pre = gc::seg_pre_from::<TikvP>(proj_init(), log, seg);
    let post = gc::seg_post_from::<TikvP>(proj_init(), log, seg);
    assert(local_cert(cfg, i, pre, post, label)) by {
        gc::lemma_seg_facts::<TikvP>(proj_init(), log, (cfg, i), seg);
    }
    assert(TikvP::node_of(ds, i) == pre);
    assert(ds_ == update_node(ds, i, post));
    assert(ds.stores.len() == cfg.n);
    assert(node_at(ds_, i) == post);
    assert(TLabel { action: label.action, ev: label.ev } == label);
    assert(TikvP::admits(cfg, ds, sched[k], logs[sched[k]], gc::count(sched, sched[k], k)));
    assert(log_label(cfg, logs, sched, k) == DistLabel { node: i, action: label.action, ev: label.ev });
}

/// FROM THE CODE'S LOGS: certified node logs (what the port's verification gives each node), interleaved by a schedule
/// that admits every segment's evidence where it falls, are a behaviour of the distributed specification: each closed
/// segment is one node action. With `theorem_dist_refines`, a behaviour of the transaction model.
pub proof fn theorem_logs_dist_behavior(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires gc::certs_ok::<TikvP>(cfg, logs), gc::sched_ok::<TikvP>(cfg, logs, sched), gc::causal::<TikvP>(cfg, logs, sched),
    ensures dist_behavior(cfg, log_states(cfg, logs, sched), log_labels(cfg, logs, sched)),
{
    let states = log_states(cfg, logs, sched);
    let labels = log_labels(cfg, logs, sched);
    assert(states[0] == dist_init(cfg));
    assert forall|k: int| 0 <= k < labels.len() implies dist_step(cfg, states[k], states[k + 1], #[trigger] labels[k]) by {
        lemma_log_step(cfg, logs, sched, k);
    }
}

} // verus!

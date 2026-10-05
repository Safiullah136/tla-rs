//! D4: the composition theorem for the Timely port.
//!
//! `N` workers each carry a ghost log with its views (`Subgraph::logs`: a `local_run` of the
//! Combined model's worker actions). Interleaved by a schedule under which every progress message
//! received had been sent (and in order: the transport's FIFO, G2), every data message consumed had
//! been produced, and every `PerformOp` is a legal change against the capabilities held (the
//! operator contract, G5), with every worker starting from the initial records (G15), the logs form
//! a behavior of the Combined model (`c_behavior`), to which `theorem_combined_safe` applies.
//!
//! The index space is the worker rank `0..n`, as for raft-rs. The global configuration after `k`
//! events is built from the workers' views at their positions in the schedule (`temp`, `prop`),
//! from the logs' send/receive entries (the FIFO queues), and from a replay of the capability side
//! (`caps`, the data pool, `glob`), which the code does not track (the dormant parts of the view).

use vstd::prelude::*;
use crate::ports::timely::progress::timestamp::Timestamp;
use crate::ports::timely::refine::{LAction, LView, local_run, local_step, lemma_inner_part_id};
use crate::protocol::Timely::combined_ext::no_ext;
use crate::ports::timely::alpha::init_pconfig;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::exchange::{EConfig, drop_seq, lemma_drop_seq_push, timestamps, records, next_performop, next_recvcap, next_sendupd, next_recvupd, restrict, lemma_zcount_restrict, lemma_zcount_timestamps, lemma_zcount_slice, lemma_zcount_records};
use crate::protocol::Timely::exchange::init_config as e_init_config;
use crate::protocol::Timely::propagate::{PConfig, frontier_changes, frontier_mset, lemma_zcount_frontier_mset};
use crate::protocol::Timely::graph::is_path_sum;
use crate::protocol::Timely::propagate::init_config as p_init_config;
use crate::protocol::Timely::combined::*;
use crate::protocol::Timely::order::{PO, justified, minting_self, minting_at};
use crate::protocol::Timely::graph::Dataflow;

verus! {

// -------------------------------------------------------------------------------------------
// The inputs
// -------------------------------------------------------------------------------------------

/// A global event: the next local action of worker `p`, or the arrival at `p` of a data message
/// carrying the capability `x` (the spec's `RecvCap`; the host's event, not the progress core's).
#[verifier::reject_recursive_types(T)]
pub enum GEvent<T> {
    Local { p: int },
    RecvCap { p: int, x: (int, T) },
}

/// The decomposition of a `PerformOp` the operator contract supplies (G5): the capabilities
/// dropped, those minted into data messages (with their receivers), those minted for the worker.
#[verifier::reject_recursive_types(T)]
pub struct Decomp<T> {
    pub neg: ZMset<(int, T)>,
    pub mint_msg: ZMset<(int, (int, T))>,
    pub mint_self: ZMset<(int, T)>,
}

/// The composition's inputs: the dataflow, the worker count, each worker's views and log, the
/// initial capabilities, the schedule, and the decompositions (indexed by schedule position).
#[verifier::reject_recursive_types(T)]
pub struct Comp<T: Timestamp> {
    pub g: Dataflow<T, T::Summary>,
    pub n: int,
    pub views: Seq<Seq<LView<T>>>,
    pub logs: Seq<Seq<LAction<T>>>,
    pub caps0: Seq<ZMset<(int, T)>>,
    pub sched: Seq<GEvent<T>>,
    pub decomp: spec_fn(int) -> Decomp<T>,
}

// -------------------------------------------------------------------------------------------
// Counters along the schedule
// -------------------------------------------------------------------------------------------

/// Whether event `e` is a local action of worker `p`.
pub open spec fn is_local<T>(e: GEvent<T>, p: int) -> bool {
    match e { GEvent::Local { p: p2 } => p2 == p, _ => false }
}

/// The number of local actions of `p` among the first `k` events: `p`'s position in its log.
pub open spec fn pos<T: Timestamp>(c: Comp<T>, p: int, k: int) -> int
    decreases k,
{
    if k <= 0 { 0 } else { pos(c, p, k - 1) + if is_local(c.sched[k - 1], p) { 1int } else { 0int } }
}

/// Worker `p`'s view after `k` events.
pub open spec fn view<T: Timestamp>(c: Comp<T>, p: int, k: int) -> LView<T> {
    c.views[p][pos(c, p, k)]
}

/// The actions of `p` performed within the first `k` events.
pub open spec fn prefix<T: Timestamp>(c: Comp<T>, p: int, k: int) -> Seq<LAction<T>> {
    c.logs[p].take(pos(c, p, k))
}

/// The action of `p` at event `k` (an event `Local { p }`).
pub open spec fn action_at<T: Timestamp>(c: Comp<T>, p: int, k: int) -> LAction<T> {
    c.logs[p][pos(c, p, k)]
}

/// The messages a log sent, in order.
pub open spec fn sends<T>(log: Seq<LAction<T>>) -> Seq<ZMset<(int, T)>>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        let r = sends(log.drop_last());
        match log.last() { LAction::SendUpd { msg } => r.push(msg), _ => r }
    }
}

/// The messages a log received from `from`, in order.
pub open spec fn recvs<T>(log: Seq<LAction<T>>, from: int) -> Seq<ZMset<(int, T)>>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        let r = recvs(log.drop_last(), from);
        match log.last() { LAction::RecvUpd { from: f, seq, msg } => if f == from { r.push(msg) } else { r }, _ => r }
    }
}

/// The progress messages in flight from `p` to `q` after `k` events: what `p` has sent that `q`
/// has not yet received.
pub open spec fn queue<T: Timestamp>(c: Comp<T>, p: int, q: int, k: int) -> Seq<ZMset<(int, T)>> {
    drop_seq(sends(prefix(c, p, k)), recvs(prefix(c, q, k), p).len() as int)
}

/// The initial records: every worker's initial capabilities (`records` of the initial exchange
/// configuration, whose pool is empty).
pub open spec fn records0<T: Timestamp>(c: Comp<T>) -> ZMset<(int, T)> {
    sum_range(|q: int| c.caps0[q], c.n)
}

/// Worker `p`'s view of the records after `k` events (the spec's `glob`): the initial records plus
/// every message received. Replayed, since the progress core keeps it only as `pts`.
pub open spec fn glob_at<T: Timestamp>(c: Comp<T>, k: int, p: int) -> ZMset<(int, T)>
    decreases k,
{
    if k <= 0 {
        records0(c)
    } else {
        let prev = glob_at(c, k - 1, p);
        if is_local(c.sched[k - 1], p) {
            match action_at(c, p, k - 1) { LAction::RecvUpd { from, seq, msg } => prev.add(msg), _ => prev }
        } else {
            prev
        }
    }
}

/// Worker `p`'s capabilities after `k` events (replayed from the decompositions and the arrivals).
pub open spec fn caps_at<T: Timestamp>(c: Comp<T>, k: int, p: int) -> ZMset<(int, T)>
    decreases k,
{
    if k <= 0 {
        c.caps0[p]
    } else {
        let prev = caps_at(c, k - 1, p);
        match c.sched[k - 1] {
            GEvent::Local { p: p2 } => if p2 == p {
                match action_at(c, p, k - 1) {
                    LAction::PerformOp { child, delta } => { let d = (c.decomp)(k - 1); prev.add(d.mint_self).sub(d.neg) }
                    _ => prev,
                }
            } else { prev },
            GEvent::RecvCap { p: p2, x } => if p2 == p { prev.add(ZMset::<(int, T)>::single(x, 1)) } else { prev },
        }
    }
}

/// The pool of capabilities carried by data messages in flight after `k` events.
pub open spec fn pool_at<T: Timestamp>(c: Comp<T>, k: int) -> ZMset<(int, (int, T))>
    decreases k,
{
    if k <= 0 {
        ZMset::empty()
    } else {
        let prev = pool_at(c, k - 1);
        match c.sched[k - 1] {
            GEvent::Local { p } => match action_at(c, p, k - 1) {
                LAction::PerformOp { child, delta } => prev.add((c.decomp)(k - 1).mint_msg),
                _ => prev,
            },
            GEvent::RecvCap { p, x } => prev.sub(ZMset::<(int, (int, T))>::single((p, x), 1)),
        }
    }
}

/// The Combined configuration after `k` events.
pub open spec fn cconfig_at<T: Timestamp>(c: Comp<T>, k: int) -> CConfig<T> {
    let n = c.n;
    CConfig {
        exch: EConfig {
            n,
            temp: Seq::new(n as nat, |p: int| view(c, p, k).temp),
            msg: Seq::new(n as nat, |p: int| Seq::new(n as nat, |q: int| queue(c, p, q, k))),
            glob: Seq::new(n as nat, |p: int| glob_at(c, k, p)),
            caps: Seq::new(n as nat, |p: int| caps_at(c, k, p)),
            data_msg: pool_at(c, k),
        },
        prop: Seq::new(n as nat, |p: int| view(c, p, k).prop),
        init: Seq::new(n as nat, |p: int| pos(c, p, k) > 0),
    }
}

/// The behavior the schedule describes.
pub open spec fn behavior_of<T: Timestamp>(c: Comp<T>) -> Seq<CConfig<T>> {
    Seq::new((c.sched.len() + 1) as nat, |k: int| cconfig_at(c, k))
}

// -------------------------------------------------------------------------------------------
// The hypotheses
// -------------------------------------------------------------------------------------------

/// A worker's view at the start: nothing to send, the records `m` applied to the empty
/// configuration (what `Subgraph::initialize`'s injection of the initial capabilities gives).
pub open spec fn init_view<T: Timestamp>(g: Dataflow<T, T::Summary>, m: ZMset<(int, T)>) -> LView<T> {
    LView { temp: ZMset::empty(), prop: cm_all(g, init_pconfig(g), m) }
}

/// The per-worker certificates: each worker's views run along its log (`Subgraph::logs`), from
/// the initial view (G15: every worker injects the sum of all workers' initial capabilities, its
/// own being `caps0[p]`), and its first action is `initialize`'s Propagate.
pub open spec fn certs_ok<T: Timestamp>(c: Comp<T>) -> bool {
    &&& c.n > 0
    &&& c.views.len() == c.n && c.logs.len() == c.n && c.caps0.len() == c.n
    &&& c.g.wf() && c.g.no_zero_cycle()
    &&& forall|p: int| 0 <= p < c.n ==> local_run(c.g, no_ext::<T>(), c.views[p], #[trigger] c.logs[p])
    &&& forall|p: int| 0 <= p < c.n ==> (#[trigger] c.logs[p]).len() >= 1 && c.logs[p][0] == LAction::<T>::Propagate
    &&& forall|p: int| 0 <= p < c.n ==> (#[trigger] c.views[p])[0] == init_view(c.g, records0(c))
    &&& forall|p: int| 0 <= p < c.n ==> (#[trigger] c.caps0[p]).nonneg()
}

/// G2, the transport: what `q` received from `p` is a prefix of what `p` sent (in order, nothing
/// lost, nothing duplicated or forged).
pub open spec fn fifo<T: Timestamp>(c: Comp<T>) -> bool {
    forall|p: int, q: int| 0 <= p < c.n && 0 <= q < c.n ==> (#[trigger] recvs(c.logs[q], p)).is_prefix_of(sends(c.logs[p]))
}

/// G5, the operator contract, at event `k` (a `PerformOp` of `p` with change `delta`): the
/// decomposition is non-negative, names workers as receivers, drops only held capabilities, mints
/// for itself at or above a held capability and into messages strictly above one, and sums to the
/// change recorded.
pub open spec fn legal_performop<T: Timestamp>(c: Comp<T>, k: int, p: int, delta: ZMset<(int, T)>) -> bool {
    let d = (c.decomp)(k);
    let po = cri_po(c.g);
    let caps = caps_at(c, k, p);
    &&& d.neg.nonneg() && d.mint_msg.nonneg() && d.mint_self.nonneg()
    &&& forall|x: (int, (int, T))| #[trigger] d.mint_msg.zcount(x) > 0 ==> 0 <= x.0 < c.n
    &&& forall|t: (int, T)| #[trigger] d.neg.zcount(t) <= caps.zcount(t)
    &&& minting_self(po, caps, d.mint_self)
    &&& forall|x: (int, (int, T))| #[trigger] d.mint_msg.zcount(x) > 0 ==> minting_at(po, caps, x.1)
    &&& delta == timestamps(d.mint_msg, c.n).add(d.mint_self).sub(d.neg)
}

/// The schedule: every event names a worker; a local event has an action left to perform; a
/// receive happens after the message was sent (causality); a `PerformOp` is legal (G5); a data
/// message consumed is in the pool (it was produced and not consumed before).
pub open spec fn sched_ok<T: Timestamp>(c: Comp<T>) -> bool {
    forall|k: int| 0 <= k < c.sched.len() ==> match #[trigger] c.sched[k] {
        GEvent::Local { p } => {
            &&& 0 <= p < c.n
            &&& pos(c, p, k) < c.logs[p].len()
            &&& match action_at(c, p, k) {
                LAction::RecvUpd { from, seq, msg } => 0 <= from < c.n && recvs(prefix(c, p, k), from).len() < sends(prefix(c, from, k)).len(),
                LAction::PerformOp { child, delta } => legal_performop(c, k, p, delta),
                // [D7] the flat composition: no scope inputs, so no frontier accepted
                LAction::Accept { d } => false,
                _ => true,
            }
        }
        GEvent::RecvCap { p, x } => 0 <= p < c.n && pool_at(c, k).zcount((p, x)) > 0,
    }
}

// -------------------------------------------------------------------------------------------
// Bookkeeping lemmas
// -------------------------------------------------------------------------------------------

/// Positions stay within the logs.
pub proof fn lemma_pos_bounds<T: Timestamp>(c: Comp<T>, p: int, k: int)
    requires certs_ok(c), sched_ok(c), 0 <= p < c.n, 0 <= k <= c.sched.len(),
    ensures 0 <= pos(c, p, k) <= c.logs[p].len(),
    decreases k,
{
    if k > 0 {
        lemma_pos_bounds(c, p, k - 1);
    }
}

/// One event moves one worker's position by one, and only that worker's.
pub proof fn lemma_pos_step<T: Timestamp>(c: Comp<T>, p: int, k: int)
    requires 0 <= k,
    ensures pos(c, p, k + 1) == pos(c, p, k) + if is_local(c.sched[k], p) { 1int } else { 0int },
{
}

/// The prefix after a local action is the prefix with that action appended; otherwise unchanged.
pub proof fn lemma_prefix_step<T: Timestamp>(c: Comp<T>, p: int, k: int)
    requires certs_ok(c), sched_ok(c), 0 <= p < c.n, 0 <= k < c.sched.len(),
    ensures
        is_local(c.sched[k], p) ==> prefix(c, p, k + 1) == prefix(c, p, k).push(action_at(c, p, k)),
        !is_local(c.sched[k], p) ==> prefix(c, p, k + 1) == prefix(c, p, k),
{
    lemma_pos_bounds(c, p, k);
    lemma_pos_step(c, p, k);
    if is_local(c.sched[k], p) {
        assert(prefix(c, p, k + 1) =~= prefix(c, p, k).push(action_at(c, p, k)));
    }
}

/// `sends` and `recvs` of a log with one action appended.
pub proof fn lemma_sends_push<T>(log: Seq<LAction<T>>, a: LAction<T>)
    ensures
        sends(log.push(a)) == (match a { LAction::SendUpd { msg } => sends(log).push(msg), _ => sends(log) }),
{
    assert(log.push(a).drop_last() =~= log);
}

pub proof fn lemma_recvs_push<T>(log: Seq<LAction<T>>, a: LAction<T>, from: int)
    ensures
        recvs(log.push(a), from) == (match a { LAction::RecvUpd { from: f, seq, msg } => if f == from { recvs(log, from).push(msg) } else { recvs(log, from) }, _ => recvs(log, from) }),
{
    assert(log.push(a).drop_last() =~= log);
}

/// `sends` / `recvs` of a prefix of a log are prefixes of the log's.
pub proof fn lemma_sends_prefix<T>(log: Seq<LAction<T>>, i: int)
    requires 0 <= i <= log.len(),
    ensures sends(log.take(i)).is_prefix_of(sends(log)),
    decreases log.len() - i,
{
    if i < log.len() {
        assert(log.take(i + 1) =~= log.take(i).push(log[i]));
        lemma_sends_push(log.take(i), log[i]);
        lemma_sends_prefix(log, i + 1);
    } else {
        assert(log.take(i) =~= log);
    }
}

pub proof fn lemma_recvs_prefix<T>(log: Seq<LAction<T>>, i: int, from: int)
    requires 0 <= i <= log.len(),
    ensures recvs(log.take(i), from).is_prefix_of(recvs(log, from)),
    decreases log.len() - i,
{
    if i < log.len() {
        assert(log.take(i + 1) =~= log.take(i).push(log[i]));
        lemma_recvs_push(log.take(i), log[i], from);
        lemma_recvs_prefix(log, i + 1, from);
    } else {
        assert(log.take(i) =~= log);
    }
}

/// Received counts never exceed sent counts (causality, by induction over the schedule).
pub proof fn lemma_counts<T: Timestamp>(c: Comp<T>, k: int)
    requires certs_ok(c), sched_ok(c), 0 <= k <= c.sched.len(),
    ensures forall|p: int, q: int| 0 <= p < c.n && 0 <= q < c.n ==>
        (#[trigger] recvs(prefix(c, q, k), p)).len() <= sends(prefix(c, p, k)).len(),
    decreases k,
{
    if k == 0 {
        assert forall|p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies
            (#[trigger] recvs(prefix(c, q, 0), p)).len() <= sends(prefix(c, p, 0)).len() by {
            assert(prefix(c, q, 0) =~= Seq::<LAction<T>>::empty());
            assert(prefix(c, p, 0) =~= Seq::<LAction<T>>::empty());
        }
    } else {
        lemma_counts(c, k - 1);
        assert forall|p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies
            (#[trigger] recvs(prefix(c, q, k), p)).len() <= sends(prefix(c, p, k)).len() by {
            lemma_prefix_step(c, p, k - 1);
            lemma_prefix_step(c, q, k - 1);
            if is_local(c.sched[k - 1], p) {
                lemma_sends_push(prefix(c, p, k - 1), action_at(c, p, k - 1));
            }
            if is_local(c.sched[k - 1], q) {
                lemma_recvs_push(prefix(c, q, k - 1), action_at(c, q, k - 1), p);
            }
        }
    }
}

/// The views are the states along the log: the step at a local event.
pub proof fn lemma_view_step<T: Timestamp>(c: Comp<T>, p: int, k: int)
    requires certs_ok(c), sched_ok(c), 0 <= p < c.n, 0 <= k < c.sched.len(),
    ensures
        is_local(c.sched[k], p) ==> local_step(c.g, no_ext::<T>(), view(c, p, k), action_at(c, p, k), view(c, p, k + 1)),
        !is_local(c.sched[k], p) ==> view(c, p, k + 1) == view(c, p, k),
{
    lemma_pos_bounds(c, p, k);
    lemma_pos_step(c, p, k);
}

/// A worker's unsent changes are canonical (the initial ones are empty; every step adds or clears).
pub proof fn lemma_temp_wf<T: Timestamp>(c: Comp<T>, p: int, i: int)
    requires certs_ok(c), 0 <= p < c.n, 0 <= i <= c.logs[p].len(),
    ensures c.views[p][i].temp.wf(),
    decreases i,
{
    if i == 0 {
        lemma_empty_wf::<(int, T)>();
    } else {
        lemma_temp_wf(c, p, i - 1);
        match c.logs[p][i - 1] {
            LAction::PerformOp { child, delta } => { lemma_add_wf(c.views[p][i - 1].temp, delta); }
            LAction::SendUpd { msg } => { lemma_empty_wf::<(int, T)>(); }
            LAction::RecvUpd { from, seq, msg } => {}
            LAction::Propagate => {}
            LAction::Accept { d } => {}
        }
    }
}

/// Every message a log sent is canonical: it was the sender's buffer at the time.
pub proof fn lemma_sends_wf<T: Timestamp>(c: Comp<T>, p: int, j: int)
    requires certs_ok(c), 0 <= p < c.n, 0 <= j <= c.logs[p].len(),
    ensures forall|i: int| 0 <= i < sends(c.logs[p].take(j)).len() ==> (#[trigger] sends(c.logs[p].take(j))[i]).wf(),
    decreases j,
{
    if j == 0 {
        assert(c.logs[p].take(0) =~= Seq::<LAction<T>>::empty());
    } else {
        lemma_sends_wf(c, p, j - 1);
        let a = c.logs[p][j - 1];
        assert(c.logs[p].take(j) =~= c.logs[p].take(j - 1).push(a));
        lemma_sends_push(c.logs[p].take(j - 1), a);
        let s0 = sends(c.logs[p].take(j - 1));
        let s1 = sends(c.logs[p].take(j));
        match a {
            LAction::SendUpd { msg } => {
                assert(local_step(c.g, no_ext::<T>(), c.views[p][j - 1], c.logs[p][j - 1], c.views[p][j]));
                assert(msg == c.views[p][j - 1].temp);
                lemma_temp_wf(c, p, j - 1);
                assert(s1 == s0.push(msg));
                assert forall|i: int| 0 <= i < s1.len() implies (#[trigger] s1[i]).wf() by {
                    if i < s0.len() { assert(s1[i] == s0[i]); } else { assert(s1[i] == msg); }
                }
            }
            _ => { assert(s1 == s0); }
        }
    }
}

// -------------------------------------------------------------------------------------------
// The initial configuration
// -------------------------------------------------------------------------------------------

/// `timestamps` of the empty pool is empty, pointwise.
proof fn lemma_timestamps_empty<T>(n: int, t: (int, T))
    ensures timestamps(ZMset::<(int, (int, T))>::empty(), n).zcount(t) == 0,
{
    lemma_zcount_timestamps(ZMset::<(int, (int, T))>::empty(), n, t);
    let f = crate::protocol::Timely::exchange::pool_counts(ZMset::<(int, (int, T))>::empty(), t);
    let z = |p: int| 0int;
    assert forall|p: int| #[trigger] f(p) == z(p) by { lemma_zcount_empty::<(int, (int, T))>((p, t)); }
    lemma_sum_int_congr(f, z, n);
    lemma_sum_int_zero(n);
}

/// The initial records are what `records` gives of the initial exchange configuration.
proof fn lemma_records0<T: Timestamp>(c: Comp<T>, t: (int, T))
    requires certs_ok(c),
    ensures records(cconfig_at(c, 0).exch).zcount(t) == records0(c).zcount(t),
{
    let e = cconfig_at(c, 0).exch;
    lemma_zcount_records(e, t);
    lemma_timestamps_empty::<T>(e.n, t);
    let f0 = |q: int| c.caps0[q];
    lemma_zcount_sum_range(f0, c.n, t);
    let f1 = crate::protocol::Timely::exchange::caps_counts(e, t);
    let f2 = |i: int| f0(i).zcount(t);
    assert forall|p: int| 0 <= p < c.n implies #[trigger] f1(p) == f2(p) by {}
    lemma_sum_int_congr(f1, f2, c.n);
}

/// The behavior starts in the spec's initial configuration.
pub proof fn lemma_init<T: Timestamp>(c: Comp<T>)
    requires certs_ok(c),
    ensures c_init(c.g, cconfig_at(c, 0)),
{
    let g = c.g;
    let cc = cconfig_at(c, 0);
    let e = cc.exch;
    let m = records0(c);
    // shapes
    assert(e.shape_ok());
    assert forall|p: int| 0 <= p < c.n implies #[trigger] cc.prop[p].shape_ok(g) by {}
    assert(cc.shape_ok(g));
    // nobody initialized
    // the exchange's initial configuration
    assert forall|p: int, t: (int, T)| 0 <= p < c.n implies #[trigger] e.temp[p].zcount(t) == 0 by {
        lemma_zcount_empty::<(int, T)>(t);
    }
    assert forall|p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies #[trigger] e.msg[p][q].len() == 0 by {
        assert(prefix(c, p, 0) =~= Seq::<LAction<T>>::empty());
        assert(prefix(c, q, 0) =~= Seq::<LAction<T>>::empty());
    }
    assert forall|p: int, t: (int, T)| 0 <= p < c.n implies #[trigger] e.glob[p].zcount(t) == records(e).zcount(t) by {
        lemma_records0(c, t);
    }
    assert forall|x: (int, (int, T))| #[trigger] e.data_msg.zcount(x) == 0 by { lemma_zcount_empty::<(int, (int, T))>(x); }
    assert(e_init_config(e));
    // each worker's propagation starts fresh with the records applied
    assert forall|p: int| 0 <= p < c.n implies p_init_config(g, #[trigger] cc.prop[p]) by {
        let pc = cc.prop[p];
        assert(pc == cm_all(g, init_pconfig(g), m));
        assert forall|l: int, t: T| 0 <= l < pc.nl implies #[trigger] pc.imp[l].zcount(t) == 0 by {
            lemma_zcount_empty::<T>(t);
        }
        assert forall|l: int, t: T| 0 <= l < pc.nl implies #[trigger] pc.work[l].zcount(t) == frontier_mset(g.po, pc.pts[l]).zcount(t) by {
            let pts1 = ZMset::<T>::empty().add(msg_at(m, l));
            assert(pc.pts[l] == pts1);
            assert(pc.work[l] == ZMset::<T>::empty().add(frontier_changes(g.po, pts1, ZMset::<T>::empty())));
            lemma_zcount_add(ZMset::<T>::empty(), frontier_changes(g.po, pts1, ZMset::<T>::empty()), t);
            lemma_zcount_empty::<T>(t);
            lemma_zcount_sub(frontier_mset(g.po, pts1), frontier_mset(g.po, ZMset::<T>::empty()), t);
            lemma_zcount_frontier_mset(g.po, ZMset::<T>::empty(), t);
            lemma_frontier_empty::<T>(g.po, t);
        }
    }
    // the pointstamps are the view of the records
    assert forall|p: int, loc: int, t: T| 0 <= p < c.n && 0 <= loc < g.nl implies
        #[trigger] cc.prop[p].pts[loc].zcount(t) == e.glob[p].zcount((loc, t)) by {
        let pc = cc.prop[p];
        assert(pc.pts[loc] == ZMset::<T>::empty().add(msg_at(m, loc)));
        lemma_zcount_add(ZMset::<T>::empty(), msg_at(m, loc), t);
        lemma_zcount_empty::<T>(t);
        lemma_zcount_slice(m, loc, t);
    }
}

/// The frontier of the empty multiset is empty.
proof fn lemma_frontier_empty<T>(po: PO<T>, t: T)
    ensures !crate::protocol::Timely::order::frontier(po, ZMset::<T>::empty()).contains(t),
{
    assert(ZMset::<T>::empty().support() =~= Set::<T>::empty());
}


// -------------------------------------------------------------------------------------------
// The step: each event is a Combined action
// -------------------------------------------------------------------------------------------

/// What one event leaves alone: the views, prefixes and records of every worker it does not name.
pub proof fn lemma_frame<T: Timestamp>(c: Comp<T>, k: int)
    requires certs_ok(c), sched_ok(c), 0 <= k < c.sched.len(),
    ensures
        forall|q: int| 0 <= q < c.n && !is_local(c.sched[k], q) ==> #[trigger] view(c, q, k + 1) == view(c, q, k),
        forall|q: int| 0 <= q < c.n && !is_local(c.sched[k], q) ==> #[trigger] prefix(c, q, k + 1) == prefix(c, q, k),
        forall|q: int| 0 <= q < c.n && !is_local(c.sched[k], q) ==> #[trigger] pos(c, q, k + 1) == pos(c, q, k),
        forall|q: int| 0 <= q < c.n && !is_local(c.sched[k], q) ==> #[trigger] glob_at(c, k + 1, q) == glob_at(c, k, q),
{
    assert forall|q: int| 0 <= q < c.n && !is_local(c.sched[k], q) implies
        #[trigger] view(c, q, k + 1) == view(c, q, k) && prefix(c, q, k + 1) == prefix(c, q, k) && pos(c, q, k + 1) == pos(c, q, k)
        && glob_at(c, k + 1, q) == glob_at(c, k, q) by {
        lemma_view_step(c, q, k);
        lemma_prefix_step(c, q, k);
        lemma_pos_step(c, q, k);
    }
}

/// How the sent and received message lists move at one event.
pub proof fn lemma_sends_step<T: Timestamp>(c: Comp<T>, p: int, k: int)
    requires certs_ok(c), sched_ok(c), 0 <= p < c.n, 0 <= k < c.sched.len(),
    ensures sends(prefix(c, p, k + 1)) == (
        if is_local(c.sched[k], p) {
            match action_at(c, p, k) { LAction::SendUpd { msg } => sends(prefix(c, p, k)).push(msg), _ => sends(prefix(c, p, k)) }
        } else { sends(prefix(c, p, k)) }),
{
    lemma_prefix_step(c, p, k);
    if is_local(c.sched[k], p) {
        lemma_sends_push(prefix(c, p, k), action_at(c, p, k));
    }
}

pub proof fn lemma_recvs_step<T: Timestamp>(c: Comp<T>, q: int, from: int, k: int)
    requires certs_ok(c), sched_ok(c), 0 <= q < c.n, 0 <= k < c.sched.len(),
    ensures recvs(prefix(c, q, k + 1), from) == (
        if is_local(c.sched[k], q) {
            match action_at(c, q, k) {
                LAction::RecvUpd { from: f, seq, msg } => if f == from { recvs(prefix(c, q, k), from).push(msg) } else { recvs(prefix(c, q, k), from) },
                _ => recvs(prefix(c, q, k), from),
            }
        } else { recvs(prefix(c, q, k), from) }),
{
    lemma_prefix_step(c, q, k);
    if is_local(c.sched[k], q) {
        lemma_recvs_push(prefix(c, q, k), action_at(c, q, k), from);
    }
}

/// A local action other than `Propagate` is never a worker's first: the first is `initialize`'s
/// Propagate (G15), so the worker is initialized.
pub proof fn lemma_not_first<T: Timestamp>(c: Comp<T>, p: int, k: int)
    requires certs_ok(c), sched_ok(c), 0 <= k < c.sched.len(), c.sched[k] == (GEvent::<T>::Local { p }), action_at(c, p, k) != LAction::<T>::Propagate,
    ensures pos(c, p, k) > 0,
{
    lemma_pos_bounds(c, p, k);
}

/// The queues when the event is neither a send nor a receive: unchanged.
pub proof fn lemma_queues_same<T: Timestamp>(c: Comp<T>, k: int)
    requires certs_ok(c), sched_ok(c), 0 <= k < c.sched.len(),
        match c.sched[k] {
            GEvent::Local { p } => match action_at(c, p, k) { LAction::SendUpd { msg } => false, LAction::RecvUpd { from, seq, msg } => false, _ => true },
            GEvent::RecvCap { p, x } => true,
        },
    ensures cconfig_at(c, k + 1).exch.msg == cconfig_at(c, k).exch.msg,
{
    assert forall|p: int, q: int| 0 <= p < c.n && 0 <= q < c.n implies #[trigger] queue(c, p, q, k + 1) == queue(c, p, q, k) by {
        lemma_sends_step(c, p, k);
        lemma_recvs_step(c, q, p, k);
    }
    assert(cconfig_at(c, k + 1).exch.msg =~~= cconfig_at(c, k).exch.msg);
}

/// `restrict` to its own support is the identity on a canonical multiset.
proof fn lemma_restrict_support<T>(m: ZMset<T>)
    requires m.wf(),
    ensures restrict(m, m.support()) == m,
{
    let r = restrict(m, m.support());
    lemma_from_counts_wf(m.support(), |t: T| if m.support().contains(t) { m.zcount(t) } else { 0 });
    assert forall|t: T| #[trigger] r.zcount(t) == m.zcount(t) by { lemma_zcount_restrict(m, m.support(), t); }
    lemma_ext(r, m);
}

/// `justified` of nothing.
proof fn lemma_justified_empty<T>(po: PO<T>, caps: ZMset<T>)
    ensures justified(po, caps, ZMset::<T>::empty()),
{
    assert forall|t: T| #[trigger] ZMset::<T>::empty().zcount(t) > 0 implies false by { lemma_zcount_empty::<T>(t); }
}

/// A `PerformOp` event is the spec's.
proof fn lemma_step_performop<T: Timestamp>(c: Comp<T>, k: int, p: int, child: int, delta: ZMset<(int, T)>)
    requires certs_ok(c), sched_ok(c), 0 <= k < c.sched.len(),
        c.sched[k] == (GEvent::<T>::Local { p }), action_at(c, p, k) == (LAction::<T>::PerformOp { child, delta }),
    ensures ({ let d = (c.decomp)(k); c_next_performop(c.g, cconfig_at(c, k), cconfig_at(c, k + 1), p, d.neg, d.mint_msg, d.mint_self) }),
{
    let g = c.g;
    let d = (c.decomp)(k);
    let c0 = cconfig_at(c, k);
    let c1 = cconfig_at(c, k + 1);
    let e0 = c0.exch;
    let e1 = c1.exch;
    lemma_frame(c, k);
    lemma_view_step(c, p, k);
    lemma_not_first(c, p, k);
    lemma_pos_step(c, p, k);
    lemma_queues_same(c, k);
    // temp
    let t0 = view(c, p, k).temp;
    let a = timestamps(d.mint_msg, c.n);
    assert(view(c, p, k + 1).temp == t0.add(delta));
    assert(delta == a.add(d.mint_self).sub(d.neg));
    lemma_add_assoc(t0, a.add(d.mint_self), d.neg.neg());
    lemma_add_assoc(t0, a, d.mint_self);
    assert(t0.add(delta) == t0.add(a).add(d.mint_self).sub(d.neg));
    assert(e1.temp =~= e0.temp.update(p, e0.temp[p].add(a).add(d.mint_self).sub(d.neg)));
    // glob, caps, pool
    assert(e1.glob =~= e0.glob);
    assert(e1.caps =~= e0.caps.update(p, e0.caps[p].add(d.mint_self).sub(d.neg)));
    assert(e1.data_msg == e0.data_msg.add(d.mint_msg));
    assert(e1 == (EConfig {
        caps: e0.caps.update(p, e0.caps[p].add(d.mint_self).sub(d.neg)),
        data_msg: e0.data_msg.add(d.mint_msg),
        temp: e0.temp.update(p, e0.temp[p].add(a).add(d.mint_self).sub(d.neg)),
        ..e0
    }));
    assert(next_performop(cri_po(g), e0, e1, p, d.neg, d.mint_msg, d.mint_self));
    assert(c1.prop =~= c0.prop);
    assert(c1.init =~= c0.init);
}

/// A `SendUpd` event is the spec's, with `tt` the whole buffer (its support).
proof fn lemma_step_sendupd<T: Timestamp>(c: Comp<T>, k: int, p: int, msg: ZMset<(int, T)>)
    requires certs_ok(c), sched_ok(c), 0 <= k < c.sched.len(),
        c.sched[k] == (GEvent::<T>::Local { p }), action_at(c, p, k) == (LAction::<T>::SendUpd { msg }),
    ensures c_next_sendupd(c.g, cconfig_at(c, k), cconfig_at(c, k + 1), p, cconfig_at(c, k).exch.temp[p].support()),
{
    let g = c.g;
    let c0 = cconfig_at(c, k);
    let c1 = cconfig_at(c, k + 1);
    let e0 = c0.exch;
    let e1 = c1.exch;
    lemma_frame(c, k);
    lemma_view_step(c, p, k);
    lemma_not_first(c, p, k);
    lemma_pos_step(c, p, k);
    lemma_pos_bounds(c, p, k);
    lemma_counts(c, k);
    let t0 = view(c, p, k).temp;
    lemma_temp_wf(c, p, pos(c, p, k));
    assert(t0.wf());
    let tt = e0.temp[p].support();
    let gamma = restrict(e0.temp[p], tt);
    lemma_restrict_support(t0);
    assert(gamma == t0);
    assert(msg == t0);
    lemma_sub_self(t0);
    lemma_justified_empty(cri_po(g), e0.caps[p]);
    // temp
    assert(e1.temp =~= e0.temp.update(p, e0.temp[p].sub(gamma)));
    // the queues: every outgoing queue of p gains the message, the others are as before
    let s0 = sends(prefix(c, p, k));
    lemma_sends_step(c, p, k);
    assert(sends(prefix(c, p, k + 1)) == s0.push(msg));
    assert forall|q: int| 0 <= q < c.n implies #[trigger] queue(c, p, q, k + 1) == queue(c, p, q, k).push(gamma) by {
        lemma_recvs_step(c, q, p, k);
        let r = recvs(prefix(c, q, k), p).len() as int;
        assert(recvs(prefix(c, q, k + 1), p).len() == r);
        assert(r <= s0.len());
        lemma_drop_seq_push(s0, msg, r);
    }
    assert forall|p2: int, q: int| 0 <= p2 < c.n && 0 <= q < c.n && p2 != p implies #[trigger] queue(c, p2, q, k + 1) == queue(c, p2, q, k) by {
        lemma_sends_step(c, p2, k);
        lemma_recvs_step(c, q, p2, k);
    }
    assert(e1.msg =~~= e0.msg.update(p, Seq::new(c.n as nat, |q: int| e0.msg[p][q].push(gamma))));
    assert(e1.glob =~= e0.glob);
    assert(e1.caps =~= e0.caps);
    assert(e1 == (EConfig {
        msg: e0.msg.update(p, Seq::new(c.n as nat, |q: int| e0.msg[p][q].push(gamma))),
        temp: e0.temp.update(p, e0.temp[p].sub(gamma)),
        ..e0
    }));
    assert(next_sendupd(cri_po(g), e0, e1, p, tt));
    assert(c1.prop =~= c0.prop);
    assert(c1.init =~= c0.init);
}

/// `drop_seq` one further is `drop_seq` then the head removed.
proof fn lemma_drop_seq_next<T>(s: Seq<ZMset<T>>, r: int)
    requires 0 <= r < s.len(),
    ensures drop_seq(s, r).len() == s.len() - r, drop_seq(s, r)[0] == s[r], drop_seq(s, r + 1) =~= drop_seq(s, r).drop_first(),
{
}

/// A `RecvUpd` event is the spec's.
proof fn lemma_step_recvupd<T: Timestamp>(c: Comp<T>, k: int, q: int, from: int, seq: int, msg: ZMset<(int, T)>)
    requires certs_ok(c), sched_ok(c), fifo(c), 0 <= k < c.sched.len(),
        c.sched[k] == (GEvent::<T>::Local { p: q }), action_at(c, q, k) == (LAction::<T>::RecvUpd { from, seq, msg }),
    ensures c_next_recvupd(c.g, cconfig_at(c, k), cconfig_at(c, k + 1), from, q),
{
    let g = c.g;
    let c0 = cconfig_at(c, k);
    let c1 = cconfig_at(c, k + 1);
    let e0 = c0.exch;
    let e1 = c1.exch;
    lemma_frame(c, k);
    lemma_view_step(c, q, k);
    lemma_not_first(c, q, k);
    lemma_pos_step(c, q, k);
    lemma_pos_bounds(c, q, k);
    lemma_pos_bounds(c, from, k);
    // the head of the queue is the message received
    let s0 = sends(prefix(c, from, k));
    let r = recvs(prefix(c, q, k), from).len() as int;
    assert(r < s0.len());
    lemma_drop_seq_next(s0, r);
    assert(e0.msg[from][q] == drop_seq(s0, r));
    assert(e0.msg[from][q].len() > 0);
    assert(e0.msg[from][q][0] == s0[r]);
    lemma_recvs_step(c, q, from, k);
    assert(recvs(prefix(c, q, k + 1), from) == recvs(prefix(c, q, k), from).push(msg));
    lemma_sends_prefix(c.logs[from], pos(c, from, k));
    assert(s0[r] == sends(c.logs[from])[r]);
    let rq = recvs(c.logs[q], from);
    let rp = recvs(prefix(c, q, k + 1), from);
    lemma_pos_bounds(c, q, k + 1);
    lemma_recvs_prefix(c.logs[q], pos(c, q, k + 1), from);
    assert(rp.is_prefix_of(rq));
    assert(rp.len() == r + 1);
    assert(rp[r] == msg);
    assert(rq.subrange(0, rp.len() as int)[r] == rq[r]);
    assert(rq[r] == msg);
    let sq = sends(c.logs[from]);
    assert(s0.is_prefix_of(sq));
    assert(sq.subrange(0, s0.len() as int)[r] == sq[r]);
    assert(rq.is_prefix_of(sq));
    assert(sq.subrange(0, rq.len() as int)[r] == sq[r]);
    assert(sq[r] == msg);
    assert(s0[r] == msg);
    assert(e0.msg[from][q][0] == msg);
    // the queues
    assert forall|p2: int, q2: int| 0 <= p2 < c.n && 0 <= q2 < c.n && !(p2 == from && q2 == q) implies #[trigger] queue(c, p2, q2, k + 1) == queue(c, p2, q2, k) by {
        lemma_sends_step(c, p2, k);
        lemma_recvs_step(c, q2, p2, k);
    }
    lemma_sends_step(c, from, k);
    assert(queue(c, from, q, k + 1) == drop_seq(s0, r + 1));
    assert(queue(c, from, q, k + 1) == e0.msg[from][q].drop_first());
    assert(e1.msg =~~= e0.msg.update(from, e0.msg[from].update(q, e0.msg[from][q].drop_first())));
    // the view of the records
    assert(e1.glob =~= e0.glob.update(q, e0.glob[q].add(e0.msg[from][q][0])));
    assert(e1.temp =~= e0.temp);
    assert(e1.caps =~= e0.caps);
    assert(e1 == (EConfig {
        msg: e0.msg.update(from, e0.msg[from].update(q, e0.msg[from][q].drop_first())),
        glob: e0.glob.update(q, e0.glob[q].add(e0.msg[from][q][0])),
        ..e0
    }));
    assert(next_recvupd(e0, e1, from, q));
    // [D7] the local step applies the message's inner part, which is the message with no external
    // pointstamps (every message sent is a sender's buffer, canonical)
    lemma_sends_wf(c, from, c.logs[from].len() as int);
    assert(c.logs[from].take(c.logs[from].len() as int) =~= c.logs[from]);
    assert(sq[r].wf());
    assert forall|x: (int, T)| !(#[trigger] no_ext::<T>().is_ext(x)) by {}
    lemma_inner_part_id(no_ext::<T>(), msg);
    assert(c1.prop =~= c0.prop.update(q, cm_all(g, c0.prop[q], e0.msg[from][q][0])));
    assert(c1.init =~= c0.init);
}

/// A `Propagate` event is the spec's.
proof fn lemma_step_propagate<T: Timestamp>(c: Comp<T>, k: int, p: int)
    requires certs_ok(c), sched_ok(c), 0 <= k < c.sched.len(),
        c.sched[k] == (GEvent::<T>::Local { p }), action_at(c, p, k) == LAction::<T>::Propagate,
    ensures c_next_propagate(c.g, cconfig_at(c, k), cconfig_at(c, k + 1), p),
{
    let c0 = cconfig_at(c, k);
    let c1 = cconfig_at(c, k + 1);
    let e0 = c0.exch;
    let e1 = c1.exch;
    lemma_frame(c, k);
    lemma_view_step(c, p, k);
    lemma_pos_step(c, p, k);
    lemma_queues_same(c, k);
    assert(e1.temp =~= e0.temp);
    assert(e1.glob =~= e0.glob);
    assert(e1.caps =~= e0.caps);
    assert(e1 == e0);
    lemma_pos_bounds(c, p, k);
    assert forall|q: int| 0 <= q < c.n implies #[trigger] c1.init[q] == c0.init.update(p, true)[q] by {
        if q == p {
            assert(pos(c, p, k + 1) == pos(c, p, k) + 1);
        } else {
            assert(!is_local(c.sched[k], q));
            assert(pos(c, q, k + 1) == pos(c, q, k));
        }
    }
    assert(c1.init =~= c0.init.update(p, true));
    assert(c1.prop =~= c0.prop.update(p, c1.prop[p]));
}

/// A `RecvCap` event is the spec's.
proof fn lemma_step_recvcap<T: Timestamp>(c: Comp<T>, k: int, p: int, x: (int, T))
    requires certs_ok(c), sched_ok(c), 0 <= k < c.sched.len(), c.sched[k] == (GEvent::<T>::RecvCap { p, x }),
    ensures c_next_recvcap(c.g, cconfig_at(c, k), cconfig_at(c, k + 1), p, x),
{
    let c0 = cconfig_at(c, k);
    let c1 = cconfig_at(c, k + 1);
    let e0 = c0.exch;
    let e1 = c1.exch;
    lemma_frame(c, k);
    lemma_queues_same(c, k);
    assert(e1.temp =~= e0.temp);
    assert(e1.glob =~= e0.glob);
    assert(e1.caps =~= e0.caps.update(p, e0.caps[p].add(ZMset::<(int, T)>::single(x, 1))));
    assert(e1 == (EConfig {
        caps: e0.caps.update(p, e0.caps[p].add(ZMset::<(int, T)>::single(x, 1))),
        data_msg: e0.data_msg.sub(ZMset::<(int, (int, T))>::single((p, x), 1)),
        ..e0
    }));
    assert(next_recvcap(e0, e1, p, x));
    assert(c1.prop =~= c0.prop);
    assert(c1.init =~= c0.init);
}

/// Every event is a step of the Combined model.
pub proof fn lemma_step<T: Timestamp>(c: Comp<T>, k: int)
    requires certs_ok(c), sched_ok(c), fifo(c), 0 <= k < c.sched.len(),
    ensures c_next(c.g, cconfig_at(c, k), cconfig_at(c, k + 1)),
{
    let g = c.g;
    let c0 = cconfig_at(c, k);
    let c1 = cconfig_at(c, k + 1);
    match c.sched[k] {
        GEvent::Local { p } => {
            match action_at(c, p, k) {
                LAction::PerformOp { child, delta } => {
                    lemma_step_performop(c, k, p, child, delta);
                    let d = (c.decomp)(k);
                    assert(c_next_performop(g, c0, c1, p, d.neg, d.mint_msg, d.mint_self));
                }
                LAction::SendUpd { msg } => {
                    lemma_step_sendupd(c, k, p, msg);
                    assert(c_next_sendupd(g, c0, c1, p, c0.exch.temp[p].support()));
                }
                LAction::RecvUpd { from, seq, msg } => {
                    lemma_step_recvupd(c, k, p, from, seq, msg);
                    assert(c_next_recvupd(g, c0, c1, from, p));
                }
                LAction::Propagate => {
                    lemma_step_propagate(c, k, p);
                    assert(c_next_propagate(g, c0, c1, p));
                }
                LAction::Accept { d } => {
                    assert(false);
                }
            }
        }
        GEvent::RecvCap { p, x } => {
            lemma_step_recvcap(c, k, p, x);
            assert(c_next_recvcap(g, c0, c1, p, x));
        }
    }
}

// -------------------------------------------------------------------------------------------
// The theorems
// -------------------------------------------------------------------------------------------

/// THE COMPOSITION THEOREM: `N` certified ghost logs (G15), interleaved by a schedule under which
/// every receive follows its send, every data message consumed was produced, and every
/// `PerformOp` is legal (G5), over a FIFO transport (G2), form a behavior of the Combined model.
pub proof fn theorem_compose<T: Timestamp>(c: Comp<T>)
    requires certs_ok(c), sched_ok(c), fifo(c),
    ensures c_behavior(c.g, behavior_of(c)),
{
    let b = behavior_of(c);
    lemma_init(c);
    assert(b[0] == cconfig_at(c, 0));
    assert forall|k: int| 0 <= k < b.len() - 1 implies c_next(c.g, #[trigger] b[k], b[k + 1]) by {
        lemma_step(c, k);
    }
}

/// Frontier safety, end to end: after every event of every such schedule, every initialized
/// worker's implied frontier at any location is at or below where any pointstamp in the system
/// could result in (Isabelle's `safe_combined`).
pub proof fn theorem_compose_safety<T: Timestamp>(c: Comp<T>, k: int)
    requires certs_ok(c), sched_ok(c), fifo(c), 0 <= k <= c.sched.len(),
    ensures safe_combined(c.g, cconfig_at(c, k)),
{
    theorem_compose(c);
    theorem_combined_safe(c.g, behavior_of(c), k);
    assert(behavior_of(c)[k] == cconfig_at(c, k));
}

/// THE OUTPUT THEOREM (roadmap §2.4): after any event, the frontier an initialized worker `p` has
/// told its operators at an input `loc2` (`Subgraph::lemma_frontier_told`: the frontier of its
/// view's implications there, as a 0/1 multiset) has an element at or below where any pointstamp
/// in the system (a record `(loc1, t)`) could result in along any path summary `s` to `loc2`: no
/// operator is told a frontier the system's pointstamps could still undercut.
pub proof fn theorem_frontier_output<T: Timestamp>(c: Comp<T>, k: int, p: int, loc1: int, t: T, loc2: int, s: T::Summary)
    requires
        certs_ok(c), sched_ok(c), fifo(c), 0 <= k <= c.sched.len(),
        0 <= p < c.n, pos(c, p, k) > 0,
        records(cconfig_at(c, k).exch).zcount((loc1, t)) > 0,
        is_path_sum(c.g, loc1, loc2, s),
    ensures
        exists|t2: T| #[trigger] frontier_mset(c.g.po, view(c, p, k).prop.imp[loc2]).zcount(t2) > 0 && c.g.po.le(t2, c.g.results_in(t, s)),
{
    theorem_compose_safety(c, k);
    let cc = cconfig_at(c, k);
    assert(cc.init[p]);
    assert(cc.prop[p] == view(c, p, k).prop);
    let t2 = choose|t2: T| #[trigger] crate::protocol::Timely::order::frontier(c.g.po, cc.prop[p].imp[loc2]).contains(t2) && c.g.po.le(t2, c.g.results_in(t, s));
    lemma_zcount_frontier_mset(c.g.po, cc.prop[p].imp[loc2], t2);
}

} // verus!

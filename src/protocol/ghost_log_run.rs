//! [A18-1] The run theorem, for any protocol: a run of N nodes, described by their certified logs and by
//! a real time for each closed segment (its *stamp*, a ghost value no node reads), has a schedule that
//! runs every closed segment exactly once and meets `sched_ok` and `causal`, so `theorem_compose`
//! applies to it (docs/ghost-log/raftrs/roadmap.md §3 A18).
//!
//! A segment's stamp is the real time at which the call that made its opening record began. That call
//! starts after the packet the segment consumes arrived (the packet is its input) and before any packet
//! the segment emits leaves, whichever order the call's code gives the emission and the ghost records.
//! The logs are taken at call boundaries: a call in progress is counted to its end.
//!
//! What stays trusted is a statement about one node or one packet (`run_ok`):
//! - C1, one segment at a time: along one node's log the stamps do not decrease;
//! - C2, the network: every packet a segment consumes was emitted, to that node, by a closed segment
//!   of some node that began earlier (no forgery, no misrouting, delivery after sending; loss,
//!   duplication and reordering stay allowed);
//! - the case's node-local scope (`node_scope`, `true` for most cases).
//!
//! The schedule is the stamps' order: at every step, the node whose next segment began first runs it,
//! ties to the smaller node id (`pick`, `merge`). A packet a segment consumes was then emitted at an
//! earlier step, and the model's network keeps it (`RunProtocol`'s lemmas), so the segment is admitted.
//!
//! C2 at every cut of a run asks that a packet leave only after the segment that records it has
//! closed; each case states how its code meets that.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, lemma_boundaries_basic};
use crate::protocol::ghost_log_compose::{ComposeProtocol, node_cert_from, nsegs, seg_pre_from, count,
    lemma_count_nonneg, lemma_count_scheduled, certs_ok, sched_ok, causal, ds_at, ds_props, behavior_of,
    lemma_ds_at_props, theorem_compose};

verus! {

// ---------------------------------------------------------------
// What a protocol supplies
// ---------------------------------------------------------------

/// A protocol whose segments consume and emit packets through the model's network.
pub trait RunProtocol: ComposeProtocol {
    /// A packet of the model's network (sender, destination and payload).
    type Pkt;

    /// The packet segment `k` of node `i`'s log consumes, if any.
    spec fn consumed(cfg: Self::Cfg, i: int, log: Seq<Entry<Self>>, k: int) -> Option<Self::Pkt>;
    /// Segment `k` of node `j`'s log emits `p`.
    spec fn emits(cfg: Self::Cfg, j: int, log: Seq<Entry<Self>>, k: int, p: Self::Pkt) -> bool;
    /// `p` is in the network of `ds`.
    spec fn in_net(cfg: Self::Cfg, ds: Self::DState, p: Self::Pkt) -> bool;
    /// What `admits` needs of node `i`'s own log besides the packet: the case's scope.
    spec fn node_scope(cfg: Self::Cfg, i: int, log: Seq<Entry<Self>>) -> bool;

    /// A packet a segment emits is in the network after the segment's step.
    proof fn lemma_emits_in_net(cfg: Self::Cfg, ds: Self::DState, j: int, log: Seq<Entry<Self>>, k: int, p: Self::Pkt)
        requires 0 <= j < Self::n(cfg), 0 <= k < nsegs::<Self>(log), Self::emits(cfg, j, log, k, p),
        ensures Self::in_net(cfg, Self::dstep(cfg, ds, j, log, k), p);

    /// The network keeps its packets.
    proof fn lemma_in_net_kept(cfg: Self::Cfg, ds: Self::DState, j: int, log: Seq<Entry<Self>>, k: int, p: Self::Pkt)
        requires 0 <= j < Self::n(cfg), 0 <= k < nsegs::<Self>(log), Self::in_net(cfg, ds, p),
        ensures Self::in_net(cfg, Self::dstep(cfg, ds, j, log, k), p);

    /// A segment whose packet is in the network, of a node within the scope, is admitted.
    proof fn lemma_admits(cfg: Self::Cfg, ds: Self::DState, i: int, log: Seq<Entry<Self>>, k: int)
        requires
            Self::cfg_ok(cfg),
            Self::dinv(cfg, ds),
            0 <= i < Self::n(cfg),
            node_cert_from::<Self>(Self::init_of(cfg, i), log, Self::consts(cfg, i)),
            0 <= k < nsegs::<Self>(log),
            Self::node_of(ds, i) == seg_pre_from::<Self>(Self::init_of(cfg, i), log, k),
            Self::node_scope(cfg, i, log),
            Self::consumed(cfg, i, log, k) matches Some(p) ==> Self::in_net(cfg, ds, p),
        ensures Self::admits(cfg, ds, i, log, k);
}

// ---------------------------------------------------------------
// The run
// ---------------------------------------------------------------

/// A run as the trusted contracts describe it: `stamp[i][k]` is the real time at which the call that
/// opened segment `k` of node `i` began.
pub open spec fn run_ok<Q: RunProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, stamp: Seq<Seq<int>>) -> bool {
    &&& stamp.len() == Q::n(cfg)
    &&& forall|i: int| 0 <= i < Q::n(cfg) ==> (#[trigger] stamp[i]).len() == nsegs::<Q>(logs[i])
    // C1: one segment at a time
    &&& forall|i: int, k1: int, k2: int| #![trigger stamp[i][k1], stamp[i][k2]]
            0 <= i < Q::n(cfg) && 0 <= k1 <= k2 < nsegs::<Q>(logs[i]) ==> stamp[i][k1] <= stamp[i][k2]
    // C2: the network
    &&& forall|i: int, k: int| 0 <= i < Q::n(cfg) && 0 <= k < nsegs::<Q>(logs[i]) && (#[trigger] Q::consumed(cfg, i, logs[i], k)) is Some ==>
            exists|j: int, k1: int| 0 <= j < Q::n(cfg) && 0 <= k1 < nsegs::<Q>(logs[j])
                && #[trigger] Q::emits(cfg, j, logs[j], k1, Q::consumed(cfg, i, logs[i], k)->Some_0)
                && stamp[j][k1] < stamp[i][k]
    // the case's scope
    &&& forall|i: int| 0 <= i < Q::n(cfg) ==> Q::node_scope(cfg, i, #[trigger] logs[i])
}

// ---------------------------------------------------------------
// The schedule: the stamps' order
// ---------------------------------------------------------------

/// Node `a`'s segment `ca` began before node `b`'s segment `cb`, ties to the smaller node id.
pub open spec fn before(stamp: Seq<Seq<int>>, a: int, ca: int, b: int, cb: int) -> bool {
    stamp[a][ca] < stamp[b][cb] || (stamp[a][ca] == stamp[b][cb] && a <= b)
}

/// Among the nodes `0..upto` with a segment left (`c[i] < ns[i]`), the one whose next segment began
/// first, ties to the smaller id; -1 if there is none.
pub open spec fn pick(ns: Seq<int>, stamp: Seq<Seq<int>>, c: Seq<int>, upto: int) -> int
    decreases upto,
{
    if upto <= 0 {
        -1
    } else {
        let b = pick(ns, stamp, c, upto - 1);
        let i = upto - 1;
        if c[i] >= ns[i] {
            b
        } else if b < 0 {
            i
        } else if stamp[i][c[i]] < stamp[b][c[b]] {
            i
        } else {
            b
        }
    }
}

/// The schedule from counters `c` (the next segment of every node), at most `fuel` steps.
pub open spec fn merge(ns: Seq<int>, stamp: Seq<Seq<int>>, c: Seq<int>, fuel: nat) -> Seq<int>
    decreases fuel,
{
    let p = pick(ns, stamp, c, ns.len() as int);
    if fuel == 0 || p < 0 {
        Seq::empty()
    } else {
        seq![p] + merge(ns, stamp, c.update(p, c[p] + 1), (fuel - 1) as nat)
    }
}

/// The counters after the first `m` steps of `s`, from `c`.
pub open spec fn ctr(c: Seq<int>, s: Seq<int>, m: int) -> Seq<int> {
    Seq::new(c.len(), |i: int| c[i] + count(s, i, m))
}

/// The segments left from counters `c`, over the nodes `0..upto`.
pub open spec fn remaining(ns: Seq<int>, c: Seq<int>, upto: int) -> int
    decreases upto,
{
    if upto <= 0 { 0 } else { remaining(ns, c, upto - 1) + (ns[upto - 1] - c[upto - 1]) }
}

pub open spec fn nseg_seq<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>) -> Seq<int> {
    Seq::new(Q::n(cfg) as nat, |i: int| nsegs::<Q>(logs[i]))
}

pub open spec fn zeros(n: int) -> Seq<int> {
    Seq::new(n as nat, |i: int| 0int)
}

/// Every step of `sched` is the stamps' choice.
pub open spec fn by_stamp<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, stamp: Seq<Seq<int>>, sched: Seq<int>) -> bool {
    forall|t: int| 0 <= t < sched.len() ==>
        #[trigger] sched[t] == pick(nseg_seq::<Q>(cfg, logs), stamp, ctr(zeros(Q::n(cfg)), sched, t), Q::n(cfg))
}

// ---------------------------------------------------------------
// The schedule's facts
// ---------------------------------------------------------------

/// `pick` names a node with a segment left whose next segment began first, or -1 when none is left.
pub proof fn lemma_pick(ns: Seq<int>, stamp: Seq<Seq<int>>, c: Seq<int>, upto: int)
    requires 0 <= upto <= ns.len(), c.len() == ns.len(),
    ensures
        pick(ns, stamp, c, upto) < 0 ==> forall|i: int| 0 <= i < upto ==> #[trigger] c[i] >= ns[i],
        pick(ns, stamp, c, upto) >= 0 ==> {
            let b = pick(ns, stamp, c, upto);
            &&& 0 <= b < upto
            &&& c[b] < ns[b]
            &&& forall|i: int| 0 <= i < upto && #[trigger] c[i] < ns[i] ==> before(stamp, b, c[b], i, c[i])
        },
    decreases upto,
{
    if upto > 0 {
        lemma_pick(ns, stamp, c, upto - 1);
        let b = pick(ns, stamp, c, upto - 1);
        let i = upto - 1;
        if c[i] < ns[i] && b >= 0 && stamp[i][c[i]] < stamp[b][c[b]] {
            assert forall|j: int| 0 <= j < upto && #[trigger] c[j] < ns[j] implies before(stamp, i, c[i], j, c[j]) by {
                if j < upto - 1 {
                    assert(before(stamp, b, c[b], j, c[j]));
                }
            }
        }
    }
}

/// Counting over a schedule with one step in front.
pub proof fn lemma_count_cons(p: int, s: Seq<int>, i: int, m: int)
    requires 1 <= m <= s.len() + 1,
    ensures count(seq![p] + s, i, m) == (if p == i { 1int } else { 0int }) + count(s, i, m - 1),
    decreases m,
{
    let t = seq![p] + s;
    if m > 1 {
        lemma_count_cons(p, s, i, m - 1);
        assert(t[m - 1] == s[m - 2]);
        assert(count(t, i, m) == count(t, i, m - 1) + (if t[m - 1] == i { 1int } else { 0int }));
        assert(count(s, i, m - 1) == count(s, i, m - 2) + (if s[m - 2] == i { 1int } else { 0int }));
    } else {
        assert(t[0] == p);
        assert(count(t, i, 0) == 0);
        assert(count(t, i, 1) == count(t, i, 0) + (if t[0] == i { 1int } else { 0int }));
        assert(count(s, i, 0) == 0);
    }
}

/// Every step of `merge` is `pick` at the counters reached so far.
pub proof fn lemma_merge(ns: Seq<int>, stamp: Seq<Seq<int>>, c: Seq<int>, fuel: nat)
    requires c.len() == ns.len(),
    ensures
        merge(ns, stamp, c, fuel).len() <= fuel,
        forall|m: int| 0 <= m < merge(ns, stamp, c, fuel).len() ==>
            #[trigger] merge(ns, stamp, c, fuel)[m] == pick(ns, stamp, ctr(c, merge(ns, stamp, c, fuel), m), ns.len() as int)
            && merge(ns, stamp, c, fuel)[m] >= 0,
    decreases fuel,
{
    let s = merge(ns, stamp, c, fuel);
    let p = pick(ns, stamp, c, ns.len() as int);
    if fuel > 0 && p >= 0 {
        lemma_pick(ns, stamp, c, ns.len() as int);
        let c2 = c.update(p, c[p] + 1);
        let s2 = merge(ns, stamp, c2, (fuel - 1) as nat);
        lemma_merge(ns, stamp, c2, (fuel - 1) as nat);
        assert(s == seq![p] + s2);
        assert forall|m: int| 0 <= m < s.len() implies
            #[trigger] s[m] == pick(ns, stamp, ctr(c, s, m), ns.len() as int) && s[m] >= 0 by {
            if m == 0 {
                assert(ctr(c, s, 0) =~= c);
            } else {
                assert(s[m] == s2[m - 1]);
                assert forall|i: int| 0 <= i < c.len() implies #[trigger] ctr(c, s, m)[i] == ctr(c2, s2, m - 1)[i] by {
                    lemma_count_cons(p, s2, i, m);
                }
                assert(ctr(c, s, m) =~= ctr(c2, s2, m - 1));
            }
        }
    }
}

pub proof fn lemma_remaining_nonneg(ns: Seq<int>, c: Seq<int>, upto: int)
    requires 0 <= upto <= ns.len(), c.len() == ns.len(), forall|i: int| 0 <= i < upto ==> #[trigger] c[i] <= ns[i],
    ensures remaining(ns, c, upto) >= 0,
    decreases upto,
{
    if upto > 0 { lemma_remaining_nonneg(ns, c, upto - 1); }
}

/// A node with a segment left makes the remainder positive.
pub proof fn lemma_remaining_pos(ns: Seq<int>, c: Seq<int>, upto: int, p: int)
    requires
        0 <= p < upto <= ns.len(), c.len() == ns.len(), c[p] < ns[p],
        forall|i: int| 0 <= i < upto ==> #[trigger] c[i] <= ns[i],
    ensures remaining(ns, c, upto) >= 1,
    decreases upto,
{
    if p < upto - 1 {
        lemma_remaining_pos(ns, c, upto - 1, p);
    } else {
        lemma_remaining_nonneg(ns, c, upto - 1);
    }
}

/// Running node `p`'s next segment takes one off the remainder.
pub proof fn lemma_remaining_step(ns: Seq<int>, c: Seq<int>, upto: int, p: int)
    requires 0 <= upto <= ns.len(), c.len() == ns.len(), 0 <= p < c.len(),
    ensures remaining(ns, c.update(p, c[p] + 1), upto) == remaining(ns, c, upto) - (if p < upto { 1int } else { 0int }),
    decreases upto,
{
    if upto > 0 { lemma_remaining_step(ns, c, upto - 1, p); }
}

/// With exactly the remainder as fuel, `merge` runs every segment left, once.
pub proof fn lemma_merge_complete(ns: Seq<int>, stamp: Seq<Seq<int>>, c: Seq<int>, fuel: nat)
    requires
        c.len() == ns.len(),
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] <= ns[i],
        fuel == remaining(ns, c, ns.len() as int),
    ensures
        merge(ns, stamp, c, fuel).len() == fuel,
        forall|i: int| 0 <= i < c.len() ==> c[i] + #[trigger] count(merge(ns, stamp, c, fuel), i, merge(ns, stamp, c, fuel).len() as int) == ns[i],
    decreases fuel,
{
    let n = ns.len() as int;
    let s = merge(ns, stamp, c, fuel);
    let p = pick(ns, stamp, c, n);
    lemma_pick(ns, stamp, c, n);
    if p < 0 {
        assert forall|i: int| 0 <= i < c.len() implies c[i] + #[trigger] count(s, i, s.len() as int) == ns[i] by {
            assert(c[i] >= ns[i]);
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] c[i] == ns[i] by { assert(c[i] >= ns[i]); }
        lemma_remaining_zero(ns, c, n);
    } else {
        lemma_remaining_pos(ns, c, n, p);
        let c2 = c.update(p, c[p] + 1);
        lemma_remaining_step(ns, c, n, p);
        let s2 = merge(ns, stamp, c2, (fuel - 1) as nat);
        lemma_merge_complete(ns, stamp, c2, (fuel - 1) as nat);
        assert(s == seq![p] + s2);
        assert forall|i: int| 0 <= i < c.len() implies c[i] + #[trigger] count(s, i, s.len() as int) == ns[i] by {
            lemma_count_cons(p, s2, i, s.len() as int);
            assert(c2[i] + count(s2, i, s2.len() as int) == ns[i]);
        }
    }
}

/// With every counter at its end, nothing remains.
pub proof fn lemma_remaining_zero(ns: Seq<int>, c: Seq<int>, upto: int)
    requires 0 <= upto <= ns.len(), c.len() == ns.len(), forall|i: int| 0 <= i < upto ==> #[trigger] c[i] == ns[i],
    ensures remaining(ns, c, upto) == 0,
    decreases upto,
{
    if upto > 0 { lemma_remaining_zero(ns, c, upto - 1); }
}

// ---------------------------------------------------------------
// Prefixes of a schedule
// ---------------------------------------------------------------

pub proof fn lemma_count_prefix(s: Seq<int>, m: int, i: int, k: int)
    requires 0 <= k <= m <= s.len(),
    ensures count(s.take(m), i, k) == count(s, i, k),
    decreases k,
{
    if k > 0 {
        lemma_count_prefix(s, m, i, k - 1);
        assert(s.take(m)[k - 1] == s[k - 1]);
    }
}

pub proof fn lemma_ds_at_prefix<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, s: Seq<int>, m: int, k: int)
    requires 0 <= k <= m <= s.len(),
    ensures ds_at::<Q>(cfg, logs, s.take(m), k) == ds_at::<Q>(cfg, logs, s, k),
    decreases k,
{
    if k > 0 {
        lemma_ds_at_prefix::<Q>(cfg, logs, s, m, k - 1);
        assert(s.take(m)[k - 1] == s[k - 1]);
        lemma_count_prefix(s, m, s[k - 1], k - 1);
    }
}

// ---------------------------------------------------------------
// Every step of the stamps' schedule is admitted
// ---------------------------------------------------------------

/// The network keeps a packet from one step to every later one.
pub proof fn lemma_net_kept_from<Q: RunProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>, p: Q::Pkt, m1: int, m: int)
    requires
        sched_ok::<Q>(cfg, logs, sched),
        0 <= m1 <= m <= sched.len(),
        Q::in_net(cfg, ds_at::<Q>(cfg, logs, sched, m1), p),
    ensures Q::in_net(cfg, ds_at::<Q>(cfg, logs, sched, m), p),
    decreases m - m1,
{
    if m1 < m {
        let j = sched[m1];
        assert(0 <= sched[m1] < Q::n(cfg) && count(sched, sched[m1], m1) < nsegs::<Q>(logs[sched[m1]]));
        lemma_count_nonneg(sched, j, m1);
        Q::lemma_in_net_kept(cfg, ds_at::<Q>(cfg, logs, sched, m1), j, logs[j], count(sched, j, m1), p);
        lemma_net_kept_from::<Q>(cfg, logs, sched, p, m1 + 1, m);
    }
}

/// Step `m` is admitted when every earlier step was.
pub proof fn lemma_admitted_at<Q: RunProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, stamp: Seq<Seq<int>>, sched: Seq<int>, m: int)
    requires
        certs_ok::<Q>(cfg, logs),
        run_ok::<Q>(cfg, logs, stamp),
        sched_ok::<Q>(cfg, logs, sched),
        by_stamp::<Q>(cfg, logs, stamp, sched),
        0 <= m < sched.len(),
        forall|k: int| 0 <= k < m ==>
            Q::admits(cfg, ds_at::<Q>(cfg, logs, sched, k), #[trigger] sched[k], logs[sched[k]], count(sched, sched[k], k)),
    ensures
        Q::admits(cfg, ds_at::<Q>(cfg, logs, sched, m), sched[m], logs[sched[m]], count(sched, sched[m], m)),
{
    let n = Q::n(cfg);
    let ds = ds_at::<Q>(cfg, logs, sched, m);
    // The prefix before `m` is a schedule the composition theorem accepts.
    let t = sched.take(m);
    assert forall|k: int| 0 <= k < t.len() implies
        0 <= #[trigger] t[k] < n && count(t, t[k], k) < nsegs::<Q>(logs[t[k]]) by {
        assert(t[k] == sched[k]);
        assert(0 <= sched[k] < n && count(sched, sched[k], k) < nsegs::<Q>(logs[sched[k]]));
        lemma_count_prefix(sched, m, sched[k], k);
    }
    assert(sched_ok::<Q>(cfg, logs, t));
    assert forall|k: int| 0 <= k < t.len() implies
        Q::admits(cfg, ds_at::<Q>(cfg, logs, t, k), #[trigger] t[k], logs[t[k]], count(t, t[k], k)) by {
        assert(t[k] == sched[k]);
        assert(Q::admits(cfg, ds_at::<Q>(cfg, logs, sched, k), sched[k], logs[sched[k]], count(sched, sched[k], k)));
        lemma_count_prefix(sched, m, sched[k], k);
        lemma_ds_at_prefix::<Q>(cfg, logs, sched, m, k);
    }
    assert(causal::<Q>(cfg, logs, t));
    lemma_ds_at_props::<Q>(cfg, logs, t, m);
    lemma_ds_at_prefix::<Q>(cfg, logs, sched, m, m);
    assert(ds_props::<Q>(cfg, logs, t, m, ds));

    let i = sched[m];
    assert(0 <= sched[m] < n && count(sched, sched[m], m) < nsegs::<Q>(logs[sched[m]]));
    let k = count(sched, i, m);
    lemma_count_nonneg(sched, i, m);
    lemma_count_prefix(sched, m, i, m);
    assert(Q::node_of(ds, i) == seg_pre_from::<Q>(Q::init_of(cfg, i), logs[i], k));
    assert(node_cert_from::<Q>(Q::init_of(cfg, i), logs[i], Q::consts(cfg, i)));
    assert(Q::node_scope(cfg, i, logs[i]));

    if let Some(p) = Q::consumed(cfg, i, logs[i], k) {
        // C2: the packet was emitted, to `i`, by a segment that began earlier.
        let (j, k1) = choose|j: int, k1: int| 0 <= j < n && 0 <= k1 < nsegs::<Q>(logs[j])
            && #[trigger] Q::emits(cfg, j, logs[j], k1, p) && stamp[j][k1] < stamp[i][k];
        // That segment ran before step `m`: otherwise the stamps would have picked it first.
        let ns = nseg_seq::<Q>(cfg, logs);
        let c = ctr(zeros(n), sched, m);
        assert(sched[m] == pick(ns, stamp, c, n));
        lemma_pick(ns, stamp, c, n);
        lemma_count_nonneg(sched, j, m);
        assert(c[i] == k);
        if count(sched, j, m) <= k1 {
            assert(c[j] == count(sched, j, m));
            assert(c[j] < ns[j]);
            assert(before(stamp, i, c[i], j, c[j]));
            assert(stamp[j][c[j]] <= stamp[j][k1]);
            assert(false);
        }
        lemma_count_scheduled(sched, j, m, k1);
        let m1 = choose|m1: int| 0 <= m1 < m && #[trigger] sched[m1] == j && count(sched, j, m1) == k1;
        assert(ds_at::<Q>(cfg, logs, sched, m1 + 1)
            == Q::dstep(cfg, ds_at::<Q>(cfg, logs, sched, m1), j, logs[j], k1));
        Q::lemma_emits_in_net(cfg, ds_at::<Q>(cfg, logs, sched, m1), j, logs[j], k1, p);
        lemma_net_kept_from::<Q>(cfg, logs, sched, p, m1 + 1, m);
    }
    Q::lemma_admits(cfg, ds, i, logs[i], k);
}

pub proof fn lemma_admitted_upto<Q: RunProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, stamp: Seq<Seq<int>>, sched: Seq<int>, m: int)
    requires
        certs_ok::<Q>(cfg, logs),
        run_ok::<Q>(cfg, logs, stamp),
        sched_ok::<Q>(cfg, logs, sched),
        by_stamp::<Q>(cfg, logs, stamp, sched),
        0 <= m <= sched.len(),
    ensures
        forall|k: int| 0 <= k < m ==>
            Q::admits(cfg, ds_at::<Q>(cfg, logs, sched, k), #[trigger] sched[k], logs[sched[k]], count(sched, sched[k], k)),
    decreases m,
{
    hide(run_ok);
    hide(by_stamp);
    hide(sched_ok);
    hide(certs_ok);
    if m > 0 {
        lemma_admitted_upto::<Q>(cfg, logs, stamp, sched, m - 1);
        lemma_admitted_at::<Q>(cfg, logs, stamp, sched, m - 1);
    }
}

// ---------------------------------------------------------------
// The theorem
// ---------------------------------------------------------------

/// THE RUN THEOREM: certified logs of a run that meets the trusted contracts have a schedule that runs
/// every closed segment exactly once, in the order the segments began, and that the composition theorem
/// accepts; the run is a behavior of the protocol's distributed model.
pub proof fn theorem_run<Q: RunProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, stamp: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires certs_ok::<Q>(cfg, logs), run_ok::<Q>(cfg, logs, stamp),
    ensures
        sched_ok::<Q>(cfg, logs, sched),
        causal::<Q>(cfg, logs, sched),
        forall|i: int| 0 <= i < Q::n(cfg) ==> #[trigger] count(sched, i, sched.len() as int) == nsegs::<Q>(logs[i]),
        behavior_of::<Q>(cfg, logs, sched)[0] == Q::dinit(cfg),
        forall|k: int| #![trigger behavior_of::<Q>(cfg, logs, sched)[k]] 0 <= k < sched.len() ==>
            Q::dnext(cfg, behavior_of::<Q>(cfg, logs, sched)[k], behavior_of::<Q>(cfg, logs, sched)[k + 1]),
{
    let n = Q::n(cfg);
    let ns = nseg_seq::<Q>(cfg, logs);
    let z = zeros(n);
    assert forall|i: int| 0 <= i < z.len() implies #[trigger] z[i] <= ns[i] by {
        lemma_boundaries_basic::<Q>(logs[i]);
    }
    lemma_remaining_nonneg(ns, z, n);
    let fuel = remaining(ns, z, n) as nat;
    let sched = merge(ns, stamp, z, fuel);
    lemma_merge(ns, stamp, z, fuel);
    lemma_merge_complete(ns, stamp, z, fuel);
    assert forall|t: int| 0 <= t < sched.len() implies
        0 <= #[trigger] sched[t] < n && count(sched, sched[t], t) < nsegs::<Q>(logs[sched[t]]) by {
        let c = ctr(z, sched, t);
        lemma_pick(ns, stamp, c, n);
        assert(c[sched[t]] == count(sched, sched[t], t));
    }
    assert(sched_ok::<Q>(cfg, logs, sched));
    assert forall|t: int| 0 <= t < sched.len() implies
        #[trigger] sched[t] == pick(nseg_seq::<Q>(cfg, logs), stamp, ctr(zeros(Q::n(cfg)), sched, t), Q::n(cfg)) by {}
    assert(by_stamp::<Q>(cfg, logs, stamp, sched));
    lemma_admitted_upto::<Q>(cfg, logs, stamp, sched, sched.len() as int);
    assert(causal::<Q>(cfg, logs, sched));
    assert forall|i: int| 0 <= i < n implies #[trigger] count(sched, i, sched.len() as int) == nsegs::<Q>(logs[i]) by {
        assert(z[i] + count(sched, i, sched.len() as int) == ns[i]);
    }
    theorem_compose::<Q>(cfg, logs, sched);
    sched
}

// ---------------------------------------------------------------
// [A18-6] The stamps' schedule on its own, for any per-node item counts
// ---------------------------------------------------------------

/// The stamps' schedule over `ns[i]` items of each node `i` (segments, or events with environment
/// marks): the same merge `theorem_run` builds.
pub open spec fn stamp_sched(ns: Seq<int>, stamp: Seq<Seq<int>>) -> Seq<int> {
    merge(ns, stamp, zeros(ns.len() as int), remaining(ns, zeros(ns.len() as int), ns.len() as int) as nat)
}

/// C1 over item counts: a stamp per item, not decreasing along each node's items.
pub open spec fn stamps_ok(ns: Seq<int>, stamp: Seq<Seq<int>>) -> bool {
    &&& stamp.len() == ns.len()
    &&& forall|i: int| 0 <= i < ns.len() ==> 0 <= #[trigger] ns[i] && stamp[i].len() == ns[i]
    &&& forall|i: int, k1: int, k2: int| #![trigger stamp[i][k1], stamp[i][k2]]
            0 <= i < ns.len() && 0 <= k1 <= k2 < ns[i] ==> stamp[i][k1] <= stamp[i][k2]
}

/// The stamps' schedule runs every item once, each node's in order, and an item whose stamp is smaller
/// than that of the item a step runs has run before that step.
pub proof fn lemma_stamp_sched(ns: Seq<int>, stamp: Seq<Seq<int>>)
    requires stamps_ok(ns, stamp),
    ensures
        forall|t: int| 0 <= t < stamp_sched(ns, stamp).len() ==>
            0 <= #[trigger] stamp_sched(ns, stamp)[t] < ns.len()
            && count(stamp_sched(ns, stamp), stamp_sched(ns, stamp)[t], t) < ns[stamp_sched(ns, stamp)[t]],
        forall|i: int| 0 <= i < ns.len() ==>
            #[trigger] count(stamp_sched(ns, stamp), i, stamp_sched(ns, stamp).len() as int) == ns[i],
        forall|t: int, j: int, e1: int| #![trigger stamp_sched(ns, stamp)[t], stamp[j][e1]]
            0 <= t < stamp_sched(ns, stamp).len() && 0 <= j < ns.len() && 0 <= e1 < ns[j]
            && stamp[j][e1] < stamp[stamp_sched(ns, stamp)[t]][count(stamp_sched(ns, stamp), stamp_sched(ns, stamp)[t], t)]
            ==> count(stamp_sched(ns, stamp), j, t) > e1,
{
    let n = ns.len() as int;
    let z = zeros(n);
    assert forall|i: int| 0 <= i < z.len() implies #[trigger] z[i] <= ns[i] by {}
    lemma_remaining_nonneg(ns, z, n);
    let fuel = remaining(ns, z, n) as nat;
    let s = merge(ns, stamp, z, fuel);
    assert(s == stamp_sched(ns, stamp));
    lemma_merge(ns, stamp, z, fuel);
    lemma_merge_complete(ns, stamp, z, fuel);
    assert forall|t: int| 0 <= t < s.len() implies 0 <= #[trigger] s[t] < n && count(s, s[t], t) < ns[s[t]] by {
        let c = ctr(z, s, t);
        lemma_pick(ns, stamp, c, n);
        assert(c[s[t]] == count(s, s[t], t));
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] count(s, i, s.len() as int) == ns[i] by {
        assert(z[i] + count(s, i, s.len() as int) == ns[i]);
    }
    assert forall|t: int, j: int, e1: int| #![trigger s[t], stamp[j][e1]]
        0 <= t < s.len() && 0 <= j < n && 0 <= e1 < ns[j] && stamp[j][e1] < stamp[s[t]][count(s, s[t], t)]
        implies count(s, j, t) > e1 by {
        let c = ctr(z, s, t);
        lemma_pick(ns, stamp, c, n);
        lemma_count_nonneg(s, j, t);
        let i = s[t];
        assert(c[i] == count(s, i, t));
        if count(s, j, t) <= e1 {
            assert(c[j] == count(s, j, t));
            assert(c[j] < ns[j]);
            assert(before(stamp, i, c[i], j, c[j]));
            assert(stamp[j][c[j]] <= stamp[j][e1]);
        }
    }
}

} // verus!

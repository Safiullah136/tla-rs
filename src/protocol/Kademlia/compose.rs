//! [K4] Composition (docs/ghost-log/libp2p/roadmap.md K4): N certified ghost logs, interleaved by a schedule under
//! which the global clock never goes back and every consumed packet had been sent (and, with `Config::delta`, is
//! consumed in time), form a behavior of the distributed model (`dist.rs`). The distributed theorems of the spec
//! (`lifetime.rs`, `binding.rs`, `lookup.rs`, `global.rs`) then hold of the nodes the logs certify: for the port,
//! of N `Behaviour`s whose `inv` holds at every entry point boundary (`inv` contains `log_inv` and `fully_closed`).
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::dist::*;
use super::ghost_log::*;

verus! {

// ---------------------------------------------------------------------------------------------------
// Segments
// ---------------------------------------------------------------------------------------------------

/// The positions just after each `Close`, and 0: segment `k` is `log[b[k] .. b[k+1])`.
pub open spec fn boundaries(log: Seq<Entry>) -> Seq<int>
    decreases log.len(),
{
    if log.len() == 0 {
        seq![0int]
    } else if log.last() is Close {
        boundaries(log.drop_last()).push(log.len() as int)
    } else {
        boundaries(log.drop_last())
    }
}

/// The number of closed segments.
pub open spec fn nsegs(log: Seq<Entry>) -> int { boundaries(log).len() - 1 }

pub open spec fn seg_lo(log: Seq<Entry>, k: int) -> int { boundaries(log)[k] }

pub open spec fn seg_hi(log: Seq<Entry>, k: int) -> int { boundaries(log)[k + 1] }

/// The clock reading of segment `k`.
pub open spec fn seg_now(log: Seq<Entry>, k: int) -> nat {
    match log[seg_lo(log, k)] { Entry::Open { now, .. } => now, _ => 0 }
}

/// The packet segment `k` consumes, if any.
pub open spec fn seg_recv(log: Seq<Entry>, k: int) -> Option<Packet> {
    match log[seg_lo(log, k)] { Entry::Open { recv, .. } => recv, _ => None }
}

/// The spec step segment `k` closes as.
pub open spec fn seg_step(log: Seq<Entry>, k: int) -> Step {
    match log[seg_hi(log, k) - 1] { Entry::Close(step) => step, _ => arbitrary() }
}

/// The packets segment `k` sends.
pub open spec fn seg_sent(log: Seq<Entry>, k: int) -> Set<Packet> { sends(log, seg_lo(log, k), seg_hi(log, k) - 1) }

/// The node's state before and after segment `k`.
pub open spec fn seg_pre(id: PeerId, log: Seq<Entry>, k: int) -> Node { replay(id, log.take(seg_lo(log, k))) }

pub open spec fn seg_post(id: PeerId, log: Seq<Entry>, k: int) -> Node { replay(id, log.take(seg_hi(log, k) - 1)) }

/// The boundaries start at 0, lie in the log, end at the log's length when it is fully closed, and each but the first
/// follows a `Close`; after the last there is no `Close`.
#[verifier::spinoff_prover]
pub proof fn lemma_bnd_basic(log: Seq<Entry>)
    ensures
        boundaries(log).len() >= 1, boundaries(log)[0] == 0,
        forall|k: int| 0 < k < boundaries(log).len() ==> 1 <= #[trigger] boundaries(log)[k],
        fully_closed(log) ==> boundaries(log).last() == log.len(),
        forall|k: int| 0 <= k < boundaries(log).len() ==> 0 <= #[trigger] boundaries(log)[k] <= log.len(),
        forall|k: int| 0 < k < boundaries(log).len() ==> (#[trigger] log[boundaries(log)[k] - 1]) is Close,
        forall|t: int| boundaries(log).last() <= t < log.len() ==> !((#[trigger] log[t]) is Close),
    decreases log.len(),
{
    if log.len() > 0 {
        let dl = log.drop_last();
        lemma_bnd_basic(dl);
        let bd = boundaries(dl);
        let b = boundaries(log);
        if log.last() is Close {
            assert(b == bd.push(log.len() as int));
            assert forall|k: int| 0 < k < b.len() implies (#[trigger] log[b[k] - 1]) is Close by {
                if k < bd.len() { assert(log[bd[k] - 1] == dl[bd[k] - 1]); }
            }
        } else {
            assert(b == bd);
            assert forall|k: int| 0 < k < b.len() implies (#[trigger] log[b[k] - 1]) is Close by {
                assert(log[bd[k] - 1] == dl[bd[k] - 1]);
            }
            assert forall|t: int| b.last() <= t < log.len() implies !((#[trigger] log[t]) is Close) by {
                if t < dl.len() { assert(log[t] == dl[t]); }
            }
        }
    }
}

/// Consecutive boundaries increase, with no `Close` strictly before the second but at its last position.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_bnd_gap(log: Seq<Entry>)
    ensures
        forall|k: int| 0 <= k < boundaries(log).len() - 1 ==> #[trigger] boundaries(log)[k] < boundaries(log)[k + 1]
            && forall|t: int| boundaries(log)[k] <= t < boundaries(log)[k + 1] - 1 ==> !((#[trigger] log[t]) is Close),
    decreases log.len(),
{
    if log.len() > 0 {
        let dl = log.drop_last();
        lemma_bnd_gap(dl);
        lemma_bnd_basic(dl);
        let bd = boundaries(dl);
        let b = boundaries(log);
        if log.last() is Close {
            assert(b == bd.push(log.len() as int));
            assert forall|k: int| 0 <= k < b.len() - 1 implies #[trigger] b[k] < b[k + 1]
                && forall|t: int| b[k] <= t < b[k + 1] - 1 ==> !((#[trigger] log[t]) is Close) by {
                assert forall|t: int| b[k] <= t < b[k + 1] - 1 implies !((#[trigger] log[t]) is Close) by {
                    assert(log[t] == dl[t]);
                    if k + 1 == bd.len() { assert(b[k] == bd.last()); }
                }
            }
        } else {
            assert(b == bd);
            assert forall|k: int| 0 <= k < b.len() - 1 implies #[trigger] b[k] < b[k + 1]
                && forall|t: int| b[k] <= t < b[k + 1] - 1 ==> !((#[trigger] log[t]) is Close) by {
                assert forall|t: int| b[k] <= t < b[k + 1] - 1 implies !((#[trigger] log[t]) is Close) by {
                    assert(log[t] == dl[t]);
                }
            }
        }
    }
}

/// Segment `k` of a well-formed log is a segment in `ghost_log`'s sense, so `log_inv` makes it a spec step.
#[verifier::spinoff_prover]
pub proof fn lemma_seg(c: Config, id: PeerId, log: Seq<Entry>, k: int)
    requires log_inv(c, id, log), 0 <= k < nsegs(log),
    ensures
        seg(log, seg_lo(log, k), seg_hi(log, k) - 1),
        node_step(c, seg_now(log, k), seg_pre(id, log, k), seg_post(id, log, k), seg_recv(log, k), seg_sent(log, k),
            seg_step(log, k)),
        replay(id, log.take(seg_hi(log, k))) == seg_post(id, log, k),
{
    lemma_bnd_basic(log);
    lemma_bnd_gap(log);
    let b = boundaries(log);
    let lo = b[k];
    let hi = b[k + 1];
    assert(lo < hi);
    assert(log[hi - 1] is Close);
    // the segment opens at `lo`: the log's first entry, or the one after a `Close`
    if lo == 0 { assert(log[0] is Open); } else { assert(log[lo - 1] is Close); assert(log[lo] is Open); }
    assert forall|t: int| lo < t < hi - 1 implies !((#[trigger] log[t]) is Open) && !(log[t] is Close) by {
        assert(!(log[t - 1] is Close));
    }
    assert(seg(log, lo, hi - 1));
    assert(seg_ok(c, id, log, lo, hi - 1));
    assert(log.take(hi).drop_last() =~= log.take(hi - 1));
}

// ---------------------------------------------------------------------------------------------------
// The schedule and the fold
// ---------------------------------------------------------------------------------------------------

/// What a verified node certifies: its log satisfies `log_inv` with its index as its identity, and it is fully
/// closed (every entry point closes its segments). N such logs, one per node of the model.
pub open spec fn certs_ok(c: Config, logs: Seq<Seq<Entry>>) -> bool {
    &&& logs.len() == c.n
    &&& forall|i: int| 0 <= i < c.n ==> log_inv(c, i as nat, #[trigger] logs[i]) && fully_closed(logs[i])
}

/// How many of the first `k` schedule entries belong to node `i`: the segment node `i` runs next.
pub open spec fn count(sched: Seq<int>, i: int, k: int) -> int
    decreases k,
{
    if k <= 0 { 0int } else { count(sched, i, k - 1) + (if sched[k - 1] == i { 1int } else { 0int }) }
}

/// The clock reading of the `k`-th scheduled segment.
pub open spec fn now_at(logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> nat {
    seg_now(logs[sched[k]], count(sched, sched[k], k))
}

/// Every entry names a node with a segment left to run, and the clock readings never go back.
pub open spec fn sched_ok(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    &&& forall|k: int| 0 <= k < sched.len() ==> 0 <= #[trigger] sched[k] < c.n
            && count(sched, sched[k], k) < nsegs(logs[sched[k]])
    &&& forall|k: int| 0 < k < sched.len() ==> now_at(logs, sched, k - 1) <= #[trigger] now_at(logs, sched, k)
}

pub open spec fn ds_init(c: Config) -> DState {
    DState { now: 0, nodes: Seq::new(c.n, |i: int| init_node(i as nat)), net: Set::empty() }
}

/// The distributed state after the first `k` schedule entries.
pub open spec fn ds_at(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> DState
    decreases k,
{
    if k <= 0 {
        ds_init(c)
    } else {
        let d = ds_at(c, logs, sched, k - 1);
        let i = sched[k - 1];
        let j = count(sched, i, k - 1);
        DState {
            now: seg_now(logs[i], j),
            nodes: d.nodes.update(i, seg_post(i as nat, logs[i], j)),
            net: d.net + seg_sent(logs[i], j),
        }
    }
}

/// The environment: a segment that consumes a packet runs after the packet was sent, in time.
pub open spec fn causal(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==> match #[trigger] seg_recv(logs[sched[k]], count(sched, sched[k], k)) {
        Some(pkt) => ds_at(c, logs, sched, k).net.contains(pkt) && timely(c, now_at(logs, sched, k), pkt),
        None => true,
    }
}

/// Each schedule entry is two steps of the model: the clock moves to the segment's reading, then the node runs it.
pub open spec fn behavior_of(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<DState> {
    Seq::new((2 * sched.len() + 1) as nat, |m: int|
        if m % 2 == 0 { ds_at(c, logs, sched, m / 2) }
        else { DState { now: now_at(logs, sched, m / 2), ..ds_at(c, logs, sched, m / 2) } })
}

pub open spec fn steps_of(logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<DStep> {
    Seq::new((2 * sched.len()) as nat, |m: int|
        if m % 2 == 0 { DStep::Tick { t: now_at(logs, sched, m / 2) } }
        else {
            let k = m / 2;
            let i = sched[k];
            let j = count(sched, i, k);
            DStep::Node { p: i as nat, step: seg_step(logs[i], j), recv: seg_recv(logs[i], j), sent: seg_sent(logs[i], j) }
        })
}

pub proof fn lemma_count_bounds(sched: Seq<int>, i: int, k: int)
    requires 0 <= k <= sched.len(),
    ensures 0 <= count(sched, i, k) <= k,
    decreases k,
{
    if k > 0 { lemma_count_bounds(sched, i, k - 1); }
}

/// What the fold keeps: every node is its log replayed to the start of the segment it runs next.
pub open spec fn ds_props(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> bool {
    let d = ds_at(c, logs, sched, k);
    &&& d.nodes.len() == c.n
    &&& forall|i: int| 0 <= i < c.n ==> #[trigger] d.nodes[i] == replay(i as nat, logs[i].take(seg_lo(logs[i], count(sched, i, k))))
    &&& k > 0 ==> d.now == now_at(logs, sched, k - 1)
    &&& k == 0 ==> d.now == 0
}

#[verifier::spinoff_prover]
pub proof fn lemma_ds_props(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires certs_ok(c, logs), sched_ok(c, logs, sched), 0 <= k <= sched.len(),
    ensures ds_props(c, logs, sched, k),
    decreases k,
{
    if k == 0 {
        let d = ds_at(c, logs, sched, 0);
        assert forall|i: int| 0 <= i < c.n implies #[trigger] d.nodes[i] == replay(i as nat, logs[i].take(seg_lo(logs[i], count(sched, i, 0)))) by {
            lemma_bnd_basic(logs[i]);
            assert(logs[i].take(0) =~= Seq::<Entry>::empty());
        }
    } else {
        lemma_ds_props(c, logs, sched, k - 1);
        let i0 = sched[k - 1];
        let j = count(sched, i0, k - 1);
        lemma_count_bounds(sched, i0, k - 1);
        let d = ds_at(c, logs, sched, k);
        assert forall|i: int| 0 <= i < c.n implies #[trigger] d.nodes[i] == replay(i as nat, logs[i].take(seg_lo(logs[i], count(sched, i, k)))) by {
            if i == i0 {
                lemma_seg(c, i as nat, logs[i], j);
                assert(count(sched, i, k) == j + 1);
            } else {
                assert(count(sched, i, k) == count(sched, i, k - 1));
            }
        }
    }
}

/// The clock step of schedule entry `k`.
#[verifier::spinoff_prover]
proof fn lemma_tick_next(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires certs_ok(c, logs), sched_ok(c, logs, sched), 0 <= k < sched.len(),
    ensures next(c, behavior_of(c, logs, sched)[2 * k], behavior_of(c, logs, sched)[2 * k + 1], steps_of(logs, sched)[2 * k]),
{
    let b = behavior_of(c, logs, sched);
    let st = steps_of(logs, sched);
    lemma_ds_props(c, logs, sched, k);
    let d = ds_at(c, logs, sched, k);
    assert((2 * k) / 2 == k && (2 * k) % 2 == 0);
    assert((2 * k + 1) / 2 == k && (2 * k + 1) % 2 == 1);
    assert(b[2 * k] == d);
    assert(b[2 * k + 1] == (DState { now: now_at(logs, sched, k), ..d }));
    assert(st[2 * k] == (DStep::Tick { t: now_at(logs, sched, k) }));
    if k > 0 { assert(now_at(logs, sched, k - 1) <= now_at(logs, sched, k)); }
}

/// The node step of schedule entry `k`.
#[verifier::spinoff_prover]
proof fn lemma_node_next(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires certs_ok(c, logs), sched_ok(c, logs, sched), causal(c, logs, sched), 0 <= k < sched.len(),
    ensures next(c, behavior_of(c, logs, sched)[2 * k + 1], behavior_of(c, logs, sched)[2 * k + 2], steps_of(logs, sched)[2 * k + 1]),
{
    let b = behavior_of(c, logs, sched);
    let st = steps_of(logs, sched);
    lemma_ds_props(c, logs, sched, k);
    lemma_ds_props(c, logs, sched, k + 1);
    let d = ds_at(c, logs, sched, k);
    let i = sched[k];
    let j = count(sched, i, k);
    lemma_count_bounds(sched, i, k);
    assert((2 * k + 1) / 2 == k && (2 * k + 1) % 2 == 1);
    assert((2 * k + 2) / 2 == k + 1 && (2 * k + 2) % 2 == 0);
    assert(b[2 * k + 1] == (DState { now: now_at(logs, sched, k), ..d }));
    assert(b[2 * k + 2] == ds_at(c, logs, sched, k + 1));
    assert(st[2 * k + 1] == (DStep::Node { p: i as nat, step: seg_step(logs[i], j), recv: seg_recv(logs[i], j), sent: seg_sent(logs[i], j) }));
    lemma_seg(c, i as nat, logs[i], j);
    assert(d.nodes[i] == seg_pre(i as nat, logs[i], j));
    assert(ds_at(c, logs, sched, k + 1).nodes[i] == seg_post(i as nat, logs[i], j));
    assert(ds_at(c, logs, sched, k + 1).nodes == d.nodes.update(i, seg_post(i as nat, logs[i], j)));
}

/// THE COMPOSITION THEOREM: N certified ghost logs, interleaved by a schedule whose clock never goes back and under
/// which every consumed packet had been sent in time, form a behavior of the distributed Kademlia model.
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
        let k = m / 2;
        assert(m == 2 * k || m == 2 * k + 1) by (nonlinear_arith) requires k == m / 2, 0 <= m;
        assert(0 <= k < sched.len()) by (nonlinear_arith) requires k == m / 2, 0 <= m < 2 * sched.len();
        if m == 2 * k {
            lemma_tick_next(c, logs, sched, k);
        } else {
            lemma_node_next(c, logs, sched, k);
        }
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
    assert(b[2 * k] == ds_at(c, logs, sched, k));
    lemma_ds_props(c, logs, sched, k);
    super::binding::theorem_response_binding(c, b, steps_of(logs, sched), 2 * k, n, j);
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
    assert(b[2 * k] == ds_at(c, logs, sched, k));
    super::lifetime::theorem_finite_stays_finite(c, b, steps_of(logs, sched), 2 * k);
}

} // verus!

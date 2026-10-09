//! [N4] Composition (docs/ghost-log/smoltcp/roadmap.md §7 N4): two endpoints' ghost logs, merged into
//! one schedule of events, are a behavior of the two-endpoint model (`dist.rs`), so S1–S3
//! (`stream.rs`) hold for what the logs replay to at every point of the schedule.
//!
//! The schedule's premises are the network contract (NG-net, NG-host). Each event is a record of one
//! endpoint's log, in that log's order. Time does not go back. A segment an event receives was
//! emitted, with the same view, by an earlier event of the other endpoint. Each endpoint opens once:
//! one connection. Several incarnations are S4's, N0c.
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;
use super::dist::*;
use super::ghost_log::*;

verus! {

/// The records of endpoint `p`, in schedule order.
pub open spec fn proj(evs: Seq<(nat, Rec)>, p: nat) -> Seq<Rec>
    decreases evs.len(),
{
    if evs.len() == 0 { Seq::empty() } else {
        let prev = proj(evs.drop_last(), p);
        if evs.last().0 == p { prev.push(evs.last().1) } else { prev }
    }
}

/// Event `k` receives a segment the other endpoint emitted earlier.
pub open spec fn causal(evs: Seq<(nat, Rec)>, k: int) -> bool {
    evs[k].1.recv matches Some(seg) ==> exists|j: int| 0 <= j < k && evs[j].0 == other(evs[k].0)
        && #[trigger] evs[j].1.sent == Some(seg)
}

/// Event `k` opens the connection only from an endpoint that never opened.
pub open spec fn one_open(evs: Seq<(nat, Rec)>, k: int) -> bool {
    opens(evs[k].1.step) ==> replay(proj(evs.take(k), evs[k].0)).incarnation == 0
}

pub open spec fn schedule_ok(c: Config, evs: Seq<(nat, Rec)>) -> bool {
    &&& forall|k: int| 0 <= k < evs.len() ==> #[trigger] evs[k].0 < 2
    &&& log_inv(c, proj(evs, 0)) && log_inv(c, proj(evs, 1))
    &&& forall|j: int, k: int| 0 <= j < k < evs.len() ==> #[trigger] evs[j].1.now <= #[trigger] evs[k].1.now
    &&& forall|k: int| 0 <= k < evs.len() ==> #[trigger] causal(evs, k)
    &&& forall|k: int| 0 <= k < evs.len() ==> #[trigger] one_open(evs, k)
}

/// The model's state before event `k`.
pub open spec fn st_pre(evs: Seq<(nat, Rec)>, k: int) -> DState {
    DState {
        now: if k == 0 { 0 } else { evs[k - 1].1.now },
        eps: seq![replay(proj(evs.take(k), 0)), replay(proj(evs.take(k), 1))],
        net: net_at(evs, k),
    }
}

/// What the events before `k` emitted.
pub open spec fn net_at(evs: Seq<(nat, Rec)>, k: int) -> Set<Packet>
    decreases k,
{
    if k <= 0 { Set::empty() } else {
        let n = net_at(evs, k - 1);
        match evs[k - 1].1.sent {
            Some(seg) => n.insert(Packet { src: evs[k - 1].0, seg, sent_at: evs[k - 1].1.now }),
            None => n,
        }
    }
}

/// An emission before `k` is in flight at `k`.
pub proof fn lemma_net_at(evs: Seq<(nat, Rec)>, j: int, k: int, seg: Segment)
    requires 0 <= j < k, evs[j].1.sent == Some(seg),
    ensures net_at(evs, k).contains(Packet { src: evs[j].0, seg, sent_at: evs[j].1.now }),
    decreases k,
{
    if j < k - 1 { lemma_net_at(evs, j, k - 1, seg); }
}

/// The model's state after the clock moves to event `k`'s time.
pub open spec fn st_mid(evs: Seq<(nat, Rec)>, k: int) -> DState {
    DState { now: evs[k].1.now, ..st_pre(evs, k) }
}

/// The emission event `k`'s received segment comes from.
pub open spec fn src_of(evs: Seq<(nat, Rec)>, k: int) -> int {
    choose|j: int| 0 <= j < k && evs[j].0 == other(evs[k].0) && #[trigger] evs[j].1.sent == evs[k].1.recv
}

pub open spec fn ep_step(evs: Seq<(nat, Rec)>, k: int) -> DStep {
    let p = evs[k].0;
    let r = evs[k].1;
    DStep::Ep {
        p,
        step: r.step,
        recv: match r.recv { Some(seg) => Some(Packet { src: other(p), seg, sent_at: evs[src_of(evs, k)].1.now }), None => None },
        sent: match r.sent { Some(seg) => Some(Packet { src: p, seg, sent_at: r.now }), None => None },
    }
}

pub open spec fn beh(evs: Seq<(nat, Rec)>) -> Seq<DState> {
    Seq::new((2 * evs.len() + 1) as nat, |i: int| if i % 2 == 0 { st_pre(evs, i / 2) } else { st_mid(evs, i / 2) })
}

pub open spec fn beh_steps(evs: Seq<(nat, Rec)>) -> Seq<DStep> {
    Seq::new((2 * evs.len()) as nat, |i: int| if i % 2 == 0 { DStep::Tick { t: evs[i / 2].1.now } } else { ep_step(evs, i / 2) })
}

/// A prefix of a log keeps `log_inv`.
pub proof fn lemma_log_inv_prefix(c: Config, l: Seq<Rec>, n: int)
    requires log_inv(c, l), 0 <= n <= l.len(),
    ensures log_inv(c, l.take(n)),
{
    let a = l.take(n);
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] endpoint_step(c, a[i].now, replay(a.take(i)),
        a[i].post, a[i].recv, a[i].sent, a[i].step) by {
        assert(a.take(i) =~= l.take(i));
        assert(endpoint_step(c, l[i].now, replay(l.take(i)), l[i].post, l[i].recv, l[i].sent, l[i].step));
    }
    assert forall|i: int, j: int| 0 <= i < j < a.len() implies #[trigger] a[i].now <= #[trigger] a[j].now by {
        assert(l[i].now <= l[j].now);
    }
}

/// The schedule up to `k` projects to a prefix of the whole projection.
pub proof fn lemma_proj_prefix(evs: Seq<(nat, Rec)>, p: nat, k: int)
    requires 0 <= k <= evs.len(),
    ensures proj(evs.take(k), p).len() <= proj(evs, p).len(),
        proj(evs, p).take(proj(evs.take(k), p).len() as int) =~= proj(evs.take(k), p),
    decreases evs.len() - k,
{
    if k == evs.len() {
        assert(evs.take(k) =~= evs);
    } else {
        lemma_proj_prefix(evs, p, k + 1);
        assert(evs.take(k + 1).drop_last() =~= evs.take(k));
        assert(evs.take(k + 1).last() == evs[k]);
    }
}

/// One more event extends its endpoint's projection by its record.
pub proof fn lemma_proj_step(evs: Seq<(nat, Rec)>, p: nat, k: int)
    requires 0 <= k < evs.len(),
    ensures proj(evs.take(k + 1), p) == (if evs[k].0 == p { proj(evs.take(k), p).push(evs[k].1) } else { proj(evs.take(k), p) }),
{
    assert(evs.take(k + 1).drop_last() =~= evs.take(k));
    assert(evs.take(k + 1).last() == evs[k]);
}

/// The model takes event `k`.
pub proof fn lemma_event(c: Config, evs: Seq<(nat, Rec)>, k: int)
    requires schedule_ok(c, evs), 0 <= k < evs.len(),
    ensures next(c, st_pre(evs, k), st_mid(evs, k), DStep::Tick { t: evs[k].1.now }),
        next(c, st_mid(evs, k), st_pre(evs, k + 1), ep_step(evs, k)),
{
    let p = evs[k].0;
    let q = other(p);
    let r = evs[k].1;
    if k > 0 { assert(evs[k - 1].1.now <= evs[k].1.now); }
    lemma_proj_step(evs, p, k);
    lemma_proj_step(evs, q, k);
    // the step is the projection's next record
    let lp = proj(evs.take(k + 1), p);
    lemma_proj_prefix(evs, p, k + 1);
    lemma_log_inv_prefix(c, proj(evs, p), lp.len() as int);
    assert(p == 0 || p == 1);
    assert(log_inv(c, lp));
    let i = lp.len() - 1;
    assert(lp.take(i) =~= proj(evs.take(k), p));
    assert(lp[i] == r);
    assert(endpoint_step(c, r.now, replay(proj(evs.take(k), p)), r.post, r.recv, r.sent, r.step));
    assert(replay(lp) == r.post);
    let s = st_mid(evs, k);
    let s2 = st_pre(evs, k + 1);
    assert(s2.eps =~= s.eps.update(p as int, s2.eps[p as int]));
    // the received segment is in flight
    if let Some(seg) = r.recv {
        assert(causal(evs, k));
        let j = src_of(evs, k);
        let pk = Packet { src: q, seg, sent_at: evs[j].1.now };
        lemma_net_at(evs, j, k, seg);
        assert(s.net.contains(pk));
    }
    assert(one_open(evs, k));
}

/// The merged logs are a behavior of the two-endpoint model.
pub proof fn theorem_compose(c: Config, evs: Seq<(nat, Rec)>)
    requires schedule_ok(c, evs),
    ensures is_behavior(c, beh(evs), beh_steps(evs)),
        forall|k: int| 0 <= k <= evs.len() ==> #[trigger] beh(evs)[2 * k] == st_pre(evs, k),
{
    let b = beh(evs);
    let st = beh_steps(evs);
    assert(evs.take(0) =~= Seq::<(nat, Rec)>::empty());
    assert(b[0] == st_pre(evs, 0));
    assert(st_pre(evs, 0).eps[0] == init_endpoint() && st_pre(evs, 0).eps[1] == init_endpoint());
    assert forall|i: int| 0 <= i < st.len() implies #[trigger] next(c, b[i], b[i + 1], st[i]) by {
        let k = i / 2;
        lemma_event(c, evs, k);
        if i % 2 == 0 {
            assert(b[i] == st_pre(evs, k) && b[i + 1] == st_mid(evs, k));
        } else {
            assert((i + 1) / 2 == k + 1);
            assert(b[i] == st_mid(evs, k) && b[i + 1] == st_pre(evs, k + 1));
        }
    }
    assert forall|k: int| 0 <= k <= evs.len() implies #[trigger] b[2 * k] == st_pre(evs, k) by {
        assert((2 * k) % 2 == 0 && (2 * k) / 2 == k);
    }
}

/// S1–S3 between a receiver `y` and the sender `x`.
pub open spec fn streams_ok(y: Endpoint, x: Endpoint) -> bool {
    // S1: what the application read is a prefix of what the peer application wrote
    &&& y.consumed <= x.out.len() && y.app_in == x.out.subrange(0, y.consumed as int)
    // S2: what the peer counts as acknowledged was received, with the peer's value
    &&& forall|j: nat| j + 1 < x.una && j < x.out.len() ==> #[trigger] y.rcvd.contains_key(j) && y.rcvd[j] == x.out[j as int]
    // S3: after the peer's FIN, the received stream is exactly what the peer wrote
    &&& y.peer_fin matches Some(f) ==> x.fin_queued && f == x.out.len() && range(y.rcvd, 0, f) == x.out
}

/// S1–S3 at any point `k` of the schedule, for what the two logs replay to there.
pub proof fn theorem_compose_streams(c: Config, evs: Seq<(nat, Rec)>, k: int, p: nat)
    requires schedule_ok(c, evs), 0 <= k <= evs.len(), p < 2,
    ensures streams_ok(replay(proj(evs.take(k), p)), replay(proj(evs.take(k), other(p)))),
{
    theorem_compose(c, evs);
    let b = beh(evs);
    let st = beh_steps(evs);
    let i = 2 * k;
    assert(b[i] == st_pre(evs, k));
    assert(b[i].eps[p as int] == replay(proj(evs.take(k), p)));
    assert(b[i].eps[other(p) as int] == replay(proj(evs.take(k), other(p))));
    crate::protocol::Tcp::stream::theorem_s1_prefix(c, b, st, i, p);
    assert forall|j: nat| j + 1 < b[i].eps[other(p) as int].una && j < b[i].eps[other(p) as int].out.len()
        implies #[trigger] b[i].eps[p as int].rcvd.contains_key(j) && b[i].eps[p as int].rcvd[j] == b[i].eps[other(p) as int].out[j as int] by {
        assert(other(other(p)) == p);
        crate::protocol::Tcp::stream::theorem_s2_acked_received(c, b, st, i, other(p), j);
    }
    if let Some(f) = b[i].eps[p as int].peer_fin {
        crate::protocol::Tcp::stream::theorem_s3_clean_close(c, b, st, i, p, f);
    }
    let y = replay(proj(evs.take(k), p));
    let x = replay(proj(evs.take(k), other(p)));
    assert(y.consumed <= x.out.len() && y.app_in == x.out.subrange(0, y.consumed as int));
    assert(forall|j: nat| j + 1 < x.una && j < x.out.len() ==> #[trigger] y.rcvd.contains_key(j) && y.rcvd[j] == x.out[j as int]);
    assert(y.peer_fin matches Some(f) ==> x.fin_queued && f == x.out.len() && range(y.rcvd, 0, f) == x.out);
    assert(streams_ok(y, x));
}

} // verus!

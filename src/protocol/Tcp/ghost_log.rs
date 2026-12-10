//! [N3-2, N10-1] The ghost log of one endpoint, on the shared core (`protocol::ghost_log_core`,
//! `ghost_log_local`); docs/ghost-log/smoltcp/coupling.md §1.
//!
//! The records are the core's `Entry<TcpP>`. A segment opens with a `Tick`, writes the whole endpoint
//! in one `Set`, sends at most one segment (`Send` to the peer), and closes with a `Close` whose label
//! carries the spec step, the clock reading and the segment it consumed (`TcpLabel`: the received
//! segment lives in the label, where the core's `action_holds` sees it, as in kad's `KadLabel`).
//! `action_holds` is `endpoint_step`. A `Rec` describes one closed segment;
//! `rec_entries` lays it out as records, and `entries_of` a run of them. `log_inv` is the library's
//! `group_ok_from` (every closed segment one `endpoint_step`, well-formed, routed) on a fully closed log.
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry as CEntry, replay_from, fully_closed as cfully_closed,
    lemma_empty_log_refines_from, lemma_replay_from_push_set, lemma_replay_from_push_passive, sends_between,
    lemma_sends_between_push_send, lemma_sends_between_push_non_send};
use crate::protocol::ghost_log_local::{LocalInv, wf, group_ok_from, seg_state_from, seg_sends, seg_dsts_ok,
    lemma_group_open_from, lemma_group_set_from, lemma_group_send_from, lemma_group_close_from, lemma_routed_empty};

verus! {

/// One closed segment, as the port's proofs build it: the step, the time, the segment received, the
/// segment sent and the endpoint after it (`rec_entries` lays it out as records).
pub struct Rec {
    pub step: Step,
    pub now: nat,
    pub recv: Option<Segment>,
    pub sent: Option<Segment>,
    pub post: Endpoint,
}

/// `rs` is a run of steps from `s` at time `t0` or later.
pub open spec fn chain_ok(c: Config, s: Endpoint, t0: nat, rs: Seq<Rec>) -> bool
    decreases rs.len(),
{
    if rs.len() == 0 { true } else {
        &&& t0 <= rs[0].now
        &&& endpoint_step(c, rs[0].now, s, rs[0].post, rs[0].recv, rs[0].sent, rs[0].step)
        &&& chain_ok(c, rs[0].post, rs[0].now, rs.drop_first())
    }
}

/// The endpoint at the end of a run from `s`.
pub open spec fn run_end(s: Endpoint, rs: Seq<Rec>) -> Endpoint {
    if rs.len() == 0 { s } else { rs.last().post }
}

/// Two runs, the second from where the first ends, make one.
pub proof fn lemma_chain_concat(c: Config, s: Endpoint, t0: nat, rs1: Seq<Rec>, t1: nat, rs2: Seq<Rec>)
    requires chain_ok(c, s, t0, rs1), chain_ok(c, run_end(s, rs1), t1, rs2),
        rs1.len() > 0 ==> rs1.last().now <= t1, rs1.len() == 0 ==> t0 <= t1,
    ensures chain_ok(c, s, t0, rs1 + rs2),
    decreases rs1.len(),
{
    if rs1.len() == 0 {
        assert(rs1 + rs2 =~= rs2);
        if rs2.len() > 0 { assert(chain_ok(c, s, t1, rs2)); }
    } else {
        let tail = rs1.drop_first();
        assert((rs1 + rs2).drop_first() =~= tail + rs2);
        assert((rs1 + rs2)[0] == rs1[0]);
        if tail.len() > 0 { assert(tail.last() == rs1.last()); } else { assert(rs1.len() == 1); }
        lemma_chain_concat(c, rs1[0].post, rs1[0].now, tail, t1, rs2);
    }
}

/// The label of a closed segment: the spec step, the clock reading of the action and the segment it
/// consumed.
pub struct TcpLabel {
    pub step: Step,
    pub now: nat,
    pub recv: Option<Segment>,
}

/// A write: the whole endpoint.
pub enum Field {
    Ep(Endpoint),
}

/// The endpoint log's protocol, for the core.
pub struct TcpP;

/// The one segment a step sends, if any.
pub open spec fn opt_sent(sent: Seq<Segment>) -> Option<Segment> {
    if sent.len() == 0 { None } else { Some(sent[0]) }
}

impl LogProtocol for TcpP {
    type State = Endpoint;
    type Field = Field;
    type Value = ();
    type Label = TcpLabel;
    type Msg = Segment;
    type Consts = Config;
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }

    open spec fn init() -> Endpoint { init_endpoint() }
    open spec fn apply(s: Endpoint, f: Field, v: ()) -> Endpoint { match f { Field::Ep(e) => e } }
    open spec fn enabled(s: Endpoint, e: CEntry<Self>) -> bool { true }
    open spec fn action_holds(label: TcpLabel, s: Endpoint, s_: Endpoint, c: Config, sent: Seq<Segment>) -> bool {
        sent.len() <= 1 && endpoint_step(c, label.now, s, s_, label.recv, opt_sent(sent), label.step)
    }
    open spec fn init_ok(s: Endpoint, c: Config) -> bool { s == init_endpoint() }
    open spec fn next(s: Endpoint, s_: Endpoint, c: Config) -> bool {
        exists|now: nat, recv: Option<Segment>, sent: Option<Segment>, step: Step|
            #[trigger] endpoint_step(c, now, s, s_, recv, sent, step)
    }
    proof fn lemma_init_ok(c: Config) {
    }
    proof fn lemma_action_next(label: TcpLabel, s: Endpoint, s_: Endpoint, c: Config, sent: Seq<Segment>) {
        assert(endpoint_step(c, label.now, s, s_, label.recv, opt_sent(sent), label.step));
    }
}

/// The shape conditions, for the core: the segment a step consumed is in its label, so there is
/// nothing for `label_compatible` to pin; an endpoint has one peer, so routing is not a condition.
impl LocalInv for TcpP {
    open spec fn label_compatible(label: TcpLabel, trigger: Option<CEntry<Self>>) -> bool { true }
    open spec fn dst_ok(label: TcpLabel, trigger: Option<CEntry<Self>>, dst: int) -> bool { true }
}

/// A record of the endpoint's log.
pub type Entry = CEntry<TcpP>;

/// The destination of every `Send`: the peer.
pub open spec fn peer_dst() -> int { 1 }

pub open spec fn label_of(r: Rec) -> TcpLabel {
    TcpLabel { step: r.step, now: r.now, recv: r.recv }
}

/// One closed segment as records.
pub open spec fn rec_entries(r: Rec) -> Seq<Entry> {
    match r.sent {
        Some(seg) => seq![Entry::Tick, Entry::Set(Field::Ep(r.post), ()), Entry::Send(peer_dst(), seg), Entry::Close(label_of(r))],
        None => seq![Entry::Tick, Entry::Set(Field::Ep(r.post), ()), Entry::Close(label_of(r))],
    }
}

/// A run of closed segments as records.
pub open spec fn entries_of(rs: Seq<Rec>) -> Seq<Entry>
    decreases rs.len(),
{
    if rs.len() == 0 { Seq::<Entry>::empty() } else { rec_entries(rs[0]) + entries_of(rs.drop_first()) }
}

/// [experiment] The records of a run hold no mark.
pub proof fn lemma_entries_no_marks(rs: Seq<Rec>)
    ensures forall|k: int| 0 <= k < entries_of(rs).len() ==> !crate::protocol::ghost_log_core::is_mark::<TcpP>(#[trigger] entries_of(rs)[k]),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_entries_no_marks(rs.drop_first());
        let a = rec_entries(rs[0]);
        let b = entries_of(rs.drop_first());
        assert forall|k: int| 0 <= k < entries_of(rs).len() implies !crate::protocol::ghost_log_core::is_mark::<TcpP>(#[trigger] entries_of(rs)[k]) by {
            if k < a.len() { assert((a + b)[k] == a[k]); } else { assert((a + b)[k] == b[k - a.len()]); }
        }
    }
}

/// The endpoint the log replays to.
pub open spec fn replay(log: Seq<Entry>) -> Endpoint {
    replay_from::<TcpP>(init_endpoint(), log)
}

/// The time of the last closed segment (0 for the empty log).
pub open spec fn last_now(log: Seq<Entry>) -> nat {
    if log.len() == 0 { 0 } else { match log.last() { CEntry::Close(l) => l.now, _ => 0 } }
}

/// Every closed segment is one `endpoint_step` from what the log before it replays to; the log is
/// well-formed, routed and fully closed.
pub open spec fn log_inv(c: Config, log: Seq<Entry>) -> bool {
    &&& group_ok_from::<TcpP>(init_endpoint(), log, c)
    &&& cfully_closed::<TcpP>(log)
}

pub proof fn lemma_empty_log(c: Config)
    ensures log_inv(c, Seq::<Entry>::empty()), replay(Seq::<Entry>::empty()) == init_endpoint(),
        last_now(Seq::<Entry>::empty()) == 0,
{
    lemma_empty_log_refines_from::<TcpP>(init_endpoint(), c);
    lemma_routed_empty::<TcpP>();
    assert(wf::<TcpP>(Seq::<Entry>::empty()));
}

/// What a closed segment replays to, whatever came before it.
pub proof fn lemma_replay_rec(log: Seq<Entry>, r: Rec)
    ensures replay(log + rec_entries(r)) == r.post,
{
    let s0 = init_endpoint();
    let l1 = log.push(Entry::Tick);
    let l2 = l1.push(Entry::Set(Field::Ep(r.post), ()));
    lemma_replay_from_push_passive::<TcpP>(s0, log, Entry::Tick);
    lemma_replay_from_push_set::<TcpP>(s0, l1, Field::Ep(r.post), ());
    let l3 = match r.sent { Some(seg) => l2.push(Entry::Send(peer_dst(), seg)), None => l2 };
    if let Some(seg) = r.sent {
        lemma_replay_from_push_passive::<TcpP>(s0, l2, Entry::Send(peer_dst(), seg));
    }
    lemma_replay_from_push_passive::<TcpP>(s0, l3, Entry::Close(label_of(r)));
    assert(l3.push(Entry::Close(label_of(r))) =~= log + rec_entries(r));
}

/// Closing a segment that is a step of the spec keeps the invariant and moves the replay.
pub proof fn lemma_push(c: Config, log: Seq<Entry>, r: Rec)
    requires log_inv(c, log), last_now(log) <= r.now,
        endpoint_step(c, r.now, replay(log), r.post, r.recv, r.sent, r.step),
    ensures log_inv(c, log + rec_entries(r)), replay(log + rec_entries(r)) == r.post,
        last_now(log + rec_entries(r)) == r.now,
{
    let s0 = init_endpoint();
    let label = label_of(r);
    lemma_group_open_from::<TcpP>(s0, log, Entry::Tick, c);
    let l1 = log.push(Entry::Tick);
    lemma_group_set_from::<TcpP>(s0, l1, Field::Ep(r.post), (), c);
    let l2 = l1.push(Entry::Set(Field::Ep(r.post), ()));
    let l3 = match r.sent { Some(seg) => l2.push(Entry::Send(peer_dst(), seg)), None => l2 };
    if let Some(seg) = r.sent {
        lemma_group_send_from::<TcpP>(s0, l2, peer_dst(), seg, c);
        assert(seg_sends::<TcpP>(l3) =~= seq![seg]);
    } else {
        assert(seg_sends::<TcpP>(l3) =~= Seq::<Segment>::empty());
    }
    assert(seg_state_from::<TcpP>(s0, l3) == replay(log));
    assert(replay_from::<TcpP>(s0, l3) == r.post);
    assert(opt_sent(seg_sends::<TcpP>(l3)) == r.sent);
    assert(seg_dsts_ok::<TcpP>(l3, label));
    lemma_group_close_from::<TcpP>(s0, l3, label, c);
    assert(l3.push(Entry::Close(label)) =~= log + rec_entries(r));
}

/// The records of a run are those of its first segment, then the rest's.
pub proof fn lemma_entries_of_concat(a: Seq<Rec>, b: Seq<Rec>)
    ensures entries_of(a + b) == entries_of(a) + entries_of(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(entries_of(a) + entries_of(b) =~= entries_of(b));
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        assert((a + b)[0] == a[0]);
        lemma_entries_of_concat(a.drop_first(), b);
        assert(entries_of(a + b) =~= entries_of(a) + entries_of(b));
    }
}

/// The log extended by a run replays to where the run ends.
pub proof fn lemma_replay_concat(log: Seq<Entry>, rs: Seq<Rec>)
    ensures replay(log + entries_of(rs)) == run_end(replay(log), rs),
    decreases rs.len(),
{
    if rs.len() == 0 {
        assert(log + entries_of(rs) =~= log);
    } else {
        let l1 = log + rec_entries(rs[0]);
        lemma_replay_rec(log, rs[0]);
        lemma_replay_concat(l1, rs.drop_first());
        assert(log + entries_of(rs) =~= l1 + entries_of(rs.drop_first()));
        if rs.len() > 1 { assert(rs.drop_first().last() == rs.last()); }
    }
}

/// The time of a log extended by a non-empty run is its last segment's.
pub proof fn lemma_last_now_concat(log: Seq<Entry>, rs: Seq<Rec>)
    requires rs.len() > 0,
    ensures last_now(log + entries_of(rs)) == rs.last().now,
    decreases rs.len(),
{
    let l1 = log + rec_entries(rs[0]);
    if rs.len() == 1 {
        assert(rs.drop_first().len() == 0);
        assert(log + entries_of(rs) =~= l1);
        assert(l1.last() == Entry::Close(label_of(rs[0])));
    } else {
        lemma_last_now_concat(l1, rs.drop_first());
        assert(log + entries_of(rs) =~= l1 + entries_of(rs.drop_first()));
        assert(rs.drop_first().last() == rs.last());
    }
}

/// Closing a run of segments: the log grows by its records.
pub proof fn lemma_push_chain(c: Config, log: Seq<Entry>, rs: Seq<Rec>)
    requires log_inv(c, log), chain_ok(c, replay(log), last_now(log), rs),
    ensures log_inv(c, log + entries_of(rs)), replay(log + entries_of(rs)) == run_end(replay(log), rs),
        rs.len() > 0 ==> last_now(log + entries_of(rs)) == rs.last().now,
        rs.len() == 0 ==> log + entries_of(rs) == log,
    decreases rs.len(),
{
    if rs.len() == 0 {
        assert(log + entries_of(rs) =~= log);
    } else {
        lemma_push(c, log, rs[0]);
        let l1 = log + rec_entries(rs[0]);
        lemma_push_chain(c, l1, rs.drop_first());
        assert(log + entries_of(rs) =~= l1 + entries_of(rs.drop_first()));
        lemma_replay_concat(log, rs);
        lemma_last_now_concat(log, rs);
    }
}

// ---------------------------------------------------------------------------------------------------
// [N10-3] What an entry point's records say about its I/O
// ---------------------------------------------------------------------------------------------------

/// The log `l1` is `l0` extended by the records of the run `rs`.
pub open spec fn grows_by(l0: Seq<Entry>, l1: Seq<Entry>, rs: Seq<Rec>) -> bool {
    l1 == l0 + entries_of(rs)
}

/// The segment a record sends, as a sequence of at most one.
pub open spec fn sent_seq(r: Rec) -> Seq<Segment> {
    match r.sent { Some(seg) => seq![seg], None => Seq::<Segment>::empty() }
}

/// The segments a run sends, in order.
pub open spec fn rec_sends(rs: Seq<Rec>) -> Seq<Segment>
    decreases rs.len(),
{
    if rs.len() == 0 { Seq::<Segment>::empty() } else { sent_seq(rs[0]) + rec_sends(rs.drop_first()) }
}

/// No record of the run consumes a segment.
pub open spec fn no_recv(rs: Seq<Rec>) -> bool {
    forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).recv is None
}

/// The records of the run that consume a segment consume `seg`, and at least one does.
pub open spec fn consumes_seg(rs: Seq<Rec>, seg: Segment) -> bool {
    &&& forall|i: int| 0 <= i < rs.len() ==> ((#[trigger] rs[i]).recv is Some ==> rs[i].recv == Some(seg))
    &&& exists|i: int| 0 <= i < rs.len() && (#[trigger] rs[i]).recv == Some(seg)
}

/// The sends of a run of runs are the runs' sends.
pub proof fn lemma_rec_sends_concat(a: Seq<Rec>, b: Seq<Rec>)
    ensures rec_sends(a + b) == rec_sends(a) + rec_sends(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(rec_sends(a) + rec_sends(b) =~= rec_sends(b));
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        assert((a + b)[0] == a[0]);
        lemma_rec_sends_concat(a.drop_first(), b);
        assert(rec_sends(a + b) =~= rec_sends(a) + rec_sends(b));
    }
}

/// One closed segment's records add its send to the sends recorded from `lo` on.
proof fn lemma_sends_rec(log: Seq<Entry>, r: Rec, lo: int)
    requires 0 <= lo <= log.len(),
    ensures sends_between::<TcpP>(log + rec_entries(r), lo, (log + rec_entries(r)).len() as int)
        == sends_between::<TcpP>(log, lo, log.len() as int) + sent_seq(r),
{
    let l1 = log.push(Entry::Tick);
    let l2 = l1.push(Entry::Set(Field::Ep(r.post), ()));
    lemma_sends_between_push_non_send::<TcpP>(log, Entry::Tick, lo);
    lemma_sends_between_push_non_send::<TcpP>(l1, Entry::Set(Field::Ep(r.post), ()), lo);
    let l3 = match r.sent { Some(seg) => l2.push(Entry::Send(peer_dst(), seg)), None => l2 };
    if let Some(seg) = r.sent {
        lemma_sends_between_push_send::<TcpP>(l2, peer_dst(), seg, lo);
    }
    lemma_sends_between_push_non_send::<TcpP>(l3, Entry::Close(label_of(r)), lo);
    assert(l3.push(Entry::Close(label_of(r))) =~= log + rec_entries(r));
    assert(sends_between::<TcpP>(log, lo, log.len() as int) + sent_seq(r) =~= sends_between::<TcpP>(l3, lo, l3.len() as int));
}

/// The `Send` records a run adds to a log, from `lo` on, are the run's sends.
pub proof fn lemma_sends_entries(log: Seq<Entry>, rs: Seq<Rec>, lo: int)
    requires 0 <= lo <= log.len(),
    ensures sends_between::<TcpP>(log + entries_of(rs), lo, (log + entries_of(rs)).len() as int)
        == sends_between::<TcpP>(log, lo, log.len() as int) + rec_sends(rs),
    decreases rs.len(),
{
    if rs.len() == 0 {
        assert(log + entries_of(rs) =~= log);
        assert(sends_between::<TcpP>(log, lo, log.len() as int) + rec_sends(rs) =~= sends_between::<TcpP>(log, lo, log.len() as int));
    } else {
        let l1 = log + rec_entries(rs[0]);
        lemma_sends_rec(log, rs[0], lo);
        lemma_sends_entries(l1, rs.drop_first(), lo);
        assert(log + entries_of(rs) =~= l1 + entries_of(rs.drop_first()));
        assert(sends_between::<TcpP>(log, lo, log.len() as int) + rec_sends(rs)
            =~= (sends_between::<TcpP>(log, lo, log.len() as int) + sent_seq(rs[0])) + rec_sends(rs.drop_first()));
    }
}

/// [A24] Every segment `sends_between` lists is sent at a position of the range.
pub proof fn lemma_sends_between_from(log: Seq<Entry>, lo: int, hi: int, u: int)
    requires 0 <= lo, hi <= log.len(), 0 <= u < sends_between::<TcpP>(log, lo, hi).len(),
    ensures exists|t: int| lo <= t < hi && #[trigger] log[t] is Send && log[t]->Send_1 == sends_between::<TcpP>(log, lo, hi)[u],
    decreases hi - lo,
{
    let rest = sends_between::<TcpP>(log, lo, hi - 1);
    match log[hi - 1] {
        CEntry::Send(_, m) => {
            assert(sends_between::<TcpP>(log, lo, hi) == rest.push(m));
            if u < rest.len() {
                lemma_sends_between_from(log, lo, hi - 1, u);
                assert(rest.push(m)[u] == rest[u]);
            } else {
                assert(log[hi - 1] is Send && log[hi - 1]->Send_1 == rest.push(m)[u]);
            }
        },
        _ => {
            assert(sends_between::<TcpP>(log, lo, hi) == rest);
            lemma_sends_between_from(log, lo, hi - 1, u);
        },
    }
}

/// [A24] The segment the log's entry at `q` consumed: the `Close` of a record that received one.
pub open spec fn consumed_at(l: Seq<Entry>, q: int) -> Option<Segment> {
    if 0 <= q < l.len() { match l[q] { CEntry::Close(lab) => lab.recv, _ => Option::None } } else { Option::None }
}

/// [A24] A record's entries consume what it received, at its `Close`, and nothing before.
proof fn lemma_consumed_rec(l: Seq<Entry>, r: Rec)
    ensures
        forall|q: int| 0 <= q < l.len() ==> #[trigger] consumed_at(l + rec_entries(r), q) == consumed_at(l, q),
        forall|q: int| l.len() <= q < (l + rec_entries(r)).len() - 1 ==> #[trigger] consumed_at(l + rec_entries(r), q) is None,
        consumed_at(l + rec_entries(r), (l + rec_entries(r)).len() - 1) == r.recv,
        (l + rec_entries(r)).len() > l.len(),
{
    let e = rec_entries(r);
    let le = l + e;
    assert forall|q: int| 0 <= q < l.len() implies #[trigger] consumed_at(le, q) == consumed_at(l, q) by {
        assert(le[q] == l[q]);
    }
    assert forall|q: int| l.len() <= q < le.len() - 1 implies #[trigger] consumed_at(le, q) is None by {
        assert(le[q] == e[q - l.len()]);
    }
    assert(le[le.len() - 1] == e[e.len() - 1]);
}

/// [A24] What a run of records adds to a log consumes exactly what its records received: the log before it is
/// unchanged, every new consumption is a record's, and every record that received is consumed in it.
pub proof fn lemma_consumed_entries(l: Seq<Entry>, rs: Seq<Rec>)
    ensures
        forall|q: int| 0 <= q < l.len() ==> #[trigger] consumed_at(l + entries_of(rs), q) == consumed_at(l, q),
        forall|q: int| #![trigger consumed_at(l + entries_of(rs), q)] l.len() <= q && consumed_at(l + entries_of(rs), q) is Some
            ==> exists|i: int| 0 <= i < rs.len() && #[trigger] rs[i].recv == consumed_at(l + entries_of(rs), q),
        forall|i: int| #![trigger rs[i]] 0 <= i < rs.len() && rs[i].recv is Some
            ==> exists|q: int| l.len() <= q && #[trigger] consumed_at(l + entries_of(rs), q) == rs[i].recv,
    decreases rs.len(),
{
    let lr = l + entries_of(rs);
    if rs.len() == 0 {
        assert(lr =~= l);
    } else {
        let l1 = l + rec_entries(rs[0]);
        let rest = rs.drop_first();
        lemma_consumed_rec(l, rs[0]);
        lemma_consumed_entries(l1, rest);
        assert(lr =~= l1 + entries_of(rest));
        assert forall|q: int| 0 <= q < l.len() implies #[trigger] consumed_at(lr, q) == consumed_at(l, q) by {
            assert(consumed_at(l1 + entries_of(rest), q) == consumed_at(l1, q));
        }
        assert forall|q: int| #![trigger consumed_at(lr, q)] l.len() <= q && consumed_at(lr, q) is Some
            implies exists|i: int| 0 <= i < rs.len() && #[trigger] rs[i].recv == consumed_at(lr, q) by {
            if q < l1.len() {
                assert(consumed_at(l1 + entries_of(rest), q) == consumed_at(l1, q));
                assert(q == l1.len() - 1);
                assert(rs[0].recv == consumed_at(lr, q));
            } else {
                assert(consumed_at(l1 + entries_of(rest), q) is Some);
                let i1 = choose|i: int| 0 <= i < rest.len() && #[trigger] rest[i].recv == consumed_at(l1 + entries_of(rest), q);
                assert(rest[i1] == rs[i1 + 1]);
                assert(rs[i1 + 1].recv == consumed_at(lr, q));
            }
        }
        assert forall|i: int| #![trigger rs[i]] 0 <= i < rs.len() && rs[i].recv is Some
            implies exists|q: int| l.len() <= q && #[trigger] consumed_at(lr, q) == rs[i].recv by {
            if i == 0 {
                let q = l1.len() - 1;
                assert(consumed_at(l1 + entries_of(rest), q) == consumed_at(l1, q));
                assert(consumed_at(lr, q) == rs[i].recv);
            } else {
                assert(rest[i - 1] == rs[i]);
                let q = choose|q: int| l1.len() <= q && #[trigger] consumed_at(l1 + entries_of(rest), q) == rest[i - 1].recv;
                assert(consumed_at(lr, q) == rs[i].recv);
            }
        }
    }
}

/// IOMatch's reading of a call's records: the `Send` records a run adds to the log are its sends.
pub proof fn lemma_new_sends(log: Seq<Entry>, rs: Seq<Rec>)
    ensures sends_between::<TcpP>(log + entries_of(rs), log.len() as int, (log + entries_of(rs)).len() as int) == rec_sends(rs),
{
    lemma_sends_entries(log, rs, log.len() as int);
    assert(sends_between::<TcpP>(log, log.len() as int, log.len() as int) =~= Seq::<Segment>::empty());
    assert(Seq::<Segment>::empty() + rec_sends(rs) =~= rec_sends(rs));
}

/// A call that records nothing.
pub proof fn lemma_grows_nil(l0: Seq<Entry>)
    ensures grows_by(l0, l0, Seq::<Rec>::empty()), no_recv(Seq::<Rec>::empty()), rec_sends(Seq::<Rec>::empty()) == Seq::<Segment>::empty(),
{
    assert(l0 + entries_of(Seq::<Rec>::empty()) =~= l0);
}

/// A call's records, one more closed segment.
pub proof fn lemma_grows_push(l0: Seq<Entry>, l: Seq<Entry>, rs: Seq<Rec>, r: Rec)
    requires grows_by(l0, l, rs),
    ensures grows_by(l0, l + rec_entries(r), rs.push(r)),
        rec_sends(rs.push(r)) == rec_sends(rs) + sent_seq(r),
        no_recv(rs) && r.recv is None ==> no_recv(rs.push(r)),
{
    let one = seq![r];
    assert(rs.push(r) =~= rs + one);
    lemma_entries_of_concat(rs, one);
    assert(one.drop_first() =~= Seq::<Rec>::empty());
    assert(one[0] == r);
    assert(entries_of(one.drop_first()) == Seq::<Entry>::empty());
    assert(rec_entries(r) + Seq::<Entry>::empty() =~= rec_entries(r));
    assert(entries_of(one) =~= rec_entries(r));
    assert(l0 + entries_of(rs.push(r)) =~= l + rec_entries(r));
    lemma_rec_sends_concat(rs, one);
    assert(rec_sends(one.drop_first()) == Seq::<Segment>::empty());
    assert(sent_seq(r) + Seq::<Segment>::empty() =~= sent_seq(r));
    assert(rec_sends(one) =~= sent_seq(r));
    if no_recv(rs) && r.recv is None {
        assert forall|i: int| 0 <= i < rs.push(r).len() implies (#[trigger] rs.push(r)[i]).recv is None by {
            if i < rs.len() { assert(rs.push(r)[i] == rs[i]); }
        }
    }
}

/// Two calls' records, one after the other.
pub proof fn lemma_grows_concat(l0: Seq<Entry>, l1: Seq<Entry>, l2: Seq<Entry>, a: Seq<Rec>, b: Seq<Rec>)
    requires grows_by(l0, l1, a), grows_by(l1, l2, b),
    ensures grows_by(l0, l2, a + b), rec_sends(a + b) == rec_sends(a) + rec_sends(b),
        no_recv(a) && no_recv(b) ==> no_recv(a + b),
{
    lemma_entries_of_concat(a, b);
    assert(l0 + entries_of(a + b) =~= (l0 + entries_of(a)) + entries_of(b));
    lemma_rec_sends_concat(a, b);
    if no_recv(a) && no_recv(b) {
        assert forall|i: int| 0 <= i < (a + b).len() implies (#[trigger] (a + b)[i]).recv is None by {
            if i < a.len() { assert((a + b)[i] == a[i]); } else { assert((a + b)[i] == b[i - a.len()]); }
        }
    }
}

/// [N10-3] An application call's I/O on the network: its records consume no segment and send none.
#[verifier::opaque]
pub open spec fn app_recs(l0: Seq<Entry>, l1: Seq<Entry>) -> bool {
    exists|rs: Seq<Rec>| #[trigger] grows_by(l0, l1, rs) && no_recv(rs) && rec_sends(rs) == Seq::<Segment>::empty()
}

/// A run that neither receives nor sends sends nothing.
proof fn lemma_rec_sends_none(rs: Seq<Rec>)
    requires forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).sent is None,
    ensures rec_sends(rs) == Seq::<Segment>::empty(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        assert forall|i: int| 0 <= i < rs.drop_first().len() implies (#[trigger] rs.drop_first()[i]).sent is None by {
            assert(rs.drop_first()[i] == rs[i + 1]);
        }
        lemma_rec_sends_none(rs.drop_first());
        assert(rs[0].sent is None);
        assert(rec_sends(rs) =~= Seq::<Segment>::empty());
    }
}

/// A call that records nothing has no network I/O.
pub proof fn lemma_app_none(l0: Seq<Entry>)
    ensures app_recs(l0, l0),
{
    reveal(app_recs);
    lemma_grows_nil(l0);
}

/// A call that records a run with no receptions and no sends has no network I/O.
pub proof fn lemma_app_recs(l0: Seq<Entry>, rs: Seq<Rec>)
    requires forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).recv is None && rs[i].sent is None,
    ensures app_recs(l0, l0 + entries_of(rs)), grows_by(l0, l0 + entries_of(rs), rs),
{
    reveal(app_recs);
    lemma_rec_sends_none(rs);
    assert(no_recv(rs));
    assert(grows_by(l0, l0 + entries_of(rs), rs));
}

/// A call that records one such segment.
pub proof fn lemma_app_one(l0: Seq<Entry>, x: Rec)
    requires x.recv is None, x.sent is None,
    ensures app_recs(l0, l0 + rec_entries(x)), grows_by(l0, l0 + rec_entries(x), seq![x]),
{
    let one = seq![x];
    assert(one.drop_first() =~= Seq::<Rec>::empty());
    assert(one[0] == x);
    assert(entries_of(one.drop_first()) == Seq::<Entry>::empty());
    assert(rec_entries(x) + Seq::<Entry>::empty() =~= rec_entries(x));
    assert(entries_of(one) =~= rec_entries(x));
    lemma_app_recs(l0, one);
}

} // verus!

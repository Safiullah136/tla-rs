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
    lemma_empty_log_refines_from, lemma_replay_from_push_set, lemma_replay_from_push_passive};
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

} // verus!

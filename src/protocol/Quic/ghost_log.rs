//! [Q3-1] The ghost log of one QUIC endpoint's stream layer, on the shared core (`protocol::ghost_log_core`,
//! `ghost_log_local`), as TCP's (`protocol::Tcp::ghost_log`); docs/ghost-log/quinn/coupling.md §1.
//!
//! The records are the core's `Entry<QuicP>`. A segment opens with a `Tick`, writes the whole endpoint in one `Set`,
//! emits at most one frame (`Send` to the peer), and closes with a `Close` whose label carries the spec step and the
//! frame it consumed (`QuicLabel`). `action_holds` is `endpoint_step`. The QUIC spec has no clock, so neither do the
//! records. The initial endpoint depends on the transport parameters, so the log replays from a given `s0` (the
//! library's `_from` forms); `init_ok` says that `s0` is a fresh endpoint.
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry as CEntry, replay_from, fully_closed as cfully_closed,
    lemma_empty_log_refines_from, lemma_replay_from_push_set, lemma_replay_from_push_passive, sends_between,
    lemma_sends_between_push_send, lemma_sends_between_push_non_send};
use crate::protocol::ghost_log_local::{LocalInv, wf, group_ok_from, seg_state_from, seg_sends, seg_dsts_ok,
    lemma_group_open_from, lemma_group_set_from, lemma_group_send_from, lemma_group_close_from, lemma_routed_empty};

verus! {

/// One closed segment, as the port's proofs build it: the step, the frame received, the frame emitted and the
/// endpoint after it (`rec_entries` lays it out as records).
pub struct Rec {
    pub step: Step,
    pub recv: Option<Frame>,
    pub sent: Option<Frame>,
    pub post: Endpoint,
}

/// `rs` is a run of steps from `s`.
pub open spec fn chain_ok(c: Config, s: Endpoint, rs: Seq<Rec>) -> bool
    decreases rs.len(),
{
    if rs.len() == 0 { true } else {
        &&& endpoint_step(c, s, rs[0].post, rs[0].recv, rs[0].sent, rs[0].step)
        &&& chain_ok(c, rs[0].post, rs.drop_first())
    }
}

/// The endpoint at the end of a run from `s`.
pub open spec fn run_end(s: Endpoint, rs: Seq<Rec>) -> Endpoint {
    if rs.len() == 0 { s } else { rs.last().post }
}

/// Two runs, the second from where the first ends, make one.
pub proof fn lemma_chain_concat(c: Config, s: Endpoint, rs1: Seq<Rec>, rs2: Seq<Rec>)
    requires chain_ok(c, s, rs1), chain_ok(c, run_end(s, rs1), rs2),
    ensures chain_ok(c, s, rs1 + rs2),
    decreases rs1.len(),
{
    if rs1.len() == 0 {
        assert(rs1 + rs2 =~= rs2);
    } else {
        let tail = rs1.drop_first();
        assert((rs1 + rs2).drop_first() =~= tail + rs2);
        assert((rs1 + rs2)[0] == rs1[0]);
        if tail.len() > 0 { assert(tail.last() == rs1.last()); } else { assert(rs1.len() == 1); }
        lemma_chain_concat(c, rs1[0].post, tail, rs2);
    }
}

/// The label of a closed segment: the spec step and the frame it consumed.
pub struct QuicLabel {
    pub step: Step,
    pub recv: Option<Frame>,
}

/// A write: the whole endpoint.
pub enum Field {
    Ep(Endpoint),
}

/// The endpoint log's protocol, for the core.
pub struct QuicP;

/// The one frame a step emits, if any.
pub open spec fn opt_sent(sent: Seq<Frame>) -> Option<Frame> {
    if sent.len() == 0 { None } else { Some(sent[0]) }
}

/// An endpoint before any stream, for some transport parameters.
pub open spec fn fresh_endpoint(s: Endpoint) -> bool {
    exists|me: Side, ll: DirPair, rl: DirPair, w: nat, pmd: nat| s == #[trigger] init_endpoint(me, ll, rl, w, pmd)
}

impl LogProtocol for QuicP {
    type State = Endpoint;
    type Field = Field;
    type Value = ();
    type Label = QuicLabel;
    type Msg = Frame;
    type Consts = Config;
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }

    /// A representative fresh endpoint; the port's log replays from the actual one (`replay`).
    open spec fn init() -> Endpoint {
        init_endpoint(Side::Client, DirPair { bi: 0, uni: 0 }, DirPair { bi: 0, uni: 0 }, 0, 0)
    }
    open spec fn apply(s: Endpoint, f: Field, v: ()) -> Endpoint { match f { Field::Ep(e) => e } }
    open spec fn enabled(s: Endpoint, e: CEntry<Self>) -> bool { true }
    open spec fn action_holds(label: QuicLabel, s: Endpoint, s_: Endpoint, c: Config, sent: Seq<Frame>) -> bool {
        sent.len() <= 1 && endpoint_step(c, s, s_, label.recv, opt_sent(sent), label.step)
    }
    open spec fn init_ok(s: Endpoint, c: Config) -> bool { fresh_endpoint(s) }
    open spec fn next(s: Endpoint, s_: Endpoint, c: Config) -> bool {
        exists|recv: Option<Frame>, sent: Option<Frame>, step: Step| #[trigger] endpoint_step(c, s, s_, recv, sent, step)
    }
    proof fn lemma_init_ok(c: Config) {
        assert(Self::init() == init_endpoint(Side::Client, DirPair { bi: 0, uni: 0 }, DirPair { bi: 0, uni: 0 }, 0, 0));
    }
    proof fn lemma_action_next(label: QuicLabel, s: Endpoint, s_: Endpoint, c: Config, sent: Seq<Frame>) {
        assert(endpoint_step(c, s, s_, label.recv, opt_sent(sent), label.step));
    }
}

/// The shape conditions, for the core: the frame a step consumed is in its label, so there is nothing for
/// `label_compatible` to pin; an endpoint has one peer, so routing is not a condition.
impl LocalInv for QuicP {
    open spec fn label_compatible(label: QuicLabel, trigger: Option<CEntry<Self>>) -> bool { true }
    open spec fn dst_ok(label: QuicLabel, trigger: Option<CEntry<Self>>, dst: int) -> bool { true }
}

/// A record of the endpoint's log.
pub type Entry = CEntry<QuicP>;

/// The destination of every `Send`: the peer.
pub open spec fn peer_dst() -> int { 1 }

pub open spec fn label_of(r: Rec) -> QuicLabel {
    QuicLabel { step: r.step, recv: r.recv }
}

/// One closed segment as records.
pub open spec fn rec_entries(r: Rec) -> Seq<Entry> {
    match r.sent {
        Some(f) => seq![Entry::Tick, Entry::Set(Field::Ep(r.post), ()), Entry::Send(peer_dst(), f), Entry::Close(label_of(r))],
        None => seq![Entry::Tick, Entry::Set(Field::Ep(r.post), ()), Entry::Close(label_of(r))],
    }
}

/// A run of closed segments as records.
pub open spec fn entries_of(rs: Seq<Rec>) -> Seq<Entry>
    decreases rs.len(),
{
    if rs.len() == 0 { Seq::<Entry>::empty() } else { rec_entries(rs[0]) + entries_of(rs.drop_first()) }
}

/// The endpoint the log replays to from `s0`.
pub open spec fn replay(s0: Endpoint, log: Seq<Entry>) -> Endpoint {
    replay_from::<QuicP>(s0, log)
}

/// Every closed segment is one `endpoint_step` from what the log before it replays to (from `s0`); the log is
/// well-formed, routed and fully closed.
pub open spec fn log_inv(c: Config, s0: Endpoint, log: Seq<Entry>) -> bool {
    &&& group_ok_from::<QuicP>(s0, log, c)
    &&& cfully_closed::<QuicP>(log)
}

pub proof fn lemma_empty_log(c: Config, s0: Endpoint)
    ensures log_inv(c, s0, Seq::<Entry>::empty()), replay(s0, Seq::<Entry>::empty()) == s0,
{
    lemma_empty_log_refines_from::<QuicP>(s0, c);
    lemma_routed_empty::<QuicP>();
    assert(wf::<QuicP>(Seq::<Entry>::empty()));
}

/// What a closed segment replays to, whatever came before it.
pub proof fn lemma_replay_rec(s0: Endpoint, log: Seq<Entry>, r: Rec)
    ensures replay(s0, log + rec_entries(r)) == r.post,
{
    let l1 = log.push(Entry::Tick);
    let l2 = l1.push(Entry::Set(Field::Ep(r.post), ()));
    lemma_replay_from_push_passive::<QuicP>(s0, log, Entry::Tick);
    lemma_replay_from_push_set::<QuicP>(s0, l1, Field::Ep(r.post), ());
    let l3 = match r.sent { Some(f) => l2.push(Entry::Send(peer_dst(), f)), None => l2 };
    if let Some(f) = r.sent {
        lemma_replay_from_push_passive::<QuicP>(s0, l2, Entry::Send(peer_dst(), f));
    }
    lemma_replay_from_push_passive::<QuicP>(s0, l3, Entry::Close(label_of(r)));
    assert(l3.push(Entry::Close(label_of(r))) =~= log + rec_entries(r));
}

/// Closing a segment that is a step of the spec keeps the invariant and moves the replay.
pub proof fn lemma_push(c: Config, s0: Endpoint, log: Seq<Entry>, r: Rec)
    requires log_inv(c, s0, log), endpoint_step(c, replay(s0, log), r.post, r.recv, r.sent, r.step),
    ensures log_inv(c, s0, log + rec_entries(r)), replay(s0, log + rec_entries(r)) == r.post,
{
    let label = label_of(r);
    lemma_group_open_from::<QuicP>(s0, log, Entry::Tick, c);
    let l1 = log.push(Entry::Tick);
    lemma_group_set_from::<QuicP>(s0, l1, Field::Ep(r.post), (), c);
    let l2 = l1.push(Entry::Set(Field::Ep(r.post), ()));
    let l3 = match r.sent { Some(f) => l2.push(Entry::Send(peer_dst(), f)), None => l2 };
    if let Some(f) = r.sent {
        lemma_group_send_from::<QuicP>(s0, l2, peer_dst(), f, c);
        assert(seg_sends::<QuicP>(l3) =~= seq![f]);
    } else {
        assert(seg_sends::<QuicP>(l3) =~= Seq::<Frame>::empty());
    }
    assert(seg_state_from::<QuicP>(s0, l3) == replay(s0, log));
    assert(replay_from::<QuicP>(s0, l3) == r.post);
    assert(opt_sent(seg_sends::<QuicP>(l3)) == r.sent);
    assert(seg_dsts_ok::<QuicP>(l3, label));
    lemma_group_close_from::<QuicP>(s0, l3, label, c);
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
pub proof fn lemma_replay_concat(s0: Endpoint, log: Seq<Entry>, rs: Seq<Rec>)
    ensures replay(s0, log + entries_of(rs)) == run_end(replay(s0, log), rs),
    decreases rs.len(),
{
    if rs.len() == 0 {
        assert(log + entries_of(rs) =~= log);
    } else {
        let l1 = log + rec_entries(rs[0]);
        lemma_replay_rec(s0, log, rs[0]);
        lemma_replay_concat(s0, l1, rs.drop_first());
        assert(log + entries_of(rs) =~= l1 + entries_of(rs.drop_first()));
        if rs.len() > 1 { assert(rs.drop_first().last() == rs.last()); }
    }
}

/// Closing a run of segments: the log grows by its records.
pub proof fn lemma_push_chain(c: Config, s0: Endpoint, log: Seq<Entry>, rs: Seq<Rec>)
    requires log_inv(c, s0, log), chain_ok(c, replay(s0, log), rs),
    ensures log_inv(c, s0, log + entries_of(rs)), replay(s0, log + entries_of(rs)) == run_end(replay(s0, log), rs),
        rs.len() == 0 ==> log + entries_of(rs) == log,
    decreases rs.len(),
{
    if rs.len() == 0 {
        assert(log + entries_of(rs) =~= log);
    } else {
        lemma_push(c, s0, log, rs[0]);
        let l1 = log + rec_entries(rs[0]);
        lemma_push_chain(c, s0, l1, rs.drop_first());
        assert(log + entries_of(rs) =~= l1 + entries_of(rs.drop_first()));
        lemma_replay_concat(s0, log, rs);
    }
}

// ---------------------------------------------------------------------------------------------------
// [Q3-7] What an entry point's records say about its I/O
// ---------------------------------------------------------------------------------------------------

/// The log `l1` is `l0` extended by the records of the run `rs`.
pub open spec fn grows_by(l0: Seq<Entry>, l1: Seq<Entry>, rs: Seq<Rec>) -> bool {
    l1 == l0 + entries_of(rs)
}

/// The segment a record sends, as a sequence of at most one.
pub open spec fn sent_seq(r: Rec) -> Seq<Frame> {
    match r.sent { Some(seg) => seq![seg], None => Seq::<Frame>::empty() }
}

/// The segments a run sends, in order.
pub open spec fn rec_sends(rs: Seq<Rec>) -> Seq<Frame>
    decreases rs.len(),
{
    if rs.len() == 0 { Seq::<Frame>::empty() } else { sent_seq(rs[0]) + rec_sends(rs.drop_first()) }
}

/// No record of the run consumes a segment.
pub open spec fn no_recv(rs: Seq<Rec>) -> bool {
    forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).recv is None
}

/// The records of the run that consume a frame consume `f`, and at least one does.
pub open spec fn consumes_frame(rs: Seq<Rec>, f: Frame) -> bool {
    &&& forall|i: int| 0 <= i < rs.len() ==> ((#[trigger] rs[i]).recv is Some ==> rs[i].recv == Some(f))
    &&& exists|i: int| 0 <= i < rs.len() && (#[trigger] rs[i]).recv == Some(f)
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
    ensures sends_between::<QuicP>(log + rec_entries(r), lo, (log + rec_entries(r)).len() as int)
        == sends_between::<QuicP>(log, lo, log.len() as int) + sent_seq(r),
{
    let l1 = log.push(Entry::Tick);
    let l2 = l1.push(Entry::Set(Field::Ep(r.post), ()));
    lemma_sends_between_push_non_send::<QuicP>(log, Entry::Tick, lo);
    lemma_sends_between_push_non_send::<QuicP>(l1, Entry::Set(Field::Ep(r.post), ()), lo);
    let l3 = match r.sent { Some(seg) => l2.push(Entry::Send(peer_dst(), seg)), None => l2 };
    if let Some(seg) = r.sent {
        lemma_sends_between_push_send::<QuicP>(l2, peer_dst(), seg, lo);
    }
    lemma_sends_between_push_non_send::<QuicP>(l3, Entry::Close(label_of(r)), lo);
    assert(l3.push(Entry::Close(label_of(r))) =~= log + rec_entries(r));
    assert(sends_between::<QuicP>(log, lo, log.len() as int) + sent_seq(r) =~= sends_between::<QuicP>(l3, lo, l3.len() as int));
}

/// The `Send` records a run adds to a log, from `lo` on, are the run's sends.
pub proof fn lemma_sends_entries(log: Seq<Entry>, rs: Seq<Rec>, lo: int)
    requires 0 <= lo <= log.len(),
    ensures sends_between::<QuicP>(log + entries_of(rs), lo, (log + entries_of(rs)).len() as int)
        == sends_between::<QuicP>(log, lo, log.len() as int) + rec_sends(rs),
    decreases rs.len(),
{
    if rs.len() == 0 {
        assert(log + entries_of(rs) =~= log);
        assert(sends_between::<QuicP>(log, lo, log.len() as int) + rec_sends(rs) =~= sends_between::<QuicP>(log, lo, log.len() as int));
    } else {
        let l1 = log + rec_entries(rs[0]);
        lemma_sends_rec(log, rs[0], lo);
        lemma_sends_entries(l1, rs.drop_first(), lo);
        assert(log + entries_of(rs) =~= l1 + entries_of(rs.drop_first()));
        assert(sends_between::<QuicP>(log, lo, log.len() as int) + rec_sends(rs)
            =~= (sends_between::<QuicP>(log, lo, log.len() as int) + sent_seq(rs[0])) + rec_sends(rs.drop_first()));
    }
}

/// IOMatch's reading of a call's records: the `Send` records a run adds to the log are its sends.
pub proof fn lemma_new_sends(log: Seq<Entry>, rs: Seq<Rec>)
    ensures sends_between::<QuicP>(log + entries_of(rs), log.len() as int, (log + entries_of(rs)).len() as int) == rec_sends(rs),
{
    lemma_sends_entries(log, rs, log.len() as int);
    assert(sends_between::<QuicP>(log, log.len() as int, log.len() as int) =~= Seq::<Frame>::empty());
    assert(Seq::<Frame>::empty() + rec_sends(rs) =~= rec_sends(rs));
}

/// A call that records nothing.
pub proof fn lemma_grows_nil(l0: Seq<Entry>)
    ensures grows_by(l0, l0, Seq::<Rec>::empty()), no_recv(Seq::<Rec>::empty()), rec_sends(Seq::<Rec>::empty()) == Seq::<Frame>::empty(),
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
    assert(rec_sends(one.drop_first()) == Seq::<Frame>::empty());
    assert(sent_seq(r) + Seq::<Frame>::empty() =~= sent_seq(r));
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

/// [Q3-7] An application call's I/O on the network: its records consume no segment and send none.
#[verifier::opaque]
pub open spec fn app_recs(l0: Seq<Entry>, l1: Seq<Entry>) -> bool {
    exists|rs: Seq<Rec>| #[trigger] grows_by(l0, l1, rs) && no_recv(rs) && rec_sends(rs) == Seq::<Frame>::empty()
}

/// A run that neither receives nor sends sends nothing.
proof fn lemma_rec_sends_none(rs: Seq<Rec>)
    requires forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).sent is None,
    ensures rec_sends(rs) == Seq::<Frame>::empty(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        assert forall|i: int| 0 <= i < rs.drop_first().len() implies (#[trigger] rs.drop_first()[i]).sent is None by {
            assert(rs.drop_first()[i] == rs[i + 1]);
        }
        lemma_rec_sends_none(rs.drop_first());
        assert(rs[0].sent is None);
        assert(rec_sends(rs) =~= Seq::<Frame>::empty());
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

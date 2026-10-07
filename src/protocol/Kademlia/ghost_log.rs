//! [K3-1] The ghost log of one Kademlia node (docs/ghost-log/libp2p/coupling.md §1), spec side, proved
//! once and blind to the port.
//!
//! A log is a sequence of segments. A segment opens with `Open` (the clock reading of the action and the
//! packet it consumes, if any), records the fields it changes (`Set`, a whole field at a time) and the
//! packets it sends (`Send`), and closes with `Close`, labelled with the spec step it takes. `replay` folds
//! the `Set`s over `init_node`. `log_inv` says that the log alternates properly and that every closed
//! segment is one `node_step`; the segment in progress is unconstrained. The lemmas below are what the
//! port's instrumentation calls: an empty log satisfies `log_inv`; opening, setting and sending keep it;
//! closing keeps it when the open segment is a `node_step`.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::routing::*;

verus! {

/// One field of `Node`, with its new value. `id` never changes.
pub enum Field {
    Store(Map<Key, Record>),
    Providers(Map<(Key, PeerId), ProviderEntry>),
    Provided(Map<Key, Set<Addr>>),
    NextSeq(nat),
    Pending(Map<nat, Request>),
    Issued(Map<nat, Request>),
    NextQuery(nat),
    Queries(Map<QueryId, Query>),
    Outputs(Seq<Output>),
    Table(Map<nat, Bucket>),
    Manual(Set<PeerId>),
}

pub enum Entry {
    Open { now: nat, recv: Option<Packet> },
    Set(Field),
    Send(Packet),
    Close(Step),
}

pub open spec fn apply_set(s: Node, f: Field) -> Node {
    match f {
        Field::Store(v) => Node { store: v, ..s },
        Field::Providers(v) => Node { providers: v, ..s },
        Field::Provided(v) => Node { provided: v, ..s },
        Field::NextSeq(v) => Node { next_seq: v, ..s },
        Field::Pending(v) => Node { pending: v, ..s },
        Field::Issued(v) => Node { issued: v, ..s },
        Field::NextQuery(v) => Node { next_query: v, ..s },
        Field::Queries(v) => Node { queries: v, ..s },
        Field::Outputs(v) => Node { outputs: v, ..s },
        Field::Table(v) => Node { table: v, ..s },
        Field::Manual(v) => Node { manual: v, ..s },
    }
}

/// The state the log reaches from `init_node(id)`.
pub open spec fn replay(id: PeerId, log: Seq<Entry>) -> Node
    decreases log.len(),
{
    if log.len() == 0 {
        init_node(id)
    } else {
        let s = replay(id, log.drop_last());
        match log.last() {
            Entry::Set(f) => apply_set(s, f),
            _ => s,
        }
    }
}

/// Segments alternate: the log starts with an `Open`, and an entry is an `Open` exactly when the one
/// before it is a `Close`.
pub open spec fn wf(log: Seq<Entry>) -> bool {
    &&& log.len() > 0 ==> log[0] is Open
    &&& forall|k: int| 0 < k < log.len() ==> ((#[trigger] log[k]) is Open <==> log[k - 1] is Close)
}

/// No segment is in progress.
pub open spec fn fully_closed(log: Seq<Entry>) -> bool {
    log.len() == 0 || log.last() is Close
}

/// `log[i..=j]` is one segment: an `Open` at `i`, a `Close` at `j`, and only `Set`s and `Send`s between.
pub open spec fn seg(log: Seq<Entry>, i: int, j: int) -> bool {
    &&& 0 <= i < j < log.len()
    &&& log[i] is Open
    &&& log[j] is Close
    &&& forall|k: int| i < k < j ==> !((#[trigger] log[k]) is Open) && !(log[k] is Close)
}

pub open spec fn send_of(e: Entry) -> Packet {
    match e { Entry::Send(p) => p, _ => arbitrary() }
}

/// The packets sent between positions `i` and `j` (exclusive).
pub open spec fn sends(log: Seq<Entry>, i: int, j: int) -> Set<Packet> {
    log.subrange(i + 1, j).filter(|e: Entry| e is Send).map_values(|e: Entry| send_of(e)).to_set()
}

/// The closed segment `log[i..=j]` is the spec step its `Close` names.
pub open spec fn seg_ok(c: Config, id: PeerId, log: Seq<Entry>, i: int, j: int) -> bool {
    let s = replay(id, log.take(i));
    let s2 = replay(id, log.take(j));
    match (log[i], log[j]) {
        (Entry::Open { now, recv }, Entry::Close(step)) => node_step(c, now, s, s2, recv, sends(log, i, j), step),
        _ => false,
    }
}

pub open spec fn log_inv(c: Config, id: PeerId, log: Seq<Entry>) -> bool {
    &&& wf(log)
    &&& forall|i: int, j: int| #[trigger] seg(log, i, j) ==> seg_ok(c, id, log, i, j)
}

/// The position of the `Open` of the segment in progress (meaningful when the log is not fully closed).
pub open spec fn open_at(log: Seq<Entry>, i: int) -> bool {
    &&& 0 <= i < log.len()
    &&& log[i] is Open
    &&& forall|k: int| i < k < log.len() ==> !((#[trigger] log[k]) is Open) && !(log[k] is Close)
}

// ---------------------------------------------------------------------------------------------------
// Replay facts
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_replay_push(id: PeerId, log: Seq<Entry>, e: Entry)
    ensures
        replay(id, log.push(e)) == (match e { Entry::Set(f) => apply_set(replay(id, log), f), _ => replay(id, log) }),
{
    assert(log.push(e).drop_last() =~= log);
}

/// A prefix of `log.push(e)` that stops at or before `log.len()` is a prefix of `log`.
pub proof fn lemma_take_push(log: Seq<Entry>, e: Entry, j: int)
    requires 0 <= j <= log.len(),
    ensures log.push(e).take(j) =~= log.take(j),
{
}

pub proof fn lemma_sends_push(log: Seq<Entry>, e: Entry, i: int, j: int)
    requires 0 <= i < j, j <= log.len(),
    ensures sends(log.push(e), i, j) == sends(log, i, j),
{
    assert(log.push(e).subrange(i + 1, j) =~= log.subrange(i + 1, j));
}

/// Every closed segment of `log` is a closed segment of `log.push(e)` with the same verdict, and a closed
/// segment of `log.push(e)` that ends before the new entry is one of `log`.
pub proof fn lemma_old_segs(c: Config, id: PeerId, log: Seq<Entry>, e: Entry, i: int, j: int)
    requires j < log.len(),
    ensures
        seg(log.push(e), i, j) <==> seg(log, i, j),
        seg(log, i, j) ==> (seg_ok(c, id, log.push(e), i, j) <==> seg_ok(c, id, log, i, j)),
{
    if 0 <= i && i < j {
        assert forall|k: int| #![trigger log.push(e)[k]] #![trigger log[k]] i < k < j implies log.push(e)[k] == log[k] by {}
        if seg(log, i, j) {
            lemma_take_push(log, e, i);
            lemma_take_push(log, e, j);
            lemma_sends_push(log, e, i, j);
        }
    }
}

/// What the open segment has sent so far: nothing right after its `Open`; one more packet per `Send`;
/// unchanged by a `Set`.
pub proof fn lemma_sends_open(log: Seq<Entry>, i: int)
    requires 0 <= i < log.len(), log.len() == i + 1,
    ensures sends(log, i, log.len() as int) == Set::<Packet>::empty(),
{
    assert(log.subrange(i + 1, log.len() as int) =~= Seq::<Entry>::empty());
    assert(log.subrange(i + 1, log.len() as int).filter(|e: Entry| e is Send) =~= Seq::<Entry>::empty()) by {
        lemma_filter_empty(log.subrange(i + 1, log.len() as int));
    }
    assert(sends(log, i, log.len() as int) =~= Set::<Packet>::empty());
}

proof fn lemma_filter_empty(s: Seq<Entry>)
    requires s.len() == 0,
    ensures s.filter(|e: Entry| e is Send).len() == 0,
{
    reveal(Seq::filter);
}

pub proof fn lemma_sends_push_entry(log: Seq<Entry>, i: int, e: Entry)
    requires 0 <= i < log.len(),
    ensures
        sends(log.push(e), i, log.len() as int + 1) == (match e {
            Entry::Send(p) => sends(log, i, log.len() as int).insert(p),
            _ => sends(log, i, log.len() as int),
        }),
{
    let a = log.subrange(i + 1, log.len() as int);
    let b = log.push(e).subrange(i + 1, log.len() as int + 1);
    assert(b =~= a.push(e));
    let f = |x: Entry| x is Send;
    let g = |x: Entry| send_of(x);
    reveal(Seq::filter);
    assert(a.push(e).filter(f) == (if f(e) { a.filter(f).push(e) } else { a.filter(f) })) by {
        assert(a.push(e).drop_last() =~= a);
    }
    if e is Send {
        assert(a.filter(f).push(e).map_values(g) =~= a.filter(f).map_values(g).push(send_of(e)));
        a.filter(f).map_values(g).lemma_push_to_set_commute(send_of(e));
    }
}

// ---------------------------------------------------------------------------------------------------
// The lemmas the instrumentation calls
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_empty_log(c: Config, id: PeerId)
    ensures log_inv(c, id, Seq::<Entry>::empty()), fully_closed(Seq::<Entry>::empty()),
        replay(id, Seq::<Entry>::empty()) == init_node(id),
{
}

/// Opening a segment on a fully closed log.
pub proof fn lemma_push_open(c: Config, id: PeerId, log: Seq<Entry>, now: nat, recv: Option<Packet>)
    requires log_inv(c, id, log), fully_closed(log),
    ensures
        log_inv(c, id, log.push(Entry::Open { now, recv })),
        open_at(log.push(Entry::Open { now, recv }), log.len() as int),
        replay(id, log.push(Entry::Open { now, recv })) == replay(id, log),
{
    let e = Entry::Open { now, recv };
    let l2 = log.push(e);
    lemma_replay_push(id, log, e);
    assert forall|k: int| 0 < k < l2.len() implies ((#[trigger] l2[k]) is Open <==> l2[k - 1] is Close) by {
        if k == log.len() { assert(log.last() is Close); } else { assert(l2[k] == log[k]); }
    }
    assert forall|i: int, j: int| #[trigger] seg(l2, i, j) implies seg_ok(c, id, l2, i, j) by {
        if j == log.len() { assert(l2[j] is Open); } else { lemma_old_segs(c, id, log, e, i, j); }
    }
}

/// Recording a field change or a send inside the open segment.
pub proof fn lemma_push_inner(c: Config, id: PeerId, log: Seq<Entry>, i: int, e: Entry)
    requires log_inv(c, id, log), open_at(log, i), e is Set || e is Send,
    ensures
        log_inv(c, id, log.push(e)),
        open_at(log.push(e), i),
        replay(id, log.push(e)) == (match e { Entry::Set(f) => apply_set(replay(id, log), f), _ => replay(id, log) }),
{
    let l2 = log.push(e);
    lemma_replay_push(id, log, e);
    assert(!(log.last() is Close)) by {
        if log.len() - 1 > i { assert(!(log[log.len() - 1] is Close)); } else { assert(log[i] is Open); }
    }
    assert forall|k: int| 0 < k < l2.len() implies ((#[trigger] l2[k]) is Open <==> l2[k - 1] is Close) by {
        if k < log.len() { assert(l2[k] == log[k]); assert(l2[k - 1] == log[k - 1]); }
    }
    assert forall|i2: int, j: int| #[trigger] seg(l2, i2, j) implies seg_ok(c, id, l2, i2, j) by {
        if j == log.len() { assert(!(l2[j] is Close)); } else { lemma_old_segs(c, id, log, e, i2, j); }
    }
    assert forall|k: int| i < k < l2.len() implies !((#[trigger] l2[k]) is Open) && !(l2[k] is Close) by {
        if k < log.len() { assert(l2[k] == log[k]); }
    }
}

/// Closing the open segment, when it is the spec step `step`.
pub proof fn lemma_push_close(c: Config, id: PeerId, log: Seq<Entry>, i: int, step: Step)
    requires
        log_inv(c, id, log),
        open_at(log, i),
        match log[i] {
            Entry::Open { now, recv } =>
                node_step(c, now, replay(id, log.take(i)), replay(id, log), recv, sends(log, i, log.len() as int), step),
            _ => false,
        },
    ensures
        log_inv(c, id, log.push(Entry::Close(step))),
        fully_closed(log.push(Entry::Close(step))),
        replay(id, log.push(Entry::Close(step))) == replay(id, log),
{
    let e = Entry::Close(step);
    let l2 = log.push(e);
    let n = log.len() as int;
    lemma_replay_push(id, log, e);
    assert forall|k: int| 0 < k < l2.len() implies ((#[trigger] l2[k]) is Open <==> l2[k - 1] is Close) by {
        if k < n { assert(l2[k] == log[k]); assert(l2[k - 1] == log[k - 1]); }
        else {
            assert(!(log[n - 1] is Close)) by { if n - 1 > i { } else { assert(log[i] is Open); } }
        }
    }
    assert forall|i2: int, j: int| #[trigger] seg(l2, i2, j) implies seg_ok(c, id, l2, i2, j) by {
        if j == n {
            // the new segment: its `Open` is the open one
            assert(i2 == i) by {
                if i2 < i { assert(!(l2[i] is Open)); assert(l2[i] == log[i]); }
                else if i2 > i { assert(l2[i2] == log[i2]); assert(!(log[i2] is Open)); }
            }
            lemma_take_push(log, e, i);
            lemma_take_push(log, e, n);
            assert(log.take(n) =~= log);
            lemma_sends_push(log, e, i, n);
        } else {
            lemma_old_segs(c, id, log, e, i2, j);
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// Local segments: no packet consumed or sent, a sequence of field changes (the shape of the local API's
// actions and of most maintenance steps)
// ---------------------------------------------------------------------------------------------------

pub open spec fn apply_sets(s: Node, fs: Seq<Field>) -> Node
    decreases fs.len(),
{
    if fs.len() == 0 { s } else { apply_set(apply_sets(s, fs.drop_last()), fs.last()) }
}

pub open spec fn push_sets(log: Seq<Entry>, fs: Seq<Field>) -> Seq<Entry>
    decreases fs.len(),
{
    if fs.len() == 0 { log } else { push_sets(log, fs.drop_last()).push(Entry::Set(fs.last())) }
}

/// The log after one local segment: open at `now`, the field changes `fs`, close as `step`.
pub open spec fn local_seg(log: Seq<Entry>, now: nat, fs: Seq<Field>, step: Step) -> Seq<Entry> {
    push_sets(log.push(Entry::Open { now, recv: None }), fs).push(Entry::Close(step))
}

proof fn lemma_push_sets(c: Config, id: PeerId, log: Seq<Entry>, i: int, fs: Seq<Field>)
    requires log_inv(c, id, log), open_at(log, i), sends(log, i, log.len() as int) == Set::<Packet>::empty(),
    ensures
        log_inv(c, id, push_sets(log, fs)),
        open_at(push_sets(log, fs), i),
        push_sets(log, fs).len() == log.len() + fs.len(),
        push_sets(log, fs).take(i) == log.take(i),
        push_sets(log, fs)[i] == log[i],
        sends(push_sets(log, fs), i, push_sets(log, fs).len() as int) == Set::<Packet>::empty(),
        replay(id, push_sets(log, fs)) == apply_sets(replay(id, log), fs),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let l1 = push_sets(log, fs.drop_last());
        lemma_push_sets(c, id, log, i, fs.drop_last());
        let e = Entry::Set(fs.last());
        lemma_push_inner(c, id, l1, i, e);
        lemma_sends_push_entry(l1, i, e);
        lemma_take_push(l1, e, i);
    }
}

pub proof fn lemma_local_seg(c: Config, id: PeerId, log: Seq<Entry>, now: nat, fs: Seq<Field>, step: Step)
    requires
        log_inv(c, id, log),
        fully_closed(log),
        node_step(c, now, replay(id, log), apply_sets(replay(id, log), fs), None, Set::<Packet>::empty(), step),
    ensures
        log_inv(c, id, local_seg(log, now, fs, step)),
        fully_closed(local_seg(log, now, fs, step)),
        replay(id, local_seg(log, now, fs, step)) == apply_sets(replay(id, log), fs),
{
    let i = log.len() as int;
    let l1 = log.push(Entry::Open { now, recv: None });
    lemma_push_open(c, id, log, now, None);
    lemma_sends_open(l1, i);
    lemma_push_sets(c, id, l1, i, fs);
    let l2 = push_sets(l1, fs);
    assert(l1.take(i) =~= log);
    lemma_push_close(c, id, l2, i, step);
}

// ---------------------------------------------------------------------------------------------------
// General segments: an optional consumed packet, field changes, then sends
// ---------------------------------------------------------------------------------------------------

pub open spec fn push_sends(log: Seq<Entry>, ps: Seq<Packet>) -> Seq<Entry>
    decreases ps.len(),
{
    if ps.len() == 0 { log } else { push_sends(log, ps.drop_last()).push(Entry::Send(ps.last())) }
}

/// The log after one segment: open at `now` consuming `recv`, the field changes `fs`, the sends `ps`,
/// close as `step`.
pub open spec fn full_seg(log: Seq<Entry>, now: nat, recv: Option<Packet>, fs: Seq<Field>, ps: Seq<Packet>, step: Step)
    -> Seq<Entry>
{
    push_sends(push_sets(log.push(Entry::Open { now, recv }), fs), ps).push(Entry::Close(step))
}

#[verifier::spinoff_prover] // [K3-4b] a separate solver (the step relation grew)
proof fn lemma_push_sends(c: Config, id: PeerId, log: Seq<Entry>, i: int, ps: Seq<Packet>)
    requires log_inv(c, id, log), open_at(log, i),
    ensures
        log_inv(c, id, push_sends(log, ps)),
        open_at(push_sends(log, ps), i),
        push_sends(log, ps).len() == log.len() + ps.len(),
        push_sends(log, ps).take(i) == log.take(i),
        push_sends(log, ps)[i] == log[i],
        sends(push_sends(log, ps), i, push_sends(log, ps).len() as int) == sends(log, i, log.len() as int) + ps.to_set(),
        replay(id, push_sends(log, ps)) == replay(id, log),
    decreases ps.len(),
{
    if ps.len() == 0 {
        assert(ps.to_set() =~= Set::<Packet>::empty());
        assert(sends(log, i, log.len() as int) + ps.to_set() =~= sends(log, i, log.len() as int));
    } else {
        let l1 = push_sends(log, ps.drop_last());
        lemma_push_sends(c, id, log, i, ps.drop_last());
        let e = Entry::Send(ps.last());
        lemma_push_inner(c, id, l1, i, e);
        lemma_sends_push_entry(l1, i, e);
        lemma_take_push(l1, e, i);
        assert(ps =~= ps.drop_last().push(ps.last()));
        ps.drop_last().lemma_push_to_set_commute(ps.last());
        assert(sends(log, i, log.len() as int) + ps.to_set()
            =~= (sends(log, i, log.len() as int) + ps.drop_last().to_set()).insert(ps.last()));
    }
}

pub proof fn lemma_full_seg(c: Config, id: PeerId, log: Seq<Entry>, now: nat, recv: Option<Packet>, fs: Seq<Field>,
    ps: Seq<Packet>, step: Step)
    requires
        log_inv(c, id, log),
        fully_closed(log),
        node_step(c, now, replay(id, log), apply_sets(replay(id, log), fs), recv, ps.to_set(), step),
    ensures
        log_inv(c, id, full_seg(log, now, recv, fs, ps, step)),
        fully_closed(full_seg(log, now, recv, fs, ps, step)),
        replay(id, full_seg(log, now, recv, fs, ps, step)) == apply_sets(replay(id, log), fs),
{
    let i = log.len() as int;
    let l1 = log.push(Entry::Open { now, recv });
    lemma_push_open(c, id, log, now, recv);
    lemma_sends_open(l1, i);
    lemma_push_sets(c, id, l1, i, fs);
    let l2 = push_sets(l1, fs);
    lemma_push_sends(c, id, l2, i, ps);
    let l3 = push_sends(l2, ps);
    assert(Set::<Packet>::empty() + ps.to_set() =~= ps.to_set());
    assert(l1.take(i) =~= log);
    lemma_push_close(c, id, l3, i, step);
}

} // verus!

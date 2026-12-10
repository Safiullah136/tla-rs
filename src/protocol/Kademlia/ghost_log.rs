//! [K3-1] The ghost log of one Kademlia node (docs/ghost-log/libp2p/coupling.md §1), spec side, proved
//! once and blind to the port.
//!
//! [A14 T6] The log is the common core's (`protocol::ghost_log_core`): its records are `Entry<KadNodeP>`,
//! a segment opens with a `Tick`, records the fields it changes (`Set`, a whole field at a time) and the
//! packets it sends (`Send`), and closes with a `Close` whose label carries the spec step it takes together
//! with the clock reading of the action and the packet it consumed (`KadLabel`: the opener's payload lives
//! in the label, where the core's `action_holds` sees it). `replay` folds the `Set`s over `init_node(id)`;
//! `log_inv` is the core's `log_inv_from` (every closed segment is one `node_step`) with the library's
//! shape conditions (`wf`, `routed`, both structural here). The lemmas the port's instrumentation calls
//! are unchanged in name and contract: an empty log satisfies `log_inv`; a local segment (`lemma_local_seg`)
//! and a general segment (`lemma_full_seg`) keep it when they are a `node_step`. Their bodies are the
//! library's group operations (`ghost_log_local`).
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::routing::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry as CEntry, replay_from, log_inv_from, fully_closed as cfully_closed,
    last_boundary, lemma_empty_log_refines_from};
use crate::protocol::ghost_log_local::{LocalInv, wf, routed, seg_dsts_ok, seg_state_from, seg_sends, group_ok_from,
    lemma_group_open_from, lemma_group_set_from, lemma_group_send_from, lemma_group_close_from, lemma_routed_empty};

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

/// The label of a closed segment: the step it takes, with the clock reading of the action and the packet
/// it consumed (the opener's payload).
pub struct KadLabel {
    pub step: Step,
    pub now: nat,
    pub recv: Option<Packet>,
}

/// The node log's protocol, for the core. Runs start from `init_node(id)`, so the `_from` forms are the
/// ones used; `init()` is the node with id 0.
pub struct KadNodeP;

impl LogProtocol for KadNodeP {
    type State = Node;
    type Field = Field;
    type Value = ();
    type Label = KadLabel;
    type Msg = Packet;
    type Consts = Config;
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }

    open spec fn init() -> Node { init_node(0) }
    open spec fn apply(s: Node, f: Field, v: ()) -> Node { apply_set(s, f) }
    open spec fn enabled(s: Node, e: CEntry<Self>) -> bool { true }
    open spec fn action_holds(label: KadLabel, s: Node, s_: Node, c: Config, sent: Seq<Packet>) -> bool {
        node_step(c, label.now, s, s_, label.recv, sent.to_set(), label.step)
    }
    open spec fn init_ok(s: Node, c: Config) -> bool { exists|id: PeerId| s == #[trigger] init_node(id) }
    open spec fn next(s: Node, s_: Node, c: Config) -> bool {
        exists|now: nat, recv: Option<Packet>, sent: Set<Packet>, step: Step| #[trigger] node_step(c, now, s, s_, recv, sent, step)
    }
    proof fn lemma_init_ok(c: Config) {
        assert(init_node(0) == init_node(0));
    }
    proof fn lemma_action_next(label: KadLabel, s: Node, s_: Node, c: Config, sent: Seq<Packet>) {
        assert(node_step(c, label.now, s, s_, label.recv, sent.to_set(), label.step));
    }
}

/// The shape conditions, for the core. The binding of a close to its trigger is structural here: the
/// packet a segment consumed is in its label, so there is nothing for `label_compatible` to pin; and a
/// packet carries its own destination (`node_step` constrains it), so routing is not a separate condition.
impl LocalInv for KadNodeP {
    open spec fn label_compatible(label: KadLabel, trigger: Option<CEntry<Self>>) -> bool { true }
    open spec fn dst_ok(label: KadLabel, trigger: Option<CEntry<Self>>, dst: int) -> bool { true }
}

/// A record of the node's log.
pub type Entry = CEntry<KadNodeP>;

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
pub open spec fn replay(id: PeerId, log: Seq<Entry>) -> Node {
    replay_from::<KadNodeP>(init_node(id), log)
}

/// What the node certifies between its entry points: every closed segment is one `node_step`
/// (the core's `log_inv_from`), with the library's shape conditions.
pub open spec fn log_inv(c: Config, id: PeerId, log: Seq<Entry>) -> bool {
    &&& group_ok_from::<KadNodeP>(init_node(id), log, c)
    &&& no_marks(log)
}

/// [experiment] The node records no host-boundary mark: its log is segments only.
pub open spec fn no_marks(log: Seq<Entry>) -> bool {
    forall|t: int| 0 <= t < log.len() ==> !crate::protocol::ghost_log_core::is_mark::<KadNodeP>(#[trigger] log[t])
}

/// A record that is no mark keeps `no_marks`.
pub proof fn lemma_no_marks_push(log: Seq<Entry>, e: Entry)
    requires no_marks(log), !crate::protocol::ghost_log_core::is_mark::<KadNodeP>(e),
    ensures no_marks(log.push(e)),
{
    assert forall|t: int| 0 <= t < log.push(e).len() implies !crate::protocol::ghost_log_core::is_mark::<KadNodeP>(#[trigger] log.push(e)[t]) by {
        if t < log.len() { assert(log.push(e)[t] == log[t]); }
    }
}

/// No segment is in progress.
pub open spec fn fully_closed(log: Seq<Entry>) -> bool {
    cfully_closed::<KadNodeP>(log)
}

/// The log only grows: `post` extends `pre`. Stated element-wise so that two growths chain without a
/// lemma (the port's entry points prove it from the segments they log, one after another).
pub open spec fn log_grows(pre: Seq<Entry>, post: Seq<Entry>) -> bool {
    &&& pre.len() <= post.len()
    &&& forall|i: int| 0 <= i < pre.len() ==> post[i] == #[trigger] pre[i]
}

// ---------------------------------------------------------------------------------------------------
// The lemmas the instrumentation calls
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_empty_log(c: Config, id: PeerId)
    ensures log_inv(c, id, Seq::<Entry>::empty()), fully_closed(Seq::<Entry>::empty()),
        replay(id, Seq::<Entry>::empty()) == init_node(id),
{
    lemma_empty_log_refines_from::<KadNodeP>(init_node(id), c);
    lemma_routed_empty::<KadNodeP>();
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
    if fs.len() == 0 { log } else { push_sets(log, fs.drop_last()).push(Entry::Set(fs.last(), ())) }
}

/// The log after one local segment: open at `now`, the field changes `fs`, close as `step`.
pub open spec fn local_seg(log: Seq<Entry>, now: nat, fs: Seq<Field>, step: Step) -> Seq<Entry> {
    push_sets(log.push(Entry::Tick), fs).push(Entry::Close(KadLabel { step, now, recv: None }))
}

/// The writes of the open segment, one by one.
proof fn lemma_push_sets(c: Config, id: PeerId, log: Seq<Entry>, fs: Seq<Field>)
    requires log_inv(c, id, log),
    ensures
        log_inv(c, id, push_sets(log, fs)),
        push_sets(log, fs).len() == log.len() + fs.len(),
        replay(id, push_sets(log, fs)) == apply_sets(replay(id, log), fs),
        seg_state_from::<KadNodeP>(init_node(id), push_sets(log, fs)) == seg_state_from::<KadNodeP>(init_node(id), log),
        seg_sends::<KadNodeP>(push_sets(log, fs)) == seg_sends::<KadNodeP>(log),
        last_boundary::<KadNodeP>(push_sets(log, fs)) == last_boundary::<KadNodeP>(log),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let l1 = push_sets(log, fs.drop_last());
        lemma_push_sets(c, id, log, fs.drop_last());
        lemma_group_set_from::<KadNodeP>(init_node(id), l1, fs.last(), (), c);
        lemma_no_marks_push(l1, Entry::Set(fs.last(), ()));
    }
}

/// Every send of the open segment is admitted (routing is structural here).
proof fn lemma_dsts_ok(log: Seq<Entry>, label: KadLabel)
    ensures seg_dsts_ok::<KadNodeP>(log, label),
{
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
    let s0 = init_node(id);
    let l1 = log.push(Entry::Tick);
    lemma_group_open_from::<KadNodeP>(s0, log, Entry::Tick, c);
    lemma_no_marks_push(log, Entry::Tick);
    lemma_push_sets(c, id, l1, fs);
    let l2 = push_sets(l1, fs);
    let label = KadLabel { step, now, recv: None };
    assert(seg_sends::<KadNodeP>(l2).to_set() =~= Set::<Packet>::empty());
    assert(KadNodeP::action_holds(label, seg_state_from::<KadNodeP>(s0, l2), replay_from::<KadNodeP>(s0, l2), c, seg_sends::<KadNodeP>(l2)));
    lemma_dsts_ok(l2, label);
    lemma_group_close_from::<KadNodeP>(s0, l2, label, c);
    lemma_no_marks_push(l2, Entry::Close(label));
}

// ---------------------------------------------------------------------------------------------------
// General segments: an optional consumed packet, field changes, then sends
// ---------------------------------------------------------------------------------------------------

pub open spec fn push_sends(log: Seq<Entry>, ps: Seq<Packet>) -> Seq<Entry>
    decreases ps.len(),
{
    if ps.len() == 0 { log } else { push_sends(log, ps.drop_last()).push(Entry::Send(ps.last().dst as int, ps.last())) }
}

/// The log after one segment: open at `now` consuming `recv`, the field changes `fs`, the sends `ps`,
/// close as `step`.
pub open spec fn full_seg(log: Seq<Entry>, now: nat, recv: Option<Packet>, fs: Seq<Field>, ps: Seq<Packet>, step: Step)
    -> Seq<Entry>
{
    push_sends(push_sets(log.push(Entry::Tick), fs), ps).push(Entry::Close(KadLabel { step, now, recv }))
}

/// The sends of the open segment, one by one: the segment's send sequence grows by exactly them.
proof fn lemma_push_sends(c: Config, id: PeerId, log: Seq<Entry>, ps: Seq<Packet>)
    requires log_inv(c, id, log),
    ensures
        log_inv(c, id, push_sends(log, ps)),
        push_sends(log, ps).len() == log.len() + ps.len(),
        replay(id, push_sends(log, ps)) == replay(id, log),
        seg_state_from::<KadNodeP>(init_node(id), push_sends(log, ps)) == seg_state_from::<KadNodeP>(init_node(id), log),
        seg_sends::<KadNodeP>(push_sends(log, ps)) == seg_sends::<KadNodeP>(log) + ps,
        last_boundary::<KadNodeP>(push_sends(log, ps)) == last_boundary::<KadNodeP>(log),
    decreases ps.len(),
{
    if ps.len() == 0 {
        assert(seg_sends::<KadNodeP>(log) + ps =~= seg_sends::<KadNodeP>(log));
    } else {
        let l1 = push_sends(log, ps.drop_last());
        lemma_push_sends(c, id, log, ps.drop_last());
        lemma_group_send_from::<KadNodeP>(init_node(id), l1, ps.last().dst as int, ps.last(), c);
        lemma_no_marks_push(l1, Entry::Send(ps.last().dst as int, ps.last()));
        assert(seg_sends::<KadNodeP>(log) + ps =~= (seg_sends::<KadNodeP>(log) + ps.drop_last()).push(ps.last()));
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
    let s0 = init_node(id);
    let l1 = log.push(Entry::Tick);
    lemma_group_open_from::<KadNodeP>(s0, log, Entry::Tick, c);
    lemma_no_marks_push(log, Entry::Tick);
    lemma_push_sets(c, id, l1, fs);
    let l2 = push_sets(l1, fs);
    lemma_push_sends(c, id, l2, ps);
    let l3 = push_sends(l2, ps);
    assert(seg_sends::<KadNodeP>(l3) =~= ps);
    let label = KadLabel { step, now, recv };
    assert(KadNodeP::action_holds(label, seg_state_from::<KadNodeP>(s0, l3), replay_from::<KadNodeP>(s0, l3), c, seg_sends::<KadNodeP>(l3)));
    lemma_dsts_ok(l3, label);
    lemma_group_close_from::<KadNodeP>(s0, l3, label, c);
    lemma_no_marks_push(l3, Entry::Close(label));
}

// ---------------------------------------------------------------------------------------------------
// Growth: a segment extends the log it is appended to (structural, no premise)
// ---------------------------------------------------------------------------------------------------

proof fn lemma_push_sets_grows(log: Seq<Entry>, fs: Seq<Field>)
    ensures log_grows(log, push_sets(log, fs)),
    decreases fs.len(),
{
    if fs.len() > 0 { lemma_push_sets_grows(log, fs.drop_last()); }
}

proof fn lemma_push_sends_grows(log: Seq<Entry>, ps: Seq<Packet>)
    ensures log_grows(log, push_sends(log, ps)),
    decreases ps.len(),
{
    if ps.len() > 0 { lemma_push_sends_grows(log, ps.drop_last()); }
}

/// A local segment extends the log.
pub broadcast proof fn lemma_local_seg_grows(log: Seq<Entry>, now: nat, fs: Seq<Field>, step: Step)
    ensures log_grows(log, #[trigger] local_seg(log, now, fs, step)),
{
    let l1 = log.push(Entry::Tick);
    let l2 = push_sets(l1, fs);
    let l3 = l2.push(Entry::Close(KadLabel { step, now, recv: None }));
    lemma_push_sets_grows(l1, fs);
    assert(log_grows(log, l1));
    assert(log_grows(l1, l2));
    assert(log_grows(l2, l3));
    assert forall|i: int| 0 <= i < log.len() implies l3[i] == #[trigger] log[i] by {
        assert(l1[i] == log[i]);
        assert(l2[i] == l1[i]);
    }
}

/// A general segment extends the log.
pub broadcast proof fn lemma_full_seg_grows(log: Seq<Entry>, now: nat, recv: Option<Packet>, fs: Seq<Field>, ps: Seq<Packet>, step: Step)
    ensures log_grows(log, #[trigger] full_seg(log, now, recv, fs, ps, step)),
{
    let l1 = log.push(Entry::Tick);
    let l2 = push_sets(l1, fs);
    let l3 = push_sends(l2, ps);
    let l4 = l3.push(Entry::Close(KadLabel { step, now, recv }));
    lemma_push_sets_grows(l1, fs);
    lemma_push_sends_grows(l2, ps);
    assert(log_grows(log, l1));
    assert(log_grows(l1, l2));
    assert(log_grows(l2, l3));
    assert(log_grows(l3, l4));
    assert forall|i: int| 0 <= i < log.len() implies l4[i] == #[trigger] log[i] by {
        assert(l1[i] == log[i]);
        assert(l2[i] == l1[i]);
        assert(l3[i] == l2[i]);
    }
}

// ===========================================================================
// [outputs 2026-10-15] Where a segment's packets sit in the log, for the port's output coupling: every message
// the behaviour queues for the handler is a `Send` the log records (behaviour.rs `queue_ok_seq`).
// ===========================================================================

/// The log records a send of packet `p` (to its own destination).
pub open spec fn recorded(log: Seq<Entry>, p: Packet) -> bool {
    exists|k: int| 0 <= k < log.len() && #[trigger] log[k] == Entry::Send(p.dst as int, p)
}

/// The writes keep the log below them and add exactly `fs.len()` records.
pub proof fn lemma_push_sets_shape(log: Seq<Entry>, fs: Seq<Field>)
    ensures
        push_sets(log, fs).len() == log.len() + fs.len(),
        forall|k: int| 0 <= k < log.len() ==> #[trigger] push_sets(log, fs)[k] == log[k],
    decreases fs.len(),
{
    if fs.len() > 0 { lemma_push_sets_shape(log, fs.drop_last()); }
}

/// The sends keep the log below them and put packet `i` at `log.len() + i`.
pub proof fn lemma_push_sends_shape(log: Seq<Entry>, ps: Seq<Packet>)
    ensures
        push_sends(log, ps).len() == log.len() + ps.len(),
        forall|k: int| 0 <= k < log.len() ==> #[trigger] push_sends(log, ps)[k] == log[k],
        forall|i: int| 0 <= i < ps.len() ==> #[trigger] push_sends(log, ps)[log.len() + i] == Entry::Send(ps[i].dst as int, ps[i]),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_push_sends_shape(log, ps.drop_last());
        let rest = push_sends(log, ps.drop_last());
        let whole = push_sends(log, ps);
        assert forall|i: int| 0 <= i < ps.len() implies #[trigger] whole[log.len() + i] == Entry::Send(ps[i].dst as int, ps[i]) by {
            if i < ps.len() - 1 {
                assert(ps.drop_last()[i] == ps[i]);
                assert(whole[log.len() + i] == rest[log.len() + i]);
            } else {
                assert(whole[log.len() + i] == Entry::Send(ps.last().dst as int, ps.last()));
            }
        }
    }
}

/// A segment's packets are its `Send` records.
pub proof fn lemma_full_seg_recorded(log: Seq<Entry>, now: nat, recv: Option<Packet>, fs: Seq<Field>, ps: Seq<Packet>, step: Step)
    ensures forall|i: int| 0 <= i < ps.len() ==> recorded(full_seg(log, now, recv, fs, ps, step), #[trigger] ps[i]),
{
    let l1 = log.push(Entry::Tick);
    lemma_push_sets_shape(l1, fs);
    let l2 = push_sets(l1, fs);
    lemma_push_sends_shape(l2, ps);
    let l3 = push_sends(l2, ps);
    let whole = full_seg(log, now, recv, fs, ps, step);
    assert forall|i: int| 0 <= i < ps.len() implies recorded(whole, #[trigger] ps[i]) by {
        let k = l2.len() + i;
        assert(l3[k] == Entry::Send(ps[i].dst as int, ps[i]));
        assert(whole[k] == l3[k]);
    }
}

/// A recorded packet stays recorded as the log grows.
pub broadcast proof fn lemma_recorded_grows(l0: Seq<Entry>, l1: Seq<Entry>, p: Packet)
    requires #[trigger] log_grows(l0, l1), #[trigger] recorded(l0, p),
    ensures recorded(l1, p),
{
    let k = choose|k: int| 0 <= k < l0.len() && #[trigger] l0[k] == Entry::Send(p.dst as int, p);
    assert(l1[k] == l0[k]);
}

} // verus!

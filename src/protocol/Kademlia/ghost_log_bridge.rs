//! [A14 T1] The node-level ghost log (`ghost_log.rs`) as an instance of the common core
//! (`protocol::ghost_log_core`), by translation. The node log keeps its own `Entry`, its own
//! `log_inv` and its two consumers (`compose.rs`, `node_inv.rs`) untouched; this module maps each
//! of its records to a record of the core (`translate`) and proves that its `log_inv` implies
//! the core's `log_inv_from` of the translated log, so the core's entry theorem applies to it.
//!
//! The three differences the translation absorbs (docs/ghost-log/raftrs/roadmap.md, A14 T1):
//! the opener's payload (the clock reading and the packet consumed) moves into the label of the
//! segment's `Close`, where the core's `action_holds` can see it; the structural alternation
//! (`wf`) is what makes every closed segment of the translated log a segment of the node log;
//! and the set of packets sent is the set of the core's send sequence.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::ghost_log::{Entry as KEntry, Field, apply_set, send_of, replay as kreplay, wf as kwf, seg, seg_ok,
    sends as ksends, log_inv as klog_inv, fully_closed as kfully_closed};
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from, log_inv_from, refines_from, segment_refines_from,
    adjacent_boundaries, is_boundary, is_close, close_label, sends_between, last_boundary, fully_closed, trace_of_from,
    is_behavior, theorem_log_refines_from, lemma_last_boundary_is_boundary, lemma_last_boundary_ge_close, is_opener, group_trigger};
use crate::protocol::ghost_log_local::{LocalInv, wf, routed, segment_routed};
use crate::protocol::ghost_log_compose::node_cert_from;

verus! {

/// The label of a closed segment: the step it takes, with the opener's payload.
pub struct KadLabel {
    pub step: Step,
    pub now: nat,
    pub recv: Option<Packet>,
}

/// The node log's protocol, for the core. Runs start from `init_node(id)`, so the
/// `_from` forms are the ones used; `init()` is the node with id 0.
pub struct KadNodeP;

impl LogProtocol for KadNodeP {
    type State = Node;
    type Field = Field;
    type Value = ();
    type Label = KadLabel;
    type Msg = Packet;
    type Consts = Config;
    type Mark = ();

    open spec fn init() -> Node { init_node(0) }
    open spec fn apply(s: Node, f: Field, v: ()) -> Node { apply_set(s, f) }
    open spec fn enabled(s: Node, e: Entry<Self>) -> bool { true }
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

/// [A14 T6] The node log's shape conditions, for the core. The binding of a close to its trigger
/// is structural here: the packet a segment consumed is in its `Open` record, which the translation
/// moves into the label, so there is nothing for `label_compatible` to pin; and a packet carries
/// its own destination (`node_step` constrains it), so routing is not a separate condition.
impl LocalInv for KadNodeP {
    open spec fn label_compatible(label: KadLabel, trigger: Option<Entry<Self>>) -> bool { true }
    open spec fn dst_ok(label: KadLabel, trigger: Option<Entry<Self>>, dst: int) -> bool { true }
}

// ---------------------------------------------------------------------------------------------------
// The translation
// ---------------------------------------------------------------------------------------------------

/// The payload of the `Open` that governs position `k`: the nearest `Open` at or before it.
pub open spec fn opener_of(log: Seq<KEntry>, k: int) -> (nat, Option<Packet>)
    decreases k,
{
    if 0 <= k < log.len() {
        match log[k] {
            KEntry::Open { now, recv } => (now, recv),
            _ => if k == 0 { arbitrary() } else { opener_of(log, k - 1) },
        }
    } else {
        arbitrary()
    }
}

/// Record `k` of the node log as a record of the core.
pub open spec fn tr(log: Seq<KEntry>, k: int) -> Entry<KadNodeP> {
    match log[k] {
        KEntry::Open { now, recv } => Entry::Tick,
        KEntry::Set(f) => Entry::Set(f, ()),
        KEntry::Send(p) => Entry::Send(p.dst as int, p),
        KEntry::Close(step) => {
            let (now, recv) = opener_of(log, k);
            Entry::Close(KadLabel { step, now, recv })
        },
    }
}

pub open spec fn translate(log: Seq<KEntry>) -> Seq<Entry<KadNodeP>> {
    Seq::new(log.len(), |k: int| tr(log, k))
}

/// The opener governing `k` is the same in every prefix that contains `k`.
pub proof fn lemma_opener_of_take(log: Seq<KEntry>, n: int, k: int)
    requires 0 <= k < n <= log.len(),
    ensures opener_of(log.take(n), k) == opener_of(log, k),
    decreases k,
{
    if !(log[k] is Open) && k > 0 {
        lemma_opener_of_take(log, n, k - 1);
    }
}

/// Translation commutes with prefixes.
pub proof fn lemma_translate_take(log: Seq<KEntry>, n: int)
    requires 0 <= n <= log.len(),
    ensures translate(log).take(n) =~= translate(log.take(n)),
{
    assert forall|k: int| 0 <= k < n implies #[trigger] translate(log).take(n)[k] == translate(log.take(n))[k] by {
        lemma_opener_of_take(log, n, k);
    }
}

/// The translated log has no marks and the same shape: a record is a `Close` exactly where
/// the node log's is, a `Send` exactly where its is.
pub proof fn lemma_tr_shape(log: Seq<KEntry>, k: int)
    requires 0 <= k < log.len(),
    ensures
        is_close(translate(log)[k]) <==> log[k] is Close,
        !(translate(log)[k] is Mark),
        translate(log)[k] is Send <==> log[k] is Send,
        log[k] is Send ==> translate(log)[k]->Send_1 == send_of(log[k]),
{
}

/// Replaying the translated log from `init_node(id)` is replaying the node log.
pub proof fn lemma_replay_translate(id: PeerId, log: Seq<KEntry>)
    ensures replay_from::<KadNodeP>(init_node(id), translate(log)) == kreplay(id, log),
    decreases log.len(),
{
    if log.len() > 0 {
        let n = log.len() as int;
        lemma_translate_take(log, n - 1);
        assert(log.take(n - 1) =~= log.drop_last());
        assert(translate(log).drop_last() =~= translate(log).take(n - 1));
        lemma_replay_translate(id, log.drop_last());
        assert(translate(log).last() == tr(log, n - 1));
    }
}

// ---------------------------------------------------------------------------------------------------
// Sends: the set of the core's send sequence over a segment is the node log's `sends`
// ---------------------------------------------------------------------------------------------------

/// The packets of the `Send` records in `[lo, hi)`, peeled from the top as `sends_between` is.
pub open spec fn kset(log: Seq<KEntry>, lo: int, hi: int) -> Set<Packet>
    decreases hi - lo,
{
    if lo >= hi {
        Set::<Packet>::empty()
    } else {
        let r = kset(log, lo, hi - 1);
        match log[hi - 1] {
            KEntry::Send(p) => r.insert(p),
            _ => r,
        }
    }
}

pub proof fn lemma_sends_between_translate(log: Seq<KEntry>, lo: int, hi: int)
    requires 0 <= lo, hi <= log.len(),
    ensures sends_between::<KadNodeP>(translate(log), lo, hi).to_set() == kset(log, lo, hi),
    decreases hi - lo,
{
    if lo >= hi {
        assert(sends_between::<KadNodeP>(translate(log), lo, hi).to_set() =~= Set::<Packet>::empty());
    } else {
        lemma_sends_between_translate(log, lo, hi - 1);
        lemma_tr_shape(log, hi - 1);
        let rest = sends_between::<KadNodeP>(translate(log), lo, hi - 1);
        match log[hi - 1] {
            KEntry::Send(p) => {
                assert(translate(log)[hi - 1] == Entry::<KadNodeP>::Send(p.dst as int, p));
                rest.lemma_push_to_set_commute(p);
            },
            _ => {},
        }
    }
}

/// A non-`Send` at the bottom of the range contributes nothing.
pub proof fn lemma_kset_drop_lo(log: Seq<KEntry>, lo: int, hi: int)
    requires 0 <= lo < hi <= log.len(), !(log[lo] is Send),
    ensures kset(log, lo, hi) == kset(log, lo + 1, hi),
    decreases hi - lo,
{
    if lo + 1 < hi {
        lemma_kset_drop_lo(log, lo, hi - 1);
    } else {
        assert(kset(log, lo, hi - 1) == Set::<Packet>::empty());
        assert(kset(log, lo + 1, hi) == Set::<Packet>::empty());
    }
}

proof fn lemma_filter_empty(s: Seq<KEntry>)
    requires s.len() == 0,
    ensures s.filter(|e: KEntry| e is Send).len() == 0,
{
    reveal(Seq::filter);
}

/// The node log's `sends(log, i, j)` (the packets strictly between `i` and `j`) is `kset(log, i + 1, j)`.
pub proof fn lemma_ksends_is_kset(log: Seq<KEntry>, i: int, j: int)
    requires 0 <= i < j <= log.len(),
    ensures ksends(log, i, j) == kset(log, i + 1, j),
    decreases j - i,
{
    let f = |x: KEntry| x is Send;
    let g = |x: KEntry| send_of(x);
    if j == i + 1 {
        assert(log.subrange(i + 1, j) =~= Seq::<KEntry>::empty());
        lemma_filter_empty(log.subrange(i + 1, j));
        assert(ksends(log, i, j) =~= Set::<Packet>::empty());
    } else {
        lemma_ksends_is_kset(log, i, j - 1);
        let a = log.subrange(i + 1, j - 1);
        let e = log[j - 1];
        assert(log.subrange(i + 1, j) =~= a.push(e));
        reveal(Seq::filter);
        assert(a.push(e).filter(f) == (if f(e) { a.filter(f).push(e) } else { a.filter(f) })) by {
            assert(a.push(e).drop_last() =~= a);
        }
        if e is Send {
            assert(a.filter(f).push(e).map_values(g) =~= a.filter(f).map_values(g).push(send_of(e)));
            a.filter(f).map_values(g).lemma_push_to_set_commute(send_of(e));
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// Segments: a closed segment of the translated log is a closed segment of the node log
// ---------------------------------------------------------------------------------------------------

/// With an `Open` at `i` and no `Open` in `(i, k]`, position `k` is governed by the opener at `i`.
pub proof fn lemma_opener_of_seg(log: Seq<KEntry>, i: int, k: int)
    requires
        0 <= i <= k < log.len(),
        log[i] is Open,
        forall|m: int| i < m <= k ==> !((#[trigger] log[m]) is Open),
    ensures opener_of(log, k) == (match log[i] { KEntry::Open { now, recv } => (now, recv), _ => arbitrary() }),
    decreases k - i,
{
    if k > i {
        lemma_opener_of_seg(log, i, k - 1);
    }
}

/// A well-formed node log has an `Open` at every core boundary inside it.
pub proof fn lemma_boundary_is_open(log: Seq<KEntry>, i: int)
    requires kwf(log), is_boundary::<KadNodeP>(translate(log), i), 0 <= i < log.len(),
    ensures log[i] is Open,
{
    if i > 0 {
        lemma_tr_shape(log, i - 1);
        assert(is_close(translate(log)[i - 1]));
    }
}

/// The closed segment `[i, j)` of the translated log is the node log's segment `[i, j - 1]`,
/// and the core's action is the node log's step.
pub proof fn lemma_segment_translate(c: Config, id: PeerId, log: Seq<KEntry>, i: int, j: int)
    requires klog_inv(c, id, log), adjacent_boundaries::<KadNodeP>(translate(log), i, j),
    ensures segment_refines_from::<KadNodeP>(init_node(id), translate(log), i, j, c),
{
    let t = translate(log);
    lemma_boundary_is_open(log, i);
    lemma_tr_shape(log, j - 1);
    assert(log[j - 1] is Close);
    assert forall|k: int| i < k < j - 1 implies !((#[trigger] log[k]) is Open) && !(log[k] is Close) by {
        lemma_tr_shape(log, k);
        if log[k] is Open {
            lemma_tr_shape(log, k - 1);
            assert(is_close(t[k - 1]));
        }
    }
    assert(seg(log, i, j - 1));
    assert(seg_ok(c, id, log, i, j - 1));
    // the label: the step at j - 1 with the opener's payload at i
    assert forall|m: int| i < m <= j - 1 implies !((#[trigger] log[m]) is Open) by {}
    lemma_opener_of_seg(log, i, j - 1);
    // the states: replay of the prefixes, the close itself passive
    lemma_translate_take(log, i);
    lemma_translate_take(log, j);
    lemma_replay_translate(id, log.take(i));
    lemma_replay_translate(id, log.take(j));
    assert(log.take(j).drop_last() =~= log.take(j - 1));
    assert(kreplay(id, log.take(j)) == kreplay(id, log.take(j - 1)));
    // the sends
    lemma_sends_between_translate(log, i, j);
    lemma_kset_drop_lo(log, i, j);
    assert(kset(log, i + 1, j) == kset(log, i + 1, j - 1));
    lemma_ksends_is_kset(log, i, j - 1);
    assert(sends_between::<KadNodeP>(t, i, j).to_set() == ksends(log, i, j - 1));
}

/// The node log's `log_inv` restricted to a prefix.
pub proof fn lemma_klog_inv_take(c: Config, id: PeerId, log: Seq<KEntry>, n: int)
    requires klog_inv(c, id, log), 0 <= n <= log.len(),
    ensures klog_inv(c, id, log.take(n)),
{
    let l = log.take(n);
    assert forall|k: int| 0 < k < l.len() implies ((#[trigger] l[k]) is Open <==> l[k - 1] is Close) by {
        assert(l[k] == log[k]);
        assert(l[k - 1] == log[k - 1]);
    }
    assert forall|i: int, j: int| #[trigger] seg(l, i, j) implies seg_ok(c, id, l, i, j) by {
        assert forall|k: int| i < k < j implies !((#[trigger] log[k]) is Open) && !(log[k] is Close) by {
            assert(log[k] == l[k]);
        }
        assert(seg(log, i, j));
        assert(l.take(i) =~= log.take(i));
        assert(l.take(j) =~= log.take(j));
        assert(l.subrange(i + 1, j) =~= log.subrange(i + 1, j));
    }
}

// ---------------------------------------------------------------------------------------------------
// The translation theorems
// ---------------------------------------------------------------------------------------------------

/// The node log's invariant implies the core's refinement of the translated log.
pub proof fn lemma_translate_refines(c: Config, id: PeerId, log: Seq<KEntry>)
    requires klog_inv(c, id, log),
    ensures refines_from::<KadNodeP>(init_node(id), translate(log), c),
{
    reveal(refines_from);
    let t = translate(log);
    assert forall|i: int, j: int| #![auto] adjacent_boundaries::<KadNodeP>(t, i, j)
        implies segment_refines_from::<KadNodeP>(init_node(id), t, i, j, c) by {
        lemma_segment_translate(c, id, log, i, j);
    }
}

/// The node log's `log_inv` is the core's `log_inv_from` of the translated log.
pub proof fn lemma_translate_log_inv(c: Config, id: PeerId, log: Seq<KEntry>)
    requires klog_inv(c, id, log),
    ensures log_inv_from::<KadNodeP>(init_node(id), translate(log), c),
{
    let t = translate(log);
    let b = last_boundary::<KadNodeP>(t);
    lemma_last_boundary_is_boundary::<KadNodeP>(t);
    assert(0 <= b <= log.len());
    lemma_translate_take(log, b);
    lemma_klog_inv_take(c, id, log, b);
    lemma_translate_refines(c, id, log.take(b));
}

/// A well-formed node log translates to a well-formed core log: its openers (the `Open`s) sit at
/// boundaries, and every close is compatible with its trigger (trivially here).
pub proof fn lemma_translate_wf(log: Seq<KEntry>)
    requires kwf(log),
    ensures wf::<KadNodeP>(translate(log)),
{
    let t = translate(log);
    assert forall|k: int| 0 <= k < t.len() && is_opener::<KadNodeP>(#[trigger] t[k]) implies is_boundary::<KadNodeP>(t, k) by {
        assert(log[k] is Open);
        if k > 0 {
            assert(log[k - 1] is Close);
            lemma_tr_shape(log, k - 1);
        }
    }
}

/// The translated log is routed (every destination is admitted).
pub proof fn lemma_translate_routed(log: Seq<KEntry>)
    ensures routed::<KadNodeP>(translate(log)),
{
}

/// A fully closed node log translates to a fully closed core log.
pub proof fn lemma_translate_fully_closed(log: Seq<KEntry>)
    requires kfully_closed(log),
    ensures fully_closed::<KadNodeP>(translate(log)),
{
    let t = translate(log);
    if log.len() > 0 {
        let n = log.len() as int;
        lemma_tr_shape(log, n - 1);
        lemma_last_boundary_ge_close::<KadNodeP>(t, n - 1);
        lemma_last_boundary_is_boundary::<KadNodeP>(t);
    }
}

/// [A14 T6] What the node certifies is the composition's per-node certificate of the translated log.
pub proof fn lemma_translate_node_cert(c: Config, id: PeerId, log: Seq<KEntry>)
    requires klog_inv(c, id, log), kfully_closed(log),
    ensures node_cert_from::<KadNodeP>(init_node(id), translate(log), c),
{
    lemma_translate_log_inv(c, id, log);
    lemma_translate_fully_closed(log);
    lemma_translate_wf(log);
    lemma_translate_routed(log);
}

/// A fully closed node log describes a behavior of the node's step relation: the core's entry
/// theorem, through the translation.
pub proof fn theorem_node_log_behavior(c: Config, id: PeerId, log: Seq<KEntry>)
    requires klog_inv(c, id, log), kfully_closed(log),
    ensures is_behavior::<KadNodeP>(trace_of_from::<KadNodeP>(init_node(id), translate(log)), c),
{
    let t = translate(log);
    lemma_translate_log_inv(c, id, log);
    lemma_translate_fully_closed(log);
    assert(KadNodeP::init_ok(init_node(id), c));
    theorem_log_refines_from::<KadNodeP>(init_node(id), t, c);
}

} // verus!

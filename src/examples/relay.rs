//! [A20-6] The relay: the two-node example of the run-model discussion (docs/ghost-log/theory/contract-framework.md
//! §5.5), checked end to end on the library.
//!
//! Node 0 (A) and node 1 (B) each run one function, `on_msg`: handed the other node's letter, it sends its own
//! (A, handed `b`, sends `a`; B, handed `a`, sends `b`); any other message is ignored. Its log records the receipt,
//! the send and the close: one segment, the action `Relay(i)`.
//!
//! What is checked:
//! 1. one node at a time: `on_msg` keeps the node's log certified and both halves of IOMatch (`RelayNode::inv`);
//!    nothing about the other node is used;
//! 2. the run: every run of fresh nodes whose calls are `on_msg`, under P1-P3, has a schedule that runs every
//!    closed segment once and is a behavior of the distributed model (`theorem_relay_run`, A20's
//!    `theorem_exec_run` at this protocol);
//! 3. the cycle: the logs A = [Recv b, Send a, Close] and B = [Recv a, Send b, Close] are each certified
//!    (`lemma_cycle_certified`), yet no such run ends with them (`theorem_no_cycle`): C2 would need each segment's
//!    stamp below the other's.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol, log_grows, lemma_log_grows_refl, lemma_log_grows_trans,
    last_boundary, sends_between, group_trigger, boundaries, is_mark, lemma_empty_log_refines_from};
use crate::protocol::ghost_log_local::{LocalInv, seg_dsts_ok, lemma_push_opener_from, lemma_push_plain_from,
    lemma_push_close_from, lemma_routed_push_non_close, lemma_routed_push_close, lemma_routed_empty};
use crate::protocol::ghost_log_compose::{ComposeProtocol, node_cert_from, nsegs, seg_lo, seg_hi, seg_sent, seg_trig,
    lemma_seg_facts, lemma_boundaries_adjacent, certs_ok, sched_ok, causal, count, behavior_of};
use crate::protocol::ghost_log_run::{RunProtocol, run_ok};
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::{ExecBridge, NodeRun};

verus! {

broadcast use gx::group_grows;

// ---------------------------------------------------------------
// The protocol: one action, "handed the other node's letter, send mine"
// ---------------------------------------------------------------

/// A packet: sender, destination, and the letter it carries (node 0's letter `a` is 0, node 1's letter `b` is 1).
#[derive(Clone, Copy)]
pub struct Packet {
    pub src: u8,
    pub dst: u8,
    pub body: u8,
}

pub open spec fn node_id(i: int) -> bool {
    i == 0 || i == 1
}

/// The packet node `i` sends: its letter, to the other node.
pub open spec fn out_of(i: int) -> Packet {
    Packet { src: i as u8, dst: (1 - i) as u8, body: i as u8 }
}

pub struct RelayP;

impl LogProtocol for RelayP {
    /// The nodes keep no state: the action is all in its trigger and its send.
    type State = ();
    type Field = ();
    type Value = ();
    /// `Close(i)`: node `i` relayed.
    type Label = int;
    type Msg = Packet;
    /// A node's constants: its index.
    type Consts = int;
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }

    open spec fn init() -> () { () }
    open spec fn apply(s: (), f: (), v: ()) -> () { () }
    open spec fn enabled(s: (), e: Entry<RelayP>) -> bool { true }
    /// `Relay(i)`: node `i` sends its letter to the other node, and nothing else.
    open spec fn action_holds(label: int, s: (), s_: (), c: int, sent: Seq<Packet>) -> bool {
        node_id(c) && label == c && sent == seq![out_of(c)]
    }
    open spec fn init_ok(s: (), c: int) -> bool { true }
    open spec fn next(s: (), s_: (), c: int) -> bool { true }
    proof fn lemma_init_ok(c: int) {}
    proof fn lemma_action_next(label: int, s: (), s_: (), c: int, sent: Seq<Packet>) {}
}

impl LocalInv for RelayP {
    /// `Relay(i)` is justified only by the receipt of the other node's letter.
    open spec fn label_compatible(label: int, trigger: Option<Entry<RelayP>>) -> bool {
        trigger == Some(Entry::<RelayP>::Recv(1 - label, out_of(1 - label)))
    }
    open spec fn dst_ok(label: int, trigger: Option<Entry<RelayP>>, dst: int) -> bool {
        dst == 1 - label
    }
}

/// The distributed model's step: node `i`, the other node's letter in the network, adds its own.
pub open spec fn relay_step(net: Set<Packet>, net_: Set<Packet>, i: int) -> bool {
    &&& node_id(i)
    &&& net.contains(out_of(1 - i))
    &&& net_ == net.insert(out_of(i))
}

/// The packet segment `k` consumes: its trigger's.
pub open spec fn consumed_of(log: Seq<Entry<RelayP>>, k: int) -> Option<Packet> {
    match seg_trig::<RelayP>(log, k) {
        Some(Entry::Recv(_, p)) => Some(p),
        _ => None,
    }
}

proof fn lemma_one_set(x: Packet)
    ensures seq![x].to_set() == set![x],
{
    assert(seq![x][0] == x);
    assert(seq![x].to_set() =~= set![x]);
}

impl ComposeProtocol for RelayP {
    type Cfg = ();
    /// The network: the nodes have no state.
    type DState = Set<Packet>;

    open spec fn n(cfg: ()) -> int { 2 }
    open spec fn cfg_ok(cfg: ()) -> bool { true }
    open spec fn consts(cfg: (), i: int) -> int { i }
    open spec fn init_of(cfg: (), i: int) -> () { () }
    open spec fn node_of(ds: Set<Packet>, i: int) -> () { () }
    open spec fn dinit(cfg: ()) -> Set<Packet> { Set::empty() }
    open spec fn dstep(cfg: (), ds: Set<Packet>, i: int, log: Seq<Entry<RelayP>>, k: int) -> Set<Packet> {
        ds + seg_sent::<RelayP>(log, k).to_set()
    }
    open spec fn dnext(cfg: (), ds: Set<Packet>, ds_: Set<Packet>) -> bool {
        exists|i: int| #[trigger] relay_step(ds, ds_, i)
    }
    open spec fn dinv(cfg: (), ds: Set<Packet>) -> bool { true }
    open spec fn admits(cfg: (), ds: Set<Packet>, i: int, log: Seq<Entry<RelayP>>, k: int) -> bool {
        consumed_of(log, k) matches Some(p) ==> ds.contains(p)
    }

    proof fn lemma_init(cfg: ()) {}

    proof fn lemma_step(cfg: (), ds: Set<Packet>, i: int, log: Seq<Entry<RelayP>>, k: int) {
        lemma_seg_facts::<RelayP>((), log, i, k);
        // The segment is `Relay(i)`: it sent `out_of(i)`, triggered by the other node's letter.
        assert(seg_sent::<RelayP>(log, k) == seq![out_of(i)]);
        lemma_one_set(out_of(i));
        let ds_ = Self::dstep(cfg, ds, i, log, k);
        assert(ds_ =~= ds.insert(out_of(i)));
        assert(consumed_of(log, k) == Some(out_of(1 - i)));
        assert(relay_step(ds, ds_, i));
    }
}

impl RunProtocol for RelayP {
    type Pkt = Packet;

    open spec fn consumed(cfg: (), i: int, log: Seq<Entry<RelayP>>, k: int) -> Option<Packet> {
        consumed_of(log, k)
    }
    open spec fn emits(cfg: (), j: int, log: Seq<Entry<RelayP>>, k: int, p: Packet) -> bool {
        seg_sent::<RelayP>(log, k).contains(p)
    }
    open spec fn in_net(cfg: (), ds: Set<Packet>, p: Packet) -> bool { ds.contains(p) }
    open spec fn node_scope(cfg: (), i: int, log: Seq<Entry<RelayP>>) -> bool { true }

    proof fn lemma_emits_in_net(cfg: (), ds: Set<Packet>, j: int, log: Seq<Entry<RelayP>>, k: int, p: Packet) {
        assert(seg_sent::<RelayP>(log, k).to_set().contains(p));
    }
    proof fn lemma_in_net_kept(cfg: (), ds: Set<Packet>, j: int, log: Seq<Entry<RelayP>>, k: int, p: Packet) {}
    proof fn lemma_admits(cfg: (), ds: Set<Packet>, i: int, log: Seq<Entry<RelayP>>, k: int) {}
}

// ---------------------------------------------------------------
// One relay segment on a certified log
// ---------------------------------------------------------------

/// `l0` followed by one relay of node `me`: [Recv(other's letter), Send(my letter), Close(me)].
pub open spec fn relay_seg(l0: Seq<Entry<RelayP>>, me: int) -> Seq<Entry<RelayP>> {
    l0.push(Entry::<RelayP>::Recv(1 - me, out_of(1 - me)))
        .push(Entry::<RelayP>::Send(1 - me, out_of(me)))
        .push(Entry::<RelayP>::Close(me))
}

pub proof fn lemma_empty_cert(me: int)
    ensures node_cert_from::<RelayP>((), Seq::<Entry<RelayP>>::empty(), me),
{
    lemma_empty_log_refines_from::<RelayP>((), me);
    lemma_routed_empty::<RelayP>();
}

/// A relay keeps the log certified.
pub proof fn lemma_relay_seg(l0: Seq<Entry<RelayP>>, me: int)
    requires node_id(me), node_cert_from::<RelayP>((), l0, me),
    ensures
        node_cert_from::<RelayP>((), relay_seg(l0, me), me),
        log_grows::<RelayP>(l0, relay_seg(l0, me)),
        relay_seg(l0, me).len() == l0.len() + 3,
        relay_seg(l0, me)[l0.len() as int] == Entry::<RelayP>::Recv(1 - me, out_of(1 - me)),
        relay_seg(l0, me)[l0.len() as int + 1] == Entry::<RelayP>::Send(1 - me, out_of(me)),
        relay_seg(l0, me)[l0.len() as int + 2] == Entry::<RelayP>::Close(me),
        forall|t: int| 0 <= t < l0.len() ==> #[trigger] relay_seg(l0, me)[t] == l0[t],
{
    let e1 = Entry::<RelayP>::Recv(1 - me, out_of(1 - me));
    let e2 = Entry::<RelayP>::Send(1 - me, out_of(me));
    let l1 = l0.push(e1);
    let l2 = l1.push(e2);
    let lo = l0.len() as int;
    lemma_push_opener_from::<RelayP>((), l0, e1, me);
    lemma_routed_push_non_close::<RelayP>(l0, e1);
    lemma_push_plain_from::<RelayP>((), l1, e2, me);
    lemma_routed_push_non_close::<RelayP>(l1, e2);
    // The open segment is [lo, lo + 2): it sent my letter, and its trigger is the other node's.
    assert(last_boundary::<RelayP>(l2) == lo);
    assert(l2[lo] == e1 && l2[lo + 1] == e2 && l2.len() == lo + 2);
    assert(sends_between::<RelayP>(l2, lo, lo) == Seq::<Packet>::empty());
    assert(sends_between::<RelayP>(l2, lo, lo + 1) == Seq::<Packet>::empty());
    assert(sends_between::<RelayP>(l2, lo, lo + 2) =~= seq![out_of(me)]);
    assert(group_trigger::<RelayP>(l2, l2.len() as int) == Some(e1));
    lemma_push_close_from::<RelayP>((), l2, me, me);
    assert(seg_dsts_ok::<RelayP>(l2, me)) by {
        assert forall|t: int| last_boundary::<RelayP>(l2) <= t < l2.len() && (#[trigger] l2[t]) is Send implies
            RelayP::dst_ok(me, group_trigger::<RelayP>(l2, l2.len() as int), l2[t]->Send_0) by {
            if t == lo { assert(l2[t] == e1); }
        }
    }
    lemma_routed_push_close::<RelayP>(l2, me);
    let l3 = relay_seg(l0, me);
    assert(l3.take(lo) =~= l0);
}

// ---------------------------------------------------------------
// The wire: what the hosts carry, against the model's packets
// ---------------------------------------------------------------

pub struct RelayWire;

impl ExecBridge<RelayP> for RelayWire {
    /// The hosts carry the packets themselves.
    type Wire = Packet;

    /// A receipt reads the packet it names.
    open spec fn reads(&self, cfg: (), i: int, e: Entry<RelayP>, w: Packet) -> bool {
        e == Entry::<RelayP>::Recv(w.src as int, w)
    }
    /// A packet handed out is recorded by a `Send` of it.
    open spec fn recorded(&self, cfg: (), j: int, l: Seq<Entry<RelayP>>, w: Packet) -> bool {
        exists|t: int| 0 <= t < l.len() && #[trigger] l[t] == Entry::<RelayP>::Send(w.dst as int, w)
    }
    open spec fn dst(&self, cfg: (), w: Packet) -> int {
        w.dst as int
    }

    open spec fn is_rcv(&self, e: Entry<RelayP>) -> bool { e is Recv }

    open spec fn rcv_pos(&self, cfg: (), log: Seq<Entry<RelayP>>, k: int) -> int { crate::protocol::ghost_log_exec::trig_pos::<RelayP>(log, k) }

    open spec fn at_close(&self) -> bool { false }

    proof fn lemma_consumed_pos(&self, cfg: (), i: int, log: Seq<Entry<RelayP>>, k: int) {
        lemma_boundaries_adjacent::<RelayP>(log, k);
        gx::lemma_opener_pos::<RelayP>(log, seg_hi::<RelayP>(log, k) - 1);
    }

    proof fn lemma_bridge(&self, cfg: (), i: int, li: Seq<Entry<RelayP>>, k: int, j: int, lj: Seq<Entry<RelayP>>, h: int, w: Packet) {
        // The packet the segment consumes is the one its trigger reads.
        lemma_boundaries_adjacent::<RelayP>(li, k);
        gx::lemma_opener_pos::<RelayP>(li, seg_hi::<RelayP>(li, k) - 1);
        assert(RelayP::consumed(cfg, i, li, k) == Some(w));
        // Its `Send` lies below `h`, in a closed segment of the sender, which emits it.
        let lh = lj.take(h);
        let t = choose|t: int| 0 <= t < lh.len() && #[trigger] lh[t] == Entry::<RelayP>::Send(w.dst as int, w);
        assert(lj[t] == lh[t]);
        let k1 = gx::lemma_seg_containing::<RelayP>(lj, t);
        lemma_boundaries_adjacent::<RelayP>(lj, k1);
        gx::lemma_send_between::<RelayP>(lj, seg_lo::<RelayP>(lj, k1), seg_hi::<RelayP>(lj, k1), t);
        assert(RelayP::emits(cfg, j, lj, k1, RelayP::consumed(cfg, i, li, k)->Some_0));
        assert(0 <= k1 < nsegs::<RelayP>(lj) && seg_lo::<RelayP>(lj, k1) <= t < seg_hi::<RelayP>(lj, k1) && t < h
            && !is_mark::<RelayP>(lj[t]) && RelayP::emits(cfg, j, lj, k1, RelayP::consumed(cfg, i, li, k)->Some_0));
    }
}

// ---------------------------------------------------------------
// The node: one function, verified alone
// ---------------------------------------------------------------

pub struct RelayNode {
    /// The node's index: 0 (A) or 1 (B).
    pub me: u8,
    /// Its ghost log.
    pub log: Ghost<Seq<Entry<RelayP>>>,
    /// The packets it has handed out (returned to the host), in order.
    pub sent: Ghost<Seq<Packet>>,
    /// The packets it has been handed (passed to `on_msg`), in order.
    pub recvd: Ghost<Seq<Packet>>,
}

impl RelayNode {
    /// At every call boundary: the log is certified, every packet handed out is recorded (IOMatch's send half),
    /// and every receipt in the log reads a packet handed in (its receive half).
    pub open spec fn inv(&self) -> bool {
        &&& node_id(self.me as int)
        &&& node_cert_from::<RelayP>((), self.log@, self.me as int)
        &&& gx::sends_recorded::<RelayP, RelayWire>(RelayWire, (), self.me as int, self.log@, self.sent@)
        &&& gx::recvs_read::<RelayP, RelayWire>(RelayWire, (), self.me as int, self.log@, self.recvd@)
    }

    pub fn new(me: u8) -> (n: Self)
        requires me == 0 || me == 1,
        ensures relay_fresh(n), n.me == me,
    {
        proof { lemma_empty_cert(me as int); }
        RelayNode { me, log: Ghost(Seq::empty()), sent: Ghost(Seq::empty()), recvd: Ghost(Seq::empty()) }
    }

    /// The example's function: handed `m`, if it is the other node's letter addressed here, send this node's
    /// letter (returned to the host, which transmits it); otherwise ignore it.
    pub fn on_msg(&mut self, m: Packet) -> (out: Option<Packet>)
        requires old(self).inv(),
        ensures
            relay_call(*old(self), *self),
            self.recvd@ == old(self).recvd@.push(m),
            self.sent@ == (match out { Some(o) => old(self).sent@.push(o), None => old(self).sent@ }),
    {
        let ghost me = self.me as int;
        let ghost l0 = self.log@;
        let ghost s0 = self.sent@;
        let ghost r0 = self.recvd@;
        self.recvd = Ghost(self.recvd@.push(m));
        let other: u8 = 1 - self.me;
        if m.src == other && m.dst == self.me && m.body == other {
            let out = Packet { src: self.me, dst: other, body: self.me };
            proof {
                assert(m == out_of(1 - me));
                assert(out == out_of(me));
                lemma_relay_seg(l0, me);
            }
            self.log = Ghost(relay_seg(l0, me));
            self.sent = Ghost(self.sent@.push(out));
            proof {
                let l3 = self.log@;
                let s1 = self.sent@;
                let r1 = self.recvd@;
                let lo = l0.len() as int;
                // Send half: the old sends keep their records; the new one is recorded at lo + 1.
                assert forall|u: int| 0 <= u < s1.len() implies RelayWire.recorded((), me, l3, #[trigger] s1[u]) by {
                    if u < s0.len() {
                        assert(s1[u] == s0[u]);
                        assert(RelayWire.recorded((), me, l0, s0[u]));
                        let t = choose|t: int| 0 <= t < l0.len() && #[trigger] l0[t] == Entry::<RelayP>::Send(s0[u].dst as int, s0[u]);
                        assert(l3[t] == l0[t]);
                    } else {
                        assert(s1[u] == out);
                        assert(l3[lo + 1] == Entry::<RelayP>::Send(out.dst as int, out));
                    }
                }
                // Receive half: the old receipts keep their packets; the new one reads `m`.
                assert forall|q: int| 0 <= q < l3.len() && (#[trigger] l3[q]) is Recv implies
                    exists|t: int| 0 <= t < r1.len() && RelayWire.reads((), me, l3[q], #[trigger] r1[t]) by {
                    if q < lo {
                        assert(l3[q] == l0[q]);
                        let t = choose|t: int| 0 <= t < r0.len() && RelayWire.reads((), me, l0[q], #[trigger] r0[t]);
                        assert(r1[t] == r0[t]);
                    } else {
                        assert(q == lo);
                        assert(r1[r0.len() as int] == m);
                        assert(RelayWire.reads((), me, l3[q], r1[r0.len() as int]));
                    }
                }
            }
            Some(out)
        } else {
            proof {
                lemma_log_grows_refl::<RelayP>(l0);
                let r1 = self.recvd@;
                assert forall|q: int| 0 <= q < l0.len() && (#[trigger] l0[q]) is Recv implies
                    exists|t: int| 0 <= t < r1.len() && RelayWire.reads((), me, l0[q], #[trigger] r1[t]) by {
                    let t = choose|t: int| 0 <= t < r0.len() && RelayWire.reads((), me, l0[q], #[trigger] r0[t]);
                    assert(r1[t] == r0[t]);
                }
            }
            None
        }
    }
}

/// What `new` ensures.
pub open spec fn relay_fresh(a: RelayNode) -> bool {
    &&& a.inv()
    &&& a.log@.len() == 0 && a.sent@.len() == 0 && a.recvd@.len() == 0
}

/// What `on_msg` ensures, between two call boundaries.
pub open spec fn relay_call(a: RelayNode, b: RelayNode) -> bool {
    &&& b.inv()
    &&& b.me == a.me
    &&& log_grows::<RelayP>(a.log@, b.log@)
    &&& gx::grows(a.sent@, b.sent@)
    &&& gx::grows(a.recvd@, b.recvd@)
}

// ---------------------------------------------------------------
// Runs
// ---------------------------------------------------------------

/// A node's run as the run model sees it: its states at the call boundaries, and the calls' real times.
pub open spec fn relay_run(st: Seq<RelayNode>, ts: Seq<int>, te: Seq<int>) -> NodeRun<RelayP, Packet> {
    NodeRun {
        logs: Seq::new(st.len(), |c: int| st[c].log@),
        sent: Seq::new(st.len(), |c: int| st[c].sent@),
        recvd: Seq::new(st.len(), |c: int| st[c].recvd@),
        ts: ts,
        te: te,
    }
}

pub open spec fn relay_runs(sts: Seq<Seq<RelayNode>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> Seq<NodeRun<RelayP, Packet>> {
    Seq::new(sts.len(), |i: int| relay_run(sts[i], ts[i], te[i]))
}

/// Node `i`'s run: a fresh node `i`, each call an `on_msg`, one call at a time (P1).
pub open spec fn relay_run_ok(i: int, st: Seq<RelayNode>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len()
    &&& relay_fresh(st[0])
    &&& st[0].me as int == i
    &&& forall|c: int| 0 <= c < ts.len() ==> #[trigger] relay_call(st[c], st[c + 1])
    &&& gx::timing_ok(relay_run(st, ts, te))
}

/// What the calls keep: the invariant and the index.
pub proof fn lemma_relay_kept(i: int, st: Seq<RelayNode>, ts: Seq<int>, te: Seq<int>, c: int)
    requires relay_run_ok(i, st, ts, te), 0 <= c < st.len(),
    ensures st[c].inv(), st[c].me == st[0].me,
    decreases c,
{
    if c > 0 {
        lemma_relay_kept(i, st, ts, te, c - 1);
        let c1 = c - 1;
        assert(relay_call(st[c1], st[c1 + 1]));
        assert(c1 + 1 == c);
    }
}

/// The function's contract gives the run model's per-call guarantees.
pub proof fn lemma_relay_node_ok(i: int, st: Seq<RelayNode>, ts: Seq<int>, te: Seq<int>)
    requires relay_run_ok(i, st, ts, te),
    ensures gx::node_ok::<RelayP, RelayWire>(RelayWire, (), i, relay_run(st, ts, te)),
{
    let r = relay_run(st, ts, te);
    assert(gx::shape_ok(r));
    assert(r.recvd[0].len() == 0);
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies #[trigger] gx::call_ok(r, c) by {
        assert(relay_call(st[c], st[c + 1]));
    }
    assert forall|c: int| 0 <= c <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<RelayP, RelayWire>(RelayWire, (), i, r, c) by {
        lemma_relay_kept(i, st, ts, te, c);
        assert(r.logs[c] == st[c].log@ && r.sent[c] == st[c].sent@ && r.recvd[c] == st[c].recvd@);
    }
}

/// A run of the two nodes meets the run model's premises, and its final logs are certified.
pub proof fn lemma_relay_exec_ok(sts: Seq<Seq<RelayNode>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>)
    requires
        sts.len() == 2, ts.len() == 2, te.len() == 2,
        forall|i: int| 0 <= i < 2 ==> relay_run_ok(i, #[trigger] sts[i], ts[i], te[i]),
        gx::net_ok::<RelayP, RelayWire>(RelayWire, (), relay_runs(sts, ts, te)),
    ensures
        certs_ok::<RelayP>((), gx::finals(relay_runs(sts, ts, te))),
        gx::exec_ok::<RelayP, RelayWire>(RelayWire, (), relay_runs(sts, ts, te)),
{
    let runs = relay_runs(sts, ts, te);
    let logs = gx::finals(runs);
    assert forall|i: int| 0 <= i < 2 implies node_cert_from::<RelayP>((), #[trigger] logs[i], i) by {
        let st = sts[i];
        assert(relay_run_ok(i, st, ts[i], te[i]));
        lemma_relay_kept(i, st, ts[i], te[i], st.len() - 1);
        assert(logs[i] == gx::final_log(runs[i]));
        assert(logs[i] == st[st.len() - 1].log@);
    }
    assert forall|i: int| 0 <= i < runs.len() implies gx::node_ok::<RelayP, RelayWire>(RelayWire, (), i, #[trigger] runs[i]) by {
        lemma_relay_node_ok(i, sts[i], ts[i], te[i]);
    }
    assert forall|i: int| 0 <= i < runs.len() implies gx::timing_ok(#[trigger] runs[i]) by {
        assert(relay_run_ok(i, sts[i], ts[i], te[i]));
    }
}

/// THE RELAY, as a distributed system: every run of fresh nodes whose calls are `on_msg`, under P1-P3, has a
/// schedule that runs every closed segment once, and is a behavior of the distributed model.
pub proof fn theorem_relay_run(sts: Seq<Seq<RelayNode>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        sts.len() == 2, ts.len() == 2, te.len() == 2,
        forall|i: int| 0 <= i < 2 ==> relay_run_ok(i, #[trigger] sts[i], ts[i], te[i]),
        gx::net_ok::<RelayP, RelayWire>(RelayWire, (), relay_runs(sts, ts, te)),
    ensures
        sched_ok::<RelayP>((), gx::finals(relay_runs(sts, ts, te)), sched),
        causal::<RelayP>((), gx::finals(relay_runs(sts, ts, te)), sched),
        forall|i: int| 0 <= i < 2 ==> #[trigger] count(sched, i, sched.len() as int) == nsegs::<RelayP>(gx::finals(relay_runs(sts, ts, te))[i]),
        behavior_of::<RelayP>((), gx::finals(relay_runs(sts, ts, te)), sched)[0] == Set::<Packet>::empty(),
        forall|k: int| #![trigger behavior_of::<RelayP>((), gx::finals(relay_runs(sts, ts, te)), sched)[k]] 0 <= k < sched.len() ==>
            RelayP::dnext((), behavior_of::<RelayP>((), gx::finals(relay_runs(sts, ts, te)), sched)[k],
                behavior_of::<RelayP>((), gx::finals(relay_runs(sts, ts, te)), sched)[k + 1]),
{
    lemma_relay_exec_ok(sts, ts, te);
    gx::theorem_exec_run::<RelayP, RelayWire>(RelayWire, (), relay_runs(sts, ts, te))
}

// ---------------------------------------------------------------
// The cycle
// ---------------------------------------------------------------

/// The cyclic logs: A = cyc(0) = [Recv b, Send a, Close], B = cyc(1) = [Recv a, Send b, Close].
pub open spec fn cyc(i: int) -> Seq<Entry<RelayP>> {
    relay_seg(Seq::<Entry<RelayP>>::empty(), i)
}

/// Each cyclic log, alone, is certified: one node cannot tell it from a real one.
pub proof fn lemma_cycle_certified(i: int)
    requires node_id(i),
    ensures node_cert_from::<RelayP>((), cyc(i), i),
{
    lemma_empty_cert(i);
    lemma_relay_seg(Seq::<Entry<RelayP>>::empty(), i);
}

/// A cyclic log is one segment, consuming the other node's letter and emitting its own.
pub proof fn lemma_cycle_facts(i: int)
    requires node_id(i),
    ensures
        nsegs::<RelayP>(cyc(i)) == 1,
        RelayP::consumed((), i, cyc(i), 0) == Some(out_of(1 - i)),
        seg_sent::<RelayP>(cyc(i), 0) == seq![out_of(i)],
{
    let e0 = Seq::<Entry<RelayP>>::empty();
    let l1 = e0.push(Entry::<RelayP>::Recv(1 - i, out_of(1 - i)));
    let l2 = l1.push(Entry::<RelayP>::Send(1 - i, out_of(i)));
    let l = cyc(i);
    assert(l.drop_last() =~= l2);
    assert(l2.drop_last() =~= l1);
    assert(l1.drop_last() =~= e0);
    assert(boundaries::<RelayP>(e0) == seq![0int]);
    assert(boundaries::<RelayP>(l1) == seq![0int]);
    assert(boundaries::<RelayP>(l2) == seq![0int]);
    assert(boundaries::<RelayP>(l) == seq![0int].push(3));
    lemma_cycle_certified(i);
    lemma_seg_facts::<RelayP>((), l, i, 0);
}

/// C2 at node `i`'s segment of the cyclic logs: the packet it consumes came from a segment with a smaller stamp,
/// and only the other node's segment emits it.
proof fn lemma_cycle_c2(logs: Seq<Seq<Entry<RelayP>>>, stamp: Seq<Seq<int>>, i: int)
    requires run_ok::<RelayP>((), logs, stamp), logs == seq![cyc(0), cyc(1)], node_id(i),
    ensures stamp[1 - i][0] < stamp[i][0],
{
    lemma_cycle_facts(0);
    lemma_cycle_facts(1);
    assert(logs[0] == cyc(0) && logs[1] == cyc(1));
    assert(RelayP::consumed((), i, logs[i], 0) == Some(out_of(1 - i)));
    let (j, k1) = choose|j: int, k1: int| 0 <= j < 2 && 0 <= k1 < nsegs::<RelayP>(logs[j])
        && #[trigger] RelayP::emits((), j, logs[j], k1, RelayP::consumed((), i, logs[i], 0)->Some_0)
        && stamp[j][k1] < stamp[i][0];
    assert(logs[j] == cyc(j));
    assert(k1 == 0);
    assert(seg_sent::<RelayP>(logs[j], 0) == seq![out_of(j)]);
    assert(seq![out_of(j)].contains(out_of(1 - i)));
    let x = choose|x: int| 0 <= x < seq![out_of(j)].len() && seq![out_of(j)][x] == out_of(1 - i);
    assert(x == 0);
    assert(out_of(j).src == out_of(1 - i).src);
    assert(j == 1 - i);
}

/// The cyclic logs, taken together, pass every per-node check.
pub proof fn lemma_cycle_certs(logs: Seq<Seq<Entry<RelayP>>>)
    requires logs == seq![cyc(0), cyc(1)],
    ensures certs_ok::<RelayP>((), logs),
{
    assert forall|i: int| 0 <= i < 2 implies node_cert_from::<RelayP>((), #[trigger] logs[i], i) by {
        lemma_cycle_certified(i);
    }
}

/// No run under P1-P3 whose logs are certified and meet the run model's per-call guarantees ends with the cyclic
/// logs: by the run model, the stamps would meet C2, and C2 puts each segment's stamp below the other's.
pub proof fn lemma_no_cyclic_run(runs: Seq<NodeRun<RelayP, Packet>>)
    requires
        gx::exec_ok::<RelayP, RelayWire>(RelayWire, (), runs),
        gx::finals(runs) == seq![cyc(0), cyc(1)],
    ensures false,
{
    let logs = gx::finals(runs);
    lemma_cycle_certs(logs);
    gx::theorem_exec_run_ok::<RelayP, RelayWire>(RelayWire, (), runs);
    let stamp = gx::exec_stamp(runs);
    lemma_cycle_c2(logs, stamp, 0);
    lemma_cycle_c2(logs, stamp, 1);
}

/// THE CYCLE, end to end: no run of the verified `on_msg` under P1-P3 ends with the cyclic logs.
pub proof fn theorem_no_cycle(sts: Seq<Seq<RelayNode>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>)
    requires
        sts.len() == 2, ts.len() == 2, te.len() == 2,
        forall|i: int| 0 <= i < 2 ==> relay_run_ok(i, #[trigger] sts[i], ts[i], te[i]),
        gx::net_ok::<RelayP, RelayWire>(RelayWire, (), relay_runs(sts, ts, te)),
        gx::finals(relay_runs(sts, ts, te)) == seq![cyc(0), cyc(1)],
    ensures false,
{
    lemma_relay_exec_ok(sts, ts, te);
    lemma_no_cyclic_run(relay_runs(sts, ts, te));
}

} // verus!

//! [A20-8] libp2p-kad as an instance of the run model (`protocol/ghost_log_exec.rs`).
//!
//! A Kademlia segment carries the packet it consumes in its `Close` label (`KadLabel::recv`), and the behaviour's
//! entry points close every segment they open (`inv` has `fully_closed`). So the receipt is read at the `Close`
//! (`at_close`), and the run model asks that the log be closed at every call boundary, which `inv` gives.
//!
//! The wire is the model's packet.
//!
//! [A24, KIO] *What a node has handed out* is read off its send record (`Behaviour::sent_of`, `surface/io.rs`): the
//! packets of the messages the behaviour put on a way out to a handler, each entered by a send wrapper with the
//! packet of the step that logged it. A `Send` the log records for a message that never got that far is not in
//! it. Until A24 this was every `Send` of the log.
//!
//! *What a node has been handed* is still read off the log (`gx::picks`): the packets its segments consumed. The
//! receive record (`Behaviour::recvd_of`) holds events, not packets: the event a handler hands in is not the event
//! the sender handed out (the handler and the transport lie between: KG2, KG20), and which packet an event is read
//! as is decided by the arm that consumes it. `recv_ok` in `inv` ties the two: every packet consumed, an event of
//! the receive record reads as (`lemma_exec_recv`).
//!
//! What stays trusted (P1 to P3 at this wire): a node's calls do not overlap; a packet a call consumed was
//! recorded as sent by a call, of some node, that had returned before the consuming call began, and names the
//! consumer as its destination; and the case's scope (`timely_log`: with `delta`, every packet was consumed in
//! time). C1 and C2 of `run_ok` are no longer premises.
//!
//! Port-owned. Kept out of `kad/mod.rs` (declared from `ports/mod.rs`), as the other bridges are.

use vstd::prelude::*;
use crate::protocol::Kademlia::types as spec;
use crate::protocol::Kademlia::ghost_log as gl;
use crate::protocol::Kademlia::ghost_log::{KadNodeP, Entry};
use crate::protocol::Kademlia::compose as kc;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_core as gk;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::ExecBridge;
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::ports::kad::Behaviour;
use crate::ports::kad::store::RecordStore;
use crate::ports::kad::surface::io as kio;

verus! {

// ---------------------------------------------------------------
// The two records, read off the log
// ---------------------------------------------------------------

/// The packet a `Send` records.
pub open spec fn send_pkt() -> spec_fn(Entry) -> Option<spec::Packet> {
    |e: Entry| match e { gk::Entry::Send(_, p) => Option::Some(p), _ => Option::None }
}

/// The packet a segment consumed: its `Close` label's.
pub open spec fn recv_pkt() -> spec_fn(Entry) -> Option<spec::Packet> {
    |e: Entry| match e { gk::Entry::Close(l) => l.recv, _ => Option::None }
}

// ---------------------------------------------------------------
// The bridge
// ---------------------------------------------------------------

/// [A20-8] The run model's view of Kademlia's wire: the model's packets.
pub struct KadWire;

impl ExecBridge<KadNodeP> for KadWire {
    type Wire = spec::Packet;

    open spec fn reads(&self, c: spec::Config, i: int, e: Entry, w: spec::Packet) -> bool {
        recv_pkt()(e) == Option::Some(w)
    }

    open spec fn recorded(&self, c: spec::Config, j: int, l: Seq<Entry>, w: spec::Packet) -> bool {
        exists|t: int| 0 <= t < l.len() && send_pkt()(#[trigger] l[t]) == Option::Some(w)
    }

    open spec fn dst(&self, c: spec::Config, w: spec::Packet) -> int {
        w.dst as int
    }

    open spec fn is_rcv(&self, e: Entry) -> bool { recv_pkt()(e) is Some }

    open spec fn rcv_pos(&self, c: spec::Config, log: Seq<Entry>, k: int) -> int { gc::seg_hi::<KadNodeP>(log, k) - 1 }

    open spec fn at_close(&self) -> bool { true }

    proof fn lemma_consumed_pos(&self, c: spec::Config, i: int, log: Seq<Entry>, k: int) {
        gc::lemma_seg_facts::<KadNodeP>(KadNodeP::init_of(c, i), log, KadNodeP::consts(c, i), k);
    }

    proof fn lemma_bridge(&self, c: spec::Config, i: int, li: Seq<Entry>, k: int, j: int, lj: Seq<Entry>, h: int, w: spec::Packet) {
        gc::lemma_seg_facts::<KadNodeP>(KadNodeP::init_of(c, i), li, KadNodeP::consts(c, i), k);
        // The packet the segment consumes is the one its Close names: `w`.
        assert(KadNodeP::consumed(c, i, li, k) == Option::Some(w));
        // `j` recorded it below `h`, inside a closed segment.
        let lt = lj.take(h);
        let t = choose|t: int| 0 <= t < lt.len() && send_pkt()(#[trigger] lt[t]) == Option::Some(w);
        assert(lt[t] == lj[t]);
        assert(lj[t] is Send && lj[t]->Send_1 == w);
        let k1 = gx::lemma_seg_containing::<KadNodeP>(lj, t);
        gc::lemma_seg_facts::<KadNodeP>(KadNodeP::init_of(c, j), lj, KadNodeP::consts(c, j), k1);
        gx::lemma_send_between::<KadNodeP>(lj, gc::seg_lo::<KadNodeP>(lj, k1), gc::seg_hi::<KadNodeP>(lj, k1), t);
        let sent = gc::seg_sent::<KadNodeP>(lj, k1);
        assert(sent.contains(w));
        assert(sent.to_set().contains(w));
        assert(KadNodeP::emits(c, j, lj, k1, w));
        assert(!gk::is_mark::<KadNodeP>(lj[t]));
        assert(0 <= k1 < gc::nsegs::<KadNodeP>(lj) && gc::seg_lo::<KadNodeP>(lj, k1) <= t < gc::seg_hi::<KadNodeP>(lj, k1) && t < h
            && !gk::is_mark::<KadNodeP>(lj[t]) && KadNodeP::emits(c, j, lj, k1, KadNodeP::consumed(c, i, li, k)->Some_0));
    }
}

// ---------------------------------------------------------------
// Runs of behaviours
// ---------------------------------------------------------------

/// One call of a behaviour: what every verified entry point ensures (the step contract: `inv` kept, the log grows,
/// [A24, KIO] the send record gains what the call handed out: nothing, `sent_same`, or some messages, `sent_some`).
#[verifier::prophetic]
pub open spec fn kad_call<TStore: RecordStore>(a: Behaviour<TStore>, b: Behaviour<TStore>) -> bool {
    &&& b.inv()
    &&& gl::log_grows(a.log_of(), b.log_of())
    &&& kio::sent_some(a.sent_of(), b.sent_of())
}

/// A fresh behaviour: what `Behaviour::with_config` ensures.
#[verifier::prophetic]
pub open spec fn kad_fresh<TStore: RecordStore>(a: Behaviour<TStore>) -> bool {
    &&& a.inv()
    &&& a.log_of() == Seq::<Entry>::empty()
}

/// A node's run as the run model sees it: its logs at the call boundaries, the two records read off them, and the
/// calls' times.
pub open spec fn kad_run<TStore: RecordStore>(st: Seq<Behaviour<TStore>>, ts: Seq<int>, te: Seq<int>) -> gx::NodeRun<KadNodeP, spec::Packet> {
    gx::NodeRun {
        logs: Seq::new(st.len(), |x: int| st[x].log_of()),
        sent: Seq::new(st.len(), |x: int| kio::pkts(st[x].sent_of())), // [A24, KIO] the send record's packets
        recvd: Seq::new(st.len(), |x: int| gx::picks(st[x].log_of(), recv_pkt())),
        ts: ts,
        te: te,
    }
}

pub open spec fn kad_runs<TStore: RecordStore>(sts: Seq<Seq<Behaviour<TStore>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> Seq<gx::NodeRun<KadNodeP, spec::Packet>> {
    Seq::new(sts.len(), |i: int| kad_run(sts[i], ts[i], te[i]))
}

/// Node `i`'s run under the configuration `c`: a fresh behaviour, each call a verified entry point, one call at a
/// time (P1); the node's rank is `i` and its configuration `c` (read at its last boundary, as `theorem_port_run`
/// does), and it consumed every packet in time (the scope).
#[verifier::prophetic]
pub open spec fn kad_run_ok<TStore: RecordStore>(c: spec::Config, i: int, st: Seq<Behaviour<TStore>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len()
    &&& kad_fresh(st[0])
    &&& forall|x: int| 0 <= x < ts.len() ==> #[trigger] kad_call(st[x], st[x + 1])
    &&& st[st.len() - 1].gid() == i as nat
    &&& st[st.len() - 1].cfg_of() == c
    &&& kc::timely_log(c, st[st.len() - 1].log_of())
    &&& gx::timing_ok(kad_run(st, ts, te))
}

/// The port's element-wise growth is the library's.
pub proof fn lemma_kad_grows(a: Seq<Entry>, b: Seq<Entry>)
    requires gl::log_grows(a, b),
    ensures gk::log_grows::<KadNodeP>(a, b),
{
    assert(b.take(a.len() as int) =~= a);
}

/// Every boundary keeps the invariant.
pub proof fn lemma_kad_kept<TStore: RecordStore>(c: spec::Config, i: int, st: Seq<Behaviour<TStore>>, ts: Seq<int>, te: Seq<int>, x: int)
    requires kad_run_ok(c, i, st, ts, te), 0 <= x < st.len(),
    ensures st[x].inv(),
{
    if x > 0 {
        let x1 = x - 1;
        assert(kad_call(st[x1], st[x1 + 1]));
    }
}

/// The step contracts and the fresh behaviour give the run model's per-call guarantees.
pub proof fn lemma_kad_node_ok<TStore: RecordStore>(c: spec::Config, i: int, st: Seq<Behaviour<TStore>>, ts: Seq<int>, te: Seq<int>)
    requires kad_run_ok(c, i, st, ts, te),
    ensures gx::node_ok::<KadNodeP, KadWire>(KadWire, c, i, kad_run(st, ts, te)),
{
    let r = kad_run(st, ts, te);
    let b = KadWire;
    assert(gx::shape_ok(r));
    assert(r.recvd[0].len() == 0);
    assert forall|x: int| 0 <= x < gx::ncalls(r) implies #[trigger] gx::call_ok(r, x) by {
        assert(kad_call(st[x], st[x + 1]));
        lemma_kad_grows(st[x].log_of(), st[x + 1].log_of());
        kio::lemma_pkts_grows(st[x].sent_of(), st[x + 1].sent_of()); // [A24, KIO]
        gx::lemma_picks_grows::<KadNodeP, spec::Packet>(st[x].log_of(), st[x + 1].log_of(), recv_pkt());
    }
    assert forall|x: int| 0 <= x <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<KadNodeP, KadWire>(b, c, i, r, x) by {
        let l = st[x].log_of();
        let sent = kio::pkts(st[x].sent_of());
        let recvd = gx::picks(l, recv_pkt());
        assert(r.logs[x] == l && r.sent[x] == sent && r.recvd[x] == recvd);
        lemma_kad_kept(c, i, st, ts, te, x);
        st[x].lemma_exec_io(); // [A24, KIO] every packet of the send record is a `Send` of the log
        assert forall|u: int| 0 <= u < sent.len() implies b.recorded(c, i, l, #[trigger] sent[u]) by {
            kio::lemma_tx_ok_recorded(st[x].gid(), st[x].sent_of(), l, u);
            let p = sent[u];
            let t = choose|t: int| 0 <= t < l.len() && #[trigger] l[t] == gk::Entry::<KadNodeP>::Send(p.dst as int, p);
            assert(send_pkt()(l[t]) == Option::Some(p));
        }
        assert forall|q: int| 0 <= q < l.len() && b.is_rcv(#[trigger] l[q]) implies
            exists|t: int| 0 <= t < recvd.len() && b.reads(c, i, l[q], #[trigger] recvd[t]) by {
            gx::lemma_picks_has::<KadNodeP, spec::Packet>(l, recv_pkt(), q);
            let t = choose|t: int| 0 <= t < recvd.len() && #[trigger] recvd[t] == recv_pkt()(l[q])->Some_0;
            assert(b.reads(c, i, l[q], recvd[t]));
        }
        lemma_kad_kept(c, i, st, ts, te, x);
        st[x].lemma_exec_cert();
        assert(gk::fully_closed::<KadNodeP>(l));
    }
}

/// [A20-8] libp2p-kad, end to end, for every run: `c.n` fresh behaviours, each call a verified entry point, under
/// P1 to P3 (`timing_ok` per node, `net_ok` across them) and the case's scope, have a schedule that runs every
/// closed segment once and forms a behavior of the distributed Kademlia model. `run_ok` is no longer a premise.
pub proof fn theorem_exec_kad<TStore: RecordStore>(c: spec::Config, sts: Seq<Seq<Behaviour<TStore>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        sts.len() == c.n, ts.len() == c.n, te.len() == c.n,
        forall|i: int| 0 <= i < c.n ==> kad_run_ok(c, i, #[trigger] sts[i], ts[i], te[i]),
        gx::net_ok::<KadNodeP, KadWire>(KadWire, c, kad_runs(sts, ts, te)),
    ensures
        forall|i: int| 0 <= i < c.n ==> #[trigger] kc::count(sched, i, sched.len() as int) == kc::nsegs(gx::finals(kad_runs(sts, ts, te))[i]),
        crate::protocol::Kademlia::dist::is_behavior(c, kc::behavior_of(c, gx::finals(kad_runs(sts, ts, te)), sched),
            kc::steps_of(gx::finals(kad_runs(sts, ts, te)), sched)),
{
    let runs = kad_runs(sts, ts, te);
    let b = KadWire;
    let logs = gx::finals(runs);
    assert forall|i: int| 0 <= i < c.n implies gl::log_inv(c, i as nat, #[trigger] logs[i]) && gl::fully_closed(logs[i]) by {
        let st = sts[i];
        assert(kad_run_ok(c, i, st, ts[i], te[i]));
        lemma_kad_kept(c, i, st, ts[i], te[i], st.len() - 1);
        st[st.len() - 1].lemma_exec_cert();
        assert(logs[i] == gx::final_log(runs[i]));
        assert(logs[i] == st[st.len() - 1].log_of());
    }
    assert(kc::certs_ok(c, logs));
    kc::lemma_certs_ok(c, logs);
    assert forall|i: int| 0 <= i < runs.len() implies gx::node_ok::<KadNodeP, KadWire>(b, c, i, #[trigger] runs[i]) by {
        lemma_kad_node_ok(c, i, sts[i], ts[i], te[i]);
    }
    assert forall|i: int| 0 <= i < runs.len() implies gx::timing_ok(#[trigger] runs[i]) by {
        assert(kad_run_ok(c, i, sts[i], ts[i], te[i]));
    }
    assert forall|i: int| 0 <= i < runs.len() implies KadNodeP::node_scope(c, i, #[trigger] gx::final_log(runs[i])) by {
        assert(kad_run_ok(c, i, sts[i], ts[i], te[i]));
        assert(gx::final_log(runs[i]) == sts[i][sts[i].len() - 1].log_of());
    }
    assert(gx::exec_ok::<KadNodeP, KadWire>(b, c, runs));
    gx::theorem_exec_run_ok::<KadNodeP, KadWire>(b, c, runs);
    kc::theorem_run(c, logs, gx::exec_stamp(runs))
}

} // verus!

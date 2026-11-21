//! [A20-8] smoltcp as an instance of the run model (`protocol/ghost_log_exec.rs`).
//!
//! A TCP segment of the log carries the wire segment it consumes in its `Close` label (`TcpLabel::recv`), and
//! every entry point of the socket leaves the log closed (`node_inv` has `log_inv`, which has `fully_closed`). So
//! the receipt is read at the `Close` (`at_close`).
//!
//! The wire is the model's packet: a sender (0 or 1) and a segment as the model reads it. [A24] Both records are
//! the socket's I/O records (`SocketGhost::sent`, `::recvd`, smoltcp/coupling.md §13): what it has handed out is
//! the packets `emit` took and the replies `process` returned, what it has been handed is the segments `process`
//! was given, each kept with the segment the socket read it as when it crossed (the two sockets read a `TcpRepr`
//! through their own sequence-number bases, `out_seg`, `in_seg`; they agree under `lemma_view_agree`'s premises,
//! which stay the network contract's). Until A24 both were read off the log (`gx::picks`). That the records and
//! the log agree (`io_inv`) holds at every boundary, from the fresh socket and each call's own I/O equations
//! (`Socket::io_step`).
//!
//! What stays trusted (P1 to P3 at this wire): a socket's calls do not overlap; a segment a call consumed was
//! recorded as sent by a call of the other socket that had returned before the consuming call began; and the
//! case's scope (`opens_once`). C1 and C2 of `run_ok` are no longer premises.
//!
//! Port-owned. Kept out of `smoltcp/mod.rs` (declared from `ports/mod.rs`), as the other bridges are.

use vstd::prelude::*;
use crate::protocol::Tcp::types::{Segment, Config};
use crate::protocol::Tcp::ghost_log::{TcpP, Entry, Rec, grows_by, app_recs, log_inv};
use crate::protocol::Tcp::dist::other;
use crate::protocol::Tcp::view::tcp_cfg;
use crate::protocol::Tcp::compose as tc;
use crate::protocol::Tcp::compose::streams_ok;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_core as gk;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::ExecBridge;
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::ports::smoltcp::socket::tcp::Socket;
use crate::ports::smoltcp::socket::TcpIo; // [A24]

verus! {

// ---------------------------------------------------------------
// The log's packets, as the bridge reads a log
// ---------------------------------------------------------------

/// The packet a `Send` of socket `j` records.
pub open spec fn send_pkt(j: nat) -> spec_fn(Entry) -> Option<(nat, Segment)> {
    |e: Entry| match e { gk::Entry::Send(_, s) => Option::Some((j, s)), _ => Option::None }
}

/// The packet a step of socket `i` consumed: the other socket's, with the segment in its `Close` label.
pub open spec fn recv_pkt(i: nat) -> spec_fn(Entry) -> Option<(nat, Segment)> {
    |e: Entry| match e {
        gk::Entry::Close(l) => match l.recv { Option::Some(s) => Option::Some((other(i), s)), Option::None => Option::None },
        _ => Option::None,
    }
}

// ---------------------------------------------------------------
// The bridge
// ---------------------------------------------------------------

/// [A20-8] The run model's view of TCP's wire: the model's packets (sender, segment).
pub struct TcpWire;

impl ExecBridge<TcpP> for TcpWire {
    type Wire = (nat, Segment);

    open spec fn reads(&self, c: Config, i: int, e: Entry, w: (nat, Segment)) -> bool {
        recv_pkt(i as nat)(e) == Option::Some(w)
    }

    open spec fn recorded(&self, c: Config, j: int, l: Seq<Entry>, w: (nat, Segment)) -> bool {
        exists|t: int| 0 <= t < l.len() && send_pkt(j as nat)(#[trigger] l[t]) == Option::Some(w)
    }

    open spec fn dst(&self, c: Config, w: (nat, Segment)) -> int {
        other(w.0) as int
    }

    open spec fn is_rcv(&self, e: Entry) -> bool { e matches gk::Entry::Close(l) && l.recv is Some }

    open spec fn rcv_pos(&self, c: Config, log: Seq<Entry>, k: int) -> int { gc::seg_hi::<TcpP>(log, k) - 1 }

    open spec fn at_close(&self) -> bool { true }

    proof fn lemma_consumed_pos(&self, c: Config, i: int, log: Seq<Entry>, k: int) {
        gc::lemma_seg_facts::<TcpP>(TcpP::init_of(c, i), log, TcpP::consts(c, i), k);
    }

    proof fn lemma_bridge(&self, c: Config, i: int, li: Seq<Entry>, k: int, j: int, lj: Seq<Entry>, h: int, w: (nat, Segment)) {
        gc::lemma_seg_facts::<TcpP>(TcpP::init_of(c, i), li, TcpP::consts(c, i), k);
        // The packet the step consumes is the one its Close names: `w`.
        assert(TcpP::consumed(c, i, li, k) == Option::Some(w));
        // `j` recorded it below `h`, inside a closed segment, which sends one segment at most.
        let lt = lj.take(h);
        let t = choose|t: int| 0 <= t < lt.len() && send_pkt(j as nat)(#[trigger] lt[t]) == Option::Some(w);
        assert(lt[t] == lj[t]);
        assert(lj[t] is Send && lj[t]->Send_1 == w.1 && w.0 == j as nat);
        let k1 = gx::lemma_seg_containing::<TcpP>(lj, t);
        gc::lemma_seg_facts::<TcpP>(TcpP::init_of(c, j), lj, TcpP::consts(c, j), k1);
        gx::lemma_send_between::<TcpP>(lj, gc::seg_lo::<TcpP>(lj, k1), gc::seg_hi::<TcpP>(lj, k1), t);
        let sent = gc::seg_sent::<TcpP>(lj, k1);
        assert(sent.contains(w.1));
        assert(sent.len() <= 1);
        assert(sent[0] == w.1);
        assert(TcpP::emits(c, j, lj, k1, w));
        assert(!gk::is_mark::<TcpP>(lj[t]));
        assert(0 <= k1 < gc::nsegs::<TcpP>(lj) && gc::seg_lo::<TcpP>(lj, k1) <= t < gc::seg_hi::<TcpP>(lj, k1) && t < h
            && !gk::is_mark::<TcpP>(lj[t]) && TcpP::emits(c, j, lj, k1, TcpP::consumed(c, i, li, k)->Some_0));
    }
}

// ---------------------------------------------------------------
// Runs of sockets
// ---------------------------------------------------------------

/// One call of a socket: what every verified entry point ensures (the step contract: `node_inv` kept; [A24] the log
/// extended by whole records and the I/O records by what crossed, by kind of call, `Socket::io_step`).
pub open spec fn tcp_call<'a>(a: Socket<'a>, b: Socket<'a>) -> bool {
    &&& b.node_inv()
    &&& Socket::io_step(a, b)
}

/// A fresh socket: what `Socket::new` ensures.
pub open spec fn tcp_fresh<'a>(a: Socket<'a>) -> bool {
    &&& a.node_inv()
    &&& a.ghost_log() == Seq::<Entry>::empty()
    &&& a.sent_io() == Seq::<TcpIo>::empty() && a.recvd_io() == Seq::<TcpIo>::empty() // [A24]
}

/// [A24] The model's packets of a send record: this socket's, as it read them.
pub open spec fn out_pkts(j: nat, ios: Seq<TcpIo>) -> Seq<(nat, Segment)> {
    Seq::new(ios.len(), |k: int| (j, ios[k].seg))
}

/// [A24] The model's packets of a receive record: the other socket's, as this one read them.
pub open spec fn in_pkts(i: nat, ios: Seq<TcpIo>) -> Seq<(nat, Segment)> {
    Seq::new(ios.len(), |k: int| (other(i), ios[k].seg))
}

/// Socket `i`'s run as the run model sees it: its logs at the call boundaries, its two I/O records there ([A24],
/// read off the log until then), and the calls' times.
pub open spec fn tcp_run<'a>(i: int, st: Seq<Socket<'a>>, ts: Seq<int>, te: Seq<int>) -> gx::NodeRun<TcpP, (nat, Segment)> {
    gx::NodeRun {
        logs: Seq::new(st.len(), |x: int| st[x].ghost_log()),
        sent: Seq::new(st.len(), |x: int| out_pkts(i as nat, st[x].sent_io())),
        recvd: Seq::new(st.len(), |x: int| in_pkts(i as nat, st[x].recvd_io())),
        ts: ts,
        te: te,
    }
}

/// Socket `i`'s run: a fresh socket, each call a verified entry point, one call at a time (P1); it opens once (the
/// scope).
pub open spec fn tcp_run_ok<'a>(i: int, st: Seq<Socket<'a>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len()
    &&& tcp_fresh(st[0])
    &&& forall|x: int| 0 <= x < ts.len() ==> #[trigger] tcp_call(st[x], st[x + 1])
    &&& tc::opens_once(st[st.len() - 1].ghost_log())
    &&& gx::timing_ok(tcp_run(i, st, ts, te))
}

/// A call's growth is the library's.
pub proof fn lemma_tcp_grows<'a>(a: Socket<'a>, b: Socket<'a>)
    requires tcp_call(a, b),
    ensures gk::log_grows::<TcpP>(a.ghost_log(), b.ghost_log()),
{
    Socket::lemma_io_step_grows(a, b);
    reveal(app_recs);
    let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(a.ghost_log(), b.ghost_log(), rs);
    assert(b.ghost_log().take(a.ghost_log().len() as int) =~= a.ghost_log());
}

/// [A24] Every boundary has IOMatch over the lifetime: the I/O records agree with the log.
pub proof fn lemma_tcp_io<'a>(i: int, st: Seq<Socket<'a>>, ts: Seq<int>, te: Seq<int>, x: int)
    requires tcp_run_ok(i, st, ts, te), 0 <= x < st.len(),
    ensures st[x].io_inv(),
    decreases x,
{
    if x == 0 {
        st[0].lemma_io_inv_fresh();
    } else {
        let x1 = x - 1;
        lemma_tcp_io(i, st, ts, te, x1);
        assert(tcp_call(st[x1], st[x1 + 1]));
        Socket::lemma_io_inv_step(st[x1], st[x1 + 1]);
    }
}

/// Every boundary keeps the coupling.
pub proof fn lemma_tcp_kept<'a>(i: int, st: Seq<Socket<'a>>, ts: Seq<int>, te: Seq<int>, x: int)
    requires tcp_run_ok(i, st, ts, te), 0 <= x < st.len(),
    ensures st[x].node_inv(),
{
    if x > 0 {
        let x1 = x - 1;
        assert(tcp_call(st[x1], st[x1 + 1]));
    }
}

/// The step contracts and the fresh socket give the run model's per-call guarantees.
pub proof fn lemma_tcp_node_ok<'a>(i: int, st: Seq<Socket<'a>>, ts: Seq<int>, te: Seq<int>)
    requires tcp_run_ok(i, st, ts, te),
    ensures gx::node_ok::<TcpP, TcpWire>(TcpWire, tcp_cfg(), i, tcp_run(i, st, ts, te)),
{
    let r = tcp_run(i, st, ts, te);
    let b = TcpWire;
    let c = tcp_cfg();
    assert(gx::shape_ok(r));
    assert(r.recvd[0].len() == 0);
    assert forall|x: int| 0 <= x < gx::ncalls(r) implies #[trigger] gx::call_ok(r, x) by {
        assert(tcp_call(st[x], st[x + 1]));
        lemma_tcp_grows(st[x], st[x + 1]);
        Socket::lemma_io_step_grows(st[x], st[x + 1]); // [A24] the records only grow
        let (sa, sb) = (st[x].sent_io(), st[x + 1].sent_io());
        let (ra, rb) = (st[x].recvd_io(), st[x + 1].recvd_io());
        assert(out_pkts(i as nat, sb).take(sa.len() as int) =~= out_pkts(i as nat, sa)) by {
            assert forall|k: int| 0 <= k < sa.len() implies sb[k] == sa[k] by { assert(sb.take(sa.len() as int)[k] == sb[k]); }
        }
        assert(in_pkts(i as nat, rb).take(ra.len() as int) =~= in_pkts(i as nat, ra)) by {
            assert forall|k: int| 0 <= k < ra.len() implies rb[k] == ra[k] by { assert(rb.take(ra.len() as int)[k] == rb[k]); }
        }
    }
    assert forall|x: int| 0 <= x <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<TcpP, TcpWire>(b, c, i, r, x) by {
        let l = st[x].ghost_log();
        let sent = out_pkts(i as nat, st[x].sent_io());
        let recvd = in_pkts(i as nat, st[x].recvd_io());
        assert(r.logs[x] == l && r.sent[x] == sent && r.recvd[x] == recvd);
        lemma_tcp_io(i, st, ts, te, x); // [A24]
        st[x].lemma_io_inv_bound();
        assert forall|u: int| 0 <= u < sent.len() implies b.recorded(c, i, l, #[trigger] sent[u]) by {
            let io = st[x].sent_io()[u];
            let t = choose|t: int| 0 <= t < l.len() && #[trigger] l[t] is Send && l[t]->Send_1 == io.seg;
            assert(send_pkt(i as nat)(l[t]) == Option::Some(sent[u]));
        }
        assert forall|q: int| 0 <= q < l.len() && b.is_rcv(#[trigger] l[q]) implies
            exists|t: int| 0 <= t < recvd.len() && b.reads(c, i, l[q], #[trigger] recvd[t]) by {
            let t = choose|t: int| 0 <= t < st[x].recvd_io().len() && Some((#[trigger] st[x].recvd_io()[t]).seg) == l[q]->Close_0.recv;
            assert(b.reads(c, i, l[q], recvd[t]));
        }
        lemma_tcp_kept(i, st, ts, te, x);
        st[x].lemma_exec_cert();
        assert(gk::fully_closed::<TcpP>(l));
    }
}

/// [A20-8] smoltcp, end to end, for every run: two fresh sockets, each call a verified entry point, under P1 to P3
/// (`timing_ok` per socket, `net_ok` across them) and the case's scope, satisfy S1 to S3 in both directions at
/// their last boundaries. `run_ok` is no longer a premise.
pub proof fn theorem_exec_smoltcp<'x, 'y>(sa: Seq<Socket<'x>>, sb: Seq<Socket<'y>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>)
    requires
        ts.len() == 2, te.len() == 2,
        tcp_run_ok(0, sa, ts[0], te[0]),
        tcp_run_ok(1, sb, ts[1], te[1]),
        gx::net_ok::<TcpP, TcpWire>(TcpWire, tcp_cfg(), seq![tcp_run(0, sa, ts[0], te[0]), tcp_run(1, sb, ts[1], te[1])]),
    ensures
        streams_ok(sa[sa.len() - 1].ep(), sb[sb.len() - 1].ep()),
        streams_ok(sb[sb.len() - 1].ep(), sa[sa.len() - 1].ep()),
{
    let runs = seq![tcp_run(0, sa, ts[0], te[0]), tcp_run(1, sb, ts[1], te[1])];
    let b = TcpWire;
    let c = tcp_cfg();
    let a1 = sa[sa.len() - 1];
    let b1 = sb[sb.len() - 1];
    let logs = seq![a1.ghost_log(), b1.ghost_log()];
    assert(gx::finals(runs) =~= logs);
    lemma_tcp_kept(0, sa, ts[0], te[0], sa.len() - 1);
    lemma_tcp_kept(1, sb, ts[1], te[1], sb.len() - 1);
    a1.lemma_exec_cert();
    b1.lemma_exec_cert();
    assert(tc::certs_ok(c, logs));
    tc::lemma_certs_ok(c, logs);
    lemma_tcp_node_ok(0, sa, ts[0], te[0]);
    lemma_tcp_node_ok(1, sb, ts[1], te[1]);
    assert forall|i: int| 0 <= i < runs.len() implies gx::node_ok::<TcpP, TcpWire>(b, c, i, #[trigger] runs[i]) by {}
    assert forall|i: int| 0 <= i < runs.len() implies gx::timing_ok(#[trigger] runs[i]) by {}
    assert forall|i: int| 0 <= i < runs.len() implies TcpP::node_scope(c, i, #[trigger] gx::final_log(runs[i])) by {}
    assert(gx::exec_ok::<TcpP, TcpWire>(b, c, runs));
    gx::theorem_exec_run_ok::<TcpP, TcpWire>(b, c, runs);
    crate::ports::smoltcp::socket::tcp::theorem_port_run(a1, b1, gx::exec_stamp(runs));
}

} // verus!

//! [A24, phase 2] The receive record's readings (docs/ghost-log/openraft/roadmap.md §0.10). A message the Engine or
//! its carrier is handed is recorded, where it is handed in, as the spec components it stands for, each with its
//! sender (`EngineOutput::grecvd`). The readings below are those components: the ones the message's payload
//! determines (the same functions the sender records them with, `ae_comps`), and, where the reading depends on this
//! node's state, the one it reads under the same condition the step records it under (never a reading the sender
//! could not have handed out). IOMatch's receive half at a step (`Engine::recv_step`): every receipt the step wrote
//! into the log is one of the messages its record gained.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::Entry;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::raft::message::{LogSegment, VoteRequest, VoteResponse};
use crate::ports::openraft::type_config::alias::VoteOf;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::follow::{first_comp, empty_comp, ent_comp, ae_reads, ae_recvs, batch_map, acc_t0, step_down_recv, recvs_of};
use crate::ports::openraft::coupling::view::{vote_req_view, vote_resp_view, prevote_resp_view};
use crate::ports::openraft_exec_bridge::recvs_seq;
use crate::ports::openraft::coupling::wire::{PMsg, TIo, tg, proj, pread, read_ok, seg_comps, lemma_read_ok_tg, lemma_read_ok_add, lemma_read_ok_empty, lemma_proj_add};
use crate::ports::openraft::coupling::follow::comp_prev;

verus! {

/// A component with its other end: the sender of one handed in, the destination of one handed out.
pub type Io = (int, LRaftMessage);

/// The messages `ms`, each with the other end `p`.
pub open spec fn to_peer(p: int, ms: Seq<LRaftMessage>) -> Seq<Io> {
    Seq::new(ms.len(), |k: int| (p, ms[k]))
}

/// What the entries part of an AppendEntries request at vote `v` stands for, at both ends: the first component (a
/// refusal's), the entry-less component, and one component per entry (the initialization entry, index 0, is outside
/// the view: the first component stands in for it).
pub open spec fn ae_comps(u: Set<u64>, v: VoteOf, seg: LogSegment) -> Seq<LRaftMessage> {
    seq![first_comp(u, v, seg), empty_comp(u, v, seg)]
        + Seq::new(seg.entries@.len(), |t: int| if seg.entries@[t].log_id.index >= 1 { ent_comp(u, v, seg, t) } else { first_comp(u, v, seg) })
}

/// A vote request, from its candidate.
pub open spec fn vote_req_rx(u: Set<u64>, req: VoteRequest) -> Seq<Io> {
    seq![(rank(u, req.vote.leader_id.node_id), vote_req_view(u, req))]
}

/// A vote response, from its voter (`target`, the node the request went to).
pub open spec fn vote_resp_rx(u: Set<u64>, target: u64, resp: VoteResponse) -> Seq<Io> {
    seq![(rank(u, target), vote_resp_view(u, resp, rank(u, target)))]
}

/// A Pre-Vote reply, from its responder: its commit share at 0/0.
pub open spec fn prevote_resp_rx(u: Set<u64>, target: u64, resp: VoteResponse) -> Seq<Io> {
    seq![(rank(u, target), prevote_resp_view(u, resp))]
}

/// A snapshot install request, from its leader.
pub open spec fn snap_rx(u: Set<u64>, v: VoteOf, sn: crate::ports::openraft::type_config::alias::SmSnapshotOf) -> Seq<Io> {
    seq![(rank(u, v.leader_id.node_id), crate::ports::openraft::coupling::snap::snap_msg(u, v, sn))]
}

/// The entries part of an AppendEntries request, from its leader.
pub open spec fn ae_rx(u: Set<u64>, v: VoteOf, seg: LogSegment) -> Seq<Io> {
    to_peer(rank(u, v.leader_id.node_id), ae_comps(u, v, seg))
}

/// The commit share a follower learns from a request (`fcommit::ghost_learn_commit`), when its commit moved.
pub(crate) open spec fn learn_rx(e0: Engine, e2: Engine) -> Seq<Io> {
    if e2.state.commit_view() > e0.state.commit_view() { seq![crate::ports::openraft::coupling::fcommit::learn_recv(e0, e2)] } else { Seq::empty() }
}

/// Whether a follower echoes the read context `x` of a request at vote `v` (`read::ghost_ae_echo`).
pub open spec fn echoes(e: Engine, v: VoteOf, x: int) -> bool {
    x != 0 && e.state.vote.data == v && v.committed && v.leader_id.node_id != e.config.id
}

/// The read probe a follower echoes, from the request's leader.
pub open spec fn echo_rx(e: Engine, v: VoteOf, x: int) -> Seq<Io> {
    let u = e.state.universe();
    if echoes(e, v, x) { seq![(rank(u, v.leader_id.node_id), crate::ports::openraft::coupling::read::echo_msg(u, v, x))] } else { Seq::empty() }
}

/// An AppendEntries request as the carrier is handed it (`CoreProtocol::handle_append_entries_request`): its
/// components, the commit share it taught, the read probe it carried.
pub(crate) open spec fn ae_request_rx(e0: Engine, e2: Engine, req: crate::ports::openraft::raft::message::AppendEntriesRequest, x: int) -> Seq<Io> {
    ae_rx(e0.state.universe(), req.vote, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries })
        + learn_rx(e0, e2) + echo_rx(e2, req.vote, x)
}

// ---- [A24, phase 2, step 3] the readings as the record holds them: each with the physical message it belongs to
// (`wire.rs`), or, for a reading that depends on this node's state, with the row that ties it to its sender

pub open spec fn vote_req_trx(u: Set<u64>, req: VoteRequest) -> Seq<TIo> { tg(vote_req_rx(u, req), PMsg::VoteReq(req)) }

pub open spec fn vote_resp_trx(u: Set<u64>, target: u64, resp: VoteResponse) -> Seq<TIo> { tg(vote_resp_rx(u, target, resp), PMsg::VoteResp(resp)) }

pub open spec fn prevote_resp_trx(u: Set<u64>, target: u64, resp: VoteResponse) -> Seq<TIo> { tg(prevote_resp_rx(u, target, resp), PMsg::PreVoteResp(resp)) }

/// A snapshot is built and sent by host code: its reading is the snapshot request row's (K row 47: its content is the sender's log prefix).
pub open spec fn snap_trx(u: Set<u64>, v: VoteOf, sn: crate::ports::openraft::type_config::alias::SmSnapshotOf) -> Seq<TIo> { tg(snap_rx(u, v, sn), PMsg::Ann(47)) }

/// The physical AppendEntries request a segment at vote `v` is.
pub open spec fn ae_pmsg(v: VoteOf, seg: LogSegment) -> PMsg { PMsg::AppendReq(v, seg.prev_log_id, seg.entries@) }

pub open spec fn ae_trx(u: Set<u64>, v: VoteOf, seg: LogSegment) -> Seq<TIo> { tg(ae_rx(u, v, seg), ae_pmsg(v, seg)) }

/// The commit share learned: its term is the receiver's log's at its new commit (B row 39).
pub(crate) open spec fn learn_trx(e0: Engine, e2: Engine) -> Seq<TIo> { tg(learn_rx(e0, e2), PMsg::Ann(39)) }

/// The read probe echoed: its context is the host's (K row 36).
pub open spec fn echo_trx(e: Engine, v: VoteOf, x: int) -> Seq<TIo> { tg(echo_rx(e, v, x), PMsg::Ann(36)) }

pub(crate) open spec fn ae_request_trx(e0: Engine, e2: Engine, req: crate::ports::openraft::raft::message::AppendEntriesRequest, x: int) -> Seq<TIo> {
    ae_trx(e0.state.universe(), req.vote, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries })
        + learn_trx(e0, e2) + echo_trx(e2, req.vote, x)
}

/// The two ends read a request's entries with one function.
pub proof fn lemma_ae_comps_seg(u: Set<u64>, v: VoteOf, seg: LogSegment)
    ensures ae_comps(u, v, seg) == seg_comps(u, v, seg.prev_log_id, seg.entries@),
{
    let es = seg.entries@;
    assert(ae_comps(u, v, seg) =~= seg_comps(u, v, seg.prev_log_id, es)) by {
        assert(seg.entries.len() == es.len());
        assert forall|t: int| 0 <= t < es.len() implies #[trigger] comp_prev(seg, t) == (if t == 0 { seg.prev_log_id } else { Some(es[t - 1].log_id) }) by {}
    }
}

/// The readings of a request handed in are its payload readings.
pub proof fn lemma_ae_trx_ok(u: Set<u64>, v: VoteOf, seg: LogSegment)
    ensures read_ok(u, ae_trx(u, v, seg)),
{
    let rx = ae_rx(u, v, seg);
    lemma_ae_comps_seg(u, v, seg);
    assert forall|t: int| 0 <= t < rx.len() implies pread(u, (#[trigger] rx[t]).0, ae_pmsg(v, seg), rx[t].1) by {
        assert(rx[t].1 == ae_comps(u, v, seg)[t]);
    }
    lemma_read_ok_tg(u, rx, ae_pmsg(v, seg));
}

pub proof fn lemma_vote_req_trx_ok(u: Set<u64>, req: VoteRequest)
    ensures read_ok(u, vote_req_trx(u, req)),
{
    lemma_read_ok_tg(u, vote_req_rx(u, req), PMsg::VoteReq(req));
}

pub proof fn lemma_vote_resp_trx_ok(u: Set<u64>, target: u64, resp: VoteResponse)
    ensures read_ok(u, vote_resp_trx(u, target, resp)),
{
    lemma_read_ok_tg(u, vote_resp_rx(u, target, resp), PMsg::VoteResp(resp));
}

pub proof fn lemma_prevote_resp_trx_ok(u: Set<u64>, target: u64, resp: VoteResponse)
    ensures read_ok(u, prevote_resp_trx(u, target, resp)),
{
    lemma_read_ok_tg(u, prevote_resp_rx(u, target, resp), PMsg::PreVoteResp(resp));
}

impl Engine {
    /// What the receive record gained from `pre` to `post`.
    pub open spec fn rx_of(pre: Engine, post: Engine) -> Seq<TIo> {
        crate::protocol::ghost_log_io::gain(pre.output.grecvd@@, post.output.grecvd@@)
    }

    /// [A24] IOMatch's receive half at a step: the record only grows, and every receipt the step wrote into the
    /// log is one of the messages the record gained (the library's `recvd_among`, with `rx_reads`). [step 3] Each
    /// reading of a physical message is one of its payload readings (`wire::read_ok`).
    #[verifier::opaque]   // revealed only in `lemma_recv_step_parts`: it keeps the steps' contexts small
    pub open spec fn recv_step(pre: Engine, post: Engine) -> bool {
        &&& crate::protocol::ghost_log_io::recvd_among(pre.output.grecvd@@, post.output.grecvd@@, pre.state.glog().len() as int, post.state.glog(), rx_reads())
        &&& read_ok(pre.state.universe(), Engine::rx_of(pre, post))
    }

    /// `recv_step` as the proofs use it.
    pub open spec fn recv_parts(pre: Engine, post: Engine) -> bool {
        &&& pre.output.grecvd@@.is_prefix_of(post.output.grecvd@@)
        &&& recvs_seq(post.state.glog(), pre.state.glog().len() as int, proj(Engine::rx_of(pre, post)))
        &&& read_ok(pre.state.universe(), Engine::rx_of(pre, post))
    }
}

/// How the log reads a handed-in component: an entry is a receipt (`None`), and a receipt reads `w` when it names
/// `w`'s sender and component.
pub open spec fn rx_reads() -> spec_fn(Entry, Option<TIo>) -> bool {
    |e: Entry, m: Option<TIo>| e is Recv && (m matches Some(w) ==> (w.0, w.1) == (e->Recv_0, e->Recv_1))
}

/// The two say the same.
pub proof fn lemma_recv_step_parts(pre: Engine, post: Engine)
    ensures Engine::recv_step(pre, post) <==> Engine::recv_parts(pre, post),
{
    reveal(Engine::recv_step);
    let rx = Engine::rx_of(pre, post);
    let ps = proj(rx);
    let l = post.state.glog();
    let lo = pre.state.glog().len() as int;
    if Engine::recv_step(pre, post) {
        assert forall|q: int| lo <= q < l.len() && (#[trigger] l[q]) is Recv implies
            exists|t: int| 0 <= t < ps.len() && #[trigger] ps[t] == (l[q]->Recv_0, l[q]->Recv_1) by {
            assert(rx_reads()(l[q], None));
            let t = choose|t: int| 0 <= t < rx.len() && rx_reads()(l[q], Some(#[trigger] rx[t]));
            assert(ps[t] == (rx[t].0, rx[t].1));
        }
    }
    if Engine::recv_parts(pre, post) {
        assert forall|q: int| lo <= q < l.len() && rx_reads()(#[trigger] l[q], None) implies
            exists|t: int| 0 <= t < rx.len() && rx_reads()(l[q], Some(#[trigger] rx[t])) by {
            let t = choose|t: int| 0 <= t < ps.len() && #[trigger] ps[t] == (l[q]->Recv_0, l[q]->Recv_1);
            assert(ps[t] == (rx[t].0, rx[t].1));
            assert(rx_reads()(l[q], Some(rx[t])));
        }
    }
}

/// Every pair of states at once (for the proofs that read several steps).
pub proof fn lemma_recv_step_all()
    ensures forall|pre: Engine, post: Engine| #[trigger] Engine::recv_step(pre, post) <==> Engine::recv_parts(pre, post),
{
    assert forall|pre: Engine, post: Engine| #[trigger] Engine::recv_step(pre, post) <==> Engine::recv_parts(pre, post) by {
        lemma_recv_step_parts(pre, post);
    }
}

/// Every receipt of `l` at or past `lo` is one of `rs`.
pub open spec fn recvs_among(l: Seq<Entry>, lo: int, rs: Seq<Io>) -> bool {
    forall|q: int| lo <= q < l.len() && (#[trigger] l[q]) is Recv ==> rs.contains((l[q]->Recv_0, l[q]->Recv_1))
}

/// A step that was handed nothing and wrote no receipt.
pub broadcast proof fn lemma_recv_step_same(pre: Engine, post: Engine)
    requires
        post.output.grecvd@@ == pre.output.grecvd@@,
        crate::ports::openraft::coupling::segment::recvs_in(post.state.glog(), pre.state.glog().len() as int, Set::empty()),
    ensures #[trigger] Engine::recv_step(pre, post),
{
    lemma_recv_step_all();
    assert(pre.output.grecvd@@.is_prefix_of(post.output.grecvd@@)) by {
        assert(post.output.grecvd@@.subrange(0, pre.output.grecvd@@.len() as int) =~= pre.output.grecvd@@);
    }
    assert(Engine::rx_of(pre, post) =~= Seq::<TIo>::empty());
    assert(proj(Engine::rx_of(pre, post)) =~= Seq::<Io>::empty());
}

/// Nothing gained is the record as it was.
pub broadcast proof fn lemma_gains_none(r0: Seq<TIo>, r1: Seq<TIo>)
    requires r1 == r0,
    ensures #[trigger] crate::protocol::ghost_log_io::recvd_gains(r0, r1, Seq::<TIo>::empty()),
{
    assert(r0 + Seq::<TIo>::empty() =~= r0);
}

/// A step whose record gained `rs`, whose receipts are among them, and whose readings are its messages'.
pub proof fn lemma_recv_step_of(pre: Engine, post: Engine, rs: Seq<TIo>)
    requires
        crate::protocol::ghost_log_io::recvd_gains(pre.output.grecvd@@, post.output.grecvd@@, rs),
        recvs_among(post.state.glog(), pre.state.glog().len() as int, proj(rs)),
        read_ok(pre.state.universe(), rs),
    ensures Engine::recv_step(pre, post),
{
    lemma_recv_step_all();
    let r0 = pre.output.grecvd@@;
    let r1 = post.output.grecvd@@;
    crate::protocol::ghost_log_io::lemma_crossed_grows(r0, r1, rs);
    assert(Engine::rx_of(pre, post) =~= rs);
    let ps = proj(rs);
    let l = post.state.glog();
    assert forall|q: int| pre.state.glog().len() <= q < l.len() && (#[trigger] l[q]) is Recv implies
        exists|t: int| 0 <= t < ps.len() && #[trigger] ps[t] == (l[q]->Recv_0, l[q]->Recv_1) by {
        assert(ps.contains((l[q]->Recv_0, l[q]->Recv_1)));
    }
}

/// A step handed one message, read as `x`, whose receipts are readings of it (`log_grows_in(.., set![x])`).
pub proof fn lemma_recv_step_one(pre: Engine, post: Engine, x: TIo)
    requires
        crate::protocol::ghost_log_io::recvd_gains(pre.output.grecvd@@, post.output.grecvd@@, seq![x]),
        crate::ports::openraft::coupling::segment::recvs_in(post.state.glog(), pre.state.glog().len() as int, set![(x.0, x.1)]),
        read_ok(pre.state.universe(), seq![x]),
    ensures Engine::recv_step(pre, post),
{
    let l = post.state.glog();
    assert(proj(seq![x]) =~= seq![(x.0, x.1)]);
    assert(seq![(x.0, x.1)][0] == (x.0, x.1));
    assert forall|q: int| pre.state.glog().len() <= q < l.len() && (#[trigger] l[q]) is Recv implies proj(seq![x]).contains((l[q]->Recv_0, l[q]->Recv_1)) by {
        assert(set![(x.0, x.1)].contains((l[q]->Recv_0, l[q]->Recv_1)));
    }
    lemma_recv_step_of(pre, post, seq![x]);
}

/// A step handed one physical message `pm`, read as `x` (a payload reading of `pm`, or a row's), whose receipts
/// are readings of it.
pub proof fn lemma_recv_step_tg1(pre: Engine, post: Engine, x: Io, pm: PMsg)
    requires
        crate::protocol::ghost_log_io::recvd_gains(pre.output.grecvd@@, post.output.grecvd@@, tg(seq![x], pm)),
        crate::ports::openraft::coupling::segment::recvs_in(post.state.glog(), pre.state.glog().len() as int, set![x]),
        pm is Ann || pread(pre.state.universe(), x.0, pm, x.1),
    ensures Engine::recv_step(pre, post),
{
    let y = (x.0, x.1, pm);
    assert(tg(seq![x], pm) =~= seq![y]);
    assert(read_ok(pre.state.universe(), seq![y])) by { assert(seq![y][0] == y); }
    assert(set![(y.0, y.1)] =~= set![x]);
    lemma_recv_step_one(pre, post, y);
}

/// A step that may be handed one message, read as `x`: when it is (`b`), its receipts read `x`; when not, it wrote
/// none.
pub proof fn lemma_recv_step_if(pre: Engine, post: Engine, b: bool, x: TIo)
    requires
        crate::protocol::ghost_log_io::recvd_gains(pre.output.grecvd@@, post.output.grecvd@@, if b { seq![x] } else { Seq::<TIo>::empty() }),
        crate::ports::openraft::coupling::segment::recvs_in(post.state.glog(), pre.state.glog().len() as int, set![(x.0, x.1)]),
        !b ==> crate::ports::openraft::coupling::segment::recvs_in(post.state.glog(), pre.state.glog().len() as int, Set::empty()),
        b ==> read_ok(pre.state.universe(), seq![x]),
    ensures Engine::recv_step(pre, post),
{
    if b {
        lemma_recv_step_one(pre, post, x);
    } else {
        assert(proj(Seq::<TIo>::empty()) =~= Seq::<Io>::empty());
        lemma_read_ok_empty(pre.state.universe());
        lemma_recv_step_of(pre, post, Seq::<TIo>::empty());
    }
}

/// Two growths whose receipts are among `rs1`, then among `rs2`.
pub proof fn lemma_recv_two(a: Engine, b: Engine, c: Engine, x1: Set<Io>, rs1: Seq<Io>, x2: Set<Io>, rs2: Seq<Io>)
    requires
        crate::ports::openraft::raft_state::RaftState::log_grows_in(&a.state, &b.state, x1),
        crate::ports::openraft::raft_state::RaftState::log_grows_in(&b.state, &c.state, x2),
        forall|w: Io| #[trigger] x1.contains(w) ==> rs1.contains(w),
        forall|w: Io| #[trigger] x2.contains(w) ==> rs2.contains(w),
    ensures recvs_among(c.state.glog(), a.state.glog().len() as int, rs1 + rs2),
{
    let lb = b.state.glog();
    let lc = c.state.glog();
    assert forall|q: int| a.state.glog().len() <= q < lc.len() && (#[trigger] lc[q]) is Recv implies (rs1 + rs2).contains((lc[q]->Recv_0, lc[q]->Recv_1)) by {
        let w = (lc[q]->Recv_0, lc[q]->Recv_1);
        if q < lb.len() {
            assert(lc[q] == lb[q]);
            assert(x1.contains(w));
            let i = choose|i: int| 0 <= i < rs1.len() && rs1[i] == w;
            assert((rs1 + rs2)[i] == w);
        } else {
            assert(x2.contains(w));
            let i = choose|i: int| 0 <= i < rs2.len() && rs2[i] == w;
            assert((rs1 + rs2)[rs1.len() + i] == w);
        }
    }
}

/// Two steps, one after the other.
pub proof fn lemma_recv_step_trans(a: Engine, b: Engine, c: Engine)
    requires Engine::recv_step(a, b), Engine::recv_step(b, c), b.state.glog().is_prefix_of(c.state.glog()),
        a.state.glog().len() <= b.state.glog().len(), b.state.universe() == a.state.universe(),
    ensures Engine::recv_step(a, c),
{
    lemma_recv_step_all();
    let ra = a.output.grecvd@@;
    let rb = b.output.grecvd@@;
    let rc = c.output.grecvd@@;
    assert(ra.is_prefix_of(rc)) by {
        assert(rc.subrange(0, ra.len() as int) =~= rb.subrange(0, ra.len() as int));
    }
    let t1 = Engine::rx_of(a, b);
    let t2 = Engine::rx_of(b, c);
    assert(Engine::rx_of(a, c) =~= t1 + t2) by {
        assert(rb =~= ra + t1);
        assert(rc =~= rb + t2);
    }
    lemma_read_ok_add(a.state.universe(), t1, t2);
    lemma_proj_add(t1, t2);
    let g1 = proj(t1);
    let g2 = proj(t2);
    let g = proj(Engine::rx_of(a, c));
    assert(g == g1 + g2);
    let lb = b.state.glog();
    let lc = c.state.glog();
    assert forall|q: int| a.state.glog().len() <= q < lc.len() && (#[trigger] lc[q]) is Recv implies
        exists|t: int| 0 <= t < g.len() && #[trigger] g[t] == (lc[q]->Recv_0, lc[q]->Recv_1) by {
        if q < lb.len() {
            assert(lc[q] == lb[q]);
            let t = choose|t: int| 0 <= t < g1.len() && #[trigger] g1[t] == (lb[q]->Recv_0, lb[q]->Recv_1);
            assert(g[t] == g1[t]);
        } else {
            let t = choose|t: int| 0 <= t < g2.len() && #[trigger] g2[t] == (lc[q]->Recv_0, lc[q]->Recv_1);
            assert(g[g1.len() + t] == g2[t]);
        }
    }
}

// ---------------------------------------------------------------
// An AppendEntries request's receipts are among its components
// ---------------------------------------------------------------

/// A Recv's message is among the log's receives.
pub proof fn lemma_recv_in_recvs_of(d: Seq<Entry>, q: int)
    requires 0 <= q < d.len(), d[q] is Recv,
    ensures recvs_of(d).contains(d[q]->Recv_1),
    decreases d.len(),
{
    crate::protocol::ghost_log_bind::lemma_recvs_of_push::<crate::protocol::RaftOR::ghost_log::RaftOrP>(d.drop_last(), d.last());
    assert(d.drop_last().push(d.last()) =~= d);
    if q < d.len() - 1 {
        lemma_recv_in_recvs_of(d.drop_last(), q);
        let k = choose|k: int| 0 <= k < recvs_of(d.drop_last()).len() && recvs_of(d.drop_last())[k] == d.drop_last()[q]->Recv_1;
        assert(recvs_of(d)[k] == recvs_of(d.drop_last())[k]);
    } else {
        assert(recvs_of(d) == recvs_of(d.drop_last()).push(d[q]->Recv_1));
        assert(recvs_of(d)[recvs_of(d).len() - 1] == d[q]->Recv_1);
    }
}

/// The entries past the first are numbered from 1 up (a request's indices are consecutive).
pub open spec fn seg_numbered(seg: LogSegment) -> bool {
    forall|t: int| #![trigger seg.entries@[t]] 1 <= t < seg.entries@.len() ==> seg.entries@[t].log_id.index >= 1
}

/// What a handled request adds to the log's receives is among its components.
pub proof fn lemma_ae_recvs_comps(u: Set<u64>, v: VoteOf, seg: LogSegment, s0: LState, r: crate::ports::openraft::raft::stream_append::StreamAppendResult)
    requires seg_numbered(seg),
    ensures forall|i: int| 0 <= i < ae_recvs(u, v, seg, s0, r).len() ==> ae_comps(u, v, seg).contains(#[trigger] ae_recvs(u, v, seg, s0, r)[i]),
{
    let cs = ae_comps(u, v, seg);
    let f = first_comp(u, v, seg);
    assert(cs[0] == f);
    assert(cs[1] == empty_comp(u, v, seg));
    let k = seg.entries@.len() as int;
    let t0 = acc_t0(seg);
    let bm = batch_map(u, v, seg, t0);
    assert forall|i: int| 0 <= i < bm.len() implies cs.contains(#[trigger] bm[i]) by {
        if t0 < k {
            let t = t0 + i;
            assert(seg.entries@[t].log_id.index >= 1) by {
                if t == 0 { assert(t0 == 0); assert(!(seg.entries.len() > 0 && seg.entries@[0].log_id.index == 0)); }
            }
            assert(cs[2 + t] == ent_comp(u, v, seg, t));
        } else {
            assert(bm[i] == cs[1]);
        }
    }
    let sd = step_down_recv(u, v, f, s0);
    assert forall|i: int| 0 <= i < sd.len() implies cs.contains(#[trigger] sd[i]) by { assert(sd[i] == cs[0]); }
    let rs = ae_recvs(u, v, seg, s0, r);
    assert forall|i: int| 0 <= i < rs.len() implies cs.contains(#[trigger] rs[i]) by {
        match r {
            Err(crate::ports::openraft::raft::StreamAppendError::HigherVote(_)) => { assert(rs[i] == cs[0]); }
            Err(crate::ports::openraft::raft::StreamAppendError::Conflict(_)) => {
                if i < sd.len() { assert(rs[i] == sd[i]); } else { assert(rs[i] == cs[0]); }
            }
            Ok(_) => {
                if i < sd.len() { assert(rs[i] == sd[i]); } else { assert(rs[i] == bm[i - sd.len()]); }
            }
        }
    }
}

/// [A24] The receipts a handled request wrote are among its components from its leader: by the batch map (which
/// receives) and the growth (from whom).
pub proof fn lemma_ae_receipts(l0: Seq<Entry>, l1: Seq<Entry>, u: Set<u64>, v: VoteOf, seg: LogSegment, s0: LState, r: crate::ports::openraft::raft::stream_append::StreamAppendResult)
    requires
        seg_numbered(seg),
        l0.is_prefix_of(l1),
        recvs_of(l1) == recvs_of(l0) + ae_recvs(u, v, seg, s0, r),
        crate::ports::openraft::coupling::segment::recvs_in(l1, l0.len() as int, ae_reads(rank(u, v.leader_id.node_id), u, v, seg)),
    ensures recvs_among(l1, l0.len() as int, ae_rx(u, v, seg)),
{
    let src = rank(u, v.leader_id.node_id);
    let d = l1.subrange(l0.len() as int, l1.len() as int);
    assert(l1 =~= l0 + d);
    crate::protocol::ghost_log_bind::lemma_recvs_of_concat::<crate::protocol::RaftOR::ghost_log::RaftOrP>(l0, d);
    assert(recvs_of(d) =~= ae_recvs(u, v, seg, s0, r)) by {
        assert(recvs_of(l0) + recvs_of(d) == recvs_of(l0) + ae_recvs(u, v, seg, s0, r));
        assert(recvs_of(d) =~= (recvs_of(l0) + recvs_of(d)).subrange(recvs_of(l0).len() as int, (recvs_of(l0) + recvs_of(d)).len() as int));
    }
    lemma_ae_recvs_comps(u, v, seg, s0, r);
    let rx = ae_rx(u, v, seg);
    assert forall|q: int| l0.len() <= q < l1.len() && (#[trigger] l1[q]) is Recv implies rx.contains((l1[q]->Recv_0, l1[q]->Recv_1)) by {
        let qd = q - l0.len();
        assert(d[qd] == l1[q]);
        lemma_recv_in_recvs_of(d, qd);
        let i = choose|i: int| 0 <= i < recvs_of(d).len() && recvs_of(d)[i] == d[qd]->Recv_1;
        assert(ae_recvs(u, v, seg, s0, r)[i] == l1[q]->Recv_1);
        assert(ae_comps(u, v, seg).contains(l1[q]->Recv_1));
        let j = choose|j: int| 0 <= j < ae_comps(u, v, seg).len() && ae_comps(u, v, seg)[j] == l1[q]->Recv_1;
        // the sender: every reading of the request is from its leader
        assert(ae_reads(src, u, v, seg).contains((l1[q]->Recv_0, l1[q]->Recv_1)));
        assert(l1[q]->Recv_0 == src) by {
            let w = (l1[q]->Recv_0, l1[q]->Recv_1);
            let base = Set::<int>::range(0, seg.entries.len() as int).map(|t: int| (src, ent_comp(u, v, seg, t)));
            if w != (src, first_comp(u, v, seg)) && w != (src, empty_comp(u, v, seg)) {
                assert(base.contains(w));
                let t = choose|t: int| #![trigger ent_comp(u, v, seg, t)] Set::<int>::range(0, seg.entries.len() as int).contains(t) && (src, ent_comp(u, v, seg, t)) == w;
            }
        }
        assert(rx[j] == (l1[q]->Recv_0, l1[q]->Recv_1));
    }
}

} // verus!

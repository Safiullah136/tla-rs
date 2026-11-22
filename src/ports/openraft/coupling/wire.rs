//! [A24, phase 2, step 3] Agreement of the two ends (docs/ghost-log/openraft/roadmap.md §0.10). Each entry of a send
//! or receive record (`EngineOutput::gsent`, `grecvd`, `StreamProtocol::gsent`) is a spec component with its other
//! end, tagged with the physical message it belongs to (`PMsg`). The payload readings of a physical message
//! (`pread`) are one function, used by both ends: a sender's gain holds every payload reading of each message it
//! hands out (`closed`), and a receiver's reading of a physical message is one of its payload readings (`read_ok`).
//! A reading that depends on the receiver's own state carries the row that ties it to its sender instead (`Ann`).
//! Then the run model's network premise on components follows from one on physical messages
//! (`exec_bridge.rs`, `theorem_exec_openraft_pnet`).

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::ports::openraft::raft::message::{VoteRequest, VoteResponse};
use crate::ports::openraft::type_config::alias::{LogIdOf, VoteOf};
use crate::ports::openraft::coupling::follow::{EntryT, comp_msg};
use crate::ports::openraft::coupling::view::{vote_req_view, vote_resp_view, prevote_resp_view, to_each, msg_cert};
use crate::ports::openraft::engine::{Command, Respond};
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::coupling::recv::Io;

verus! {

/// A physical message as it crosses, for the records. A request's entries as their sequence.
pub enum PMsg {
    /// A vote request (`SendVote`), read as `vote_req_view`.
    VoteReq(VoteRequest),
    /// A vote response, read with its voter's rank (`vote_resp_view`).
    VoteResp(VoteResponse),
    /// A Pre-Vote reply, read as the responder's commit share at 0/0 (`prevote_resp_view`).
    PreVoteResp(VoteResponse),
    /// An AppendEntries request (a stream's, or a heartbeat's, which has no entries): vote, previous log id,
    /// entries, read as its components (`seg_comps`).
    AppendReq(VoteOf, Option<LogIdOf>, Seq<EntryT>),
    /// A message none of whose readings is fixed by its payload alone (an AppendEntries reply, read by the leader
    /// through host notifications; a snapshot reply), or that stands for no spec message (a Pre-Vote request).
    Other,
    /// A reading of the receiver that depends on its own state, with the number of the row that ties it to a
    /// component its sender handed out (K rows 34, 36, 49, B row 39, K row 44 for a refusal's higher vote, K row 47 for a snapshot).
    Ann(int),
}

/// A record's entry: the other end, the component, the physical message.
pub type TIo = (int, LRaftMessage, PMsg);

/// The components alone.
pub open spec fn proj(ws: Seq<TIo>) -> Seq<Io> {
    Seq::new(ws.len(), |k: int| (ws[k].0, ws[k].1))
}

/// Components, each tagged with the physical message `pm`.
pub open spec fn tg(ws: Seq<Io>, pm: PMsg) -> Seq<TIo> {
    Seq::new(ws.len(), |k: int| (ws[k].0, ws[k].1, pm))
}

/// An AppendEntries request's components at both ends (`recv::ae_comps`, over the entries as a sequence).
pub open spec fn seg_comps(u: Set<u64>, v: VoteOf, p: Option<LogIdOf>, es: Seq<EntryT>) -> Seq<LRaftMessage> {
    let first = comp_msg(u, v, p, if es.len() > 0 && es[0].log_id.index > 0 { Some(es[0]) } else { None });
    let empty = comp_msg(u, v, if es.len() > 0 { Some(es[0].log_id) } else { p }, None);
    seq![first, empty] + Seq::new(es.len(), |t: int|
        if es[t].log_id.index >= 1 { comp_msg(u, v, if t == 0 { p } else { Some(es[t - 1].log_id) }, Some(es[t])) } else { first })
}

/// `r` is a payload reading of `pm` from `src`: one function for both ends.
pub open spec fn pread(u: Set<u64>, src: int, pm: PMsg, r: LRaftMessage) -> bool {
    match pm {
        PMsg::VoteReq(req) => r == vote_req_view(u, req),
        PMsg::VoteResp(resp) => r == vote_resp_view(u, resp, src),
        PMsg::PreVoteResp(resp) => r == prevote_resp_view(u, resp),
        PMsg::AppendReq(v, p, es) => seg_comps(u, v, p, es).contains(r),
        _ => false,
    }
}

/// A sender's gain: every payload reading of a message it handed out is in it, to the same destination.
pub open spec fn closed(u: Set<u64>, me: int, ws: Seq<TIo>) -> bool {
    forall|t: int, r: LRaftMessage| 0 <= t < ws.len() && #[trigger] pread(u, me, ws[t].2, r) ==> ws.contains((ws[t].0, r, ws[t].2))
}

/// A receiver's gain: each reading of a physical message is one of its payload readings (an `Ann` reading is its
/// row's).
pub open spec fn read_ok(u: Set<u64>, ws: Seq<TIo>) -> bool {
    forall|t: int| 0 <= t < ws.len() && !((#[trigger] ws[t]).2 is Ann) ==> pread(u, ws[t].0, ws[t].2, ws[t].1)
}

/// The physical message a queued command hands out (`EngineOutput::hand_out`).
pub open spec fn cmd_pmsg(c: Command) -> PMsg {
    match c {
        Command::SendVote { vote_req } => PMsg::VoteReq(vote_req),
        Command::Respond { resp: Respond::Vote(vs), .. } => PMsg::VoteResp(vs.value),
        _ => PMsg::Other,
    }
}

/// A queued command's message to each destination closes: its one payload reading is the command's reading.
pub proof fn lemma_cmd_closed(st: RaftState, c: Command, m: LRaftMessage, ds: Seq<int>)
    requires msg_cert(st, c, m),
    ensures closed(st.universe(), st.gc().my_id, tg(to_each(ds, m), cmd_pmsg(c))),
{
    let u = st.universe();
    let me = st.gc().my_id;
    let ws = to_each(ds, m);
    assert forall|t: int, r: LRaftMessage| #![trigger ws[t], pread(u, me, cmd_pmsg(c), r)] 0 <= t < ws.len() && pread(u, me, cmd_pmsg(c), r) implies ws.contains((ws[t].0, r)) by {
        assert(r == m);
        assert(ws[t] == (ds[t], m));
    }
    lemma_closed_tg(u, me, ws, cmd_pmsg(c));
}

pub broadcast proof fn lemma_proj_add(a: Seq<TIo>, b: Seq<TIo>)
    ensures #[trigger] proj(a + b) == proj(a) + proj(b),
{
    assert(proj(a + b) =~= proj(a) + proj(b));
}

pub broadcast proof fn lemma_proj_tg(ws: Seq<Io>, pm: PMsg)
    ensures #[trigger] proj(tg(ws, pm)) == ws,
{
    assert(proj(tg(ws, pm)) =~= ws);
}

pub broadcast proof fn lemma_tg_add(a: Seq<Io>, b: Seq<Io>, pm: PMsg)
    ensures #[trigger] tg(a + b, pm) == tg(a, pm) + tg(b, pm),
{
    assert(tg(a + b, pm) =~= tg(a, pm) + tg(b, pm));
}

pub proof fn lemma_closed_empty(u: Set<u64>, me: int)
    ensures closed(u, me, Seq::<TIo>::empty()),
{
}

pub proof fn lemma_closed_add(u: Set<u64>, me: int, a: Seq<TIo>, b: Seq<TIo>)
    requires closed(u, me, a), closed(u, me, b),
    ensures closed(u, me, a + b),
{
    let w = a + b;
    assert forall|t: int, r: LRaftMessage| 0 <= t < w.len() && #[trigger] pread(u, me, w[t].2, r) implies w.contains((w[t].0, r, w[t].2)) by {
        if t < a.len() {
            assert(w[t] == a[t]);
            assert(pread(u, me, a[t].2, r));
            let k = choose|k: int| #![trigger a[k]] 0 <= k < a.len() && a[k] == (a[t].0, r, a[t].2);
            assert(w[k] == a[k]);
        } else {
            assert(w[t] == b[t - a.len()]);
            assert(pread(u, me, b[t - a.len()].2, r));
            let k = choose|k: int| #![trigger b[k]] 0 <= k < b.len() && b[k] == (b[t - a.len()].0, r, b[t - a.len()].2);
            assert(w[a.len() + k] == b[k]);
        }
    }
}

/// Components tagged with a message whose payload readings, to each of their destinations, are among them.
pub proof fn lemma_closed_tg(u: Set<u64>, me: int, ws: Seq<Io>, pm: PMsg)
    requires forall|t: int, r: LRaftMessage| #![trigger ws[t], pread(u, me, pm, r)] 0 <= t < ws.len() && pread(u, me, pm, r) ==> ws.contains((ws[t].0, r)),
    ensures closed(u, me, tg(ws, pm)),
{
    let w = tg(ws, pm);
    assert forall|t: int, r: LRaftMessage| 0 <= t < w.len() && #[trigger] pread(u, me, w[t].2, r) implies w.contains((w[t].0, r, w[t].2)) by {
        assert(w[t] == (ws[t].0, ws[t].1, pm));
        assert(pread(u, me, pm, r));
        assert(ws.contains((ws[t].0, r)));
        let k = choose|k: int| #![trigger ws[k]] 0 <= k < ws.len() && ws[k] == (ws[t].0, r);
        assert(w[k] == (ws[t].0, r, pm));
    }
}

/// One component tagged with a message whose only payload reading it is.
pub proof fn lemma_closed_one(u: Set<u64>, me: int, d: int, pm: PMsg, m: LRaftMessage)
    requires forall|r: LRaftMessage| #[trigger] pread(u, me, pm, r) ==> r == m,
    ensures closed(u, me, tg(seq![(d, m)], pm)),
{
    let ws = seq![(d, m)];
    assert forall|t: int, r: LRaftMessage| #![trigger ws[t], pread(u, me, pm, r)] 0 <= t < ws.len() && pread(u, me, pm, r) implies ws.contains((ws[t].0, r)) by {
        assert(ws[0] == (d, m));
    }
    lemma_closed_tg(u, me, ws, pm);
}

/// A message with no payload reading closes anything tagged with it.
pub proof fn lemma_closed_none(u: Set<u64>, me: int, ws: Seq<Io>, pm: PMsg)
    requires pm is Other || pm is Ann,
    ensures closed(u, me, tg(ws, pm)),
{
    lemma_closed_tg(u, me, ws, pm);
}

pub proof fn lemma_read_ok_empty(u: Set<u64>)
    ensures read_ok(u, Seq::<TIo>::empty()),
{
}

pub proof fn lemma_read_ok_add(u: Set<u64>, a: Seq<TIo>, b: Seq<TIo>)
    requires read_ok(u, a), read_ok(u, b),
    ensures read_ok(u, a + b),
{
    let w = a + b;
    assert forall|t: int| 0 <= t < w.len() && !((#[trigger] w[t]).2 is Ann) implies pread(u, w[t].0, w[t].2, w[t].1) by {
        if t < a.len() { assert(w[t] == a[t]); } else { assert(w[t] == b[t - a.len()]); }
    }
}

/// Readings, each a payload reading of `pm` from its sender.
pub proof fn lemma_read_ok_tg(u: Set<u64>, ws: Seq<Io>, pm: PMsg)
    requires forall|t: int| 0 <= t < ws.len() ==> pread(u, (#[trigger] ws[t]).0, pm, ws[t].1),
    ensures read_ok(u, tg(ws, pm)),
{
    let w = tg(ws, pm);
    assert forall|t: int| 0 <= t < w.len() && !((#[trigger] w[t]).2 is Ann) implies pread(u, w[t].0, w[t].2, w[t].1) by {
        assert(w[t] == (ws[t].0, ws[t].1, pm));
    }
}

/// Readings tagged with their row.
pub proof fn lemma_read_ok_ann(u: Set<u64>, ws: Seq<Io>, k: int)
    ensures read_ok(u, tg(ws, PMsg::Ann(k))),
{
}

} // verus!

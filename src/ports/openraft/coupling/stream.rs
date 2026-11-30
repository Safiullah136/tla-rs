//! [O4-8] The replication stream's request builder (coupling.md §2.12): what a request's commit must be, and what the
//! committed channel gives.

use vstd::prelude::*;
use crate::ports::openraft::type_config::alias::{LogIdOf, LeaderIdOf, VoteOf};
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::quorum::p_gt;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::raft::message::LogSegment;
use crate::ports::openraft::coupling::follow::{EntryT, ent_view, comp_msg, comp_prev, ent_comp, first_comp, empty_comp};
use crate::ports::openraft::coupling::sends::{sent_to, sends_ok, ae_msg, probe_ctx, cnt, pctxs, ci_msg, lemma_pctxs_ok};
use crate::ports::openraft::coupling::view::{log_id_index, log_id_term};
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, replay};
use crate::ports::openraft::LogIdOptionExt;

verus! {

/// [O4-8] The leader of `v` shares `c`: the core sent `c` on the committed channel while this node led at vote `v`
/// (it ran a `ReplicateCommitted` the Engine pushed at `v`, `try_commit_quorum_accepted`, after the share of `c` is
/// recorded under `v`), or `c` was published by an earlier leader of this node and lies within the commit the node
/// leads at `v` with (its eager record carries the shares up to its commit). Host row K52 is what a read of the
/// channel gives; [fix, F-O1] K row 60 is what the two reads in the fixed order give.
pub uninterp spec fn published(v: LeaderIdOf, c: LogIdOf) -> bool;

/// [O4-8] A request of the stream at vote `v` may carry the commit `c`: none, or one the leader of `v` published.
pub open spec fn stream_commit_ok(v: LeaderIdOf, c: Option<LogIdOf>) -> bool {
    c is None || published(v, c.unwrap())
}

/// [O4-8] A log id of the current vote's leader at or below the local commit (in log-id order) lies at or below it in
/// index: the local commit is a log id of this log, so its leader is at most the vote's, hence the same.
pub proof fn lemma_own_commit_index(st: RaftState, c: LogIdOf)
    requires
        st.commit_in(),
        st.universe().finite(),
        st.universe().contains(st.vote.data.leader_id.node_id),
        c.leader_id == st.vote.data.leader_id,
        st.vote.data.leader_id.term > 0,
        !p_gt(Some(c), st.io_state.apply_progress.accepted),
    ensures
        (c.index as int) <= st.commit_view(),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    assert(vstd::laws_cmp::obeys_cmp::<u64>());
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
    let u = st.universe();
    if let Some(a) = st.io_state.apply_progress.accepted {
        crate::ports::openraft::shims::verus_glue::lemma_log_id_order(a, c);
        assert(st.lid_in(a));
        if a.leader_id != c.leader_id {
            lemma_enc_order(u, c.leader_id.term, c.leader_id.node_id, a.leader_id.term, a.leader_id.node_id);
        }
    } else {
        assert(p_gt(Some(c), st.io_state.apply_progress.accepted));
    }
}

// ---------------------------------------------------------------
// [O10-14] The entries half of a stream's request: IOMatch at the stream
// ---------------------------------------------------------------

/// [O10-14] The index right after `prev`, in integers (none: 0).
pub open spec fn next_ix(prev: Option<LogIdOf>) -> int {
    match prev { None => 0, Some(x) => x.index as int + 1 }
}

/// [O10-14] Entries numbered consecutively from right after `prev` (what K row 53 says the store returns).
pub open spec fn seg_consecutive(prev: Option<LogIdOf>, es: Seq<EntryT>) -> bool {
    forall|t: int| #![trigger es[t]] 0 <= t < es.len() ==> es[t].log_id.index as int == next_ix(prev) + t
}

/// [O10-14] A log id the state's shadow log holds with its term (index 0, the initialization entry, is outside the
/// view and carries term 0 on the wire).
pub open spec fn held_prev(st: RaftState, p: Option<LogIdOf>, s: LState) -> bool {
    match p {
        None => true,
        Some(x) => x.index == 0 || ((x.index as int) <= s.log.len()
            && s.log[x.index - 1].term == enc(st.universe(), x.leader_id.term, x.leader_id.node_id)),
    }
}

/// [O10-14] An entry the state's shadow log holds: at its index, its view.
pub open spec fn held_entry(st: RaftState, e: EntryT) -> bool {
    e.log_id.index >= 1 ==> ((e.log_id.index as int) <= replay(st.glog()).log.len() && replay(st.glog()).log[e.log_id.index - 1] == ent_view(st.universe(), e))
}

/// [OCH-5] The storage command at position `j` of the storage record is an append whose every entry the state's
/// shadow log holds: what is handed to the log store is, entry by entry, what the log's replay has at that index
/// (the leader's term, the payload's value, a membership payload's configuration). IOMatch of the storage channel
/// for the entries, stated when the step that queued the command has recorded it. Opaque.
#[verifier::opaque]
pub open spec fn stored_held(st: RaftState, g: Seq<crate::ports::openraft::engine::Command>, j: int) -> bool {
    &&& 0 <= j < g.len()
    &&& g[j] matches crate::ports::openraft::engine::Command::AppendEntries { entries, .. }
        && forall|k: int| #![trigger entries@[k]] 0 <= k < entries@.len() ==> held_entry(st, entries@[k])
}

/// [OCH-5] A leader's batch, stored and recorded: the command `batch_stored` describes (the leader's ids from
/// `first` on, the payloads `ps`) holds entries of the log once the log has grown by the batch's spec entries
/// (`batch_entries`), the batch starting right past the log (`first` is its length plus one) at the leader's term.
pub proof fn lemma_stored_held(st: RaftState, log0: Seq<LLogEntry>, t: int, g: Seq<crate::ports::openraft::engine::Command>, j: int,
    lid: crate::ports::openraft::type_config::alias::CommittedLeaderIdOf, first: u64, ps: Seq<crate::ports::openraft::type_config::alias::PayloadOf>)
    requires
        0 <= j < g.len(),
        g[j] matches crate::ports::openraft::engine::Command::AppendEntries { entries, .. } && entries@.len() == ps.len()
            && forall|k: int| #![trigger entries@[k]] 0 <= k < ps.len() ==>
                entries@[k].log_id == (crate::ports::openraft::log_id::LogId { leader_id: lid, index: (first + k) as u64 }) && entries@[k].payload == ps[k],
        replay(st.glog()).log == log0 + crate::ports::openraft::coupling::leader::batch_entries(t, st.universe(), ps),
        first as int == log0.len() + 1,
        first as int + ps.len() <= u64::MAX as int,
        enc(st.universe(), lid.term, lid.node_id) == t,
    ensures stored_held(st, g, j),
{
    reveal(stored_held);
    let u = st.universe();
    let es = crate::ports::openraft::coupling::leader::batch_entries(t, u, ps);
    let lg = replay(st.glog()).log;
    match g[j] {
        crate::ports::openraft::engine::Command::AppendEntries { entries, .. } => {
            assert forall|k: int| #![trigger entries@[k]] 0 <= k < entries@.len() implies held_entry(st, entries@[k]) by {
                let e = entries@[k];
                assert(e.log_id.index as int == first + k);
                assert(lg[e.log_id.index - 1] == es[k]);
                assert(es[k] == crate::ports::openraft::coupling::leader::payload_entry(t, u, ps[k]));
                assert(ent_view(u, e) == es[k]);
            }
        },
        _ => {},
    }
}

/// [OCH-5] From position `h` of the storage record on, either nothing was queued, or the last command is an append
/// whose every entry the log holds.
pub open spec fn tail_held(st: RaftState, g: Seq<crate::ports::openraft::engine::Command>, h: int) -> bool {
    h == g.len() || stored_held(st, g, g.len() - 1)
}

/// [OCH-5] IOMatch of the storage channel for a follower's accepted request, at the step: there is a point of the
/// step's additions to the storage record (where the follower's handler began) from which either nothing was queued
/// (the request's entries were all present), or the last command is the append of the request's entries from the
/// first conflict on, each held by the log. What the step's other calls queued before that point (a vote to save, a
/// truncation) is not described here.
pub open spec fn follower_append_held(st: RaftState, g0: Seq<crate::ports::openraft::engine::Command>, g: Seq<crate::ports::openraft::engine::Command>) -> bool {
    exists|h: int| g0.len() <= h <= g.len() && #[trigger] tail_held(st, g, h)
}

/// [OCH-5] The follower's append, stored and recorded: the last command is the append of the suffix `es[fc..]`, and
/// the log holds every entry of that suffix.
pub proof fn lemma_follower_held(st: RaftState, g: Seq<crate::ports::openraft::engine::Command>, es: Seq<EntryT>, fc: int)
    requires
        0 <= fc < es.len(), g.len() > 0,
        g.last() matches crate::ports::openraft::engine::Command::AppendEntries { entries, .. } && entries@ == es.subrange(fc, es.len() as int),
        forall|i: int| #![trigger es[i]] fc <= i < es.len() ==> held_entry(st, es[i]),
    ensures stored_held(st, g, g.len() - 1),
{
    reveal(stored_held);
    match g.last() {
        crate::ports::openraft::engine::Command::AppendEntries { entries, .. } => {
            assert forall|k: int| #![trigger entries@[k]] 0 <= k < entries@.len() implies held_entry(st, entries@[k]) by {
                assert(entries@[k] == es[fc + k]);
            }
        },
        _ => {},
    }
}

/// [O10-14] The state a stream's request came from (K row 57): a step boundary of this node (the invariant holds) at
/// the stream's vote `v`, leading, whose log holds the request's `prev` and every entry it carries (the entries the
/// store returned are the shadow log's at their indices), and whose universe holds the stream's target, another node.
pub(crate) open spec fn stream_snapshot(e: Engine, v: LeaderIdOf, target: u64, prev: Option<LogIdOf>, es: Seq<EntryT>) -> bool {
    &&& snap_base(e, v, target)
    &&& held_prev(e.state, prev, e.state.gview())
    &&& forall|t: int| #![trigger es[t]] 0 <= t < es.len() ==> held_entry(e.state, es[t])
}

/// [O10-14] The snapshot's state part (opaque: the invariant stays one atom where the entries are reasoned about).
#[verifier::opaque]
pub(crate) open spec fn snap_base(e: Engine, v: LeaderIdOf, target: u64) -> bool {
    &&& e.inv()
    &&& e.leader is Some
    &&& e.state.vote.data.leader_id == v
    &&& e.state.universe().contains(target) && target != e.config.id
}

/// [O10-14] IOMatch for a stream's request: every spec message the follower may read it as -- one component per entry
/// in the view (`batch_map`), the first component (a refusal's), the entry-less component -- is a `Send` to the target
/// in the leader's ghost log at that state. A log only grows within an incarnation, so the fact stays true.
pub(crate) open spec fn stream_sent(e: Engine, v: VoteOf, target: u64, seg: LogSegment) -> bool {
    let u = e.state.universe();
    let f = rank(u, target);
    let l = e.state.glog();
    &&& forall|t: int| #![trigger seg.entries@[t]] 0 <= t < seg.entries.len() && seg.entries@[t].log_id.index >= 1 ==> sent_to(l, f, ent_comp(u, v, seg, t))
    &&& sent_to(l, f, first_comp(u, v, seg))
    &&& sent_to(l, f, empty_comp(u, v, seg))
}

/// [O10-14] What the snapshot's invariant gives about the leader's eager sends: the menu (`sends_ok`) is over the
/// view, the view is the state's, the target is another server.
pub(crate) proof fn lemma_menu(e: Engine, target: u64)
    requires
        e.inv(), e.leader is Some,
        e.state.universe().contains(target), target != e.config.id,
    ensures ({
        let st = e.state;
        let u = st.universe();
        let c = st.gc();
        let s = replay(st.glog());
        &&& s.role is Leader
        &&& s.log == replay(st.glog()).log
        &&& s.current_term == enc(u, st.vote.data.leader_id.term, st.vote.data.leader_id.node_id)
        &&& c.my_id == rank(u, st.vote.data.leader_id.node_id)
        &&& c.servers.contains(rank(u, target)) && rank(u, target) != c.my_id
        &&& sends_ok(st.glog(), c)
    }),
{
    let st = e.state;
    let u = st.universe();
    assert(e.coupled());
    assert(e.roles_ok());
    assert(e.universe_ok());
    lemma_rank_bounds(u, target);
    if target < e.config.id { lemma_rank_lt(u, target, e.config.id); } else { lemma_rank_lt(u, e.config.id, target); }
}

/// [O10-14] One menu message: the component at `prev = p` (with the entry `x`, or none) is the leader's eager send at
/// that position.
pub(crate) proof fn lemma_comp_sent(e: Engine, v: VoteOf, target: u64, p: Option<LogIdOf>, x: Option<EntryT>)
    requires
        snap_base(e, v.leader_id, target),
        held_prev(e.state, p, e.state.gview()),
        match x {
            None => log_id_index(p) <= replay(e.state.glog()).log.len(),
            Some(et) => et.log_id.index >= 1 && et.log_id.index as int == log_id_index(p) + 1 && held_entry(e.state, et),
        },
    ensures sent_to(e.state.glog(), rank(e.state.universe(), target), comp_msg(e.state.universe(), v, p, x)),
{
    reveal(snap_base);
    let st = e.state;
    let u = st.universe();
    let c = st.gc();
    let l = st.glog();
    let s = replay(l);
    lemma_menu(e, target);
    let f = rank(u, target);
    let i = log_id_index(p);
    let h = x is Some;
    assert(probe_ctx(s, 0));
    assert(0 <= i && i + cnt(h) <= s.log.len());
    assert(sent_to(l, f, ae_msg(s, c, i, h, 0, 0)));
    // the prev's term: held, or index 0 on both sides
    assert(log_id_term(u, p) == (if i > 0 { s.log[i - 1].term } else { 0 }));
    assert(comp_msg(u, v, p, x) == ae_msg(s, c, i, h, 0, 0));
}

/// [O10-14] The entries half of IOMatch at the stream: from the snapshot, every component of the request is a recorded
/// send (`sends_ok`, the leader's eager record, coupling.md §2.7).
pub(crate) proof fn lemma_stream_sent(e: Engine, v: VoteOf, target: u64, seg: LogSegment)
    requires
        stream_snapshot(e, v.leader_id, target, seg.prev_log_id, seg.entries@),
        seg_consecutive(seg.prev_log_id, seg.entries@),
    ensures stream_sent(e, v, target, seg),
{
    let st = e.state;
    let es = seg.entries@;
    let k = es.len();
    // the prev of component `t` is held
    assert forall|t: int| 0 <= t < k && #[trigger] es[t].log_id.index >= 1 implies held_prev(st, comp_prev(seg, t), st.gview())
        && es[t].log_id.index as int == log_id_index(comp_prev(seg, t)) + 1 by {
        if t > 0 {
            assert(held_entry(st, es[t - 1]));
            assert(es[t - 1].log_id.index as int == es[t].log_id.index as int - 1);
        } else {
            assert(es[0].log_id.index as int == next_ix(seg.prev_log_id));
        }
    }
    assert forall|t: int| #![trigger seg.entries@[t]] 0 <= t < k && seg.entries@[t].log_id.index >= 1 implies
        sent_to(st.glog(), rank(st.universe(), target), ent_comp(st.universe(), v, seg, t)) by {
        assert(held_entry(st, es[t]));
        lemma_comp_sent(e, v, target, comp_prev(seg, t), Some(es[t]));
    }
    // the first component: the entry at `prev + 1`, or none at `prev`
    if k > 0 && es[0].log_id.index > 0 {
        assert(es[0].log_id.index >= 1);
        lemma_comp_sent(e, v, target, comp_prev(seg, 0), Some(es[0]));
    } else {
        if k > 0 { assert(seg.prev_log_id is None); }
        lemma_comp_sent(e, v, target, seg.prev_log_id, None);
    }
    // the entry-less component: at the first entry, or at `prev`
    if k > 0 {
        assert(held_entry(st, es[0]));
        lemma_comp_sent(e, v, target, Some(es[0].log_id), None);
    } else {
        lemma_comp_sent(e, v, target, seg.prev_log_id, None);
    }
}

// ---------------------------------------------------------------
// [A24] A stream's request as a hand-over: the components the run model reads it as (roadmap.md 0.10)
// ---------------------------------------------------------------

/// Every spec message the follower may read the request as, each to the target: the first component (a refusal's),
/// the entry-less component, and one component per entry (an entry at index 0 has none; the first stands in).
pub(crate) open spec fn stream_wires(u: Set<u64>, v: VoteOf, target: u64, seg: LogSegment) -> Seq<(int, LRaftMessage)> {
    let f = rank(u, target);
    seq![(f, first_comp(u, v, seg)), (f, empty_comp(u, v, seg))]
        + Seq::new(seg.entries@.len(), |t: int| (f, if seg.entries@[t].log_id.index >= 1 { ent_comp(u, v, seg, t) } else { first_comp(u, v, seg) }))
}

/// IOMatch for the request handed out: every component it stands for is a send the leader recorded.
pub(crate) proof fn lemma_stream_wires_sent(e: Engine, v: VoteOf, target: u64, seg: LogSegment)
    requires stream_sent(e, v, target, seg),
    ensures crate::ports::openraft::coupling::heartbeat::wires_sent(e.state.glog(), stream_wires(e.state.universe(), v, target, seg)),
{
    let u = e.state.universe();
    let ws = stream_wires(u, v, target, seg);
    let l = e.state.glog();
    assert forall|i: int| 0 <= i < ws.len() implies crate::ports::openraft::coupling::heartbeat::wire_sent(l, #[trigger] ws[i]) by {
        if i >= 2 {
            let t = i - 2;
            assert(seg.entries@[t] == seg.entries@[t]);
        }
    }
}

// ---------------------------------------------------------------
// [A24, phase 2] What a request stands for beyond its entries: the commit shares and the read probes
// ---------------------------------------------------------------

/// The read probes a request to `target` carries, one per context the leader's eager sends go through (`pctxs`: 0,
/// then each pending read's): the entry-less append at 0 with commit 0 and that context. A follower that echoes a
/// context reads the request as one of them (`read::echo_msg`, K row 36).
pub(crate) open spec fn probe_wires(e: Engine, target: u64) -> Seq<(int, LRaftMessage)> {
    let s = replay(e.state.glog());
    let c = e.state.gc();
    let f = rank(e.state.universe(), target);
    Seq::new(pctxs(s).len(), |b: int| (f, ae_msg(s, c, 0, false, 0, pctxs(s)[b])))
}

/// The commit shares a request carrying the commit `top` stands for: the share of every position up to it, to
/// `target`. A follower that learns its commit from the request reads it as one of them (`fcommit::learn_recv`).
pub(crate) open spec fn share_wires(e: Engine, target: u64, top: int) -> Seq<(int, LRaftMessage)> {
    let s = replay(e.state.glog());
    let f = rank(e.state.universe(), target);
    Seq::new((top + 1) as nat, |k: int| (f, ci_msg(s, k)))
}

/// The index a request's commit carries (none: 0).
pub open spec fn commit_top(c: Option<LogIdOf>) -> int {
    match c { None => 0, Some(x) => x.index as int }
}

/// [A24, phase 2, step 3] A stream's request, as the physical message the follower is handed.
pub(crate) open spec fn stream_pmsg(v: VoteOf, seg: LogSegment) -> crate::ports::openraft::coupling::wire::PMsg {
    crate::ports::openraft::coupling::wire::PMsg::AppendReq(v, seg.prev_log_id, seg.entries@)
}

/// The request's menu holds every payload reading of the request (its entry components, read with the follower's
/// function), to its target.
pub(crate) proof fn lemma_stream_menu_closed(e: Engine, v: VoteOf, target: u64, seg: LogSegment, c: Option<LogIdOf>)
    ensures crate::ports::openraft::coupling::wire::closed(e.state.universe(), e.state.gc().my_id,
        crate::ports::openraft::coupling::wire::tg(stream_menu(e, v, target, seg, c), stream_pmsg(v, seg))),
{
    let u = e.state.universe();
    let me = e.state.gc().my_id;
    let f = rank(u, target);
    let ws = stream_menu(e, v, target, seg, c);
    let sw = stream_wires(u, v, target, seg);
    let cs = crate::ports::openraft::coupling::recv::ae_comps(u, v, seg);
    crate::ports::openraft::coupling::recv::lemma_ae_comps_seg(u, v, seg);
    assert(sw.len() == cs.len());
    assert forall|j: int| 0 <= j < sw.len() implies #[trigger] sw[j] == (f, cs[j]) by {}
    assert forall|k: int| 0 <= k < ws.len() implies (#[trigger] ws[k]).0 == f by {
        let sh = share_wires(e, target, commit_top(c));
        let pw = probe_wires(e, target);
        if k < sw.len() { assert(ws[k] == sw[k]); }
        else if k < sw.len() + sh.len() { assert(ws[k] == sh[k - sw.len()]); }
        else { assert(ws[k] == pw[k - sw.len() - sh.len()]); }
    }
    assert forall|k: int, r: LRaftMessage| #![trigger ws[k], crate::ports::openraft::coupling::wire::pread(u, me, stream_pmsg(v, seg), r)] 0 <= k < ws.len() && crate::ports::openraft::coupling::wire::pread(u, me, stream_pmsg(v, seg), r) implies ws.contains((ws[k].0, r)) by {
        assert(cs.contains(r));
        let j = choose|j: int| #![trigger cs[j]] 0 <= j < cs.len() && cs[j] == r;
        assert(ws[j] == sw[j]);
        assert(ws[k].0 == f);
    }
    crate::ports::openraft::coupling::wire::lemma_closed_tg(u, me, ws, stream_pmsg(v, seg));
}

/// [K row 57, phase 2] The commit a stream's request carries lies within the commit of the state it was read from.
pub(crate) open spec fn stream_commit_in(e: Engine, c: Option<LogIdOf>) -> bool {
    commit_top(c) <= replay(e.state.glog()).commit_index
}

/// Every spec message a stream's request stands for at its leader: its entry components, the shares up to its
/// commit, the read probes.
pub(crate) open spec fn stream_menu(e: Engine, v: VoteOf, target: u64, seg: LogSegment, c: Option<LogIdOf>) -> Seq<(int, LRaftMessage)> {
    stream_wires(e.state.universe(), v, target, seg) + share_wires(e, target, commit_top(c)) + probe_wires(e, target)
}

/// The probes are sends the leader recorded (`sends_ok`, every context it may carry).
pub(crate) proof fn lemma_probe_wires_sent(e: Engine, target: u64)
    requires e.inv(), e.leader is Some, e.state.universe().contains(target), target != e.config.id,
    ensures crate::ports::openraft::coupling::heartbeat::wires_sent(e.state.glog(), probe_wires(e, target)),
{
    let s = replay(e.state.glog());
    let c = e.state.gc();
    let l = e.state.glog();
    lemma_menu(e, target);
    lemma_pctxs_ok(s);
    let ws = probe_wires(e, target);
    assert forall|i: int| 0 <= i < ws.len() implies crate::ports::openraft::coupling::heartbeat::wire_sent(l, #[trigger] ws[i]) by {
        assert(probe_ctx(s, pctxs(s)[i]));
        assert(sent_to(l, rank(e.state.universe(), target), ae_msg(s, c, 0, false, 0, pctxs(s)[i])));
    }
}

/// The shares up to a commit within the leader's are sends it recorded (`sends_ok`, broadcast: destination 0).
pub(crate) proof fn lemma_share_wires_sent(e: Engine, target: u64, top: int)
    requires e.inv(), e.leader is Some, e.state.universe().contains(target), target != e.config.id,
        0 <= top <= replay(e.state.glog()).commit_index,
    ensures crate::ports::openraft::coupling::heartbeat::wires_sent(e.state.glog(), share_wires(e, target, top)),
{
    let s = replay(e.state.glog());
    let l = e.state.glog();
    lemma_menu(e, target);
    let ws = share_wires(e, target, top);
    assert forall|i: int| 0 <= i < ws.len() implies crate::ports::openraft::coupling::heartbeat::wire_sent(l, #[trigger] ws[i]) by {
        assert(sent_to(l, 0, ci_msg(s, i)));
        assert(ci_msg(s, i) is CommitInfo);
    }
}

/// `wires_sent` of a concatenation.
pub(crate) proof fn lemma_wires_sent_cat(l: Seq<Entry>, a: Seq<(int, LRaftMessage)>, b: Seq<(int, LRaftMessage)>)
    requires crate::ports::openraft::coupling::heartbeat::wires_sent(l, a), crate::ports::openraft::coupling::heartbeat::wires_sent(l, b),
    ensures crate::ports::openraft::coupling::heartbeat::wires_sent(l, a + b),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies crate::ports::openraft::coupling::heartbeat::wire_sent(l, #[trigger] (a + b)[i]) by {
        if i < a.len() { assert((a + b)[i] == a[i]); } else { assert((a + b)[i] == b[i - a.len()]); }
    }
}

/// The whole menu of a stream's request is sent (the entries half, `stream_sent`; the shares, under row 57's
/// commit clause; the probes).
pub(crate) proof fn lemma_stream_menu_sent(e: Engine, v: VoteOf, target: u64, seg: LogSegment, c: Option<LogIdOf>)
    requires stream_sent(e, v, target, seg), snap_base(e, v.leader_id, target), stream_commit_in(e, c),
    ensures crate::ports::openraft::coupling::heartbeat::wires_sent(e.state.glog(), stream_menu(e, v, target, seg, c)),
{
    reveal(snap_base);
    lemma_stream_wires_sent(e, v, target, seg);
    let l = e.state.glog();
    match c { None => {}, Some(x) => { assert(x.index >= 0); } }
    lemma_share_wires_sent(e, target, commit_top(c));
    lemma_probe_wires_sent(e, target);
    lemma_wires_sent_cat(l, stream_wires(e.state.universe(), v, target, seg), share_wires(e, target, commit_top(c)));
    lemma_wires_sent_cat(l, stream_wires(e.state.universe(), v, target, seg) + share_wires(e, target, commit_top(c)), probe_wires(e, target));
}

} // verus!

// [A16 2026-10-17] The bindings of Mako's core: what the shell sends from a reply, against what
// the ghost log recorded (`sends_recorded`: every send `reply_send` names is a `Send` the call
// appended). The reply's messages as the spec's: a campaign's RequestVote, a vote answer, an
// append answer (`ae_view`, the batch as the spec sees it), a tick's appends (`payload_msg`, one
// AppendEntries per entry of the payload). [A17b 2026-10-18] And the receiver's column: what the ghost
// log received, the shell handed in (`recvs_from_input`: every `Recv` the call appended is one `event_recv`
// names for the event). Spec functions only; the proofs are in `coupling.rs`.
// The index: `docs/ghost-log/mako/audit-surface.md`.

#[allow(unused_imports)]
use crate::*;
use vstd::prelude::*;
#[allow(unused_imports)]
use glr::protocol::Raft::types::*;
#[allow(unused_imports)]
use glr::protocol::Raft::raft::*;
#[allow(unused_imports)]
use glr::protocol::Raft::ghost_log::*;
#[allow(unused_imports)]
use glr::protocol::Raft::membership::*;
#[allow(unused_imports)]
use glr::protocol::Raft::ghost_log_compose::cluster_c;
#[allow(unused_imports)]
use super::views::*;
#[allow(unused_imports)]
use super::scope::*;
#[allow(unused_imports)]
use super::couple::*;
#[allow(unused_imports)]
use crate::coupling::{comp_msg, empty_msg, reply_msg, request_vote_msg, vote_reply_view}; // [A17b] the messages the receiver's column names

verus! {

// The RequestVote a started campaign broadcasts, as the spec sees it.
pub open spec fn campaign_msg(me: int, r: CampaignStart) -> LRaftMessage {
    LRaftMessage::RequestVote {
        term: r.term_ as int,
        candidate: me,
        last_log_index: r.lst_idx_ as int,
        last_log_term: r.lst_term_ as int,
    }
}

// An inbound AppendEntries as the spec sees it: the leader's rank, the
// RPC's term, prev, prev term and commit, the payload's entries, and this
// server's rank (the answers' sender).
pub struct AeView<C> {
    pub ldr: int,
    pub term: int,
    pub prev: int,
    pub prev_term: int,
    pub lc: int,
    pub es: Seq<RaftEntry<C>>,
    pub me: int,
}

// The view of the RPC raft_on_append_entries handles.
pub open spec fn ae_view<C, W: InboundBatch<C>>(core: &RaftCore<C>, wire: &W, leader: u16, term: u64,
                                              prev: u64, prev_term: u64, lc: u64) -> AeView<C> {
    AeView {
        ldr: rank(core.config_members_@, leader),
        term: term as int,
        prev: prev as int,
        prev_term: prev_term as int,
        lc: lc as int,
        es: wire.spec_entries(),
        me: core.my_rank(),
    }
}

pub open spec fn ae_answer<C>(x: AeView<C>, term: int, success: bool, match_index: int) -> LRaftMessage {
    LRaftMessage::AppendResponse { term, success, match_index, follower: x.me, read_ctx: 0 }
}

// Component i of the leader's AppendEntries, as the spec sees it: the log's
// entry prev + i + 1 behind its predecessor (the RPC's prev for i = 0); or,
// without entries, prev and its term, with V1's commit min(commit, prev).
// The follower's comp_msg / empty_msg are this message (the host contract:
// the wire carries the leader's entries).
pub open spec fn send_msg(log: Seq<LLogEntry>, me: int, term: int, prev: int, prev_term: int, lc: int,
                          has_entry: bool, i: int) -> LRaftMessage {
    if has_entry {
        LRaftMessage::AppendEntries {
            term,
            leader: me,
            prev_index: prev + i,
            prev_term: if i == 0 { prev_term } else { log[prev + i - 1].term },
            entry_term: log[prev + i].term,
            value: log[prev + i].value,
            entry_change: LConfChange::NoChange,
            has_entry: true,
            leader_commit: lc,
            read_ctx: 0,
        }
    } else {
        LRaftMessage::AppendEntries {
            term,
            leader: me,
            prev_index: prev,
            prev_term,
            entry_term: 0,
            value: 0,
            entry_change: LConfChange::NoChange,
            has_entry: false,
            leader_commit: if lc <= prev { lc } else { prev },
            read_ctx: 0,
        }
    }
}

// How many components a send carries: one for a heartbeat, else its
// entries.
pub open spec fn send_count<C>(s: AppendSend<C>) -> int {
    if s.payload_ == AppendPayload::HEARTBEAT { 1 } else { s.sent_end_index_ as int - s.prev_log_index_ as int }
}

/// A send recorded by the call that took the log from `l0` to `l`.
pub open spec fn recorded_send(l0: Seq<Entry>, l: Seq<Entry>, d: int, m: LRaftMessage) -> bool {
    exists|k: int| l0.len() <= k < l.len() && #[trigger] l[k] == Entry::Send(d, m)
}

/// The term the payload carries for its entry `i`: the raw entry's `entry_term_`, a batch's `terms_[i]`.
pub open spec fn payload_term<C>(s: AppendSend<C>, i: int) -> int {
    if s.payload_ == AppendPayload::RAW_ENTRY { s.entry_term_ as int } else { s.terms_@[i] as int }
}

/// Component `i` of the AppendEntries the shell builds from `s`: the header's fields and, with entries,
/// the payload's entry `i` behind its predecessor (the header's prev term for `i = 0`).
pub open spec fn payload_msg<C>(s: AppendSend<C>, me: int, i: int) -> LRaftMessage {
    let prev = s.prev_log_index_ as int;
    if s.payload_ != AppendPayload::HEARTBEAT {
        LRaftMessage::AppendEntries {
            term: s.term_ as int,
            leader: me,
            prev_index: prev + i,
            prev_term: if i == 0 { s.prev_log_term_ as int } else { payload_term(s, i - 1) },
            entry_term: payload_term(s, i),
            value: value_view(s.cmds_@[i]),
            entry_change: LConfChange::NoChange,
            has_entry: true,
            leader_commit: s.commit_index_ as int,
            read_ctx: 0,
        }
    } else {
        send_msg(Seq::<LLogEntry>::empty(), me, s.term_ as int, prev, s.prev_log_term_ as int, s.commit_index_ as int, false, 0)
    }
}

/// Component i of send j: to the follower's rank, the message built from the payload (`payload_msg`).
pub open spec fn tick_send_at<C>(cfg: Seq<u16>, me: int, sends: Seq<AppendSend<C>>, j: int, i: int) -> (int, LRaftMessage) {
    (rank(cfg, sends[j].site_id_), payload_msg(sends[j], me, i))
}

/// `(d, m)` is some component of some AppendEntries the tick hands the shell, read from its payload.
pub open spec fn tick_sends_has<C>(cfg: Seq<u16>, me: int, sends: Seq<AppendSend<C>>, d: int, m: LRaftMessage) -> bool {
    exists|j: int, i: int| 0 <= j < sends.len() && 0 <= i < send_count(sends[j]) && (d, m) == #[trigger] tick_send_at(cfg, me, sends, j, i)
}

/// The shell sends `m` to the server of rank `d` from reply `r` (host-contract.md §2, the sender's
/// column, as the spec sees it). A campaign's RequestVote (one record, to this server's own rank:
/// the broadcast, which the composition expands); a vote's answer, to the candidate; an
/// AppendEntries' answer, to the leader (its match is the inclusive end the call proved, 0 on a
/// refusal); a tick's AppendEntries, per component, to each follower. The other replies send
/// nothing.
pub open spec fn reply_send<C, W: InboundBatch<C>>(pre: &RaftCore<C>, post: &RaftCore<C>, ev: &Event<'_, C, W>, r: &Reply<C>, d: int, m: LRaftMessage) -> bool {
    match *ev {
        Event::StartElection { .. } => match *r {
            Reply::Campaign(c) => c.started_ && d == pre.my_rank() && m == campaign_msg(pre.my_rank(), c),
            _ => false,
        },
        Event::RecvRequestVote { can_id, .. } => match *r {
            Reply::Vote { term, granted } => d == rank(pre.config_members_@, can_id)
                && m == LRaftMessage::VoteResponse { term: term as int, granted: granted != 0, voter: pre.my_rank() },
            _ => false,
        },
        Event::RecvAppendEntries { wire, leader_site_id, leader_current_term, leader_prev_log_index, leader_prev_log_term, leader_commit_index, .. } => match *r {
            Reply::Append { ok, term, last_log_index, .. } => {
                let x = ae_view(pre, wire, leader_site_id, leader_current_term, leader_prev_log_index, leader_prev_log_term, leader_commit_index);
                d == x.ldr && m == ae_answer(x, term as int, ok != 0, if ok != 0 { last_log_index as int } else { 0int })
            },
            _ => false,
        },
        Event::TickHeartbeat { .. } => match *r {
            Reply::Tick(t) => tick_sends_has(post.config_members_@, post.my_rank(), t.sends_@, d, m),
            _ => false,
        },
        _ => false,
    }
}

/// Every message the shell sends from reply `r` is a send the call recorded.
pub open spec fn sends_recorded<C, W: InboundBatch<C>>(pre: &RaftCore<C>, post: &RaftCore<C>, ev: &Event<'_, C, W>, r: &Reply<C>) -> bool {
    forall|d: int, m: LRaftMessage| #[trigger] reply_send(pre, post, ev, r, d, m) ==> recorded_send(pre.g_log_@, post.g_log_@, d, m)
}

// ---- [A17b 2026-10-18] The receiver's column: what the ghost log receives is what the shell handed in ----

/// The inbound events: the four that carry a message (or a tally of messages) from another server.
pub open spec fn inbound<C, W: InboundBatch<C>>(ev: &Event<'_, C, W>) -> bool {
    ||| ev is RecvRequestVote
    ||| ev is RecvAppendEntries
    ||| ev is RecvAppendReply
    ||| ev is SettleElection
}

/// One of the messages an AppendEntries event stands for, as the spec sees it: the empty message of a
/// batch without entries, else one component per entry (`comp_msg`).
pub open spec fn ae_comp<C>(x: AeView<C>, m: LRaftMessage) -> bool {
    if x.es.len() == 0 { m == empty_msg(x) } else { exists|i: int| 0 <= i < x.es.len() && m == #[trigger] comp_msg(x, i) }
}

/// Event `ev` stands for the reception of `m` from the server of rank `s` (host-contract.md §2, the
/// receiver's column, as the spec sees it): a vote request from its candidate; an AppendEntries batch's
/// components from its leader (`ae_view`); an append reply from the follower its slot was sent to; a
/// settled tally's vote replies, one per voter. The other events stand for no reception.
pub open spec fn event_recv<C, W: InboundBatch<C>>(pre: &RaftCore<C>, ev: &Event<'_, C, W>, s: int, m: LRaftMessage) -> bool {
    let cfg = pre.config_members_@;
    match *ev {
        Event::RecvRequestVote { can_id, can_term, lst_log_idx, lst_log_term, .. } =>
            s == rank(cfg, can_id) && m == request_vote_msg(cfg, can_id, can_term, lst_log_idx, lst_log_term),
        Event::RecvAppendEntries { wire, leader_site_id, leader_current_term, leader_prev_log_index, leader_prev_log_term, leader_commit_index, .. } => {
            let x = ae_view(pre, wire, leader_site_id, leader_current_term, leader_prev_log_index, leader_prev_log_term, leader_commit_index);
            s == x.ldr && ae_comp(x, m)
        },
        Event::RecvAppendReply { ord, status, term, last_log_index, .. } => {
            let f = pre.pending_rpcs_.spec_follower(ord as int);
            s == rank(cfg, f) && m == reply_msg(cfg, f, status, term, last_log_index)
        },
        Event::SettleElection { voters, granted, reply_terms, .. } =>
            exists|k: int| 0 <= k < voters@.len() && s == rank(cfg, voters@[k]) && m == #[trigger] vote_reply_view(cfg, voters@[k], granted@[k], reply_terms@[k]),
        _ => false,
    }
}

/// Every reception the call recorded for an inbound event is one the event stands for: the ghost log
/// receives nothing the shell did not hand in. (The other events append no `Recv`; that half is not yet
/// stated as a theorem, roadmap.md §7.)
pub open spec fn recvs_from_input<C, W: InboundBatch<C>>(pre: &RaftCore<C>, post: &RaftCore<C>, ev: &Event<'_, C, W>) -> bool {
    inbound(ev) ==> forall|k: int| pre.g_log_@.len() <= k < post.g_log_@.len()
        ==> ((#[trigger] post.g_log_@[k]) matches Entry::Recv(s, m) ==> event_recv(pre, ev, s, m))
}

/// `event_recv` as `step_checked` reads the event [F9]: a success reply claiming more than this leader's log
/// is read as the unavailable replica's reply (`status` false, term 0, index 0); every other event as it is.
pub open spec fn event_recv_checked<C, W: InboundBatch<C>>(pre: &RaftCore<C>, ev: &Event<'_, C, W>, s: int, m: LRaftMessage) -> bool {
    match *ev {
        Event::RecvAppendReply { ord, status, last_log_index, .. } =>
            if status && last_log_index as int > pre.raft_log_.spec_last_index() {
                let f = pre.pending_rpcs_.spec_follower(ord as int);
                s == rank(pre.config_members_@, f) && m == reply_msg(pre.config_members_@, f, false, 0, 0)
            } else {
                event_recv(pre, ev, s, m)
            },
        _ => event_recv(pre, ev, s, m),
    }
}

/// `recvs_from_input` for `step_checked`: against the event as F9 reads it.
pub open spec fn recvs_from_input_checked<C, W: InboundBatch<C>>(pre: &RaftCore<C>, post: &RaftCore<C>, ev: &Event<'_, C, W>) -> bool {
    inbound(ev) ==> forall|k: int| pre.g_log_@.len() <= k < post.g_log_@.len()
        ==> ((#[trigger] post.g_log_@[k]) matches Entry::Recv(s, m) ==> event_recv_checked(pre, ev, s, m))
}

} // verus!

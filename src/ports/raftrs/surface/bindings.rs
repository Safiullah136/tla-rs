//! [A16] The bindings of the raft-rs port: what the code emits or consumes, against what
//! the log records (the framework's obligations 2 and 3). Every message queued for the
//! wire copies a `Send` of the log (`wire_ok`, emission rule E1, component by component:
//! `comps_recorded_in`); every `ReadState` handed to the host is a read the spec
//! completed, witnessed in the log (`read_outs_ok`, through the library's witnessed
//! outputs); the pending reads are the spec's (`reads_ok`). Spec functions only; the
//! proofs live in `coupling.rs` and `outputs.rs`. Port-owned. The index:
//! `docs/ghost-log/raftrs/audit-surface.md`.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, replay, log_inv, fully_closed, wf as log_wf, routed, seg_state, seg_trigger, group_trigger, log_grows, dangling_opener, is_opener, last_boundary};
use crate::protocol::ghost_log_outputs as core;
use crate::protocol::ghost_log_outputs::Witness;
use crate::ports::raftrs::eraftpb::{Message, MessageType, ConfState, Snapshot, Entry, EntryType, ConfChange, ConfChangeV2, ConfChangeSingle, ConfChangeType, ConfChangeTransition};
use crate::ports::raftrs::raft::{Raft, StateRole, INVALID_INDEX, INVALID_ID};
use crate::ports::raftrs::storage::Storage;
use crate::ports::raftrs::read_only::ReadState;
use crate::ports::raftrs::ProgressState;
use super::views::*;
use super::scope::*;
use super::couple::*;

verus! {

/// [A7-5 BR1] Component i of `m` has a `Send` in `l` (E1 per component); a
/// broadcast's recorded destination is free, anything else goes to `m.to`.
/// (Stated in Raft's terms, so the port's proofs show it from a witness as they
/// always have; `lemma_comp_recorded_iff` is its reading as the core's.)
pub open spec fn comp_recorded_in(l: Seq<GEntry>, voters: Set<u64>, m: Message, i: int) -> bool {
    exists|k: int, d: int| 0 <= k < l.len()
        && l[k] == GEntry::Send(d, msg_view_at(voters, m, i))
        && ((m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote) || d == rank(voters, m.to))
}

/// [A7-5 BR1] Components `0..n` of `m` are all recorded in `l` (recursive on
/// purpose: no quantifier, so it transfers between equal logs by congruence).
pub open spec fn comps_recorded_in(l: Seq<GEntry>, voters: Set<u64>, m: Message, n: int) -> bool
    decreases n,
{
    n <= 0 || (comp_recorded_in(l, voters, m, n - 1) && comps_recorded_in(l, voters, m, n - 1))
}

/// [A8] A read context (its bytes) as the spec's context: an injective
/// encoding (base 256 with every byte shifted by one, so that no two byte
/// strings, whatever their lengths, share a code).
pub open spec fn ctx_view(b: Seq<u8>) -> int
    decreases b.len(),
{
    if b.len() == 0 { 0int } else { ctx_view(b.drop_last()) * 256 + b.last() as int + 1 }
}

/// `m` is a read answer `(ctx, index)`.
pub open spec fn read_answer_msg(m: LRaftMessage, ctx: int, index: int) -> bool {
    match m {
        LRaftMessage::ReadIndexResp { ctx: c2, index: i2, .. } => c2 == ctx && i2 == index,
        _ => false,
    }
}

/// [A14 T1] The witness of the read output `(ctx, index)`: the segment's states say a
/// leader answered it locally, or its trigger is the answer's receipt.
pub open spec fn read_witness(ctx: int, index: int) -> Witness<RaftP> {
    Witness {
        // [fix F9] `ctx` is the requester's context: the read's tag; the read is answered
        // under the context the leader named it by
        states: |pre: LState, post: LState| {
            &&& pre.role is Leader
            &&& exists|j: int| 0 <= j < pre.pending_reads.len() && (#[trigger] pre.pending_reads[j]).tag == ctx
                    && pre.pending_reads[j].read_index == index && !pre.pending_reads[j].has_origin
                    && post.served_ctxs.contains(pre.pending_reads[j].ctx)
        },
        trigger: |e: GEntry| match e {
            GEntry::Recv(_, m) => read_answer_msg(m, ctx, index),
            _ => false,
        },
    }
}

/// The witness of a `ReadState`.
pub open spec fn rs_witness(rs: ReadState) -> Witness<RaftP> {
    read_witness(ctx_view(rs.request_ctx@), rs.index as int)
}

pub open spec fn rs_witness_fn() -> spec_fn(ReadState) -> Witness<RaftP> {
    |r: ReadState| rs_witness(r)
}

/// [A13] Segment `k0` of `l` (closed) answered the local read `(ctx, index)`.
pub open spec fn local_read_seg(l: Seq<GEntry>, k0: int, ctx: int, index: int) -> bool {
    core::seg_states_at::<RaftP>(l, k0, read_witness(ctx, index))
}

/// The position a segment's trigger is looked up from.
pub open spec fn seg_upto(l: Seq<GEntry>, k0: int) -> int { core::seg_upto::<RaftP>(l, k0) }

/// [A13] Segment `k0` of `l` received the read answer `(ctx, index)`.
pub open spec fn taken_read_seg(l: Seq<GEntry>, k0: int, ctx: int, index: int) -> bool {
    core::seg_trigger_at::<RaftP>(l, k0, read_witness(ctx, index))
}

/// Segment `q` of `l` witnesses the read output `(ctx, index)`.
pub open spec fn read_out_at(l: Seq<GEntry>, q: int, ctx: int, index: int) -> bool {
    core::out_at::<RaftP>(l, q, read_witness(ctx, index))
}

pub open spec fn read_out_ok(l: Seq<GEntry>, rs: ReadState) -> bool {
    core::out_ok::<RaftP>(l, rs_witness(rs))
}

/// Every read output is witnessed in the log (opaque in the core).
pub open spec fn read_outs_ok_of(rs: Seq<ReadState>, l: Seq<GEntry>) -> bool {
    core::outs_ok::<RaftP, ReadState>(rs, l, rs_witness_fn())
}

/// Openers only at boundaries (W1 of the ghost log's `wf`).
pub open spec fn openers_at_boundaries(l: Seq<GEntry>) -> bool { core::openers_at_boundaries::<RaftP>(l) }

/// The receipt of a read answer (any).
pub open spec fn is_read_answer(e: GEntry) -> bool {
    e is Recv && e->Recv_1 is ReadIndexResp
}

impl<T: Storage> Raft<T> {
    /// [A8] The read bookkeeping's ties to the configuration: a queued
    /// request was forwarded by a voter (or is local), its acknowledgers are
    /// voters, and reads are answered by quorum (`ReadOnlyOption::Safe`, the
    /// configuration gate).
    pub open spec fn reads_ok(&self) -> bool {
        &&& self.r.read_only.option == crate::ports::raftrs::read_only::ReadOnlyOption::Safe
        &&& forall|i: int| 0 <= i < self.r.read_only.len() ==> {
            let st = #[trigger] self.r.read_only.status_at(i);
            // [A9] nodes of the universe: a forwarder or acknowledger may have left
            // the configuration since (the quorum counts voters only)
            &&& (st.req.from == INVALID_ID || self.universe().contains(st.req.from))
            &&& st.acks@.subset_of(self.universe())
            // the leader's own acknowledgement is counted at the request (raft-rs
            // `add_request`): what the re-check's self-acknowledgement relies on
            &&& st.acks@.contains(self.r.id)
            // B32: a queued context is non-empty (its heartbeats carry it)
            &&& self.r.read_only.ctx_at(i).len() > 0
        }
    }

    /// [A13 F2] Every read output waiting for the next `Ready` is a completed read,
    /// witnessed in the ghost log (`outputs.rs`).
    pub open spec fn read_outs_ok(&self) -> bool {
        crate::ports::raftrs::outputs::read_outs_ok_of(self.r.read_states@, self.log@@)
    }

    /// Emission rule E1: every message of a modeled type queued for the wire
    /// is this node's and a copy of a `Send` recorded in the ghost log.
    /// [A7-1] A message of an unmodeled type (pre-vote, forwarded proposal,
    /// transfer, timeout-now) carries no obligation: it is a wire message
    /// with zero semantic sends (BR1 with k = 0), outside the certificate;
    /// the receiving node never opens a `Recv` group for it either.
    pub open spec fn wire_ok(&self) -> bool {
        forall|i: int| 0 <= i < self.msgs@.len() ==> self.wire_msg_ok(#[trigger] self.msgs@[i])
    }

    /// What E1 asks of one queued message.
    pub open spec fn wire_msg_ok(&self, m: Message) -> bool {
        modeled_msg_type(m.msg_type) ==> (m.from == self.r.id && self.wire_recorded(m))
    }

    /// The `Send` a queued wire message copies: same view, and the same
    /// destination unless it is a broadcast (RequestVote copies go to every
    /// server from one semantic send).
    // [A7-5 BR1] every component (an append's entries) has its own Send
    pub open spec fn wire_recorded(&self, m: Message) -> bool {
        comps_recorded_in(self.log@@, self.universe(), m, msg_view_count(m))
    }
}

/// [A19] IOMatch, the send half, over the node's lifetime: every message the node has handed its host (`RawNode`'s
/// ghost `sent`, the outboxes of the `Ready`s and `LightReady`s it returned) has every component recorded as a
/// `Send` of the log. `wire_ok` says it of the queue; this keeps it after the messages leave.
pub open spec fn sent_ok(sent: Seq<Message>, voters: Set<u64>, l: Seq<GEntry>) -> bool {
    forall|j: int| 0 <= j < sent.len() && modeled_msg_type((#[trigger] sent[j]).msg_type) ==>
        comps_recorded_in(l, voters, sent[j], msg_view_count(sent[j]))
}

/// [A20-2] Every modeled message the node has handed out names it as the sender, by its rank `me` (what
/// `wire_msg_ok` says of the queue): the composition reads a `Recv`'s source from it.
pub open spec fn sent_from(sent: Seq<Message>, voters: Set<u64>, me: int) -> bool {
    forall|j: int| 0 <= j < sent.len() && modeled_msg_type((#[trigger] sent[j]).msg_type) ==> rank(voters, sent[j].from) == me
}

/// The wire messages whose receipt opens a `Recv` group: the modeled types,
/// except a granted pre-vote answer, which has no component (raft-rs builds
/// it from a default message: no commit position, B24; the tally it feeds is
/// ghost-free).
pub open spec fn recv_modeled(m: Message) -> bool {
    modeled_msg_type(m.msg_type) && !(m.msg_type == MessageType::MsgRequestPreVoteResponse && !m.reject)
}

/// [A20-2] The wire types that carry a commit position (`ci_view`): the vote and pre-vote requests and answers.
pub open spec fn ci_carrier(t: MessageType) -> bool {
    ||| t == MessageType::MsgRequestVote
    ||| t == MessageType::MsgRequestVoteResponse
    ||| t == MessageType::MsgRequestPreVote
    ||| t == MessageType::MsgRequestPreVoteResponse
}

/// [A19] A `Recv` record reads `m`: its source is `m`'s sender and its message one of `m`'s readings (a component,
/// `msg_view_at`, of which `msg_view` is the first; or the commit position a vote message carries, `ci_view`).
/// [A20-2] Only a vote message carries one (`ci_carrier`), so every reading is a recorded component.
pub open spec fn recv_reads(voters: Set<u64>, e: GEntry, m: Message) -> bool {
    &&& e is Recv
    &&& e->Recv_0 == rank(voters, m.from)
    &&& (e->Recv_1 == msg_view(voters, m) || (ci_carrier(m.msg_type) && e->Recv_1 == ci_view(m))
        || exists|i: int| 0 <= i < msg_view_count(m) && e->Recv_1 == #[trigger] msg_view_at(voters, m, i))
}

/// [A19] IOMatch's receive half for one call that is handed `m`: every `Recv` record `post` adds to `pre` reads `m`,
/// and a message the spec does not see as a wire message (a local one, a granted pre-vote answer) adds none.
#[verifier::opaque] // [A19] read through the lemmas in `outputs.rs`: unfolded, the quantifier costs the large handlers
pub open spec fn recvs_of(voters: Set<u64>, pre: Seq<GEntry>, post: Seq<GEntry>, m: Message) -> bool {
    forall|k: int| pre.len() <= k < post.len() && (#[trigger] post[k]) is Recv ==>
        recv_modeled(m) && recv_reads(voters, post[k], m)
}

/// [A19] A call that is handed no message adds no `Recv` record.
#[verifier::opaque] // [A19] read through the lemmas in `outputs.rs`: unfolded, the quantifier costs the large handlers
pub open spec fn no_recvs(pre: Seq<GEntry>, post: Seq<GEntry>) -> bool {
    forall|k: int| pre.len() <= k < post.len() ==> !((#[trigger] post[k]) is Recv)
}

/// [A19] IOMatch's receive half over the node's lifetime: every `Recv` recorded since `base` (where this
/// incarnation's log began) reads a message handed to `step` (`RawNode`'s ghost `recvd`).
/// [A20-2] The message read is a modeled one (what `recvs_of` says of each call).
pub open spec fn recvd_ok(recvd: Seq<Message>, base: nat, voters: Set<u64>, l: Seq<GEntry>) -> bool {
    forall|k: int| base <= k < l.len() && (#[trigger] l[k]) is Recv ==>
        exists|j: int| 0 <= j < recvd.len() && recv_modeled(recvd[j]) && #[trigger] recv_reads(voters, l[k], recvd[j])
}

// ---------------------------------------------------------------
// [IOMatch at a step, against the log; theory/contract-framework.md §8.6] The two halves of one call, in the
// library's forms. The lifetime forms above (`sent_ok`, `recvd_ok`) stay in `RawNode::wf`.
// ---------------------------------------------------------------

/// How a handed-out message stands to the log: a modeled one has every component recorded as a `Send`.
pub open spec fn msg_rec(voters: Set<u64>, l: Seq<GEntry>) -> spec_fn(Message) -> bool {
    |m: Message| modeled_msg_type(m.msg_type) ==> comps_recorded_in(l, voters, m, msg_view_count(m))
}

/// [send half] The library's *among*: the send record only grew, and every message it gained in this call has its
/// components recorded in the log after the call. (Among, not equal: a message is recorded by the step that queues
/// it and handed out by a later `ready` or `advance`.)
#[verifier::opaque]
pub open spec fn sent_step(s0: Seq<Message>, s1: Seq<Message>, voters: Set<u64>, l: Seq<GEntry>) -> bool {
    crate::protocol::ghost_log_io::sent_among(s0, s1, msg_rec(voters, l))
}

/// The step's send half from the invariant's: a record every message of which is recorded, and that only grew.
pub broadcast proof fn lemma_sent_step(s0: Seq<Message>, s1: Seq<Message>, voters: Set<u64>, l: Seq<GEntry>)
    requires sent_ok(s1, voters, l), crate::protocol::ghost_log_exec::grows(s0, s1),
    ensures #[trigger] sent_step(s0, s1, voters, l),
{
    reveal(sent_step);
    assert(s0 =~= s1.subrange(0, s0.len() as int)) by { assert(s1.take(s0.len() as int) == s0); }
    let g = crate::protocol::ghost_log_io::gain(s0, s1);
    assert forall|k: int| 0 <= k < g.len() implies msg_rec(voters, l)(#[trigger] g[k]) by {
        assert(g[k] == s1[s0.len() + k]);
    }
}

/// How the log reads a handed-in message: an entry is a receipt when it is a `Recv` (`None`), and it reads the
/// message `x` when `x` is a modeled wire message and the record reads it (`recv_reads`).
pub open spec fn rx_reads(voters: Set<u64>) -> spec_fn(GEntry, Option<Message>) -> bool {
    |e: GEntry, m: Option<Message>| e is Recv && (m matches Some(x) ==> recv_modeled(x) && recv_reads(voters, e, x))
}

/// [receive half] The library's *among*: the receive record only grew, and every `Recv` the log gained in this
/// call reads a message the record gained in this call. (Among, not equal: a message may be handed in and no
/// `Recv` recorded, where the spec does not see it as a wire message or the node drops it.)
#[verifier::opaque]
pub open spec fn recv_step(r0: Seq<Message>, r1: Seq<Message>, voters: Set<u64>, l0: Seq<GEntry>, l1: Seq<GEntry>) -> bool {
    crate::protocol::ghost_log_io::recvd_among(r0, r1, l0.len() as int, l1, rx_reads(voters))
}

/// A call handed `m`, whose new `Recv` records read `m` (`recvs_of`, what the core's handlers state).
pub broadcast proof fn lemma_recv_step(r0: Seq<Message>, r1: Seq<Message>, voters: Set<u64>, l0: Seq<GEntry>, l1: Seq<GEntry>, m: Message)
    requires crate::protocol::ghost_log_io::recvd_gains(r0, r1, seq![m]), recvs_of(voters, l0, l1, m),
    ensures #![trigger recv_step(r0, r1, voters, l0, l1), recvs_of(voters, l0, l1, m)] recv_step(r0, r1, voters, l0, l1),
{
    reveal(recv_step);
    reveal(recvs_of);
    crate::protocol::ghost_log_io::lemma_gain_of(r0, r1, seq![m]);
    let g = crate::protocol::ghost_log_io::gain(r0, r1);
    assert forall|q: int| l0.len() <= q < l1.len() && rx_reads(voters)(#[trigger] l1[q], None) implies
        exists|t: int| 0 <= t < g.len() && rx_reads(voters)(l1[q], Some(#[trigger] g[t])) by {
        assert(g[0] == m);
        assert(rx_reads(voters)(l1[q], Some(g[0])));
    }
}

/// A call that left the log as it was recorded no `Recv`.
pub broadcast proof fn lemma_recv_step_none(r0: Seq<Message>, r1: Seq<Message>, voters: Set<u64>, l: Seq<GEntry>)
    requires crate::protocol::ghost_log_exec::grows(r0, r1),
    ensures #[trigger] recv_step(r0, r1, voters, l, l),
{
    reveal(recv_step);
    assert(r0 =~= r1.subrange(0, r0.len() as int)) by { assert(r1.take(r0.len() as int) == r0); }
}


// ---------------------------------------------------------------
// [A26-1] The application channel: what is delivered to the application
// ---------------------------------------------------------------

/// [A26-1] One delivery to the application: the committed entries a `LightReady` hands it, or a snapshot that
/// replaces its state. The element of the record `RawNode::delivered` (what really crossed).
pub enum Delivery {
    Entries(Seq<Entry>),
    Snapshot(Snapshot),
}

/// [A26-1] The `Expose(Deliver)` mark recording a delivery up to index `to`.
pub open spec fn deliver_mark_of(to: u64) -> GEntry {
    crate::protocol::ghost_log_core::mark_entry(crate::protocol::Raft::ghost_log::LMark::Deliver(to))
}

/// [A26-1] The index a delivery brings the application to.
pub open spec fn delivery_to(d: Delivery) -> int {
    match d {
        Delivery::Entries(es) => if es.len() > 0 { es.last().index as int } else { 0 },
        Delivery::Snapshot(sn) => sn.spec_metadata().index as int,
    }
}

/// [A26-1] A delivery continues the application's sequence from `prev`: entries come after it, one after another; a
/// snapshot does not go back. (Not "right after": a store compacted past the applied index at a restart makes
/// raft-rs resume from the store's first entry, `RaftLog::next_entries_since`.)
pub open spec fn delivery_follows(d: Delivery, prev: int) -> bool {
    match d {
        Delivery::Entries(es) => {
            &&& es.len() > 0
            &&& es[0].index as int > prev
            &&& forall|i: int| 0 <= i < es.len() ==> #[trigger] es[i].index as int == es[0].index + i
        }
        Delivery::Snapshot(sn) => sn.spec_metadata().index as int >= prev,
    }
}

/// [A26-1] IOMatch of one delivery against the spec state `s` at its mark: every entry delivered is committed in `s`
/// and is `s`'s entry at its index; a snapshot is `s`'s committed prefix up to its index.
pub open spec fn delivery_reads(u: Set<u64>, d: Delivery, s: LState) -> bool {
    match d {
        Delivery::Entries(es) => forall|i: int| 0 <= i < es.len() ==> {
            &&& 1 <= (#[trigger] es[i]).index && es[i].index as int <= s.commit_index && es[i].index as int <= s.log.len()
            &&& entry_view(u, es[i]) == s.log[es[i].index - 1]
        },
        Delivery::Snapshot(sn) => {
            &&& sn.spec_metadata().index as int <= s.commit_index && sn.spec_metadata().index as int <= s.log.len()
            &&& sn.prefix@ == s.log.take(sn.spec_metadata().index as int)
        },
    }
}

/// [A26-1] Position `p` of the log holds the `Expose(Deliver)` mark of delivery `x`, which reads the replay there.
pub open spec fn delivery_at(u: Set<u64>, x: Delivery, l: Seq<GEntry>, p: int) -> bool {
    &&& 0 <= p < l.len()
    &&& l[p] == deliver_mark_of(delivery_to(x) as u64)
    &&& fully_closed(l.take(p)) // a boundary: the replay there is a state of the node's run
    &&& delivery_reads(u, x, replay(l.take(p)))
}

/// [A26-1] The delivery is recorded in the log: a mark at which it reads the replay.
pub open spec fn delivery_recorded(u: Set<u64>, x: Delivery, l: Seq<GEntry>) -> bool {
    exists|p: int| #[trigger] delivery_at(u, x, l, p)
}

/// [A26-1] IOMatch of the application channel over the node's lifetime: the deliveries `d` follow one another from
/// `base` (where this incarnation's application started) up to the node's cursor, and each is recorded by an
/// `Expose(Deliver)` mark of the log at which it reads the replay. Opaque: a step's proof uses it through
/// `outputs.rs`'s lemmas (growth, a delivery, a fresh node).
#[verifier::opaque]
pub open spec fn delivered_ok(d: Seq<Delivery>, base: int, cursor: int, u: Set<u64>, l: Seq<GEntry>) -> bool {
    &&& forall|k: int| 0 <= k < d.len() ==> delivery_follows(#[trigger] d[k], if k == 0 { base } else { delivery_to(d[k - 1]) })
    &&& cursor == (if d.len() == 0 { base } else { delivery_to(d.last()) })
    &&& forall|k: int| 0 <= k < d.len() ==> delivery_recorded(u, #[trigger] d[k], l)
}


// ---------------------------------------------------------------
// [A26-3] The persistence channel: what the host is told to persist
// ---------------------------------------------------------------

/// [A26-3] What one `Ready` (or `LightReady`) hands the host to persist: the entries to append, the hard state if
/// it changed, a snapshot to install, and a `LightReady`'s commit index. The element of the record
/// `RawNode::stored` (what really crossed).
pub struct Persist {
    pub number: u64,
    pub entries: Seq<Entry>,
    pub hs: Option<crate::ports::raftrs::eraftpb::HardState>,
    pub snapshot: Option<Snapshot>,
    pub commit: Option<u64>,
}

/// [A26-3] A hard state is the spec state's term, vote and commit index.
pub open spec fn hs_reads(u: Set<u64>, h: crate::ports::raftrs::eraftpb::HardState, s: LState) -> bool {
    &&& s.current_term == h.term as int
    &&& s.commit_index == h.commit as int
    &&& s.has_voted == (h.vote != 0)
    &&& s.voted_for == (if h.vote == 0 { 0int } else { rank(u, h.vote) })
}

/// [A26-3] IOMatch of what is handed out to persist against the spec state `s` at its `Ready` mark
/// (`Expose(Persist)`): the entries are `s`'s log, one after another, through its end; the hard state is `s`'s; a
/// snapshot is `s`'s committed prefix up to its index; a commit index is `s`'s.
pub open spec fn persist_reads(u: Set<u64>, x: Persist, s: LState) -> bool {
    &&& forall|i: int| 0 <= i < x.entries.len() ==> {
            &&& 1 <= (#[trigger] x.entries[i]).index && x.entries[i].index as int <= s.log.len()
            &&& x.entries[i].index as int == x.entries[0].index + i
            &&& entry_view(u, x.entries[i]) == s.log[x.entries[i].index - 1]
        }
    &&& x.entries.len() > 0 ==> x.entries.last().index as int == s.log.len()
    &&& x.hs is Some ==> hs_reads(u, x.hs.unwrap(), s)
    &&& x.snapshot is Some ==> {
            let sn = x.snapshot.unwrap();
            &&& sn.spec_metadata().index as int <= s.commit_index && sn.spec_metadata().index as int <= s.log.len()
            &&& sn.prefix@ == s.log.take(sn.spec_metadata().index as int)
        }
    &&& x.commit is Some ==> x.commit.unwrap() as int == s.commit_index
}

/// [A26-3] Position `p` of the log holds the `Ready` mark numbered as `x`, at a boundary, at which `x` reads the replay.
pub open spec fn persist_at(u: Set<u64>, x: Persist, l: Seq<GEntry>, p: int) -> bool {
    &&& 0 <= p < l.len()
    &&& (match l[p] {
            GEntry::Expose(crate::protocol::Raft::ghost_log::LMark::Ready { number, term, vote, commit }) => number == x.number,
            _ => false,
        })
    &&& fully_closed(l.take(p))
    &&& persist_reads(u, x, replay(l.take(p)))
}

pub open spec fn persist_recorded(u: Set<u64>, x: Persist, l: Seq<GEntry>) -> bool {
    exists|p: int| #[trigger] persist_at(u, x, l, p)
}

/// [A26-3] IOMatch of the persistence channel over the node's lifetime: everything handed out to persist is
/// recorded by a `Ready` mark of the log at which it reads the replay. Opaque (used through `outputs.rs`'s lemmas).
#[verifier::opaque]
pub open spec fn stored_ok(d: Seq<Persist>, u: Set<u64>, l: Seq<GEntry>) -> bool {
    forall|k: int| 0 <= k < d.len() ==> persist_recorded(u, #[trigger] d[k], l)
}

// ---------------------------------------------------------------
// [A26-4] The application's requests
// ---------------------------------------------------------------

/// [A26-4] What the application hands in: a proposal's payload, a read's context. The element of the record
/// `RawNode::requested` (what really crossed).
pub enum Request {
    Propose { data: Seq<u8> },
    Read { ctx: Seq<u8> },
}

/// [A26-4] The action an appended entry closes, read off the entry: a command's value, a configuration entry's
/// change.
pub open spec fn prop_label(u: Set<u64>, e: Entry) -> crate::protocol::Raft::ghost_log::ActionLabel {
    if crate::ports::raftrs::surface::views::is_conf_type(e.entry_type) {
        crate::protocol::Raft::ghost_log::ActionLabel::ProposeConfChange { change: crate::ports::raftrs::surface::views::change_view(u, e.entry_type, e.data@) }
    } else {
        crate::protocol::Raft::ghost_log::ActionLabel::ClientRequest { value: crate::ports::raftrs::surface::views::entry_value_view(e.entry_type, e.data@) }
    }
}

/// [A26-4] The log ends with the close of the action that appends `e`: the value (or the change) the leader's log
/// gained is `e`'s payload as the views read it. What `Raft::append_entry`, the one writer of a `ClientRequest` or
/// `ProposeConfChange`, states of the entry it was handed. Opaque.
#[verifier::opaque]
pub open spec fn prop_closed(l: Seq<GEntry>, u: Set<u64>, e: Entry) -> bool {
    l.len() > 0 && l.last() == GEntry::Close(prop_label(u, e))
}

/// [A26-3b] IOMatch of the host's reports "persisted up to `n`" (`Confirm(Persisted)`): position `p` of the log
/// holds the `Persisted` mark with the number handed in.
pub open spec fn report_at(n: u64, l: Seq<GEntry>, p: int) -> bool {
    0 <= p < l.len() && l[p] == crate::protocol::ghost_log_core::mark_entry(crate::protocol::Raft::ghost_log::LMark::Persisted(n))
}

pub open spec fn report_recorded(n: u64, l: Seq<GEntry>) -> bool {
    exists|p: int| #[trigger] report_at(n, l, p)
}

/// [A26-3b] Over the node's lifetime: every report the host made (`RawNode::reported`, what really crossed) is a
/// `Persisted` mark of the log with that number. Opaque (used through `outputs.rs`'s lemmas). The converse, that
/// no `Persisted` mark is written but at a report, is structural: one function writes the mark, called at one
/// place, beside the record's one extension (`scripts/raftrs_surface_lint.py`).
#[verifier::opaque]
pub open spec fn reported_ok(d: Seq<u64>, l: Seq<GEntry>) -> bool {
    forall|k: int| #![trigger d[k]] 0 <= k < d.len() ==> report_recorded(d[k], l)
}

/// [A26-3b] The storage contract over the record: the store holds what the element `x` of `RawNode::stored` handed
/// out to persist. Every entry of `x` reads back at its index, and a snapshot of `x` is the store's (its position
/// and the term there). Stated on the store and on what crossed only: nothing of the node's state is named, so a
/// host can establish it from its own storage code.
pub open spec fn store_holds<T: crate::ports::raftrs::Storage>(store: T, x: Persist) -> bool {
    &&& forall|i: int| 0 <= i < x.entries.len() ==> {
            let e = #[trigger] x.entries[i];
            &&& store.spec_entry_term(e.index as int) == e.term as int
            &&& store.spec_entry_data(e.index as int) == e.data@
            &&& store.spec_entry_type(e.index as int) == e.entry_type
        }
    &&& x.snapshot is Some ==> {
            let m = x.snapshot.unwrap().spec_metadata();
            &&& store.spec_snapshot_index() == m.index as int
            &&& store.spec_entry_term(m.index as int) == m.term as int
        }
}

} // verus!

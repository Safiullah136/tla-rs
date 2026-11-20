//! [O4-6] Restart and leader restore (coupling.md §2.10): the Engine rebuilt from storage after a crash records
//! `LRestart`, the resume decision being `startup`'s. [O10-13] It restarts from the certified log of the crashed
//! incarnation's ghost log, settled up to the io the host finds durable in its store (`restart_cert`): the
//! tickets that io released are closed first (their owed replies had left), the rest are discarded with their
//! unflushed writes. The row that makes this honest: every message the crashed incarnation sent is in that
//! certified log (`restart_ok`); a crash after a reply left while an earlier append's io had not flushed (a
//! conflict reject behind pending appends) violates it and is excluded, explicitly.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{LRestart, last_conf_index, conf_after_cut, restart_conf_committed};
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::engine::{Engine, Command};
use crate::ports::openraft::raft_state::{RaftState, IOId};
use crate::ports::openraft::coupling::sends::sends_ok;
use crate::ports::openraft::coupling::tickets::{TLog, empty_tlog, view_upto, cert, raw_recorded, tl_ok, lemma_tl_empty, lemma_view_ok, lemma_no_opens_pending, tl_close_upto};   // [O10-13]
use crate::ports::openraft::coupling::gstate::{settle_count, lemma_settle_count, recorded};
use crate::protocol::RaftOR::ghost_log::{RaftOrP, init_state};
use crate::protocol::ghost_log_tickets_bridge::{ticket_extend, cert_log, lemma_cert_log_ok, lemma_cert_log_disc, seq_disc};
use crate::ports::openraft::quorum_set::VecProgressEntry;

verus! {

/// The writes of a restart as a follower: the role, the durable log, the commit, the forgotten records.
pub open spec fn sets_restart_follower(c: LConstants, dlog: Seq<LLogEntry>, new_commit: int) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::Role, LogValue::VRole(LServerRole::Follower)),
        (LogField::RaftLog, LogValue::VLog(dlog)),
        (LogField::CommitIndex, LogValue::VInt(new_commit)),
        (LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())),
        (LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
        (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
        (LogField::Accepted, LogValue::VInt(0int)),
        (LogField::SentLen, LogValue::VInt(0int)),
        (LogField::Config, LogValue::VIntSet(crate::ports::openraft::coupling::member::log_conf(c, dlog).0)),   // [O8-3d, S9] the durable log's last configuration entry
        (LogField::Outgoing, LogValue::VIntSet(crate::ports::openraft::coupling::member::log_conf(c, dlog).1)),
        (LogField::ConfIndex, LogValue::VInt(crate::ports::openraft::coupling::member::log_conf(c, dlog).2)),
        (LogField::ConfCommitted, LogValue::VInt(restart_conf_committed(dlog, new_commit))),   // [S9 §4f] `get_membership`'s committed one
    ]
}

/// The writes of a restart as leader (resume): the role, the durable log, the leader's records forgotten.
pub open spec fn sets_restart_leader(c: LConstants, s: LState, dlog: Seq<LLogEntry>, nc: int) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::Role, LogValue::VRole(LServerRole::Leader)),
        (LogField::RaftLog, LogValue::VLog(dlog)),
        (LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::Accepted, LogValue::VInt(s.durable_len)),
        (LogField::Config, LogValue::VIntSet(conf_after_cut(c, s, s.durable_len).0)),   // [O8-3d, S9] the configuration, cut to the durable log
        (LogField::Outgoing, LogValue::VIntSet(conf_after_cut(c, s, s.durable_len).1)),
        (LogField::ConfIndex, LogValue::VInt(conf_after_cut(c, s, s.durable_len).2)),
        (LogField::ConfCommitted, LogValue::VInt(restart_conf_committed(dlog, nc))),   // [S9 §4f]
    ]
}

pub open spec fn restart_follower_post(c: LConstants, s: LState, dlog: Seq<LLogEntry>, nc: int) -> LState {
    LState {
        role: LServerRole::Follower, log: dlog, commit_index: nc, votes_granted: Set::<int>::empty(),
        match_index: Map::<u64, u64>::empty(), next_index: Map::<u64, u64>::empty(),
        pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), accepted: 0int, sent_len: 0int,
        config: crate::ports::openraft::coupling::member::log_conf(c, dlog).0, outgoing: crate::ports::openraft::coupling::member::log_conf(c, dlog).1, conf_index: crate::ports::openraft::coupling::member::log_conf(c, dlog).2,
        conf_committed: restart_conf_committed(dlog, nc), ..s
    }
}

pub open spec fn restart_leader_post(c: LConstants, s: LState, dlog: Seq<LLogEntry>, nc: int) -> LState {
    LState {
        role: LServerRole::Leader, log: dlog, match_index: Map::<u64, u64>::empty(), next_index: Map::<u64, u64>::empty(),
        accepted: s.durable_len,
        config: conf_after_cut(c, s, s.durable_len).0, outgoing: conf_after_cut(c, s, s.durable_len).1, conf_index: conf_after_cut(c, s, s.durable_len).2,
        conf_committed: restart_conf_committed(dlog, nc), ..s
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_apply_restart_follower(c: LConstants, s: LState, dlog: Seq<LLogEntry>, nc: int)
    ensures apply_sets(s, sets_restart_follower(c, dlog, nc)) == restart_follower_post(c, s, dlog, nc),
{
    let q = sets_restart_follower(c, dlog, nc);
    assert(q.take(14) =~= q);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 11);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 12);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 13);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 14);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 4);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 5);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 6);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 7);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 8);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 9);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 10);
    lemma_apply_sets_empty(s);
    let a1 = apply_sets(s, q.take(1));
    let a2 = apply_sets(s, q.take(2));
    let a3 = apply_sets(s, q.take(3));
    let a4 = apply_sets(s, q.take(4));
    let a5 = apply_sets(s, q.take(5));
    let a6 = apply_sets(s, q.take(6));
    let a7 = apply_sets(s, q.take(7));
    let a8 = apply_sets(s, q.take(8));
    let a9 = apply_sets(s, q.take(9));
    let a10 = apply_sets(s, q.take(10));
    assert(a1 == LState { role: LServerRole::Follower, ..s });
    assert(a2 == LState { log: dlog, ..a1 });
    assert(a3 == LState { commit_index: nc, ..a2 });
    assert(a4 == LState { votes_granted: Set::<int>::empty(), ..a3 });
    assert(a5 == LState { match_index: Map::<u64, u64>::empty(), ..a4 });
    assert(a6 == LState { next_index: Map::<u64, u64>::empty(), ..a5 });
    assert(a7 == LState { pending_reads: Seq::<LReadReq>::empty(), ..a6 });
    assert(a8 == LState { served_ctxs: Set::<int>::empty(), ..a7 });
    assert(a9 == LState { accepted: 0int, ..a8 });
    assert(a10 == LState { sent_len: 0int, ..a9 });
    let a11 = apply_sets(s, q.take(11));
    let a12 = apply_sets(s, q.take(12));
    let a13 = apply_sets(s, q.take(13));
    assert(a11 == LState { config: crate::ports::openraft::coupling::member::log_conf(c, dlog).0, ..a10 });
    assert(a12 == LState { outgoing: crate::ports::openraft::coupling::member::log_conf(c, dlog).1, ..a11 });
    assert(a13 == LState { conf_index: crate::ports::openraft::coupling::member::log_conf(c, dlog).2, ..a12 });
    let a14 = apply_sets(s, q.take(14));
    assert(a14 == LState { conf_committed: restart_conf_committed(dlog, nc), ..a13 });
}

#[verifier::spinoff_prover]
pub proof fn lemma_apply_restart_leader(c: LConstants, s: LState, dlog: Seq<LLogEntry>, nc: int)
    ensures apply_sets(s, sets_restart_leader(c, s, dlog, nc)) == restart_leader_post(c, s, dlog, nc),
{
    let q = sets_restart_leader(c, s, dlog, nc);
    assert(q.take(9) =~= q);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 6);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 7);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 8);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 9);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 4);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 5);
    lemma_apply_sets_empty(s);
    let a1 = apply_sets(s, q.take(1));
    let a2 = apply_sets(s, q.take(2));
    let a3 = apply_sets(s, q.take(3));
    let a4 = apply_sets(s, q.take(4));
    let a5 = apply_sets(s, q.take(5));
    assert(a1 == LState { role: LServerRole::Leader, ..s });
    assert(a2 == LState { log: dlog, ..a1 });
    assert(a3 == LState { match_index: Map::<u64, u64>::empty(), ..a2 });
    assert(a4 == LState { next_index: Map::<u64, u64>::empty(), ..a3 });
    assert(a5 == LState { accepted: s.durable_len, ..a4 });
}

/// [O10-13] A view's configuration is its log's (`log_conf`): what a restart's cut rule reads.
pub open spec fn view_conf_ok(v: LState, c: LConstants) -> bool {
    crate::ports::openraft::coupling::member::log_conf(c, v.log) == (v.config, v.outgoing, v.conf_index)
}

/// [O10-13] The certificate a restart resumes from: the crashed incarnation's ghost log `k0`, settled up to the
/// io `io` the host finds durable in its store (the tickets that io released close, in order), then its
/// certified log.
pub open spec fn restart_cert(k0: TLog, io: Option<IOId>) -> Seq<Entry> {
    crate::ports::openraft::coupling::keep::keep_log(k0, io)   // [O12-3] up to the first ticket that claims durability and the durable io does not cover, then the released early tickets
}

pub open spec fn restart_view(k0: TLog, io: Option<IOId>) -> LState { replay(restart_cert(k0, io)) }

impl Engine {
    /// [O10-13] The ghost state a restart starts from: the spec-mirroring fields read off the certificate's view,
    /// the node's constants and read bookkeeping; the ghost log is set by `ghost_restart`.
    pub open spec fn gs_of_view(g: GhostState, v: LState) -> GhostState {
        GhostState {
            log_g: Ghost(v.log), voted_g: Ghost(v.has_voted), voted_for_g: Ghost(v.voted_for),
            votes_g: Ghost(v.votes_granted), match_g: Ghost(v.match_index), next_g: Ghost(v.next_index),
            durable_g: Ghost(v.durable_len), sent_g: Ghost(v.sent_len), accepted_g: Ghost(v.accepted),
            reads_g: Ghost(v.pending_reads), served_g: Ghost(v.served_ctxs),
            ..g
        }
    }

    /// [O4-6, O10-13; K row 41] The host's restart: this Engine is rebuilt from storage after a crash, from the
    /// crashed incarnation's ghost log `k0` and the io `io` its store holds flushed (`restart_cert`: the tickets
    /// that io released are closed, the rest discarded). The rows: every message the crashed incarnation sent is
    /// in the certificate (a reply that left behind an append whose io never flushed makes the restart
    /// unsatisfiable: the case neither design certifies); the certificate's streams' sends and configuration
    /// read as the resume needs them. The store holds the certificate's vote (its term and grant), its log to a
    /// length `n` between its durable prefix and its log (a later io may have reached the disk before its
    /// report), a committed id of that log at most its commit (K13), the membership of that log (K54); the
    /// accepted io is the vote's with no log id, nothing flushed yet and no cluster commit (`IOState::new`); no
    /// role, nothing queued. The ghost state is read off the certificate's view (`gs_of_view`), and the rebuilt
    /// code state couples to the certificate's durable log (`dv`: the port's own clauses, against that log).
    pub(crate) open spec fn restart_ok(&self, k0: TLog, io: Option<IOId>, n: int) -> bool {
        let st = self.state;
        let c = st.gc();
        let kl = restart_cert(k0, io);
        let v = restart_view(k0, io);
        let dv = RaftState { gs: GhostState { log_g: Ghost(v.log.take(n)), durable_g: Ghost(n), ..st.gs }, ..st };
        &&& self.universe_ok()
        &&& tl_ok(k0, c)
        // [O12-3] finding (i), "every message sent is certified", is a theorem (`lemma_restart_sends`) of: the crashed
        // incarnation's invariants; (R1) an open ticket that claims durability and whose sends are out is covered by the
        // durable io (K row 28 at the crash: the campaign's request leaves after `SaveVote`); the residue (`keep.rs`)
        &&& crate::ports::openraft::coupling::ahead::ahead_ok(k0, c) && crate::ports::openraft::coupling::keep::keep_ok(k0)
        &&& crate::ports::openraft::coupling::keep::out_claims_durable(k0, io)
        &&& crate::ports::openraft::coupling::keep::residue_ok(k0, io)
        &&& sends_ok(kl, c)   // the certificate carries the streams' sends (a resume needs them)
        &&& crate::protocol::RaftOR::raft::conf_loaded(v) ==> view_conf_ok(v, c)
        &&& v.durable_len <= n <= v.log.len()
        &&& self.leader is None && self.candidate is None && self.pre_candidate is None
        &&& self.output.commands@ == Seq::<Command>::empty()
        &&& self.output.pending_responds.on_log_io@ == Seq::<crate::ports::openraft::engine::respond_command::PendingRespond<IOId>>::empty()   // [O10-13] no reply waits
        &&& st.gs == Self::gs_of_view(st.gs, v)
        &&& st.wf() && st.has_room()
        &&& st.term_view() == v.current_term
        &&& st.grant_ok(st.gview())
        &&& st.ctx_ok(st.gview())
        &&& dv.log_ids_agree(dv.gview()) && dv.gate_log(dv.gview()) && dv.log_mono(dv.gview()) && dv.commit_in() && dv.snap_in()
        &&& st.commit_view() <= v.commit_index
        &&& st.io_state.log_progress.accepted == Some(IOId::of_vote_spec(st.vote.data))
        &&& st.io_state.log_progress.flushed is None
        &&& st.io_state.cluster_committed.value is None
    }

    /// [O12-3] Finding (i), from R1 and the residue: every message the crashed incarnation sent is in the certificate.
    pub(crate) proof fn lemma_restart_sends(&self, k0: TLog, io: Option<IOId>, n: int)
        requires self.restart_ok(k0, io, n),
        ensures forall|m: LRaftMessage| #[trigger] raw_recorded(k0, m) ==> recorded(restart_cert(k0, io), m),
    {
        crate::ports::openraft::coupling::ahead::lemma_ahead_ok_parts(k0, self.state.gc());
        crate::ports::openraft::coupling::keep::theorem_restart_sends(k0, self.state.gc(), io);
    }

    /// [fix, F-O2] The Engine with its vote demoted in memory, as upstream #2236's `startup` does for a former leader:
    /// the same leader id, uncommitted (`to_non_committed().into_vote()`); the lease is not part of the invariant.
    pub(crate) open spec fn demoted(&self) -> Engine {
        Engine { state: RaftState { vote: crate::ports::openraft::utime::Leased {
            data: crate::ports::openraft::vote::Vote { leader_id: self.state.vote.data.leader_id, committed: false },
            ..self.state.vote }, ..self.state }, ..*self }
    }

}

/// [O10-9] The converse of `lemma_last_conf`: the last configuration index names a configuration entry (when above
/// 0) and nothing above it is one.
pub proof fn lemma_lci_props(g: Seq<LLogEntry>)
    ensures
        last_conf_index(g) >= 1 ==> !(g[last_conf_index(g) - 1].change is NoChange),
        forall|p: int| #![trigger g[p]] last_conf_index(g) <= p < g.len() ==> g[p].change is NoChange,
    decreases g.len(),
{
    crate::ports::openraft::coupling::member::lemma_lci_le(g);
    if g.len() == 0 {
    } else if !(g.last().change is NoChange) {
        assert(g[g.len() - 1] == g.last());
    } else {
        let d = g.drop_last();
        lemma_lci_props(d);
        crate::ports::openraft::coupling::member::lemma_lci_le(d);
        let k = last_conf_index(g);
        assert(k == last_conf_index(d));
        if k >= 1 { assert(g[k - 1] == d[k - 1]); }
        assert forall|p: int| #![trigger g[p]] k <= p < g.len() implies g[p].change is NoChange by {
            if p < g.len() - 1 { assert(g[p] == d[p]); } else { assert(g[p] == g.last()); }
        }
    }
}

/// [O10-9] The spec's cut rule on a view whose configuration is its log's: the configuration of the kept prefix
/// (`lemma_conf_after_cut_log`, read off the view instead of the code's membership state).
pub proof fn lemma_conf_after_cut_view(c: LConstants, v: LState, n: int)
    requires
        view_conf_ok(v, c),
        0 <= n <= v.log.len(),
    ensures conf_after_cut(c, v, n) == crate::ports::openraft::coupling::member::log_conf(c, v.log.take(n)),
{
    let g = v.log;
    let ke = last_conf_index(g);
    let gn = g.take(n);
    lemma_lci_props(g);
    crate::ports::openraft::coupling::member::lemma_lci_le(g);
    assert(v.conf_index == ke);
    if n >= g.len() {
        assert(gn =~= g);
    } else if ke <= n {
        assert forall|p: int| #![trigger gn[p]] ke <= p < gn.len() implies gn[p].change is NoChange by { assert(gn[p] == g[p]); }
        if ke >= 1 { assert(gn[ke - 1] == g[ke - 1]); }
        crate::ports::openraft::coupling::member::lemma_last_conf(gn, ke);
        assert(gn.take(ke) =~= g.take(ke));
    } else {
        let k = last_conf_index(gn);
        crate::ports::openraft::coupling::member::lemma_lci_le(gn);
        assert(gn.take(k) =~= g.take(k));
    }
}

impl Engine {
    /// [O10-13] A ticket history whose certified log is `kl` and which has no open ticket, from a closed
    /// sequential log under the discipline.
    pub(crate) proof fn tl_of_log(kl: Seq<Entry>, c: LConstants) -> (tl: TLog)
        requires
            crate::protocol::RaftOR::ghost_log::log_inv(kl, c), crate::protocol::RaftOR::ghost_log::wf(kl),
            crate::protocol::RaftOR::ghost_log::routed(kl), fully_closed(kl), seq_disc::<RaftOrP>(kl), crate::protocol::ghost_log_tickets_bridge::canonical::<RaftOrP>(kl),
        ensures tl_ok(tl, c), tl.opens.len() == 0, cert(tl) == kl, crate::ports::openraft::coupling::tickets::view(tl) == kl,
            crate::ports::openraft::coupling::tickets::raw_state(tl) == replay(kl),
            forall|m: LRaftMessage| raw_recorded(tl, m) <==> recorded(kl, m),
            crate::ports::openraft::coupling::ahead::ahead_ok(tl, c),   // [O12]
    {
        reveal(seq_disc);
        lemma_tl_empty(c);
        let e = empty_tlog();
        lemma_no_opens_pending(e, c);
        assert(cert(e).is_prefix_of(kl)) by { assert(kl.take(0) =~= Seq::<Entry>::empty()); }
        assert forall|u: crate::protocol::ghost_log_tickets::Ticket| !e.book.open(u) by {}
        let (h, b) = ticket_extend::<RaftOrP>(init_state(), e.hist, e.book, kl, c);
        let tl = TLog { hist: h, book: b, opens: Seq::empty(), open: Map::empty() };
        assert forall|t: crate::protocol::ghost_log_tickets::Ticket| #[trigger] tl.book.open(t) <==> tl.opens.contains(t) by {}
        assert(crate::ports::openraft::coupling::tickets::opens_ok(tl));
        assert(crate::ports::openraft::coupling::tickets::groups_ok(tl, c));
        assert(crate::ports::openraft::coupling::tickets::positions_ok(tl));
        assert(crate::ports::openraft::coupling::tickets::below_ok(tl));
        assert(crate::ports::openraft::coupling::tickets::view(tl) == kl);
        // the raw sends are the certificate's: the history was built from it
        assert(kl.skip(0) =~= kl);
        assert(crate::protocol::ghost_log_tickets::raw_sends::<RaftOrP>(e.hist) =~= Seq::<LRaftMessage>::empty());
        assert(crate::protocol::ghost_log_tickets::raw_sends::<RaftOrP>(h) =~= crate::protocol::ghost_log_bind::sends_of::<RaftOrP>(kl));
        assert forall|m: LRaftMessage| raw_recorded(tl, m) <==> recorded(kl, m) by { crate::ports::openraft::coupling::gstate::lemma_recorded_sends_of(kl, m); }
        crate::ports::openraft::coupling::ahead::lemma_ahead_no_opens(tl, c);
        tl
    }

    /// [O4-6, O10-13] The restart: the certified log of the crashed ghost log settled up to the durable io, then
    /// `LFlush` to the stored log's length, then `LRestart` with `startup`'s decision. Called by the host once,
    /// between rebuilding the Engine from storage and `startup`, with the crashed incarnation's ghost log, the
    /// durable io and the stored length as ghosts. As a follower the invariant holds at once; as a leader
    /// `startup`'s `become_leader` is still to come (O4-6 part 2). The new incarnation's certified log continues
    /// the certificate (nothing is flushed yet, so its own tickets stay open until its first flush report).
    #[verifier::rlimit(120)]
    #[verifier::spinoff_prover]
    pub(crate) fn ghost_restart(&mut self, Ghost(k0): Ghost<TLog>, Ghost(io): Ghost<Option<IOId>>, Ghost(n): Ghost<int>)
        requires
            old(self).restart_ok(k0, io, n),
            // [K row 42] the rebuilt membership has this node as a voter (static voters, as boundary row 30), and the
            // restored vote is not `initialize`'s term-0 ballot (coupling.md §7)
            old(self).state.membership_state.contains_spec(old(self).config.id) || (*old(self).state.membership_state.committed).membership.is_voter_spec(old(self).config.id),
            old(self).state.mem_ok_log(restart_view(k0, io).log.take(n)),   // [O8-3, K row 54] `get_membership`: the last two membership entries of the durable log
            old(self).state.restart_mem_ok(old(self).state.commit_view()),   // [S9 §4f, K row 54, widened 2026-10-31] the committed one: the effective one if applied, else the one before
            old(self).state.mem_ids_in(),   // [contract audit, K row 54] their log ids are the log's, as read from it (or at most the purged id)
        ensures
            // [fix, F-O2] no resume (upstream #2236): every node restarts as a follower; a former leader's vote is demoted
            // by `startup` before anything else runs, and the invariant holds of the demoted Engine
            !old(self).state.is_leader_spec(old(self).config.id) ==> self.inv(),
            old(self).state.is_leader_spec(old(self).config.id) ==> self.demoted().inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            restart_cert(k0, io).is_prefix_of(self.state.gcert()),   // [O10-13] the new incarnation's certified log continues the certificate
            // [O13-3] what a run reads of a restart: the view continues the certificate, the restart's own records hold no
            // receipt, and the node keeps its index space and its constants
            restart_cert(k0, io).is_prefix_of(self.state.glog()),
            crate::ports::openraft::coupling::segment::recvs_in(self.state.glog(), restart_cert(k0, io).len() as int, Set::empty()),
            self.state.gs.universe == old(self).state.gs.universe && self.state.gs.c == old(self).state.gs.c,
    {
        let ghost st = self.state;
        let ghost c = st.gc();
        let ghost kl = restart_cert(k0, io);
        let ghost v = restart_view(k0, io);
        let ghost nc = st.commit_view();
        let ghost resume = false;   // [fix, F-O2] no resume: a former leader restarts as a follower and campaigns (upstream #2236)
        // [O10-13] the certificate: the crashed history settled up to the durable io, as a fresh ticket history
        let ghost mut tl0: TLog = st.gs.tl@@;
        proof {
            // [O12-3] the kept prefix with the released early tickets appended: a legal closed log, with the prefix's state
            crate::ports::openraft::coupling::keep::lemma_keep_count(k0, io);
            crate::ports::openraft::coupling::ahead::lemma_ahead_ok_parts(k0, c);
            crate::ports::openraft::coupling::keep::lemma_with_early(k0, c, crate::ports::openraft::coupling::keep::keep_count(k0, io), k0.opens.len() as int);
            old(self).lemma_restart_sends(k0, io, n);   // [O12-3] finding (i)
            tl0 = Engine::tl_of_log(kl, c);
        }
        proof { assert(tl_ok(tl0, c)); assert(crate::ports::openraft::coupling::tlh::tl_rule_ok(tl0)); self.state.gs.tl.borrow_mut().reset(tl0); } // [A21] the restart: a fresh ticket history
        let ghost l0 = self.state.glog();
        proof {
            assert(l0 == kl);
            assert(replay(l0) == v);
            lemma_view_ok(tl0, c);
            // [O12-2] a fresh history: nothing open; the accepted io is the stored vote's
            old(self).state.lemma_wf_dvl();
            crate::ports::openraft::coupling::keep::lemma_keep_no_opens(tl0);   // [O12-3]
            crate::ports::openraft::coupling::cover::lemma_cover_no_opens(tl0, self.state.vote.data, self.state.io_state.log_progress.accepted);
            crate::ports::openraft::coupling::cover::lemma_flat_no_opens(tl0, self.state.io_state.log_progress.accepted);
            assert(self.state.log_ok());
        }
        // [S8] `LFlush` to the stored log's length: the store may hold more than the certificate's durable prefix
        self.state.ghost_flush_to(Ghost(n));
        let ghost l2 = self.state.glog();
        let ghost c1 = self.state.gcert();
        let ghost s = replay(l2);
        let ghost dlog = s.log.take(n);
        let ghost sets = sets_restart_follower(c, dlog, nc);
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::Restart { resume, new_commit: nc, new_applied: nc }; // [B45, M1] eager: the applied index is the commit
        proof {
            reveal(Engine::wf);
            assert(s == (LState { durable_len: n, ..v }));
            // [S9, O8-3d] an eager restart takes the last configuration entry of the durable log (`log_conf`)
            assert(crate::protocol::RaftOR::raft::restart_conf_index(c, dlog, nc) == last_conf_index(dlog));
            // the committed id lies in the stored log (`commit_in` against it)
            assert(nc <= n);
            // [fix, F-O2] finding rows 1 and 2 (the resume guard) are gone with the resume
            lemma_apply_restart_follower(c, s, dlog, nc);
            assert(send_msgs(no_sends) =~= Seq::<LRaftMessage>::empty());
            assert(s.durable_len == n);
            assert(LRestart(s, apply_sets(s, sets), c, resume, nc, nc, send_msgs(no_sends)));
            assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
        }
        self.state.record_segment_if(Ghost(true), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        self.state.gs.log_g = Ghost(dlog);
        self.state.gs.match_g = Ghost(Map::<u64, u64>::empty());
        self.state.gs.next_g = Ghost(Map::<u64, u64>::empty());
        self.state.gs.accepted_g = Ghost(0int);
        self.state.gs.sent_g = Ghost(0int);
        self.state.gs.votes_g = Ghost(Set::<int>::empty());
        self.state.gs.reads_g = Ghost(Seq::<LReadReq>::empty());
        self.state.gs.served_g = Ghost(Set::<int>::empty());
        proof {
            let lf = self.state.glog();
            lemma_prefix_trans(l0, l2, lf);
            // [O13-3] neither the flush nor the restart's segment records a receipt
            assert forall|q: int| l0.len() <= q < lf.len() && (#[trigger] lf[q]) is Recv implies Set::<(int, LRaftMessage)>::empty().contains((lf[q]->Recv_0, lf[q]->Recv_1)) by {
                if q < l2.len() { assert(lf[q] == l2[q]); }
            }
            // [O10-13] the certified log continues the certificate
            reveal(RaftState::tick_post);
            lemma_prefix_trans(kl, c1, self.state.gcert());
            if st.is_leader_spec(self.config.id) {
                Engine::lemma_restart_demoted(k0, io, n, st, *self);   // [fix, F-O2] a former leader, demoted by `startup`
            } else {
                assert(!(st.vote.data.committed && st.vote.data.leader_id.node_id == self.config.id && st.vote.data.leader_id.term > 0));
                Engine::lemma_restart_follower(k0, io, n, st, *self);
            }
        }
    }



}

/// [O4-6] The blank entry's growth of the log ids (`leader_append_entries` of one entry at the leader's id).
pub open spec fn blank_ext(st0: RaftState, st1: RaftState) -> bool {
    let w = st0.vote.data.leader_id;
    &&& st1.log_ids.purged == st0.log_ids.purged
    &&& st1.log_ids.last_index_view() == st0.log_ids.last_index_view() + 1
    &&& st1.log_ids.keeps_leaders(st0.log_ids)
    &&& st1.log_ids.at_view(0) == st0.log_ids.at_view(0)
    &&& st1.log_ids.new_range_at(st0.log_ids.last_index_view(), st1.log_ids.last_index_view(), w)
    &&& st1.log_ids.last_spec() is Some && st1.log_ids.last_spec().unwrap().leader_id == w
}

/// [O4-6] `become_leader`'s new leader (none of this vote before): its voters match nothing and its quorum set has
/// the universe; the state keeps the vote, the commits and the ghost state, the accepted io stays the leader's, and
/// the log ids are kept or grown by the blank entry.
pub open spec fn fresh_lead(st0: RaftState, st1: RaftState, leader: Option<Box<crate::ports::openraft::proposer::Leader<crate::ports::openraft::proposer::LeaderQuorumSet>>>) -> bool {
    &&& leader matches Some(l) && (forall|j: int| 0 <= j < l.progress.entries@.len() ==> (#[trigger] l.progress.entries@[j]).matching is None)
            && crate::ports::openraft::coupling::member::mem_same(*l.progress.quorum_set, crate::ports::openraft::coupling::member::eff_mem(st1))   // [O8-3c] the effective membership
            && crate::ports::openraft::coupling::member::mem_same(*l.clock_progress.quorum_set, *l.progress.quorum_set)   // [O4-7]
    &&& st1.gs == st0.gs
    &&& st1.vote == st0.vote
    &&& st1.membership_state == st0.membership_state   // [O8-3]
    &&& st1.snapshot_meta == st0.snapshot_meta && st1.purge_upto == st0.purge_upto   // [O4-5]
    &&& st1.io_state.apply_progress == st0.io_state.apply_progress
    &&& st1.io_state.cluster_committed == st0.io_state.cluster_committed
    &&& (st0.lead_io_ok() && st0.log_ids.last_spec() is Some) ==> st1.lead_io_ok()
    &&& st1.log_ids == st0.log_ids || (st0.log_ids.last_spec() is Some ==> blank_ext(st0, st1))
    &&& st0.log_ids.last_spec() is Some ==> (leader matches Some(l) && crate::ports::openraft::coupling::read::noop_new(st0, l.noop_log_id)   // [O4-7] the blank entry: held, or the one appended
            && (st1.log_ids == st0.log_ids ==> st0.log_ids.at_view(l.noop_log_id.index as int) == Some(l.noop_log_id)))
    &&& leader matches Some(l) ==> forall|t: int| 0 <= t < l.clock_progress.entries@.len() ==> (#[trigger] l.clock_progress.entries@[t]).val is None
            || l.clock_progress.entries@[t].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&st0.vote.data.leader_id)   // [O4-7] a new clock: only the leader's own ([O8-3d] per entry)
}

/// [O4-6] Progress values kept keep a fresh leader fresh.
pub proof fn lemma_fresh_kept(
    p0: crate::ports::openraft::progress::VecProgress<crate::ports::openraft::progress::entry::ProgressEntry, crate::ports::openraft::proposer::LeaderQuorumSet>,
    p1: crate::ports::openraft::progress::VecProgress<crate::ports::openraft::progress::entry::ProgressEntry, crate::ports::openraft::proposer::LeaderQuorumSet>,
)
    requires
        p0.wf(),
        p1.same_values(p0),
        forall|j: int| 0 <= j < p0.entries@.len() ==> (#[trigger] p0.entries@[j]).matching is None,
    ensures
        forall|j: int| 0 <= j < p1.entries@.len() ==> (#[trigger] p1.entries@[j]).matching is None,
        p1.quorum_set == p0.quorum_set,
{
    assert forall|j: int| 0 <= j < p1.entries@.len() implies (#[trigger] p1.entries@[j]).matching is None by {
        assert(p1.entries@[j].progress_spec() == p0.entries@[j].progress_spec());
        assert(p0.entries@[j].matching is None);
    }
}

impl Engine {

    /// [O4-6, O10-9] A restart as a follower keeps the invariant: the rebuilt state couples to the certificate's
    /// durable log.
    #[verifier::rlimit(60)]
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_restart_follower(k0: TLog, io: Option<IOId>, n: int, st: RaftState, post: Engine)
        requires
            (Engine { state: st, ..post }).restart_ok(k0, io, n),
            post.state == (RaftState { gs: post.state.gs, ..st }),
            post.leader is None && post.candidate is None,
            !(st.vote.data.committed && st.vote.data.leader_id.node_id == post.config.id && st.vote.data.leader_id.term > 0),   // [O4-6] no resume: no committed vote of this node above term 0
            post.state.log_ok(), fully_closed(post.state.glog()),
            post.state.gs == (GhostState {
                tl: post.state.gs.tl, log_g: Ghost(restart_view(k0, io).log.take(n)), durable_g: Ghost(n),
                match_g: Ghost(Map::<u64, u64>::empty()), next_g: Ghost(Map::<u64, u64>::empty()),
                accepted_g: Ghost(0int), sent_g: Ghost(0int), votes_g: Ghost(Set::<int>::empty()),
                reads_g: Ghost(Seq::<LReadReq>::empty()), served_g: Ghost(Set::<int>::empty()),
                ..st.gs }),
            replay(post.state.glog()) == restart_follower_post(st.gc(), LState { durable_len: n, ..restart_view(k0, io) }, restart_view(k0, io).log.take(n), st.commit_view()),
            restart_cert(k0, io).is_prefix_of(post.state.glog()),
            st.mem_ok_log(restart_view(k0, io).log.take(n)),   // [O8-3, K row 54]
            st.restart_mem_ok(st.commit_view()),   // [S9 §4f, K row 54]
            st.mem_ids_in(),   // [contract audit, K row 54]
        ensures
            post.inv(),
    {
        reveal(Engine::resp_ok_at);   // [O10-13] no reply queued or waiting at a restart
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        let q = post.state;
        let c = st.gc();
        let v = restart_view(k0, io);
        let dlog = v.log.take(n);
        let dv = RaftState { gs: GhostState { log_g: Ghost(dlog), durable_g: Ghost(n), ..st.gs }, ..st };
        assert(q.log_ids_agree(q.gview()) && q.gate_log(q.gview()) && q.log_mono(q.gview()) && q.commit_in() && q.snap_in());   // the clauses against the durable log
        assert(q.gs.log_g@ == dlog);   // [O8-3] the durable prefix
        assert(q.mem_ok(q.gview()));
        q.lemma_conf_of_log();   // [O8-3d] the durable log's last configuration entry
        q.lemma_mem_ok_restart_committed(st.commit_view());   // [S9 §4f]
        assert(post.alpha() == replay(q.glog()));
        assert(q.acc_ok(q.gview()));
        Engine::lemma_out_frame_refl(post.output);
        Engine::lemma_wire_ok_frame(post, post);
        assert(post.inv_g0());
    }

    /// [fix, F-O2] A restart of a former leader as a follower: the invariant holds of the Engine with its vote demoted,
    /// which is the Engine `startup` produces before it does anything else (upstream #2236).
    #[verifier::rlimit(60)]
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_restart_demoted(k0: TLog, io: Option<IOId>, n: int, st: RaftState, post: Engine)
        requires
            (Engine { state: st, ..post }).restart_ok(k0, io, n),
            post.state == (RaftState { gs: post.state.gs, ..st }),
            post.leader is None && post.candidate is None,
            st.is_leader_spec(post.config.id),   // [fix, F-O2] a former leader: its committed vote, demoted by `startup`
            post.state.log_ok(), fully_closed(post.state.glog()),
            crate::ports::openraft::coupling::cover::flat(post.state.gs.tl@@, st.io_state.log_progress.accepted),   // [O12-2] the restart's tickets: all on the stored vote's io, none changes the term
            post.state.gs == (GhostState {
                tl: post.state.gs.tl, log_g: Ghost(restart_view(k0, io).log.take(n)), durable_g: Ghost(n),
                match_g: Ghost(Map::<u64, u64>::empty()), next_g: Ghost(Map::<u64, u64>::empty()),
                accepted_g: Ghost(0int), sent_g: Ghost(0int), votes_g: Ghost(Set::<int>::empty()),
                reads_g: Ghost(Seq::<LReadReq>::empty()), served_g: Ghost(Set::<int>::empty()),
                ..st.gs }),
            replay(post.state.glog()) == restart_follower_post(st.gc(), LState { durable_len: n, ..restart_view(k0, io) }, restart_view(k0, io).log.take(n), st.commit_view()),
            restart_cert(k0, io).is_prefix_of(post.state.glog()),
            st.mem_ok_log(restart_view(k0, io).log.take(n)),   // [O8-3, K row 54]
            st.restart_mem_ok(st.commit_view()),   // [S9 §4f, K row 54]
            st.mem_ids_in(),   // [contract audit, K row 54]
        ensures
            post.demoted().inv(),
    {
        reveal(Engine::resp_ok_at);   // [O10-13] no reply queued or waiting at a restart
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        let e = post.demoted();
        let q = e.state;
        let c = st.gc();
        let v = restart_view(k0, io);
        let dlog = v.log.take(n);
        let dv = RaftState { gs: GhostState { log_g: Ghost(dlog), durable_g: Ghost(n), ..st.gs }, ..st };
        assert(q.log_ids_agree(q.gview()) && q.gate_log(q.gview()) && q.log_mono(q.gview()) && q.commit_in() && q.snap_in());   // the clauses against the durable log
        assert(q.gs.log_g@ == dlog);   // [O8-3] the durable prefix
        assert(q.mem_ok(q.gview()));
        q.lemma_conf_of_log();   // [O8-3d] the durable log's last configuration entry
        q.lemma_mem_ok_restart_committed(st.commit_view());   // [S9 §4f]
        // [fix, F-O2] the accepted io is the stored, committed vote's (`restart_ok`: the vote's io, no log id)
        assert(st.vote.data.committed);
        assert(st.io_state.log_progress.accepted == Some(IOId::of_vote_spec(st.vote.data)));
        assert(q.io_state == st.io_state);
        assert(q.vote.data.leader_id == st.vote.data.leader_id && !q.vote.data.committed);
        assert(q.demoted_io()) by { reveal(crate::ports::openraft::shims::verus_glue::io_demoted); }
        crate::ports::openraft::coupling::cover::lemma_cover_demote(post.state.gs.tl@@, st.vote.data, q.vote.data, st.io_state.log_progress.accepted);   // [O12-2] the coverage invariant at the demoted vote
        assert(q.log_ok());
        assert(e.alpha() == replay(q.glog()));
        assert(q.acc_ok(q.gview()));
        Engine::lemma_out_frame_refl(e.output);
        Engine::lemma_wire_ok_frame(e, e);
        assert(e.inv_g0());
    }
}

} // verus!

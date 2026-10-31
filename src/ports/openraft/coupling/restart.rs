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
    view_upto(k0, settle_count(k0, io))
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
        &&& forall|m: LRaftMessage| raw_recorded(k0, m) ==> recorded(kl, m)   // [O10-13, finding (i)] every message sent is certified
        &&& sends_ok(kl, c)   // the certificate carries the streams' sends (a resume needs them)
        &&& crate::protocol::RaftOR::raft::conf_loaded(v) ==> view_conf_ok(v, c)
        &&& v.durable_len <= n <= v.log.len()
        &&& self.leader is None && self.candidate is None && self.pre_candidate is None
        &&& self.output.commands@ == Seq::<Command>::empty()
        &&& self.output.pending_responds.on_log_io@ == Seq::<crate::ports::openraft::engine::respond_command::PendingRespond<IOId>>::empty()   // [O10-13] no reply waits
        &&& st.gs == Self::gs_of_view(st.gs, v)
        &&& st.wf() && st.has_room()
        &&& st.term_view() == v.current_term
        &&& st.grant_ok()
        &&& st.ctx_ok()
        &&& dv.log_ids_agree() && dv.gate_log() && dv.log_mono() && dv.commit_in() && dv.snap_in()
        &&& st.commit_view() <= v.commit_index
        &&& st.io_state.log_progress.accepted == Some(IOId::of_vote_spec(st.vote.data))
        &&& st.io_state.log_progress.flushed is None
        &&& st.io_state.cluster_committed.value is None
        // [K7] a resuming leader: the certificate led (a committed vote of this node is persisted by the step that made
        // it leader), its store holds a log id, and its configuration was loaded
        &&& self.resumes() ==> v.role is Leader && st.log_ids.last_spec() is Some && crate::protocol::RaftOR::raft::conf_loaded(v)
    }

    /// [O4-6] `startup`'s decision: restore as leader (the persisted vote is committed and names this node, a voter,
    /// and `enable_leader_restore` is on).
    pub(crate) open spec fn resumes(&self) -> bool {
        self.state.is_leader_spec(self.config.id) && self.config.enable_leader_restore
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
            old(self).config.enable_leader_restore,   // [K7] the gate: leader restore on (the default)
            // [K row 42] the rebuilt membership has this node as a voter (static voters, as boundary row 30), and the
            // restored vote is not `initialize`'s term-0 ballot (coupling.md §7)
            old(self).state.membership_state.contains_spec(old(self).config.id) || (*old(self).state.membership_state.committed).membership.is_voter_spec(old(self).config.id),
            old(self).resumes() ==> old(self).state.vote.data.leader_id.term > 0,
            old(self).state.mem_ok_log(restart_view(k0, io).log.take(n)),   // [O8-3, K row 54] `get_membership`: the last two membership entries of the durable log
            old(self).state.restart_mem_ok(old(self).state.commit_view()),   // [S9 §4f, K row 54, widened 2026-10-31] the committed one: the effective one if applied, else the one before
            old(self).state.mem_ids_in(),   // [contract audit, K row 54] their log ids are the log's, as read from it (or at most the purged id)
        ensures
            !old(self).resumes() ==> self.inv(),
            old(self).resumes() ==> self.inv_resume(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            restart_cert(k0, io).is_prefix_of(self.state.gcert()),   // [O10-13] the new incarnation's certified log continues the certificate
    {
        let ghost st = self.state;
        let ghost c = st.gc();
        let ghost kl = restart_cert(k0, io);
        let ghost v = restart_view(k0, io);
        let ghost nc = st.commit_view();
        let ghost resume = self.resumes();
        // [O10-13] the certificate: the crashed history settled up to the durable io, as a fresh ticket history
        let ghost mut tl0: TLog = st.gs.tl@;
        proof {
            lemma_settle_count(k0, io);
            let r = tl_close_upto(k0, c, settle_count(k0, io));
            assert(cert(r) == kl);
            lemma_cert_log_ok::<RaftOrP>(init_state(), r.hist, r.book, c);
            lemma_cert_log_disc::<RaftOrP>(init_state(), r.hist, r.book, c);
            tl0 = Engine::tl_of_log(kl, c);
        }
        self.state.gs.tl = Ghost(tl0);
        let ghost l0 = self.state.glog();
        proof {
            assert(l0 == kl);
            assert(replay(l0) == v);
            lemma_view_ok(tl0, c);
            assert(self.state.log_ok());
        }
        // [S8] `LFlush` to the stored log's length: the store may hold more than the certificate's durable prefix
        self.state.ghost_flush_to(Ghost(n));
        let ghost l2 = self.state.glog();
        let ghost c1 = self.state.gcert();
        let ghost s = replay(l2);
        let ghost dlog = s.log.take(n);
        let ghost sets = if resume { sets_restart_leader(c, s, dlog, nc) } else { sets_restart_follower(c, dlog, nc) };
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::Restart { resume, new_commit: nc };
        proof {
            reveal(Engine::wf);
            assert(s == (LState { durable_len: n, ..v }));
            // [S9, O8-3d] an eager restart takes the last configuration entry of the durable log (`log_conf`)
            assert(crate::protocol::RaftOR::raft::restart_conf_index(c, dlog, nc) == last_conf_index(dlog));
            // the committed id lies in the stored log (`commit_in` against it)
            assert(nc <= n);
            if resume {
                // [O4-6, findings.md] the resume guard: what `startup` does not check
                crate::ports::openraft::shims::verus_glue::finding_row(1, s.sent_len <= s.durable_len);   // K7: every entry sent under this leader id is durable
                crate::ports::openraft::shims::verus_glue::finding_row(2, nc == s.commit_index);   // K7: the rebuilt commit is the old one (with K13 it puts every committed entry in the durable prefix)
            }
            if resume { lemma_apply_restart_leader(c, s, dlog, nc); } else { lemma_apply_restart_follower(c, s, dlog, nc); }
            assert(send_msgs(no_sends) =~= Seq::<LRaftMessage>::empty());
            assert(s.durable_len == n);
            assert(LRestart(s, apply_sets(s, sets), c, resume, nc, send_msgs(no_sends)));
            assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
        }
        self.state.record_segment_if(Ghost(true), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        let ghost g0 = self.state.gs;
        self.state.gs.log_g = Ghost(dlog);
        self.state.gs.match_g = Ghost(Map::<u64, u64>::empty());
        self.state.gs.next_g = Ghost(Map::<u64, u64>::empty());
        self.state.gs.accepted_g = Ghost(if resume { n } else { 0int });
        self.state.gs.sent_g = Ghost(if resume { g0.sent_g@ } else { 0int });
        self.state.gs.votes_g = Ghost(if resume { g0.votes_g@ } else { Set::<int>::empty() });
        self.state.gs.reads_g = Ghost(if resume { g0.reads_g@ } else { Seq::<LReadReq>::empty() });
        self.state.gs.served_g = Ghost(if resume { g0.served_g@ } else { Set::<int>::empty() });
        proof {
            let lf = self.state.glog();
            lemma_prefix_trans(l0, l2, lf);
            // [O10-13] the certified log continues the certificate
            reveal(RaftState::tick_post);
            lemma_prefix_trans(kl, c1, self.state.gcert());
            if !resume {
                assert(!(st.vote.data.committed && st.vote.data.leader_id.node_id == self.config.id && st.vote.data.leader_id.term > 0));
                Engine::lemma_restart_follower(k0, io, n, st, *self);
            } else { Engine::lemma_restart_leader(k0, io, n, st, *self); }
        }
    }

    /// [O4-6, O10-9] A restart as leader: the invariant at the spec's role, before `startup` makes the leader.
    #[verifier::rlimit(60)]
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_restart_leader(k0: TLog, io: Option<IOId>, n: int, st: RaftState, post: Engine)
        requires
            (Engine { state: st, ..post }).restart_ok(k0, io, n),
            (Engine { state: st, ..post }).resumes(),
            st.vote.data.leader_id.term > 0,
            st.commit_view() == restart_view(k0, io).commit_index,
            post.state == (RaftState { gs: post.state.gs, ..st }),
            post.leader is None && post.candidate is None && post.pre_candidate is None,
            post.state.log_ok(), fully_closed(post.state.glog()),
            post.state.gs == (GhostState {
                tl: post.state.gs.tl, log_g: Ghost(restart_view(k0, io).log.take(n)), durable_g: Ghost(n),
                match_g: Ghost(Map::<u64, u64>::empty()), next_g: Ghost(Map::<u64, u64>::empty()),
                accepted_g: Ghost(n),
                ..st.gs }),
            replay(post.state.glog()) == restart_leader_post(st.gc(), LState { durable_len: n, ..restart_view(k0, io) }, restart_view(k0, io).log.take(n), st.commit_view()),
            restart_cert(k0, io).is_prefix_of(post.state.glog()),
            st.mem_ok_log(restart_view(k0, io).log.take(n)),   // [O8-3, K row 54]
            st.restart_mem_ok(st.commit_view()),   // [S9 §4f, K row 54]
            st.mem_ids_in(),   // [contract audit, K row 54]
            st.membership_state.contains_spec(post.config.id) || (*st.membership_state.committed).membership.is_voter_spec(post.config.id),   // [K row 42]
        ensures
            post.inv_resume(),
    {
        reveal(Engine::resp_ok_at);   // [O10-13] no reply queued or waiting at a restart
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        let q = post.state;
        let c = st.gc();
        let v = restart_view(k0, io);
        let kl = restart_cert(k0, io);
        let s = LState { durable_len: n, ..v };
        let dlog = v.log.take(n);
        let dv = RaftState { gs: GhostState { log_g: Ghost(dlog), durable_g: Ghost(n), ..st.gs }, ..st };
        assert(q.log_ids_agree() && q.gate_log() && q.log_mono() && q.commit_in() && q.snap_in());   // the clauses against the durable log
        assert(q.gs.log_g@ == dlog);   // [O8-3] the durable prefix
        assert(q.mem_ok());
        q.lemma_conf_of_log();   // [O8-3d] the configuration cut to the durable log is the durable log's last configuration entry
        lemma_conf_after_cut_view(c, v, n);
        assert(conf_after_cut(c, s, n) == conf_after_cut(c, v, n));
        q.lemma_mem_ok_restart_committed(st.commit_view());   // [S9 §4f] the committed one is the spec's known-committed entry after the restart
        q.lemma_member_eff_some(post.config.id);   // [O8-3c]
        assert(replay(q.glog()) == view_with_role(q, LServerRole::Leader));
        Engine::lemma_out_frame_refl(post.output);
        Engine::lemma_wire_ok_frame(post, post);
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(q.vote.data.leader_id, true);
        assert(sends_ok(kl, c));   // the certificate carries the streams' sends
        crate::ports::openraft::coupling::sends::lemma_sends_prefix(kl, q.glog(), c);
    }

    /// [O4-6] Between a restart that resumes as leader and `startup`'s `become_leader`: the spec is the leader of the
    /// durable log already, the Engine has no leader yet. Every clause of the invariant that does not read the
    /// leader holds, and what a new leader's clauses need: no cluster commit, the accepted prefix is the log, the
    /// accepted io is of the vote, a committed vote of this node above term 0, a last log id.
    pub(crate) open spec fn inv_resume(&self) -> bool {
        &&& self.wf()
        &&& self.state.has_room()
        &&& self.resumes()
        &&& self.leader is None && self.candidate is None && self.pre_candidate is None
        &&& self.universe_ok()
        &&& self.state.log_ok()
        &&& fully_closed(self.state.glog())
        &&& replay(self.state.glog()) == view_with_role(self.state, LServerRole::Leader)
        &&& self.state.log_ids_agree()
        &&& self.state.gate_log()
        &&& self.state.mem_ok()   // [O8-3]
        &&& self.state.mem_ids_in()   // [contract audit]
        &&& (*self.state.membership_state.effective).log_id is Some   // [O8-3c] a member (K row 42) has a membership entry
        &&& self.state.grant_ok()
        &&& self.wire_ok()
        &&& self.state.log_mono()
        &&& self.state.commit_in()
        &&& self.state.snap_in()
        &&& self.state.ctx_ok()   // [O4-7]
        &&& self.state.gs.accepted_g@ == self.state.gs.log_g@.len()
        &&& self.state.lead_io_ok()
        &&& self.state.io_state.cluster_committed.value is None
        &&& self.state.vote.data.leader_id.term > 0
        &&& self.state.log_ids.last_spec() is Some
        &&& crate::ports::openraft::coupling::sends::sends_ok(self.state.glog(), self.state.gc())
        &&& self.resp_ok()   // [O10-13]
    }

    /// [O4-6] An Engine with a new leader on a resumed state: the invariant's ghost part (the leader's clauses from
    /// its fresh progress; the state as at the resume, but the accepted io (the leader's) and the eager sends).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_resume_inv(pre: Engine, e: Engine)
        requires
            pre.inv_resume(),
            e.config == pre.config,
            e.candidate is None && e.pre_candidate is None,
            e.leader matches Some(l) && l.progress.inv()
                && (forall|j: int| 0 <= j < l.progress.entries@.len() ==> (#[trigger] l.progress.entries@[j]).matching is None)
                && crate::ports::openraft::coupling::member::mem_same(*l.progress.quorum_set, crate::ports::openraft::coupling::member::eff_mem(e.state))   // [O8-3c]
                && crate::ports::openraft::coupling::member::mem_same(*l.clock_progress.quorum_set, *l.progress.quorum_set)   // [O4-7]
                && crate::ports::openraft::coupling::read::noop_new(pre.state, l.noop_log_id)   // [O4-7]
                && (forall|t: int| 0 <= t < l.clock_progress.entries@.len() ==> (#[trigger] l.clock_progress.entries@[t]).val is None
                    || l.clock_progress.entries@[t].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&pre.state.vote.data.leader_id)),   // [O4-7] a new clock ([O8-3d] per entry)
            e.state.log_ids == pre.state.log_ids,
            e.state.snapshot_meta == pre.state.snapshot_meta, e.state.purge_upto == pre.state.purge_upto,   // [O4-5]
            e.state.vote == pre.state.vote,
            e.state.io_state.apply_progress == pre.state.io_state.apply_progress,
            e.state.io_state.cluster_committed == pre.state.io_state.cluster_committed,
            e.state.lead_io_ok(),
            e.state.gs == (GhostState { tl: e.state.gs.tl, sent_g: e.state.gs.sent_g, ..pre.state.gs }),
            e.state.log_ok(), fully_closed(e.state.glog()),
            replay(e.state.glog()) == (LState { sent_len: e.state.gs.sent_g@, ..replay(pre.state.glog()) }),
            pre.state.glog().is_prefix_of(e.state.glog()),
            crate::ports::openraft::coupling::sends::sends_ok(e.state.glog(), e.state.gc()),
            out_frame(pre.output, e.output),
            RaftState::raw_grows(&pre.state, &e.state), RaftState::bounds_kept(&pre.state, &e.state),   // [O10-13] the reply binding's transport
            e.state.membership_state == pre.state.membership_state,   // [O8-3]
        ensures
            e.inv_g(),
    {
        e.lemma_fresh_leader_ok();
        RaftState::lemma_mem_keep(pre.state, e.state);   // [O8-3]
        e.state.lemma_qs_conf(e.leader.unwrap().progress.quorum_set);   // [O8-3c]
        assert(e.alpha() == replay(e.state.glog()));
        Engine::lemma_wire_ok_frame(pre, e);
        Engine::lemma_resp_ok_kept(pre, e);   // [O10-13]
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        crate::ports::openraft::coupling::read::lemma_noop_new(pre.state, e.leader.unwrap().noop_log_id);   // [O4-7] the blank entry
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
    /// [O4-6] `startup`'s resume, recorded: the new leader's blank entry (`LClientRequest`, when `become_leader`
    /// appended one; else nothing) and its eager sends (§2.7).
    pub(crate) fn ghost_resume(&mut self, Ghost(pre): Ghost<Engine>)
        requires
            pre.inv_resume(),
            old(self).wf(),
            old(self).config == pre.config,
            old(self).candidate is None && old(self).pre_candidate is None,
            fresh_lead(pre.state, old(self).state, old(self).leader),
            out_frame(pre.output, old(self).output),
        ensures
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost e0 = *self;
        let ghost blank = self.state.log_ids != pre.state.log_ids;
        let ghost mid = Engine { leader: self.leader, ..pre };
        let ghost es = if blank {
            seq![LLogEntry { term: replay(self.state.glog()).current_term, value: crate::ports::openraft::coupling::leader::payload_value(<crate::ports::openraft::type_config::alias::PayloadOf as crate::ports::openraft::entry::RaftPayload>::blank_spec()), change: LConfChange::NoChange }]
        } else { Seq::<LLogEntry>::empty() };
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf);
            Engine::lemma_out_frame_refl(pre.output);
            RaftState::lemma_moved_same(pre.state, mid.state);   // [O10-13]
            Engine::lemma_resume_inv(pre, mid);
            assert(replay(self.state.glog()).role is Leader);
        }
        self.state.record_batch(Ghost(es), Ghost(None));
        let ghost st_b = self.state;   // [O10-13]
        proof { crate::ports::openraft::coupling::rank::lemma_rank_bounds(self.state.universe(), self.config.id); }
        self.state.ghost_send_all();   // [O4-3] the eager sends (coupling.md §2.7)
        proof {
            RaftState::lemma_moved_same(pre.state, e0.state); RaftState::lemma_moved_trans(pre.state, e0.state, st_b); RaftState::lemma_moved_trans(pre.state, st_b, self.state);   // [O10-13] the reply binding's transport
            Engine::lemma_wf_ghost_only(&e0, self);
            if blank {
                reveal(crate::ports::openraft::raft_state::RaftState::wf);
                mid.lemma_append_coupled(*self, es, None);
            } else {
                Engine::lemma_resume_inv(pre, *self);
                reveal(crate::ports::openraft::raft_state::RaftState::wf);
                crate::ports::openraft::coupling::read::lemma_noop_new(pre.state, self.leader.unwrap().noop_log_id);   // [O4-7] the blank entry was held
            }
        }
    }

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
        assert(q.log_ids_agree() && q.gate_log() && q.log_mono() && q.commit_in() && q.snap_in());   // the clauses against the durable log
        assert(q.gs.log_g@ == dlog);   // [O8-3] the durable prefix
        assert(q.mem_ok());
        q.lemma_conf_of_log();   // [O8-3d] the durable log's last configuration entry
        q.lemma_mem_ok_restart_committed(st.commit_view());   // [S9 §4f]
        assert(post.alpha() == replay(q.glog()));
        assert(q.acc_ok());
        Engine::lemma_out_frame_refl(post.output);
        Engine::lemma_wire_ok_frame(post, post);
        assert(post.inv_g0());
    }
}

} // verus!

// [S9 §4f, RaftOR] The known-committed configuration entry (openraft's committed membership) is
// inductive: ConfCommittedOk (docs/ghost-log/spec/openraft-spec.md S9 §4f). A server's
// `conf_committed` is a configuration entry of its log at or below the active one, committed by a
// term at or below the server's. It is set by a proposal (the parent, known committed by the
// guard), by a follower's placed configuration entry (the previous active entry: the leader's term
// log holds both, EagerCommitted), by a snapshot (the content's last configuration entry, within
// the new commit), by a restart (the second-to-last configuration entry of the durable log: the
// log held both), and by the commit index reaching the active entry; a cut keeps it.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::membership::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_induction::*;
use crate::protocol::RaftOR::refinement_proof::election_eager::{lemma_leader_event_facts, lemma_election_inv_eager_facts, lemma_server_conf_committed, lemma_ei_lot};
use crate::protocol::RaftOR::refinement_proof::eager_records::*;
use crate::protocol::RaftOR::refinement_proof::eager_induction::lemma_committed_in_prefix;
use crate::protocol::RaftOR::refinement_proof::invariants::lemma_lnext_term_monotone;
use vstd::prelude::*;

verus! {

    /// `committed_in` is monotone in the term bound.
    pub proof fn lemma_committed_in_term_up(ds: RaftDistributedState, t1: int, t2: int, log: Seq<LLogEntry>, j: int)
        requires committed_in(ds, t1, log, j), t1 <= t2,
        ensures committed_in(ds, t2, log, j),
    {
        if j > 0 {
            let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                ds.term_log.dom().contains(tc) && tc <= t1 && j <= ds.term_commit[tc];
            assert(ds.term_log.dom().contains(tc) && tc <= t2 && j <= ds.term_commit[tc]);
        }
    }

    /// A position within a server's commit index is committed at the server's term (ServerCommitPrefix).
    pub proof fn lemma_committed_within_commit(ds: RaftDistributedState, i: int, j: int)
        requires ServerCommitPrefix(ds), 0 <= i < ds.num_servers, 0 <= j <= ds.server_states[i].commit_index,
        ensures committed_in(ds, ds.server_states[i].current_term, ds.server_states[i].log, j),
    {
        let s = ds.server_states[i];
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        assert forall |k: int| #![trigger s.log[k]] 0 <= k < j implies s.log[k] == ds.commit_log[k] by {}
        if j > 0 {
            let t = choose |t: int| #![trigger ds.term_log.dom().contains(t)]
                ds.term_log.dom().contains(t) && t <= s.current_term && s.commit_index <= ds.term_commit[t];
            assert(ds.term_log.dom().contains(t) && t <= s.current_term && j <= ds.term_commit[t]);
        }
    }

    /// What a step does to the known-committed entry, by kind (the one case split over `kind_holds`).
    pub open spec fn cc_change_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        &&& s_.current_term >= s.current_term
        &&& match st.kind {
            StepKind::ProposeConfChange { .. } => {
                &&& s_.conf_committed == (if c.conf_eager { s.conf_index } else { s.conf_committed })
                &&& s_.log.len() == s.log.len() + 1 && prefix_eq(s_.log, s.log, s.log.len() as int)
                &&& s_.current_term == s.current_term
            },
            StepKind::ClientRequest { .. } => {
                &&& s_.conf_committed == s.conf_committed
                &&& s_.log.len() == s.log.len() + 1 && prefix_eq(s_.log, s.log, s.log.len() as int)
            },
            StepKind::FollowerAppend { .. } => {
                let m = kind_pkt(st.kind).unwrap().msg;
                let prev = m->AppendEntries_prev_index;
                let et = m->AppendEntries_entry_term;
                let ch = m->AppendEntries_entry_change;
                let he = m->AppendEntries_has_entry;
                &&& s_.log == ae_log_after(s, prev, et, m->AppendEntries_value, ch, he)
                &&& s_.current_term == m->AppendEntries_term
                &&& conf_committed_step_ok(c, s_, ae_conf_committed_after(c, s, prev, et, ch, he))
                &&& 0 <= prev <= s.log.len()
            },
            StepKind::FollowerHeartbeat { .. } => s_.log == s.log && conf_committed_step_ok(c, s_, s.conf_committed),
            StepKind::LearnCommit { .. } => s_.log == s.log && conf_committed_step_ok(c, s_, s.conf_committed),
            StepKind::AdvanceCommit { .. } => s_.log == s.log && conf_committed_step_ok(c, s_, s.conf_committed),
            StepKind::RejectAppend { .. } => {
                &&& s_.conf_committed == conf_committed_after_cut(c, s, s_.log.len() as int)
                &&& s_.log.len() <= s.log.len() && prefix_eq(s_.log, s.log, s_.log.len() as int)
            },
            StepKind::InstallSnapshot { pkt, term, index, snap_term, prefix } => {
                &&& ds.network.contains(pkt) && pkt.msg == LRaftMessage::Snapshot { term, index, snap_term, prefix }
                &&& ({
                    ||| (s_.log == s.log && s_.conf_committed == s.conf_committed)
                    ||| (s_.log == s.log && s_.commit_index == index && c.conf_eager && s_.conf_committed == last_conf_index(prefix))
                    ||| (s_.log == prefix && s_.commit_index == index && s_.conf_committed == (if c.conf_eager { last_conf_index(prefix) } else { s.conf_committed }))
                })
            },
            StepKind::Restart { new_commit, .. } => {
                &&& s_.log == s.log.take(s.durable_len)
                &&& 0 <= s.durable_len <= s.log.len()
                &&& 0 <= new_commit <= s.commit_index && new_commit <= s.durable_len
                &&& s_.current_term == s.current_term
                &&& s_.conf_committed == (if c.conf_eager { restart_conf_committed(s.log.take(s.durable_len), new_commit) } else { s.conf_committed })
            },
            _ => s_.log == s.log && s_.conf_committed == s.conf_committed,
        }
    }

    #[verifier::spinoff_prover]
    pub proof fn lemma_cc_change_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st),
        ensures cc_change_facts(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(kind_holds(st.kind, ds, st.server_id, s, s_, c, st.sent));
        assert(s_.current_term >= s.current_term);
        match st.kind {
            StepKind::ProposeConfChange { change } => {
                assert(LProposeConfChange(s, s_, c, change, st.sent));
                assert forall |k: int| #![trigger s_.log[k]] 0 <= k < s.log.len() implies s_.log[k] == s.log[k] by {}
            },
            StepKind::ClientRequest { value } => {
                assert(LClientRequest(s, s_, c, value, st.sent));
                assert forall |k: int| #![trigger s_.log[k]] 0 <= k < s.log.len() implies s_.log[k] == s.log[k] by {}
            },
            StepKind::FollowerAppend { pkt, term, leader, prev, prev_term, entry_term, value, entry_change, has_entry, leader_commit, read_ctx } => {
                assert(LFollowerAppendEntries(s, s_, c, term, leader, prev, prev_term, entry_term, value, entry_change, has_entry, leader_commit, st.sent));
            },
            StepKind::FollowerHeartbeat { pkt, term, leader_commit, read_ctx } => {
                assert(LFollowerHeartbeat(s, s_, c, term, leader_commit, read_ctx, st.sent));
            },
            StepKind::LearnCommit { pkt, term, commit, commit_term } => {
                assert(LLearnCommit(s, s_, c, term, commit, commit_term, st.sent));
            },
            StepKind::AdvanceCommit { nci } => {
                assert(LAdvanceCommitIndex(s, s_, c, nci, st.sent));
            },
            StepKind::RejectAppend { pkt, term, prev, prev_term, has_entry, read_ctx, reply_ctx } => {
                assert(LRejectAppendEntries(s, s_, c, term, prev, prev_term, has_entry, read_ctx, reply_ctx, st.sent));
                if s_.log != s.log {
                    lemma_reject_truncation_facts(ds, ds_, st);
                } else {
                    assert(conf_after_cut(c, s, s.log.len() as int) == (s.config, s.outgoing, s.conf_index));
                    assert(prefix_eq(s_.log, s.log, s_.log.len() as int));
                }
            },
            StepKind::InstallSnapshot { pkt, term, index, snap_term, prefix } => {
                assert(LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, st.sent));
            },
            StepKind::Restart { resume, new_commit, new_applied } => {
                assert(LRestart(s, s_, c, resume, new_commit, new_applied, st.sent));
            },
            _ => {},
        }
    }

    /// The per-server clause from its two halves (the active entry is the last configuration entry: eager
    /// `conf_srv_ok`).
    proof fn lemma_cc_srv_ok(ds: RaftDistributedState, s: LState, cfg0: Set<int>)
        requires
            conf_srv_ok(cfg0, true, s),
            s.conf_committed == 0 || (is_conf_entry(s.log, s.conf_committed) && committed_in(ds, s.current_term, s.log, s.conf_committed)),
        ensures conf_committed_srv_ok(ds, s),
    {
        if s.conf_committed != 0 {
            lemma_last_conf_index_facts(s.log);
            assert(s.conf_index == last_conf_index(s.log));
            if s.conf_committed > s.conf_index { assert(!is_conf_entry(s.log, s.conf_committed)); }
        }
    }

    /// The carry: the known-committed entry stays, the log keeps its prefix up to it, the term does not fall.
    proof fn lemma_cc_carry(ds: RaftDistributedState, ds_: RaftDistributedState, s: LState, s_: LState)
        requires
            records_grow(ds, ds_),
            conf_committed_srv_ok(ds, s),
            s_.conf_committed == s.conf_committed, s.conf_committed > 0,
            prefix_eq(s_.log, s.log, s.conf_committed),
            s_.current_term >= s.current_term,
        ensures is_conf_entry(s_.log, s_.conf_committed), committed_in(ds_, s_.current_term, s_.log, s_.conf_committed),
    {
        let j = s.conf_committed;
        assert(s_.log[j - 1] == s.log[j - 1]);
        lemma_committed_in_prefix(ds, s.current_term, s.log, s_.log, j);
        lemma_committed_in_term_up(ds, s.current_term, s_.current_term, s_.log, j);
        lemma_committed_in_grow(ds, ds_, s_.current_term, s_.log, j);
    }

    /// The raise: the commit index reached the active entry, which becomes the known-committed one.
    proof fn lemma_cc_raise(ds_: RaftDistributedState, i: int, cfg0: Set<int>)
        requires
            ServerCommitPrefix(ds_), 0 <= i < ds_.num_servers,
            conf_srv_ok(cfg0, true, ds_.server_states[i]),
            ds_.server_states[i].conf_committed == ds_.server_states[i].conf_index,
            ds_.server_states[i].conf_index > 0,
            ds_.server_states[i].conf_index <= ds_.server_states[i].commit_index,
        ensures ({
            let s_ = ds_.server_states[i];
            is_conf_entry(s_.log, s_.conf_committed) && committed_in(ds_, s_.current_term, s_.log, s_.conf_committed)
        }),
    {
        lemma_committed_within_commit(ds_, i, ds_.server_states[i].conf_index);
    }

    /// A follower's placed configuration entry: the active entry of the kept prefix is a configuration entry
    /// below the placed one, and the leader's term log holds both (EagerCommitted).
    #[verifier::spinoff_prover]
    proof fn lemma_cc_placed(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), cc_change_facts(ds, ds_, st), conf_eager_of(ds), st_c(ds, st).conf_eager,
            AppendEntriesFromTermLog(ds), LeadersOwnTermLogs(ds), EagerCommitted(ds_),
            conf_srv_ok(init_config_of(ds), true, st_s(ds, st)),
            st.kind is FollowerAppend,
            ({
                let s = st_s(ds, st);
                let m = kind_pkt(st.kind).unwrap().msg;
                let prev = m->AppendEntries_prev_index;
                let et = m->AppendEntries_entry_term;
                let ch = m->AppendEntries_entry_change;
                let he = m->AppendEntries_has_entry;
                &&& he && (prev == s.log.len() || (prev < s.log.len() && s.log[prev].term != et))
                &&& !(ch is NoChange)
                &&& ds_.server_states[st.server_id].conf_committed == conf_after_cut(st_c(ds, st), s, ae_kept(s, prev, et, he)).2
                &&& ds_.server_states[st.server_id].conf_committed > 0
            }),
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            is_conf_entry(s_.log, s_.conf_committed) && committed_in(ds_, s_.current_term, s_.log, s_.conf_committed)
        }),
    {
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        let c = st_c(ds, st);
        let cfg0 = init_config_of(ds);
        let m = kind_pkt(st.kind).unwrap().msg;
        let t = m->AppendEntries_term;
        let prev = m->AppendEntries_prev_index;
        let et = m->AppendEntries_entry_term;
        let ch = m->AppendEntries_entry_change;
        let he = m->AppendEntries_has_entry;
        let e = LLogEntry { term: et, value: m->AppendEntries_value, change: ch };
        let kept = ae_kept(s, prev, et, he);
        let j = s_.conf_committed;
        assert(kept == prev);
        // the placed entry and the kept prefix
        assert(s_.log == s.log.take(prev).push(e)) by {
            if prev == s.log.len() { assert(s.log.take(prev) =~= s.log); }
        }
        assert(s_.log.len() == prev + 1 && s_.log[prev] == e);
        assert forall |k: int| #![trigger s_.log[k]] 0 <= k < prev implies s_.log[k] == s.log[k] by {}
        assert(is_conf_entry(s_.log, prev + 1));
        // the active entry of the kept prefix: a configuration entry at or below `kept`
        assert(0 < j <= kept && is_conf_entry(s.log, j)) by {
            if s.conf_index <= kept || kept >= s.log.len() {
                assert(j == s.conf_index);
            } else {
                let pk = s.log.take(kept);
                assert(j == last_conf_index(pk));
                lemma_last_conf_index_facts(pk);
                assert(is_conf_entry(pk, j));
                assert(pk[j - 1] == s.log[j - 1]);
            }
        }
        assert(is_conf_entry(s_.log, j));
        // the leader's term log holds the kept prefix and the placed entry: `j` is committed
        lemma_accept_core(ds, ds_, st);
        assert(accept_post_core(ds, s, s_, c, m, st.sent, false));
        assert(prefix_eq(s_.log, ds_.term_log[t], prev + 1));
        let tl = ds_.term_log[t];
        assert(tl[j - 1] == s_.log[j - 1] && tl[prev] == s_.log[prev]);
        assert(is_conf_entry(tl, j) && is_conf_entry(tl, prev + 1));
        assert(conf_committed_by(ds_, t, tl)) by { reveal(EagerCommitted); }
        assert(committed_in(ds_, t, tl, j));
        assert(prefix_eq(s_.log, tl, j)) by {
            assert forall |k: int| #![trigger s_.log[k]] 0 <= k < j implies s_.log[k] == tl[k] by {}
        }
        lemma_committed_in_prefix(ds_, t, tl, s_.log, j);
        assert(s_.current_term == t);
    }

    /// A restart. The durable log's last configuration entry within the saved committed prefix is committed
    /// (ServerCommitPrefix). Otherwise the second-to-last one was held together with the last one, so it is committed
    /// (EagerCommitted for a leader's log, `lemma_server_conf_committed` otherwise).
    #[verifier::spinoff_prover]
    proof fn lemma_cc_restart(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), cc_change_facts(ds, ds_, st), records_grow(ds, ds_), election_inv(ds), conf_eager_of(ds),
            st_c(ds, st).conf_eager,
            st.kind is Restart,
            ServerCommitPrefix(ds),
            ds_.server_states[st.server_id].conf_committed > 0,
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            is_conf_entry(s_.log, s_.conf_committed) && committed_in(ds_, s_.current_term, s_.log, s_.conf_committed)
        }),
    {
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        let t = s.current_term;
        lemma_election_inv_eager_facts(ds);
        assert(ds.server_states[sid] == s);
        let d = s.durable_len;
        let dlog = s.log.take(d);
        assert(s_.log == dlog && s_.current_term == t);
        let k = last_conf_index(dlog);
        let j1 = s_.conf_committed;
        let nc = st.kind->Restart_new_commit;
        lemma_last_conf_index_facts(dlog);
        if k <= nc {
            // [S9 §4f, widened 2026-10-31] the last configuration entry is within the saved committed prefix
            assert(j1 == k && k > 0);
            assert(is_conf_entry(dlog, k));
            assert(dlog[k - 1] == s.log[k - 1]);
            assert(is_conf_entry(s.log, k));
            lemma_committed_within_commit(ds, sid, k);
        } else {
            assert(j1 == second_last_conf_index(dlog));
            assert(k > 0) by { if k == 0 { assert(second_last_conf_index(dlog) == 0); assert(j1 == 0); } }
            let pk = dlog.take(k - 1);
            assert(j1 == last_conf_index(pk));
            lemma_last_conf_index_facts(pk);
            assert(is_conf_entry(pk, j1));
            assert(pk[j1 - 1] == dlog[j1 - 1]);
            assert(is_conf_entry(dlog, j1) && is_conf_entry(dlog, k) && j1 < k);
            assert(dlog[j1 - 1] == s.log[j1 - 1] && dlog[k - 1] == s.log[k - 1]);
            assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, k));
            // the log held both: the earlier one is committed
            assert(conf_committed_by(ds, t, s.log)) by {
                if s.role is Leader {
                    lemma_leader_event_facts(ds, sid);
                    reveal(EagerCommitted);
                } else {
                    lemma_server_conf_committed(ds, sid);
                }
            }
        }
        assert(committed_in(ds, t, s.log, j1));
        assert(prefix_eq(dlog, s.log, j1)) by {
            assert forall |q: int| #![trigger dlog[q]] 0 <= q < j1 implies dlog[q] == s.log[q] by {}
        }
        lemma_committed_in_prefix(ds, t, s.log, dlog, j1);
        lemma_committed_in_grow(ds, ds_, t, dlog, j1);
    }

    /// A snapshot install that sets the known-committed entry: the content's last configuration entry, within
    /// the new commit index, is this log's (the content is the committed log's prefix).
    #[verifier::spinoff_prover]
    proof fn lemma_cc_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), cc_change_facts(ds, ds_, st), records_grow(ds, ds_), SnapshotPrefixOk(ds),
            ServerCommitPrefix(ds_), st_c(ds, st).conf_eager,
            st.kind is InstallSnapshot,
            ds_.server_states[st.server_id].conf_committed > 0,
            ds_.server_states[st.server_id].commit_index == st.kind->InstallSnapshot_index,
            ds_.server_states[st.server_id].conf_committed == last_conf_index(st.kind->InstallSnapshot_prefix),
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            is_conf_entry(s_.log, s_.conf_committed) && committed_in(ds_, s_.current_term, s_.log, s_.conf_committed)
        }),
    {
        let sid = st.server_id;
        let s_ = ds_.server_states[sid];
        let pkt = st.kind->InstallSnapshot_pkt;
        let index = st.kind->InstallSnapshot_index;
        let prefix = st.kind->InstallSnapshot_prefix;
        assert(ds.network.contains(pkt));
        assert(prefix == ds.commit_log.take(index) && 1 <= index <= ds.commit_log.len());
        let k = s_.conf_committed;
        lemma_last_conf_index_facts(prefix);
        assert(is_conf_entry(prefix, k));
        assert(prefix[k - 1] == ds.commit_log[k - 1]);
        assert(prefix_eq(s_.log, ds_.commit_log, index));
        assert(ds_.commit_log[k - 1] == ds.commit_log[k - 1]);
        assert(s_.log[k - 1] == prefix[k - 1]);
        assert(is_conf_entry(s_.log, k));
        lemma_committed_within_commit(ds_, sid, k);
    }

    /// The proposal: the parent, the active entry, is known committed (within the commit index, or the
    /// known-committed one).
    #[verifier::spinoff_prover]
    proof fn lemma_cc_step_propose(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), records_grow(ds, ds_), cc_change_facts(ds, ds_, st),
            conf_eager_of(ds), st_c(ds, st).conf_eager,
            ServerCommitPrefix(ds), ServerCommitPrefix(ds_),
            conf_committed_srv_ok(ds, st_s(ds, st)),
            conf_srv_ok(init_config_of(ds), true, st_s(ds, st)),
            conf_srv_ok(init_config_of(ds), true, ds_.server_states[st.server_id]),
            ds_.server_states[st.server_id].conf_committed > 0,
            st.kind is ProposeConfChange,
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            is_conf_entry(s_.log, s_.conf_committed) && committed_in(ds_, s_.current_term, s_.log, s_.conf_committed)
        }),
    {
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        let t = s.current_term;
        let cfg0 = init_config_of(ds);
        let cc = s.conf_committed;
        let cc_ = s_.conf_committed;
        assert(cc_ == s.conf_index && s.conf_index > 0);
        assert(is_conf_entry(s.log, cc_));
        if s.conf_index <= s.commit_index {
            lemma_committed_within_commit(ds, sid, cc_);
        } else {
            assert(cc == s.conf_index);
        }
        assert(committed_in(ds, t, s.log, cc_));
        assert(prefix_eq(s_.log, s.log, cc_));
        assert(s_.log[cc_ - 1] == s.log[cc_ - 1]);
        lemma_committed_in_prefix(ds, t, s.log, s_.log, cc_);
        lemma_committed_in_grow(ds, ds_, t, s_.log, cc_);
    }

    /// The follower's accept: the commit reached the active entry, a placed configuration entry, or the cut.
    #[verifier::spinoff_prover]
    proof fn lemma_cc_step_append(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), records_grow(ds, ds_), cc_change_facts(ds, ds_, st),
            conf_eager_of(ds), st_c(ds, st).conf_eager,
            ServerCommitPrefix(ds), ServerCommitPrefix(ds_),
            conf_committed_srv_ok(ds, st_s(ds, st)),
            conf_srv_ok(init_config_of(ds), true, st_s(ds, st)),
            conf_srv_ok(init_config_of(ds), true, ds_.server_states[st.server_id]),
            ds_.server_states[st.server_id].conf_committed > 0,
            AppendEntriesFromTermLog(ds), LeadersOwnTermLogs(ds), EagerCommitted(ds_),
            st.kind is FollowerAppend,
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            is_conf_entry(s_.log, s_.conf_committed) && committed_in(ds_, s_.current_term, s_.log, s_.conf_committed)
        }),
    {
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        let c = st_c(ds, st);
        let cfg0 = init_config_of(ds);
        let cc = s.conf_committed;
        let cc_ = s_.conf_committed;
        let m = kind_pkt(st.kind).unwrap().msg;
        let prev = m->AppendEntries_prev_index;
        let et = m->AppendEntries_entry_term;
        let ch = m->AppendEntries_entry_change;
        let he = m->AppendEntries_has_entry;
        let kept = ae_kept(s, prev, et, he);
        let base = ae_conf_committed_after(c, s, prev, et, ch, he);
        let placed = he && (prev == s.log.len() || (prev < s.log.len() && s.log[prev].term != et));
        if cc_ == s_.conf_index && s_.conf_index <= s_.commit_index {
            lemma_cc_raise(ds_, sid, cfg0);
        } else {
            assert(cc_ == base);
            if placed && !(ch is NoChange) {
                lemma_cc_placed(ds, ds_, st);
            } else {
                // the cut keeps the entry
                assert(cc_ == cc && cc <= kept);
                assert(prefix_eq(s_.log, s.log, cc)) by {
                    if placed { assert(kept == prev); assert(s_.log == s.log.take(prev).push(LLogEntry { term: et, value: m->AppendEntries_value, change: ch })); }
                    else { assert(s_.log == s.log); }
                    assert forall |k: int| #![trigger s_.log[k]] 0 <= k < cc implies s_.log[k] == s.log[k] by {}
                }
                lemma_cc_carry(ds, ds_, s, s_);
            }
        }
    }

    /// The other kinds: a cut keeps the entry, an install or a restart reads it off a committed prefix, the
    /// rest keep it or raise it to the active entry when the commit reaches it.
    #[verifier::spinoff_prover]
    proof fn lemma_cc_step_other(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), records_grow(ds, ds_), cc_change_facts(ds, ds_, st),
            conf_eager_of(ds), st_c(ds, st).conf_eager,
            ServerCommitPrefix(ds), ServerCommitPrefix(ds_),
            conf_committed_srv_ok(ds, st_s(ds, st)),
            conf_srv_ok(init_config_of(ds), true, st_s(ds, st)),
            conf_srv_ok(init_config_of(ds), true, ds_.server_states[st.server_id]),
            ds_.server_states[st.server_id].conf_committed > 0,
            SnapshotPrefixOk(ds), election_inv(ds),
            !(st.kind is ProposeConfChange), !(st.kind is FollowerAppend),
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            is_conf_entry(s_.log, s_.conf_committed) && committed_in(ds_, s_.current_term, s_.log, s_.conf_committed)
        }),
    {
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        let c = st_c(ds, st);
        let cfg0 = init_config_of(ds);
        let cc = s.conf_committed;
        let cc_ = s_.conf_committed;
        if st.kind is RejectAppend {
            let n_ = s_.log.len() as int;
            assert(cc_ == conf_committed_after_cut(c, s, n_));
            assert(cc_ == cc && cc <= n_);
            lemma_cc_carry(ds, ds_, s, s_);
        } else if st.kind is InstallSnapshot {
            if cc_ == cc && s_.log == s.log {
                lemma_cc_carry(ds, ds_, s, s_);
            } else {
                lemma_cc_install(ds, ds_, st);
            }
        } else if st.kind is Restart {
            lemma_cc_restart(ds, ds_, st);
        } else if cc_ == cc {
            assert(s_.log == s.log || (st.kind is ClientRequest && prefix_eq(s_.log, s.log, s.log.len() as int)));
            assert(prefix_eq(s_.log, s.log, cc));
            lemma_cc_carry(ds, ds_, s, s_);
        } else {
            assert(cc_ == s_.conf_index && s_.conf_index <= s_.commit_index);
            lemma_cc_raise(ds_, sid, cfg0);
        }
    }

    /// The known-committed entry after a step is never negative (it is an index of the log or 0).
    proof fn lemma_cc_nonneg(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            cc_change_facts(ds, ds_, st),
            conf_committed_srv_ok(ds, st_s(ds, st)),
            conf_srv_ok(init_config_of(ds), true, st_s(ds, st)),
            conf_srv_ok(init_config_of(ds), true, ds_.server_states[st.server_id]),
        ensures ds_.server_states[st.server_id].conf_committed >= 0,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        match st.kind {
            StepKind::FollowerAppend { .. } => {
                let m = kind_pkt(st.kind).unwrap().msg;
                let kept = ae_kept(s, m->AppendEntries_prev_index, m->AppendEntries_entry_term, m->AppendEntries_has_entry);
                lemma_last_conf_index_facts(s.log.take(kept));
            },
            StepKind::InstallSnapshot { prefix, .. } => {
                lemma_last_conf_index_facts(prefix);
            },
            StepKind::Restart { .. } => {
                let dlog = s.log.take(s.durable_len);
                lemma_last_conf_index_facts(dlog);
                let k = last_conf_index(dlog);
                if k > 0 { lemma_last_conf_index_facts(dlog.take(k - 1)); }
            },
            _ => {},
        }
    }

    /// The stepping server keeps the clause (dispatch on the kind; the facts are extracted by the caller).
    proof fn lemma_conf_committed_ok_step(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), records_grow(ds, ds_), cc_change_facts(ds, ds_, st),
            conf_eager_of(ds), st_c(ds, st).conf_eager, election_inv(ds),
            ServerCommitPrefix(ds), ServerCommitPrefix(ds_),
            AppendEntriesFromTermLog(ds), LeadersOwnTermLogs(ds), SnapshotPrefixOk(ds), EagerCommitted(ds_),
            conf_committed_srv_ok(ds, st_s(ds, st)),
            conf_srv_ok(init_config_of(ds), true, st_s(ds, st)),
            conf_srv_ok(init_config_of(ds), true, ds_.server_states[st.server_id]),
        ensures conf_committed_srv_ok(ds_, ds_.server_states[st.server_id]),
    {
        let s_ = ds_.server_states[st.server_id];
        let cfg0 = init_config_of(ds);
        lemma_cc_nonneg(ds, ds_, st);
        if s_.conf_committed == 0 {
        } else if st.kind is ProposeConfChange {
            lemma_cc_step_propose(ds, ds_, st);
        } else if st.kind is FollowerAppend {
            lemma_cc_step_append(ds, ds_, st);
        } else {
            lemma_cc_step_other(ds, ds_, st);
        }
        lemma_cc_srv_ok(ds_, s_, cfg0);
    }

    /// [S9 §4f] ConfCommittedOk is inductive.
    pub proof fn lemma_conf_committed_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), records_grow(ds, ds_),
            election_inv(ds), conf_eager_of(ds), LogInvariants(ds),
            ServerCommitPrefix(ds_), ConfIndexOk(ds_), EagerCommitted(ds_),
        ensures ConfCommittedOk(ds_),
    {
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        let c = st_c(ds, st);
        let cfg0 = init_config_of(ds);
        lemma_election_inv_eager_facts(ds);
        lemma_ei_lot(ds);
        lemma_cc_change_facts(ds, ds_, st);
        assert(ConfCommittedOk(ds));
        assert(conf_committed_srv_ok(ds, s));
        assert(init_config_of(ds_) == cfg0 && conf_eager_of(ds_));
        assert(conf_srv_ok(cfg0, true, s) && conf_srv_ok(cfg0, true, s_));
        assert(c.conf_eager);
        assert(AppendEntriesFromTermLog(ds) && SnapshotPrefixOk(ds) && ServerCommitPrefix(ds));
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies
            conf_committed_srv_ok(ds_, ds_.server_states[i]) by {
            if i != sid {
                let si = ds.server_states[i];
                assert(ds_.server_states[i] == si);
                assert(conf_committed_srv_ok(ds, si));
                if si.conf_committed > 0 { lemma_committed_in_grow(ds, ds_, si.current_term, si.log, si.conf_committed); }
            } else {
                lemma_conf_committed_ok_step(ds, ds_, st);
            }
        }
    }

} // verus!

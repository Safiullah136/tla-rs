// [S9, RaftOR] Read safety in the eager discipline: a read blocked by a later term `b` never
// collects a quorum of acknowledgers (docs/ghost-log/spec/openraft-spec.md S9 §4b). The blocker
// committed past its election log, so its configuration `Y` is a chain point within the read's
// snapshot. The leader's configuration `X` is the last configuration entry of its log. Either
// they are adjacent (the acknowledgers meet `b`'s voters), or a committed configuration entry
// between them was certified at a term above the leader's (its certificate's quorum, or the
// barrier before it, meets the acknowledgers), or the leader's log holds it after all.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer_eager::*;
use crate::protocol::RaftOR::refinement_proof::election_eager::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::{election_inv, lemma_election_inv_log_facts};
use crate::protocol::RaftOR::refinement_proof::read_invariants::*;
use vstd::prelude::*;

verus! {

    /// The blocked read: leader `i` at `t`, blocker `b > t` committed past the snapshot,
    /// acknowledgers a quorum of the leader's configuration, each one `ack_ok`.
    pub open spec fn read_pre_e(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>) -> bool {
        let s = ds.server_states[i];
        &&& election_inv(ds)
        &&& conf_eager_of(ds)
        &&& ConfCertsOk(ds)
        &&& 0 <= i < ds.num_servers
        &&& s.role is Leader
        &&& ds.term_log.dom().contains(b) && b > s.current_term
        &&& ds.term_conf_index[b] <= snap <= ds.commit_log.len()
        &&& 0 < snap <= ds.term_commit[b]
        &&& (forall |w: int| #[trigger] acks.contains(w) ==> ack_ok(ds, s.current_term, snap, b, w))
        &&& quorum_ok(acks, s.config, s.outgoing)
    }

    /// The blocker's election log is committed.
    proof fn lemma_blocker_elog(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>)
        requires read_pre_e(ds, i, snap, b, acks),
        ensures ({
            let el = elog_of(ds, b);
            &&& el.len() <= ds.commit_log.len()
            &&& prefix_eq(el, ds.commit_log, el.len() as int)
            &&& ds.term_conf_index[b] <= el.len()
        }),
    {
        lemma_transfer_inv_e_of(ds);
        lemma_election_e(ds, b);
        lemma_election_inv_misc(ds);
        let el = elog_of(ds, b);
        let tl = ds.term_log[b];
        let n = ds.term_commit[b];
        assert(tl[n - 1].term == b);
        assert(el.len() < n) by {
            if el.len() >= n {
                assert(tl[n - 1] == el[n - 1]);
                assert(el[n - 1].term <= el[el.len() - 1].term);
            }
        }
        assert(prefix_eq(ds.commit_log, tl, n));
        assert forall |k: int| #![trigger el[k]] 0 <= k < el.len() implies el[k] == ds.commit_log[k] by {
            assert(tl[k] == el[k]);
        }
    }

    /// Acknowledgers that meet the blocker's voters: impossible.
    proof fn lemma_acks_meet_voters(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, c: Set<int>, o: Set<int>)
        requires
            read_pre_e(ds, i, snap, b, acks),
            quorum_ok(acks, c, o),
            quorums_meet(c, o, ds.term_config[b], ds.term_outgoing[b]) || quorums_meet(ds.term_config[b], ds.term_outgoing[b], c, o),
        ensures false,
    {
        lemma_transfer_inv_e_of(ds);
        lemma_meet_voters(ds, b, acks, c, o);
        let w = choose |w: int| #![auto] acks.contains(w) && ds.term_voters[b].contains(w);
        assert(ack_ok(ds, ds.server_states[i].current_term, snap, b, w));
    }

    /// The certificate of a committed configuration entry within the snapshot.
    proof fn lemma_global_cert(ds: RaftDistributedState, j: int)
        requires election_inv(ds), conf_eager_of(ds), ConfCertsOk(ds), is_conf_entry(ds.commit_log, j),
        ensures ({
            let cert = ds.conf_certs[j];
            &&& cert_ok_e(ds, cert.term, j, cert)
            &&& ds.conf_certs.dom().contains(j)
        }),
    {
        assert(ds.conf_certs.dom().contains(j));
        assert(conf_cert_rec(ds, j));
        let cert = ds.conf_certs[j];
        assert(cert_ok(ds, cert.term, j, cert));
        reveal(cert_ok);
    }

    /// A configuration entry committed by a term at or below the leader's is in its log.
    proof fn lemma_leader_has_committed(ds: RaftDistributedState, i: int, j: int, tc: int)
        requires
            election_inv(ds), conf_eager_of(ds),
            0 <= i < ds.num_servers, ds.server_states[i].role is Leader,
            0 < j <= ds.commit_log.len(),
            ds.term_log.dom().contains(tc), tc <= ds.server_states[i].current_term, j <= ds.term_commit[tc],
        ensures prefix_eq(ds.server_states[i].log, ds.commit_log, j),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        lemma_ei_lot(ds);
        assert(ds.term_log.dom().contains(t));
        assert(prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int));
        lemma_term_log_has_committed(ds, t, j, tc);
        assert forall |k: int| #![trigger s.log[k]] 0 <= k < j implies s.log[k] == ds.commit_log[k] by {
            assert(s.log[k] == ds.term_log[t][k]);
        }
    }

    /// A term's log holds what a term at or below it committed.
    proof fn lemma_term_log_has_committed(ds: RaftDistributedState, t: int, j: int, tc: int)
        requires
            election_inv(ds), conf_eager_of(ds),
            ds.term_log.dom().contains(t),
            0 < j <= ds.commit_log.len(),
            ds.term_log.dom().contains(tc), tc <= t, j <= ds.term_commit[tc],
        ensures prefix_eq(ds.term_log[t], ds.commit_log, j),
    {
        lemma_ei_lot(ds);
        assert(prefix_eq(ds.commit_log, ds.term_log[tc], ds.term_commit[tc]));
        if tc < t {
            lemma_transfer_inv_e_of(ds);
            lemma_record_event(ds, tc);
            lemma_election_e(ds, t);
            lemma_transfer_e(ds, tc, ds.term_commit[tc], ds.term_commit_quorum[tc], ds.term_commit_log[tc], t);
            assert forall |k: int| #![trigger ds.term_log[t][k]] 0 <= k < j implies ds.term_log[t][k] == ds.commit_log[k] by {
                assert(ds.term_log[t][k] == ds.term_log[tc][k]);
            }
        }
    }

    /// The certificate of a committed configuration entry: at a term above the leader's, its
    /// quorum misses the acknowledgers; otherwise the entry is in the leader's log.
    proof fn lemma_cert_or_held(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            read_pre_e(ds, i, snap, b, acks),
            is_conf_entry(ds.commit_log, j), j <= snap,
        ensures
            ds.conf_certs[j].term > ds.server_states[i].current_term ==>
                !(exists |w: int| #![auto] acks.contains(w) && ds.conf_certs[j].quorum.contains(w)),
            ds.conf_certs[j].term <= ds.server_states[i].current_term ==> prefix_eq(ds.server_states[i].log, ds.commit_log, j),
            ds.conf_certs[j].config == chain(ds, j), ds.conf_certs[j].outgoing == chain_out(ds, j),
            is_quorum_of(ds.conf_certs[j].quorum, chain(ds, j), chain_out(ds, j)),
    {
        let t = ds.server_states[i].current_term;
        let cert = ds.conf_certs[j];
        lemma_global_cert(ds, j);
        if cert.term > t {
            if exists |w: int| #![auto] acks.contains(w) && cert.quorum.contains(w) {
                let w = choose |w: int| #![auto] acks.contains(w) && cert.quorum.contains(w);
                assert(ack_ok(ds, t, snap, b, w));
            }
        } else {
            lemma_leader_has_committed(ds, i, j, cert.term);
        }
    }

    /// The barrier of a committed configuration entry within the snapshot that does not refine
    /// its parent, at a term above the leader's: its quorum misses the acknowledgers.
    proof fn lemma_barrier_missed(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            read_pre_e(ds, i, snap, b, acks),
            is_conf_entry(ds.commit_log, j), j <= snap,
            ds.commit_log[j - 1].term > ds.server_states[i].current_term,
            !entry_refines(ds, ds.commit_log, j),
        ensures
            !(exists |w: int| #![auto] acks.contains(w) && ds.term_barrier[ds.commit_log[j - 1].term].quorum.contains(w)),
    {
        let t = ds.server_states[i].current_term;
        let tau = ds.commit_log[j - 1].term;
        if exists |w: int| #![auto] acks.contains(w) && ds.term_barrier[tau].quorum.contains(w) {
            let w = choose |w: int| #![auto] acks.contains(w) && ds.term_barrier[tau].quorum.contains(w);
            assert(ack_ok(ds, t, snap, b, w));
        }
    }

    /// [S9] No quorum of a blocked read's acknowledgers exists, eager.
    pub proof fn lemma_blocked_read_no_quorum_e(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>)
        requires read_pre_e(ds, i, snap, b, acks),
        ensures false,
    {
        let s = ds.server_states[i];
        let lt = s.log;
        let ky = ds.term_conf_index[b];
        let el = elog_of(ds, b);
        lemma_transfer_inv_e_of(ds);
        lemma_election_e(ds, b);
        lemma_blocker_elog(ds, i, snap, b, acks);
        if ky <= lt.len() && prefix_eq(el, lt, ky) {
            lemma_read_y_in_lt(ds, i, snap, b, acks);
        } else {
            lemma_read_y_apart(ds, i, snap, b, acks);
        }
    }

    /// The blocker's entry is in the leader's log.
    proof fn lemma_read_y_in_lt(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>)
        requires
            read_pre_e(ds, i, snap, b, acks),
            ds.term_conf_index[b] <= ds.server_states[i].log.len(),
            prefix_eq(elog_of(ds, b), ds.server_states[i].log, ds.term_conf_index[b]),
        ensures false,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let lt = s.log;
        let ky = ds.term_conf_index[b];
        let el = elog_of(ds, b);
        let cfg0 = init_config_of(ds);
        let n_s = ds.num_servers;
        lemma_transfer_inv_e_of(ds);
        lemma_election_e(ds, b);
        lemma_leader_event_facts(ds, i);
        let kx = last_conf_index(lt);
        lemma_last_conf_index_facts(lt);
        lemma_last_conf_index_facts(el);
        lemma_agree_conf(cfg0, el, lt, ky);
        if ky > 0 { assert(is_conf_entry(lt, ky)); }
        lemma_last_config_whole(cfg0, lt);
        lemma_fold_config_flat(cfg0, lt, kx, lt.len() as int);
        assert(s.config == fold_config(cfg0, lt, kx) && s.outgoing == fold_outgoing(cfg0, lt, kx));
        lemma_fold_finite(cfg0, lt, ky, n_s);
        if kx == ky {
            lemma_same_meets(fold_config(cfg0, lt, ky), fold_outgoing(cfg0, lt, ky));
            lemma_acks_meet_voters(ds, i, snap, b, acks, s.config, s.outgoing);
        }
        lemma_first_conf_entry_after(lt, ky, kx);
        let c = first_conf_entry_after(lt, ky, kx);
        lemma_first_child(lt, ky, c);
        if c == kx {
            lemma_parent_meets(cfg0, lt, kx, n_s);
            lemma_acks_meet_voters(ds, i, snap, b, acks, s.config, s.outgoing);
        }
        // a committed child of the blocker's entry, in the leader's log: in the blocker's too
        assert(committed_in(ds, t, lt, c));
        assert(lt[c - 1] == ds.commit_log[c - 1]);
        assert(lt[c - 1].term <= t);
        lemma_elog_has_committed(ds, b, c);
        assert(el[c - 1] == ds.commit_log[c - 1]);
        assert(is_conf_entry(el, c));
    }

    /// The blocker's entry is not in the leader's log.
    #[verifier::spinoff_prover] // [F9] tipped past the default rlimit when `LReadReq` gained its tag
    proof fn lemma_read_y_apart(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>)
        requires
            read_pre_e(ds, i, snap, b, acks),
            !(ds.term_conf_index[b] <= ds.server_states[i].log.len()
                && prefix_eq(elog_of(ds, b), ds.server_states[i].log, ds.term_conf_index[b])),
        ensures false,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let lt = s.log;
        let ky = ds.term_conf_index[b];
        let el = elog_of(ds, b);
        let cfg0 = init_config_of(ds);
        lemma_transfer_inv_e_of(ds);
        lemma_election_e(ds, b);
        lemma_blocker_elog(ds, i, snap, b, acks);
        lemma_leader_event_facts(ds, i);
        let kx = last_conf_index(lt);
        lemma_last_conf_index_facts(lt);
        let px = if kx > 0 { conf_parent(lt, kx) } else { 0 };
        if kx > 0 {
            lemma_conf_parent_facts(lt, kx);
            if px > 0 { assert(committed_in(ds, t, lt, px)); }
        }
        // the parent lies below the blocker's entry, both on the chain
        assert(prefix_eq(lt, ds.commit_log, px));
        assert(px < ky) by {
            if px >= ky {
                assert forall |k: int| #![trigger el[k]] 0 <= k < ky implies el[k] == lt[k] by {
                    assert(el[k] == ds.commit_log[k]);
                    assert(lt[k] == ds.commit_log[k]);
                }
            }
        }
        assert(el[ky - 1] == ds.commit_log[ky - 1]);
        assert(is_conf_entry(ds.commit_log, ky));
        lemma_first_conf_entry_after(ds.commit_log, px, ky);
        let j = first_conf_entry_after(ds.commit_log, px, ky);
        if px > 0 { assert(is_conf_entry(ds.commit_log, px)) by { assert(lt[px - 1] == ds.commit_log[px - 1]); } }
        lemma_first_child(ds.commit_log, px, j);
        if j <= lt.len() && prefix_eq(lt, ds.commit_log, j) {
            lemma_read_x_on_chain(ds, i, snap, b, acks, j);
        } else {
            lemma_read_x_sibling(ds, i, snap, b, acks, j);
        }
    }

    /// The leader's log holds the first committed configuration entry `j` past its parent: `j`
    /// is its entry, which lies below the blocker's; the next committed entry past it is
    /// certified at a term above the leader's, against the acknowledgers, or is in its log.
    #[verifier::rlimit(30)]   // [2026-10-28] at the default limit's edge on Verus 0.2026.10.18 (the pinned 10.12 passed)
    proof fn lemma_read_x_on_chain(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            read_pre_e(ds, i, snap, b, acks),
            !(ds.term_conf_index[b] <= ds.server_states[i].log.len()
                && prefix_eq(elog_of(ds, b), ds.server_states[i].log, ds.term_conf_index[b])),
            is_conf_entry(ds.commit_log, j), j <= ds.term_conf_index[b],
            j <= ds.server_states[i].log.len(), prefix_eq(ds.server_states[i].log, ds.commit_log, j),
            ({
                let lt = ds.server_states[i].log;
                let kx = last_conf_index(lt);
                let px = if kx > 0 { conf_parent(lt, kx) } else { 0 };
                &&& px < j
                &&& conf_parent(ds.commit_log, j) == px
            }),
        ensures false,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let lt = s.log;
        let ky = ds.term_conf_index[b];
        let el = elog_of(ds, b);
        let cfg0 = init_config_of(ds);
        let n_s = ds.num_servers;
        lemma_transfer_inv_e_of(ds);
        lemma_election_e(ds, b);
        lemma_blocker_elog(ds, i, snap, b, acks);
        lemma_leader_event_facts(ds, i);
        let kx = last_conf_index(lt);
        lemma_last_conf_index_facts(lt);
        assert(lt[j - 1] == ds.commit_log[j - 1]);
        assert(is_conf_entry(lt, j));
        // j is the leader's entry
        assert(kx == j) by {
            if kx > j {
                lemma_conf_parent_facts(lt, kx);
            }
        }
        // j lies below the blocker's entry (else the blocker's entry is in the leader's log)
        assert(j < ky) by {
            if j == ky {
                assert forall |k: int| #![trigger el[k]] 0 <= k < ky implies el[k] == lt[k] by {
                    assert(el[k] == ds.commit_log[k]);
                }
            }
        }
        assert(el[ky - 1] == ds.commit_log[ky - 1]);
        assert(is_conf_entry(ds.commit_log, ky));
        lemma_first_conf_entry_after(ds.commit_log, j, ky);
        let j2 = first_conf_entry_after(ds.commit_log, j, ky);
        lemma_first_child(ds.commit_log, j, j2);
        lemma_cert_or_held(ds, i, snap, b, acks, j2);
        let cert = ds.conf_certs[j2];
        if cert.term > t {
            // its quorum (a child of the leader's configuration) meets the acknowledgers
            lemma_election_inv_misc(ds);
            lemma_election_inv_eager_facts(ds);
            lemma_from_leaders_ok(ds, ds.commit_log);
            lemma_parent_meets(cfg0, ds.commit_log, j2, n_s);
            assert(prefix_eq(lt, ds.commit_log, j));
            lemma_agree_conf(cfg0, lt, ds.commit_log, j);
            lemma_last_config_whole(cfg0, lt);
            lemma_fold_config_flat(cfg0, lt, kx, lt.len() as int);
            assert(s.config == fold_config(cfg0, ds.commit_log, j) && s.outgoing == fold_outgoing(cfg0, ds.commit_log, j));
            assert(quorum_ok(cert.quorum, chain(ds, j2), chain_out(ds, j2)));
            lemma_meet_q(chain(ds, j2), chain_out(ds, j2), s.config, s.outgoing, cert.quorum, acks);
        } else {
            assert(lt[j2 - 1] == ds.commit_log[j2 - 1]);
            assert(is_conf_entry(lt, j2));
        }
    }

    /// The leader's entry is a sibling of the first committed configuration entry `j` past its
    /// parent.
    proof fn lemma_read_x_sibling(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            read_pre_e(ds, i, snap, b, acks),
            is_conf_entry(ds.commit_log, j), j <= ds.term_conf_index[b],
            !(j <= ds.server_states[i].log.len() && prefix_eq(ds.server_states[i].log, ds.commit_log, j)),
            ({
                let lt = ds.server_states[i].log;
                let kx = last_conf_index(lt);
                let px = if kx > 0 { conf_parent(lt, kx) } else { 0 };
                &&& px < j
                &&& conf_parent(ds.commit_log, j) == px
                &&& prefix_eq(lt, ds.commit_log, px)
            }),
        ensures false,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let lt = s.log;
        let ky = ds.term_conf_index[b];
        lemma_transfer_inv_e_of(ds);
        lemma_cert_or_held(ds, i, snap, b, acks, j);
        let cert = ds.conf_certs[j];
        let kx = last_conf_index(lt);
        lemma_last_conf_index_facts(lt);
        if cert.term <= t {
            return;
        }
        // the leader's entry is a configuration entry (the initial configuration's quorums meet
        // its child's)
        if kx == 0 {
            lemma_read_x_init(ds, i, snap, b, acks, j);
        } else {
            let tx = lt[kx - 1].term;
            let tj = ds.commit_log[j - 1].term;
            if tx == tj {
                lemma_read_sib_same(ds, i, snap, b, acks, j);
            } else if tx < tj {
                lemma_read_sib_newer_committed(ds, i, snap, b, acks, j);
            } else {
                lemma_read_sib_newer_leader(ds, i, snap, b, acks, j);
            }
        }
    }

    /// The leader's configuration is the initial one: the certificate of the first committed
    /// configuration entry (a child of it) meets the acknowledgers.
    proof fn lemma_read_x_init(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            read_pre_e(ds, i, snap, b, acks),
            is_conf_entry(ds.commit_log, j), j <= ds.term_conf_index[b],
            last_conf_index(ds.server_states[i].log) == 0,
            conf_parent(ds.commit_log, j) == 0,
            ds.conf_certs[j].term > ds.server_states[i].current_term,
        ensures false,
    {
        let s = ds.server_states[i];
        let lt = s.log;
        let cfg0 = init_config_of(ds);
        lemma_transfer_inv_e_of(ds);
        lemma_leader_event_facts(ds, i);
        lemma_cert_or_held(ds, i, snap, b, acks, j);
        lemma_election_inv_eager_facts(ds);
        let cert = ds.conf_certs[j];
        lemma_election_inv_misc(ds);
        lemma_last_conf_index_facts(lt);
        lemma_last_config_whole(cfg0, lt);
        lemma_fold_config_flat(cfg0, lt, 0, lt.len() as int);
        assert(s.config == cfg0 && s.outgoing == Set::<int>::empty());
        assert(fold_config(cfg0, ds.commit_log, 0) == cfg0);
        lemma_from_leaders_ok(ds, ds.commit_log);
        lemma_parent_meets(cfg0, ds.commit_log, j, ds.num_servers);
        lemma_meet_q(chain(ds, j), chain_out(ds, j), s.config, s.outgoing, cert.quorum, acks);
    }

    /// Siblings of one term: two children of one parent in one term log, impossible.
    proof fn lemma_read_sib_same(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            read_pre_e(ds, i, snap, b, acks),
            is_conf_entry(ds.commit_log, j), j <= ds.term_conf_index[b],
            !(j <= ds.server_states[i].log.len() && prefix_eq(ds.server_states[i].log, ds.commit_log, j)),
            ({
                let lt = ds.server_states[i].log;
                let kx = last_conf_index(lt);
                &&& kx > 0
                &&& conf_parent(lt, kx) < j
                &&& conf_parent(ds.commit_log, j) == conf_parent(lt, kx)
                &&& prefix_eq(lt, ds.commit_log, conf_parent(lt, kx))
                &&& lt[kx - 1].term == ds.commit_log[j - 1].term
            }),
        ensures false,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let lt = s.log;
        let kx = last_conf_index(lt);
        let px = conf_parent(lt, kx);
        let tau = lt[kx - 1].term;
        lemma_transfer_inv_e_of(ds);
        lemma_leader_event_facts(ds, i);
        lemma_election_inv_misc(ds);
        lemma_last_conf_index_facts(lt);
        lemma_conf_parent_facts(lt, kx);
        lemma_conf_parent_facts(ds.commit_log, j);
        // the committed entry is in tau's log; so is the leader's
        assert(log_from_leaders(ds, ds.commit_log));
        let tl = ds.term_log[tau];
        assert(ds.term_log.dom().contains(tau) && prefix_eq(ds.commit_log, tl, j));
        let ml = if tau == t { tl.len() as int } else { kx };
        assert(prefix_eq(lt, tl, ml)) by {
            if tau < t { assert(prefix_eq(lt, ds.term_log[tau], kx)); }
        }
        if tau == t {
            // a committed entry of the leader's term is in its published log
            assert(j <= tl.len());
            assert forall |k: int| #![trigger lt[k]] 0 <= k < j implies lt[k] == ds.commit_log[k] by {
                assert(lt[k] == tl[k]);
            }
            assert(false);
        }
        if kx == j {
            assert forall |k: int| #![trigger lt[k]] 0 <= k < j implies lt[k] == ds.commit_log[k] by {
                assert(lt[k] == tl[k]);
            }
        } else if kx < j {
            assert(ds.commit_log[kx - 1] == tl[kx - 1]);
            assert(lt[kx - 1] == tl[kx - 1]);
            assert(is_conf_entry(ds.commit_log, kx));
        } else {
            assert(ds.commit_log[j - 1] == tl[j - 1]);
            assert(lt[j - 1] == tl[j - 1]);
            assert(is_conf_entry(lt, j));
        }
    }

    /// The sibling cases' common facts: the leader's entry `kx` (parent `px`) and the committed
    /// sibling `j` (same parent), certified above the leader's term.
    pub open spec fn sib_pre(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int) -> bool {
        let lt = ds.server_states[i].log;
        let kx = last_conf_index(lt);
        &&& read_pre_e(ds, i, snap, b, acks)
        &&& is_conf_entry(ds.commit_log, j) && j <= ds.term_conf_index[b]
        &&& !(j <= lt.len() && prefix_eq(lt, ds.commit_log, j))
        &&& ds.conf_certs[j].term > ds.server_states[i].current_term
        &&& kx > 0
        &&& conf_parent(lt, kx) < j
        &&& conf_parent(ds.commit_log, j) == conf_parent(lt, kx)
        &&& prefix_eq(lt, ds.commit_log, conf_parent(lt, kx))
    }

    /// The configurations in a sibling case.
    proof fn lemma_sib_configs(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires sib_pre(ds, i, snap, b, acks, j),
        ensures ({
            let s = ds.server_states[i];
            let lt = s.log;
            let cl = ds.commit_log;
            let kx = last_conf_index(lt);
            let px = conf_parent(lt, kx);
            let cfg0 = init_config_of(ds);
            let pa = fold_config(cfg0, cl, px);
            let po = fold_outgoing(cfg0, cl, px);
            &&& is_conf_entry(lt, kx)
            &&& quorum_ok(acks, fold_config(cfg0, lt, kx), fold_outgoing(cfg0, lt, kx))
            &&& quorums_meet(fold_config(cfg0, lt, kx), fold_outgoing(cfg0, lt, kx), pa, po)
            &&& quorums_meet(chain(ds, j), chain_out(ds, j), pa, po)
            &&& is_quorum_of(ds.conf_certs[j].quorum, chain(ds, j), chain_out(ds, j))
            &&& entry_ok(ds, cl, j) && entry_ok(ds, lt, kx)
            &&& (entry_refines(ds, cl, j) ==> quorum_refines(chain(ds, j), chain_out(ds, j), pa, po))
            &&& (entry_refines(ds, lt, kx) ==> quorum_refines(fold_config(cfg0, lt, kx), fold_outgoing(cfg0, lt, kx), pa, po))
        }),
    {
        lemma_sib_configs_leader(ds, i, snap, b, acks, j);
        lemma_sib_configs_committed(ds, i, snap, b, acks, j);
    }

    /// The leader's side of a sibling case.
    proof fn lemma_sib_configs_leader(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires sib_pre(ds, i, snap, b, acks, j),
        ensures ({
            let s = ds.server_states[i];
            let lt = s.log;
            let cl = ds.commit_log;
            let kx = last_conf_index(lt);
            let px = conf_parent(lt, kx);
            let cfg0 = init_config_of(ds);
            let pa = fold_config(cfg0, cl, px);
            let po = fold_outgoing(cfg0, cl, px);
            &&& is_conf_entry(lt, kx)
            &&& quorum_ok(acks, fold_config(cfg0, lt, kx), fold_outgoing(cfg0, lt, kx))
            &&& quorums_meet(fold_config(cfg0, lt, kx), fold_outgoing(cfg0, lt, kx), pa, po)
            &&& entry_ok(ds, lt, kx)
            &&& (entry_refines(ds, lt, kx) ==> quorum_refines(fold_config(cfg0, lt, kx), fold_outgoing(cfg0, lt, kx), pa, po))
        }),
    {
        let s = ds.server_states[i];
        let lt = s.log;
        let cl = ds.commit_log;
        let kx = last_conf_index(lt);
        let px = conf_parent(lt, kx);
        let cfg0 = init_config_of(ds);
        lemma_leader_event_facts(ds, i);
        lemma_last_conf_index_facts(lt);
        lemma_conf_parent_facts(lt, kx);
        lemma_agree_conf(cfg0, lt, cl, px);
        lemma_last_config_whole(cfg0, lt);
        lemma_fold_config_flat(cfg0, lt, kx, lt.len() as int);
        lemma_election_inv_eager_facts(ds);
        assert(chain(ds, 0) == cfg0);
        lemma_parent_meets(cfg0, lt, kx, ds.num_servers);
    }

    /// The committed sibling's side.
    proof fn lemma_sib_configs_committed(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires sib_pre(ds, i, snap, b, acks, j),
        ensures ({
            let s = ds.server_states[i];
            let lt = s.log;
            let cl = ds.commit_log;
            let kx = last_conf_index(lt);
            let px = conf_parent(lt, kx);
            let cfg0 = init_config_of(ds);
            let pa = fold_config(cfg0, cl, px);
            let po = fold_outgoing(cfg0, cl, px);
            &&& quorums_meet(chain(ds, j), chain_out(ds, j), pa, po)
            &&& is_quorum_of(ds.conf_certs[j].quorum, chain(ds, j), chain_out(ds, j))
            &&& entry_ok(ds, cl, j)
            &&& (entry_refines(ds, cl, j) ==> quorum_refines(chain(ds, j), chain_out(ds, j), pa, po))
        }),
    {
        let cl = ds.commit_log;
        let cfg0 = init_config_of(ds);
        lemma_cert_or_held(ds, i, snap, b, acks, j);
        lemma_ei_lot(ds);
        lemma_election_inv_eager_facts(ds);
        assert(chain(ds, 0) == cfg0);
        lemma_from_leaders_ok(ds, cl);
        lemma_parent_meets(cfg0, cl, j, ds.num_servers);
    }

    /// The committed sibling is the newer one.
    proof fn lemma_read_sib_newer_committed(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            sib_pre(ds, i, snap, b, acks, j),
            ds.server_states[i].log[last_conf_index(ds.server_states[i].log) - 1].term < ds.commit_log[j - 1].term,
        ensures false,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let lt = s.log;
        let cl = ds.commit_log;
        let kx = last_conf_index(lt);
        let px = conf_parent(lt, kx);
        let tj = cl[j - 1].term;
        let cfg0 = init_config_of(ds);
        let pa = fold_config(cfg0, cl, px);
        let po = fold_outgoing(cfg0, cl, px);
        lemma_sib_configs(ds, i, snap, b, acks, j);
        let cert = ds.conf_certs[j];
        if entry_refines(ds, cl, j) {
            // its certificate's quorum is one of the parent: it meets the acknowledgers
            assert(quorum_ok(cert.quorum, chain(ds, j), chain_out(ds, j)));
            assert(quorum_ok(cert.quorum, pa, po));
            lemma_meet_q(fold_config(cfg0, lt, kx), fold_outgoing(cfg0, lt, kx), pa, po, acks, cert.quorum);
            lemma_cert_or_held(ds, i, snap, b, acks, j);
        } else if tj > t {
            lemma_read_sncm_barrier_above(ds, i, snap, b, acks, j);
        } else {
            lemma_read_sncm_barrier_below(ds, i, snap, b, acks, j);
        }
    }

    /// The committed sibling's barrier, at a term above the leader's, made under the parent:
    /// it meets the acknowledgers.
    proof fn lemma_read_sncm_barrier_above(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            sib_pre(ds, i, snap, b, acks, j),
            ds.server_states[i].log[last_conf_index(ds.server_states[i].log) - 1].term < ds.commit_log[j - 1].term,
            ds.commit_log[j - 1].term > ds.server_states[i].current_term,
            !entry_refines(ds, ds.commit_log, j),
        ensures false,
    {
        let s = ds.server_states[i];
        let lt = s.log;
        let cl = ds.commit_log;
        let kx = last_conf_index(lt);
        let px = conf_parent(lt, kx);
        let tj = cl[j - 1].term;
        let cfg0 = init_config_of(ds);
        let pa = fold_config(cfg0, cl, px);
        let po = fold_outgoing(cfg0, cl, px);
        lemma_sib_configs(ds, i, snap, b, acks, j);
        lemma_transfer_inv_e_of(ds);
        lemma_election_inv_misc(ds);
        lemma_leader_event_facts(ds, i);
        assert(ds.term_barrier.dom().contains(tj) && ds.term_barrier[tj].commit < j);
        let bb = ds.term_barrier[tj];
        lemma_barrier_event(ds, tj);
        lemma_lfl_run(ds, cl, j);
        lemma_conf_parent_facts(lt, kx);
        if px > 0 {
            assert(lt[px - 1] == cl[px - 1]);
            assert(lt[px - 1].term <= lt[kx - 1].term);
        }
        lemma_election_at_parent(ds, tj, cl, j);
        assert(quorum_ok(bb.quorum, pa, po));
        lemma_meet_q(fold_config(cfg0, lt, kx), fold_outgoing(cfg0, lt, kx), pa, po, acks, bb.quorum);
        lemma_barrier_missed(ds, i, snap, b, acks, j);
    }

    /// The committed sibling's barrier at or below the leader's term: the leader's log holds it
    /// (or, at the leader's term, the sibling), with the leader's entry below it, which puts the
    /// leader's entry into the sibling's term log before the sibling.
    proof fn lemma_read_sncm_barrier_below(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            sib_pre(ds, i, snap, b, acks, j),
            ds.server_states[i].log[last_conf_index(ds.server_states[i].log) - 1].term < ds.commit_log[j - 1].term,
            ds.commit_log[j - 1].term <= ds.server_states[i].current_term,
            !entry_refines(ds, ds.commit_log, j),
        ensures false,
    {
        lemma_sib_configs_committed(ds, i, snap, b, acks, j);
        lemma_sncm_below_core(ds, i, j);
    }

    /// The core of the previous lemma, without the acknowledgers.
    proof fn lemma_sncm_below_core(ds: RaftDistributedState, i: int, j: int)
        requires
            election_inv(ds), conf_eager_of(ds),
            0 <= i < ds.num_servers, ds.server_states[i].role is Leader,
            is_conf_entry(ds.commit_log, j),
            entry_ok(ds, ds.commit_log, j), !entry_refines(ds, ds.commit_log, j),
            ({
                let lt = ds.server_states[i].log;
                let kx = last_conf_index(lt);
                &&& !(j <= lt.len() && prefix_eq(lt, ds.commit_log, j))
                &&& kx > 0
                &&& conf_parent(lt, kx) < j
                &&& conf_parent(ds.commit_log, j) == conf_parent(lt, kx)
                &&& lt[kx - 1].term < ds.commit_log[j - 1].term
                &&& ds.commit_log[j - 1].term <= ds.server_states[i].current_term
            }),
        ensures false,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let lt = s.log;
        let cl = ds.commit_log;
        let kx = last_conf_index(lt);
        let tj = cl[j - 1].term;
        if tj == t {
            lemma_own_term_committed_held(ds, i, j);
            return;
        }
        assert(ds.term_barrier.dom().contains(tj) && ds.term_barrier[tj].commit < j);
        lemma_commit_log_run(ds, j);
        lemma_barrier_holds_leader_entry(ds, i, j);
        lemma_last_conf_index_facts(lt);
        lemma_conf_parent_facts(lt, kx);
        assert(is_conf_entry(cl, kx));
        lemma_conf_parent_facts(cl, j);
    }

    /// commit_log at a position agrees with the term log of its entry's term.
    proof fn lemma_commit_log_run(ds: RaftDistributedState, j: int)
        requires election_inv(ds), 0 < j <= ds.commit_log.len(),
        ensures
            ds.term_log.dom().contains(ds.commit_log[j - 1].term),
            prefix_eq(ds.commit_log, ds.term_log[ds.commit_log[j - 1].term], j),
    {
        lemma_ei_lot(ds);
        assert(log_from_leaders(ds, ds.commit_log));
    }

    /// A barrier below the leader's term that precedes a committed configuration entry `j` of
    /// its term: the leader's log holds the barrier, its entry (of an older term) below it, so
    /// `j`'s term log holds the leader's entry before `j`.
    proof fn lemma_barrier_holds_leader_entry(ds: RaftDistributedState, i: int, j: int)
        requires
            election_inv(ds), conf_eager_of(ds),
            0 <= i < ds.num_servers, ds.server_states[i].role is Leader,
            0 < j <= ds.commit_log.len(),
            ({
                let lt = ds.server_states[i].log;
                let kx = last_conf_index(lt);
                let tj = ds.commit_log[j - 1].term;
                &&& kx > 0
                &&& lt[kx - 1].term < tj
                &&& tj < ds.server_states[i].current_term
                &&& ds.term_log.dom().contains(tj)
                &&& prefix_eq(ds.commit_log, ds.term_log[tj], j)
                &&& ds.term_barrier.dom().contains(tj) && ds.term_barrier[tj].commit < j
            }),
        ensures ({
            let lt = ds.server_states[i].log;
            let kx = last_conf_index(lt);
            kx < j && ds.commit_log[kx - 1] == lt[kx - 1]
        }),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let lt = s.log;
        let cl = ds.commit_log;
        let kx = last_conf_index(lt);
        let tj = cl[j - 1].term;
        lemma_transfer_inv_e_of(ds);
        lemma_ei_lot(ds);
        lemma_last_conf_index_facts(lt);
        let bb = ds.term_barrier[tj];
        let blog = ds.term_barrier_log[tj];
        lemma_barrier_event(ds, tj);
        lemma_election_e(ds, t);
        lemma_transfer_e(ds, tj, bb.commit, bb.quorum, blog, t);
        let bc = bb.commit;
        let tl = ds.term_log[t];
        assert(prefix_eq(lt, tl, tl.len() as int));
        assert(tl[bc - 1] == ds.term_log[tj][bc - 1]);
        assert(ds.term_log[tj][bc - 1].term == tj);
        assert(bc <= tl.len());
        assert(lt[bc - 1] == tl[bc - 1]);
        lemma_leader_monotone(ds, i);
        assert(kx < bc) by {
            if kx >= bc { assert(lt[bc - 1].term <= lt[kx - 1].term); }
        }
        assert(lt[kx - 1] == tl[kx - 1]);
        assert(tl[kx - 1] == ds.term_log[tj][kx - 1]);
        assert(cl[kx - 1] == ds.term_log[tj][kx - 1]);
    }

    /// A committed entry of the leader's term is in its published log.
    proof fn lemma_own_term_committed_held(ds: RaftDistributedState, i: int, j: int)
        requires
            election_inv(ds), 0 <= i < ds.num_servers, ds.server_states[i].role is Leader,
            0 < j <= ds.commit_log.len(), ds.commit_log[j - 1].term == ds.server_states[i].current_term,
        ensures j <= ds.server_states[i].log.len(), prefix_eq(ds.server_states[i].log, ds.commit_log, j),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        lemma_ei_lot(ds);
        let cl = ds.commit_log;
        assert(log_from_leaders(ds, cl));
        let tl = ds.term_log[t];
        assert(cl[j - 1].term == t && prefix_eq(cl, tl, j));
        assert(prefix_eq(s.log, tl, tl.len() as int));
        assert forall |k: int| #![trigger s.log[k]] 0 <= k < j implies s.log[k] == cl[k] by {
            assert(s.log[k] == tl[k]);
        }
    }

    /// A leader's log has ascending terms.
    proof fn lemma_leader_monotone(ds: RaftDistributedState, i: int)
        requires election_inv(ds), 0 <= i < ds.num_servers,
        ensures terms_monotone(ds.server_states[i].log),
    {
        lemma_election_inv_log_facts(ds);
        let lg = ds.server_states[i].log;
        assert forall |a: int, c: int| #![trigger lg[a], lg[c]] 0 <= a <= c < lg.len() implies lg[a].term <= lg[c].term by {
            assert(ds.server_states[i].log[a].term <= ds.server_states[i].log[c].term);
        }
    }

    /// The leader's entry is the newer sibling.
    proof fn lemma_read_sib_newer_leader(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            sib_pre(ds, i, snap, b, acks, j),
            ds.commit_log[j - 1].term < ds.server_states[i].log[last_conf_index(ds.server_states[i].log) - 1].term,
        ensures false,
    {
        let s = ds.server_states[i];
        let lt = s.log;
        let cl = ds.commit_log;
        let kx = last_conf_index(lt);
        let px = conf_parent(lt, kx);
        let cfg0 = init_config_of(ds);
        let pa = fold_config(cfg0, cl, px);
        let po = fold_outgoing(cfg0, cl, px);
        lemma_sib_configs(ds, i, snap, b, acks, j);
        let cert = ds.conf_certs[j];
        if entry_refines(ds, lt, kx) {
            assert(quorum_ok(acks, pa, po));
            lemma_meet_q(chain(ds, j), chain_out(ds, j), pa, po, cert.quorum, acks);
            lemma_cert_or_held(ds, i, snap, b, acks, j);
        } else {
            lemma_read_snl_barrier(ds, i, snap, b, acks, j);
        }
    }

    /// The leader's term's barrier (or its entry's term's) came before its entry; the
    /// certifying term, above the leader's, carries it with the committed sibling below it,
    /// which puts the sibling into the leader's log.
    proof fn lemma_read_snl_barrier(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>, j: int)
        requires
            sib_pre(ds, i, snap, b, acks, j),
            ds.commit_log[j - 1].term < ds.server_states[i].log[last_conf_index(ds.server_states[i].log) - 1].term,
            !entry_refines(ds, ds.server_states[i].log, last_conf_index(ds.server_states[i].log)),
        ensures false,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let lt = s.log;
        let cl = ds.commit_log;
        let kx = last_conf_index(lt);
        let tx = lt[kx - 1].term;
        lemma_sib_configs(ds, i, snap, b, acks, j);
        lemma_transfer_inv_e_of(ds);
        lemma_election_inv_misc(ds);
        lemma_leader_event_facts(ds, i);
        assert(ds.term_barrier.dom().contains(tx) && ds.term_barrier[tx].commit < kx);
        let bb = ds.term_barrier[tx];
        let blog = ds.term_barrier_log[tx];
        let bc = bb.commit;
        lemma_barrier_event(ds, tx);
        let cert = ds.conf_certs[j];
        let ct = cert.term;
        lemma_global_cert(ds, j);
        assert(cert_ok_e(ds, ct, j, cert));
        assert(ds.term_log.dom().contains(ct));
        lemma_election_e(ds, ct);
        assert(tx < ct);
        assert(transfer_e_pre(ds, tx, bc, bb.quorum, blog, ct));
        lemma_transfer_e(ds, tx, bc, bb.quorum, blog, ct);
        let tc = ds.term_log[ct];
        let tlx = ds.term_log[tx];
        assert(tc[j - 1] == cl[j - 1]);
        assert(tc[bc - 1] == tlx[bc - 1]);
        assert(tlx[bc - 1].term == tx);
        assert(terms_monotone(tc));
        assert(j < bc) by {
            if j >= bc { assert(tc[bc - 1].term <= tc[j - 1].term); }
        }
        assert(prefix_eq(lt, tlx, bc)) by {
            if tx < t {
                assert(prefix_eq(lt, ds.term_log[tx], kx));
            } else {
                assert(bc <= ds.term_commit[t] <= ds.term_log[t].len());
                assert forall |k: int| #![trigger lt[k]] 0 <= k < bc implies lt[k] == tlx[k] by {}
            }
        }
        assert forall |k: int| #![trigger lt[k]] 0 <= k < j implies lt[k] == cl[k] by {
            assert(lt[k] == tlx[k]);
            assert(tlx[k] == tc[k]);
            assert(tc[k] == cl[k]);
        }
    }

    /// The facts of a configuration entry of a log from leaders (election_eager's, exposed).
    pub proof fn lemma_lfl_run_pub(ds: RaftDistributedState, lw: Seq<LLogEntry>, k: int)
        requires transfer_inv_e(ds), log_from_leaders(ds, lw), 1 <= k <= lw.len(),
        ensures ({
            let tau = lw[k - 1].term;
            let e = elog_of(ds, tau).len() as int;
            &&& ds.term_log.dom().contains(tau)
            &&& prefix_eq(lw, ds.term_log[tau], k)
            &&& e < k
            &&& prefix_eq(lw, elog_of(ds, tau), e)
            &&& (forall |i: int| #![trigger lw[i]] e <= i < k ==> lw[i].term == tau)
        }),
    {
        lemma_lfl_run(ds, lw, k);
    }

} // verus!

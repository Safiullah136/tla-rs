// [S9, RaftOR] Election safety in the eager discipline: a candidate at a term that already has
// a recorded leader never reaches a quorum (docs/ghost-log/spec/openraft-spec.md S9 §4b). Both
// elections are made under the last configuration entry of their logs. When one entry lies in
// the other log, the two quorums meet (the same configuration, or a parent and a child), or a
// committed child in between puts itself into the older log; when the two are siblings, the
// newer one refines the parent or comes after its barrier, which the older log then holds;
// otherwise a committed sibling of one meets it (commit_transfer_eager's sibling lemma).

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer_eager::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::{election_inv, lemma_shared_voter_contra, lemma_election_inv_log_facts};
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::term_log_extension::*;
use crate::protocol::RaftOR::refinement_proof::eager_records::*;
use vstd::prelude::*;

verus! {

    /// The facts of the two elections at `t`: the candidate `i` and the recorded leader.
    pub open spec fn two_pre(ds: RaftDistributedState, i: int) -> bool {
        let t = ds.server_states[i].current_term;
        &&& election_inv(ds)
        &&& transfer_inv_e(ds)
        &&& 0 <= i < ds.num_servers
        &&& ds.server_states[i].role is Candidate
        &&& election_quorum_ok(ds.server_states[i])
        &&& ds.term_log.dom().contains(t)
        &&& ds.term_leader[t] != i
    }

    /// A voter shared by the two elections: its one vote at `t` went to both.
    proof fn lemma_shared(ds: RaftDistributedState, i: int, c1: Set<int>, o1: Set<int>, c2: Set<int>, o2: Set<int>)
        requires
            two_pre(ds, i),
            quorums_meet(c1, o1, c2, o2),
            quorum_ok(wit_q(ds, ds.server_states[i].current_term, Option::Some(i)), c1, o1)
                && quorum_ok(wit_q(ds, ds.server_states[i].current_term, Option::None), c2, o2)
            || quorum_ok(wit_q(ds, ds.server_states[i].current_term, Option::None), c1, o1)
                && quorum_ok(wit_q(ds, ds.server_states[i].current_term, Option::Some(i)), c2, o2),
        ensures false,
    {
        let t = ds.server_states[i].current_term;
        let vx = wit_q(ds, t, Option::Some(i));
        let vy = wit_q(ds, t, Option::None);
        lemma_election_e(ds, t);
        let w = if quorum_ok(vx, c1, o1) && quorum_ok(vy, c2, o2) {
            choose |w: int| vx.contains(w) && vy.contains(w)
        } else {
            choose |w: int| vy.contains(w) && vx.contains(w)
        };
        assert(vx.contains(w) && vy.contains(w));
        assert(ds.term_voters[t].contains(w));
        lemma_shared_voter_contra(ds, i, w);
    }

    /// A configuration entry `j` committed by a term at or below `t`, of an older term: it is
    /// in the election log of `t`.
    pub proof fn lemma_elog_has_committed(ds: RaftDistributedState, t: int, j: int)
        requires
            transfer_inv_e(ds), ds.term_log.dom().contains(t),
            0 < j <= ds.commit_log.len(),
            ds.commit_log[j - 1].term < t,
            exists |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                ds.term_log.dom().contains(tc) && tc <= t && j <= ds.term_commit[tc],
        ensures prefix_eq(elog_of(ds, t), ds.commit_log, j),
    {
        let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc <= t && j <= ds.term_commit[tc];
        assert(CommitLogOk(ds)) by { reveal(transfer_inv_e); reveal(transfer_inv); }
        assert(prefix_eq(ds.commit_log, ds.term_log[tc], ds.term_commit[tc]));
        assert(prefix_eq(ds.term_log[t], ds.commit_log, j)) by {
            if tc < t {
                lemma_record_event(ds, tc);
                lemma_election_e(ds, t);
                lemma_transfer_e(ds, tc, ds.term_commit[tc], ds.term_commit_quorum[tc], ds.term_commit_log[tc], t);
                assert forall |k: int| #![trigger ds.term_log[t][k]] 0 <= k < j implies ds.term_log[t][k] == ds.commit_log[k] by {
                    assert(ds.term_log[t][k] == ds.term_log[tc][k]);
                }
            }
        }
        assert(ds.term_log[t][j - 1].term < t);
        assert(ds.term_log[tc][j - 1] == ds.commit_log[j - 1]);
        reveal(transfer_inv_e);
        reveal(transfer_inv);
        lemma_election_log_has_entry(ds, t, j);
        let el = elog_of(ds, t);
        lemma_election_e(ds, t);
        assert forall |k: int| #![trigger el[k]] 0 <= k < j implies el[k] == ds.commit_log[k] by {
            assert(ds.term_log[t][k] == el[k]);
        }
    }

    /// The facts of a configuration entry `k` of a log from leaders (of term `tau`): the log
    /// holds `tau`'s election log, and only `tau`'s entries between it and `k`.
    pub proof fn lemma_lfl_run(ds: RaftDistributedState, lw: Seq<LLogEntry>, k: int)
        requires
            transfer_inv_e(ds), log_from_leaders(ds, lw), 1 <= k <= lw.len(),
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
        let tau = lw[k - 1].term;
        assert(ds.term_log.dom().contains(tau) && prefix_eq(lw, ds.term_log[tau], k));
        lemma_election_e(ds, tau);
        let tl = ds.term_log[tau];
        let el = elog_of(ds, tau);
        let e = el.len() as int;
        assert(tl[k - 1] == lw[k - 1]);
        assert(e < k) by {
            if e >= k {
                assert(tl[k - 1] == el[k - 1]);
                assert(el[k - 1].term <= el[e - 1].term);
            }
        }
        assert forall |i: int| #![trigger lw[i]] 0 <= i < e implies lw[i] == el[i] by {
            assert(lw[i] == tl[i]);
            assert(tl[i] == el[i]);
        }
        assert forall |i: int| #![trigger lw[i]] e <= i < k implies lw[i].term == tau by {
            assert(lw[i] == tl[i]);
        }
    }

    /// [S9] No second election at a recorded term, eager.
    pub proof fn lemma_no_second_election_e(ds: RaftDistributedState, i: int)
        requires two_pre(ds, i),
        ensures false,
    {
        let t = ds.server_states[i].current_term;
        let cx = Option::Some(i);
        let cy = Option::<int>::None;
        let lx = wit_log(ds, t, cx);
        let ly = wit_log(ds, t, cy);
        let kx = wit_k(ds, t, cx);
        let ky = wit_k(ds, t, cy);
        lemma_wit_e(ds, t, cx);
        lemma_wit_e(ds, t, cy);
        if kx <= ly.len() && prefix_eq(lx, ly, kx) {
            lemma_x_in_y(ds, i);
        } else if ky <= lx.len() && prefix_eq(ly, lx, ky) {
            lemma_y_in_x(ds, i);
        } else {
            lemma_apart(ds, i);
        }
    }

    /// The candidate's entry is in the recorded election log.
    proof fn lemma_x_in_y(ds: RaftDistributedState, i: int)
        requires
            two_pre(ds, i),
            wit_k(ds, ds.server_states[i].current_term, Option::Some(i)) <= elog_of(ds, ds.server_states[i].current_term).len(),
            prefix_eq(ds.server_states[i].log, elog_of(ds, ds.server_states[i].current_term), wit_k(ds, ds.server_states[i].current_term, Option::Some(i))),
        ensures false,
    {
        let t = ds.server_states[i].current_term;
        let cx = Option::Some(i);
        let cy = Option::<int>::None;
        let lx = wit_log(ds, t, cx);
        let ly = wit_log(ds, t, cy);
        let kx = wit_k(ds, t, cx);
        let ky = wit_k(ds, t, cy);
        let cfg0 = init_config_of(ds);
        let n_s = ds.num_servers;
        lemma_wit_e(ds, t, cx);
        lemma_wit_e(ds, t, cy);
        lemma_election_e(ds, t);
        lemma_agree_conf(cfg0, lx, ly, kx);
        lemma_last_conf_index_facts(ly);
        lemma_last_conf_index_facts(lx);
        if kx > 0 { assert(is_conf_entry(ly, kx)); }
        lemma_fold_finite(cfg0, ly, kx, n_s);
        if ky == kx {
            lemma_same_meets(fold_config(cfg0, ly, kx), fold_outgoing(cfg0, ly, kx));
            lemma_shared(ds, i, fold_config(cfg0, ly, kx), fold_outgoing(cfg0, ly, kx), fold_config(cfg0, ly, kx), fold_outgoing(cfg0, ly, kx));
        }
        lemma_first_conf_entry_after(ly, kx, ky);
        let c = first_conf_entry_after(ly, kx, ky);
        lemma_first_child(ly, kx, c);
        lemma_parent_meets(cfg0, ly, c, n_s);
        if c == ky {
            lemma_shared(ds, i, fold_config(cfg0, ly, ky), fold_outgoing(cfg0, ly, ky), fold_config(cfg0, ly, kx), fold_outgoing(cfg0, ly, kx));
        }
        // a committed child of the candidate's entry, certified below t, meets its voters
        lemma_inner_cert(ds, t - 1, ly, c, ky);
        let ts = choose |ts: int| #![trigger ds.term_conf_certs.dom().contains((ts, c))]
            ts <= t - 1 && ds.term_conf_certs.dom().contains((ts, c));
        let cert = ds.term_conf_certs[(ts, c)];
        let clg = ds.term_log[ts].take(cert.commit);
        lemma_cert_event(ds, ts, c);
        assert(prefix_eq(clg, ly, c)) by {
            assert forall |k: int| #![trigger clg[k]] 0 <= k < c implies clg[k] == ly[k] by {
                assert(clg[k] == ds.commit_log[k]);
            }
        }
        lemma_agree_conf(cfg0, clg, ly, c);
        lemma_last_config_whole(cfg0, clg);
        lemma_last_conf_index_facts(clg);
        lemma_meet_q(fold_config(cfg0, ly, c), fold_outgoing(cfg0, ly, c), fold_config(cfg0, ly, kx), fold_outgoing(cfg0, ly, kx),
            cert.quorum, wit_q(ds, t, cx));
        assert(transfer_e_pre(ds, ts, cert.commit, cert.quorum, clg, t));
        lemma_intermediate_e(ds, ts, cert.commit, cert.quorum, clg, t);
        lemma_transfer_e(ds, ts, cert.commit, cert.quorum, clg, t);
        lemma_voter_w(ds, cx, ts, cert.commit, cert.quorum, clg, t);
        assert(lx[c - 1] == ds.term_log[ts][c - 1]);
        assert(clg[c - 1] == ds.term_log[ts][c - 1]);
        assert(is_conf_entry(lx, c));
    }

    /// The recorded election's entry is in the candidate's log.
    proof fn lemma_y_in_x(ds: RaftDistributedState, i: int)
        requires
            two_pre(ds, i),
            wit_k(ds, ds.server_states[i].current_term, Option::<int>::None) <= ds.server_states[i].log.len(),
            prefix_eq(elog_of(ds, ds.server_states[i].current_term), ds.server_states[i].log, wit_k(ds, ds.server_states[i].current_term, Option::<int>::None)),
        ensures false,
    {
        let t = ds.server_states[i].current_term;
        let cx = Option::Some(i);
        let cy = Option::<int>::None;
        let lx = wit_log(ds, t, cx);
        let ly = wit_log(ds, t, cy);
        let kx = wit_k(ds, t, cx);
        let ky = wit_k(ds, t, cy);
        let cfg0 = init_config_of(ds);
        let n_s = ds.num_servers;
        lemma_wit_e(ds, t, cx);
        lemma_wit_e(ds, t, cy);
        lemma_candidate_facts_e(ds, i);
        lemma_agree_conf(cfg0, ly, lx, ky);
        lemma_last_conf_index_facts(ly);
        lemma_last_conf_index_facts(lx);
        if ky > 0 { assert(is_conf_entry(lx, ky)); }
        lemma_fold_finite(cfg0, lx, ky, n_s);
        if ky == kx {
            lemma_same_meets(fold_config(cfg0, lx, kx), fold_outgoing(cfg0, lx, kx));
            lemma_shared(ds, i, fold_config(cfg0, lx, kx), fold_outgoing(cfg0, lx, kx), fold_config(cfg0, lx, kx), fold_outgoing(cfg0, lx, kx));
        }
        lemma_first_conf_entry_after(lx, ky, kx);
        let c = first_conf_entry_after(lx, ky, kx);
        lemma_first_child(lx, ky, c);
        lemma_parent_meets(cfg0, lx, c, n_s);
        if c == kx {
            lemma_shared(ds, i, fold_config(cfg0, lx, kx), fold_outgoing(cfg0, lx, kx), fold_config(cfg0, lx, ky), fold_outgoing(cfg0, lx, ky));
        }
        // a committed child of the recorded entry: in the recorded election log
        assert(committed_in(ds, t, lx, c));
        assert(lx[c - 1] == ds.commit_log[c - 1]);
        assert(lx[c - 1].term <= last_term(lx)) by { assert(lx[c - 1].term <= lx[lx.len() - 1].term); }
        lemma_elog_has_committed(ds, t, c);
        assert(ly[c - 1] == lx[c - 1]);
        assert(is_conf_entry(ly, c));
    }

    /// Neither entry is in the other log.
    proof fn lemma_apart(ds: RaftDistributedState, i: int)
        requires
            two_pre(ds, i),
            !(wit_k(ds, ds.server_states[i].current_term, Option::Some(i)) <= elog_of(ds, ds.server_states[i].current_term).len()
                && prefix_eq(ds.server_states[i].log, elog_of(ds, ds.server_states[i].current_term), wit_k(ds, ds.server_states[i].current_term, Option::Some(i)))),
            !(wit_k(ds, ds.server_states[i].current_term, Option::<int>::None) <= ds.server_states[i].log.len()
                && prefix_eq(elog_of(ds, ds.server_states[i].current_term), ds.server_states[i].log, wit_k(ds, ds.server_states[i].current_term, Option::<int>::None))),
        ensures false,
    {
        let t = ds.server_states[i].current_term;
        let cx = Option::Some(i);
        let cy = Option::<int>::None;
        let lx = wit_log(ds, t, cx);
        let ly = wit_log(ds, t, cy);
        let kx = wit_k(ds, t, cx);
        let ky = wit_k(ds, t, cy);
        lemma_wit_e(ds, t, cx);
        lemma_wit_e(ds, t, cy);
        lemma_candidate_facts_e(ds, i);
        assert(kx > 0 && ky > 0);
        lemma_conf_parent_facts(lx, kx);
        lemma_conf_parent_facts(ly, ky);
        let px = conf_parent(lx, kx);
        let py = conf_parent(ly, ky);
        // both parents are committed, with their logs agreeing with commit_log up to them
        if px > 0 { assert(committed_in(ds, t, lx, px)); }
        lemma_elog_parent_committed(ds, t);
        let pxin = px <= ly.len() && prefix_eq(ly, lx, px);
        let pyin = py <= lx.len() && prefix_eq(lx, ly, py);
        if pxin && pyin {
            lemma_parents_equal(ds, i);
            lemma_two_siblings(ds, i);
        } else if pxin {
            lemma_apart_x_parent_in(ds, i);
        } else if pyin {
            lemma_apart_y_parent_in(ds, i);
        } else {
            // each parent lies beyond the other's: px > py and py > px
            if px <= py {
                assert forall |k: int| #![trigger ly[k]] 0 <= k < px implies ly[k] == lx[k] by {
                    assert(ly[k] == ds.commit_log[k]);
                    assert(lx[k] == ds.commit_log[k]);
                }
            } else {
                assert forall |k: int| #![trigger lx[k]] 0 <= k < py implies lx[k] == ly[k] by {
                    assert(ly[k] == ds.commit_log[k]);
                    assert(lx[k] == ds.commit_log[k]);
                }
            }
        }
    }

    /// Both parents in the other log: they are the same.
    proof fn lemma_parents_equal(ds: RaftDistributedState, i: int)
        requires
            two_pre(ds, i),
            wit_k(ds, ds.server_states[i].current_term, Option::Some(i)) > 0,
            wit_k(ds, ds.server_states[i].current_term, Option::<int>::None) > 0,
            ({
                let t = ds.server_states[i].current_term;
                let lx = ds.server_states[i].log;
                let ly = elog_of(ds, t);
                let px = conf_parent(lx, wit_k(ds, t, Option::Some(i)));
                let py = conf_parent(ly, wit_k(ds, t, Option::<int>::None));
                &&& px <= ly.len() && prefix_eq(ly, lx, px)
                &&& py <= lx.len() && prefix_eq(lx, ly, py)
                &&& !(wit_k(ds, t, Option::Some(i)) <= ly.len() && prefix_eq(lx, ly, wit_k(ds, t, Option::Some(i))))
                &&& !(wit_k(ds, t, Option::<int>::None) <= lx.len() && prefix_eq(ly, lx, wit_k(ds, t, Option::<int>::None)))
            }),
        ensures ({
            let t = ds.server_states[i].current_term;
            conf_parent(ds.server_states[i].log, wit_k(ds, t, Option::Some(i))) == conf_parent(elog_of(ds, t), wit_k(ds, t, Option::<int>::None))
        }),
    {
        let t = ds.server_states[i].current_term;
        let lx = wit_log(ds, t, Option::Some(i));
        let ly = wit_log(ds, t, Option::<int>::None);
        let kx = wit_k(ds, t, Option::Some(i));
        let ky = wit_k(ds, t, Option::<int>::None);
        lemma_wit_e(ds, t, Option::Some(i));
        lemma_wit_e(ds, t, Option::<int>::None);
        lemma_conf_parent_facts(lx, kx);
        lemma_conf_parent_facts(ly, ky);
        let px = conf_parent(lx, kx);
        let py = conf_parent(ly, ky);
        lemma_last_conf_index_facts(lx);
        lemma_last_conf_index_facts(ly);
        // px is a configuration entry of ly at or below its last, not its last: at or below py
        if px > py {
            assert(ly[px - 1] == lx[px - 1]);
            assert(is_conf_entry(ly, px));
            if px < ky { assert(false); }
            else if px > ky { assert(false); }
            else {
                assert forall |k: int| #![trigger ly[k]] 0 <= k < ky implies ly[k] == lx[k] by {}
            }
        }
        if py > px {
            assert(lx[py - 1] == ly[py - 1]);
            assert(is_conf_entry(lx, py));
            if py < kx { assert(false); }
            else if py > kx { assert(false); }
            else {
                assert forall |k: int| #![trigger lx[k]] 0 <= k < kx implies lx[k] == ly[k] by {}
            }
        }
    }

    /// Two sibling elections: the newer refines the parent (the quorums meet), or its barrier,
    /// made under the parent, meets the older one's voters and puts the older entry into the
    /// newer's term log before it.
    proof fn lemma_two_siblings(ds: RaftDistributedState, i: int)
        requires
            two_pre(ds, i),
            ({
                let t = ds.server_states[i].current_term;
                let lx = ds.server_states[i].log;
                let ly = elog_of(ds, t);
                let kx = wit_k(ds, t, Option::Some(i));
                let ky = wit_k(ds, t, Option::<int>::None);
                &&& kx > 0 && ky > 0
                &&& conf_parent(lx, kx) == conf_parent(ly, ky)
                &&& conf_parent(lx, kx) <= ly.len() && prefix_eq(ly, lx, conf_parent(lx, kx))
                &&& !(kx <= ly.len() && prefix_eq(lx, ly, kx))
                &&& !(ky <= lx.len() && prefix_eq(ly, lx, ky))
            }),
        ensures false,
    {
        let t = ds.server_states[i].current_term;
        let cx = Option::Some(i);
        let cy = Option::<int>::None;
        let lx = wit_log(ds, t, cx);
        let ly = wit_log(ds, t, cy);
        let kx = wit_k(ds, t, cx);
        let ky = wit_k(ds, t, cy);
        let a = conf_parent(lx, kx);
        let cfg0 = init_config_of(ds);
        let n_s = ds.num_servers;
        lemma_wit_e(ds, t, cx);
        lemma_wit_e(ds, t, cy);
        lemma_conf_parent_facts(lx, kx);
        lemma_conf_parent_facts(ly, ky);
        lemma_agree_conf(cfg0, ly, lx, a);
        let pa = fold_config(cfg0, lx, a);
        let po = fold_outgoing(cfg0, lx, a);
        lemma_parent_meets(cfg0, lx, kx, n_s);
        lemma_parent_meets(cfg0, ly, ky, n_s);
        let tx = lx[kx - 1].term;
        let ty = ly[ky - 1].term;
        lemma_lfl_run(ds, lx, kx);
        lemma_lfl_run(ds, ly, ky);
        assert(TermLogsWellFormed(ds)) by { reveal(transfer_inv_e); reveal(transfer_inv); }
        if tx == ty {
            let tl = ds.term_log[tx];
            if kx == ky {
                assert forall |k: int| #![trigger lx[k]] 0 <= k < kx implies lx[k] == ly[k] by {
                    assert(lx[k] == tl[k]);
                    assert(ly[k] == tl[k]);
                }
            } else if kx < ky {
                assert(ly[kx - 1] == tl[kx - 1]);
                assert(is_conf_entry(ly, kx));
            } else {
                assert(lx[ky - 1] == tl[ky - 1]);
                assert(is_conf_entry(lx, ky));
            }
        } else if tx < ty {
            // the recorded entry is the newer one
            assert(entry_ok(ds, ly, ky));
            if quorum_refines(fold_config(cfg0, ly, ky), fold_outgoing(cfg0, ly, ky), pa, po) {
                assert(quorum_ok(wit_q(ds, t, cy), pa, po));
                lemma_shared(ds, i, fold_config(cfg0, lx, kx), fold_outgoing(cfg0, lx, kx), pa, po);
            }
            assert(ds.term_barrier.dom().contains(ty) && ds.term_barrier[ty].commit < ky);
            let b = ds.term_barrier[ty];
            let blog = ds.term_barrier_log[ty];
            lemma_barrier_event(ds, ty);
            if a > 0 {
                assert(ly[a - 1] == lx[a - 1]);
                assert(lx[a - 1].term <= lx[kx - 1].term);
            }
            lemma_election_at_parent(ds, ty, ly, ky);
            assert(quorum_ok(b.quorum, pa, po));
            lemma_meet_q(fold_config(cfg0, lx, kx), fold_outgoing(cfg0, lx, kx), pa, po, wit_q(ds, t, cx), b.quorum);
            assert(ty < t) by { assert(ly[ky - 1].term <= ly[ly.len() - 1].term); }
            assert(transfer_e_pre(ds, ty, b.commit, b.quorum, blog, t));
            lemma_intermediate_e(ds, ty, b.commit, b.quorum, blog, t);
            lemma_transfer_e(ds, ty, b.commit, b.quorum, blog, t);
            lemma_voter_w(ds, cx, ty, b.commit, b.quorum, blog, t);
            let bc = b.commit;
            assert(lx[bc - 1] == ds.term_log[ty][bc - 1]);
            assert(kx < bc) by {
                if kx >= bc { assert(lx[bc - 1].term <= lx[kx - 1].term); }
            }
            assert(ly[kx - 1] == ds.term_log[ty][kx - 1]);
            assert(is_conf_entry(ly, kx));
        } else {
            // the candidate's entry is the newer one
            assert(entry_ok(ds, lx, kx));
            if quorum_refines(fold_config(cfg0, lx, kx), fold_outgoing(cfg0, lx, kx), pa, po) {
                assert(quorum_ok(wit_q(ds, t, cx), pa, po));
                lemma_shared(ds, i, pa, po, fold_config(cfg0, ly, ky), fold_outgoing(cfg0, ly, ky));
            }
            assert(ds.term_barrier.dom().contains(tx) && ds.term_barrier[tx].commit < kx);
            let b = ds.term_barrier[tx];
            let blog = ds.term_barrier_log[tx];
            lemma_barrier_event(ds, tx);
            if a > 0 {
                assert(lx[a - 1] == ly[a - 1]);
                assert(ly[a - 1].term <= ly[ky - 1].term);
            }
            lemma_election_at_parent(ds, tx, lx, kx);
            assert(quorum_ok(b.quorum, pa, po));
            lemma_meet_q(fold_config(cfg0, ly, ky), fold_outgoing(cfg0, ly, ky), pa, po, wit_q(ds, t, cy), b.quorum);
            assert(tx < t) by { assert(lx[kx - 1].term <= lx[lx.len() - 1].term); }
            assert(transfer_e_pre(ds, tx, b.commit, b.quorum, blog, t));
            lemma_intermediate_e(ds, tx, b.commit, b.quorum, blog, t);
            lemma_voter_w(ds, cy, tx, b.commit, b.quorum, blog, t);
            let bc = b.commit;
            assert(ly[bc - 1] == ds.term_log[tx][bc - 1]);
            assert(ky < bc) by {
                if ky >= bc { assert(ly[bc - 1].term <= ly[ky - 1].term); }
            }
            assert(lx[ky - 1] == ds.term_log[tx][ky - 1]);
            assert(is_conf_entry(lx, ky));
        }
    }

    /// The candidate's parent is in the recorded log, the recorded parent is not in the
    /// candidate's: the recorded log holds a committed sibling of the candidate's entry, whose
    /// certificate puts it into the candidate's log (the sibling lemma).
    proof fn lemma_apart_x_parent_in(ds: RaftDistributedState, i: int)
        requires
            two_pre(ds, i),
            ({
                let t = ds.server_states[i].current_term;
                let lx = ds.server_states[i].log;
                let ly = elog_of(ds, t);
                let kx = wit_k(ds, t, Option::Some(i));
                let ky = wit_k(ds, t, Option::<int>::None);
                let px = conf_parent(lx, kx);
                let py = conf_parent(ly, ky);
                &&& kx > 0 && ky > 0
                &&& px <= ly.len() && prefix_eq(ly, lx, px)
                &&& !(py <= lx.len() && prefix_eq(lx, ly, py))
                &&& !(kx <= ly.len() && prefix_eq(lx, ly, kx))
                &&& px <= ds.commit_log.len() && prefix_eq(lx, ds.commit_log, px)
                &&& py <= ds.commit_log.len() && prefix_eq(ly, ds.commit_log, py)
            }),
        ensures false,
    {
        let t = ds.server_states[i].current_term;
        let cx = Option::Some(i);
        let cy = Option::<int>::None;
        let lx = wit_log(ds, t, cx);
        let ly = wit_log(ds, t, cy);
        let kx = wit_k(ds, t, cx);
        let ky = wit_k(ds, t, cy);
        let px = conf_parent(lx, kx);
        let py = conf_parent(ly, ky);
        let cfg0 = init_config_of(ds);
        lemma_wit_e(ds, t, cx);
        lemma_wit_e(ds, t, cy);
        lemma_conf_parent_facts(lx, kx);
        lemma_conf_parent_facts(ly, ky);
        lemma_last_conf_index_facts(lx);
        lemma_last_conf_index_facts(ly);
        assert(px < py) by {
            if py <= px {
                assert forall |k: int| #![trigger lx[k]] 0 <= k < py implies lx[k] == ly[k] by {
                    assert(lx[k] == ds.commit_log[k]);
                    assert(ly[k] == ds.commit_log[k]);
                }
            }
        }
        if px > 0 { assert(ly[px - 1] == lx[px - 1]); assert(is_conf_entry(ly, px)); }
        assert(is_conf_entry(ly, py));
        lemma_election_e(ds, t);
        lemma_first_conf_entry_after(ly, px, py);
        let j = first_conf_entry_after(ly, px, py);
        lemma_first_child(ly, px, j);
        lemma_inner_cert(ds, t - 1, ly, j, ky);
        let ts = choose |ts: int| #![trigger ds.term_conf_certs.dom().contains((ts, j))]
            ts <= t - 1 && ds.term_conf_certs.dom().contains((ts, j));
        let cert = ds.term_conf_certs[(ts, j)];
        let clg = ds.term_log[ts].take(cert.commit);
        lemma_cert_event(ds, ts, j);
        assert(prefix_eq(clg, ly, j)) by {
            assert forall |k: int| #![trigger clg[k]] 0 <= k < j implies clg[k] == ly[k] by {
                assert(clg[k] == ds.commit_log[k]);
            }
        }
        lemma_agree_conf(cfg0, clg, ly, j);
        assert(conf_parent(clg, j) == px);
        assert(prefix_eq(clg, lx, px)) by {
            assert forall |k: int| #![trigger clg[k]] 0 <= k < px implies clg[k] == lx[k] by {
                assert(clg[k] == ds.commit_log[k]);
            }
        }
        assert(!(j == kx && prefix_eq(lx, clg, kx))) by {
            if j == kx && prefix_eq(lx, clg, kx) {
                assert forall |k: int| #![trigger lx[k]] 0 <= k < kx implies lx[k] == ly[k] by {
                    assert(lx[k] == clg[k]);
                }
            }
        }
        assert(sibling_pre_w(ds, cx, clg, t));
        assert(transfer_e_pre(ds, ts, cert.commit, cert.quorum, clg, t));
        lemma_intermediate_e(ds, ts, cert.commit, cert.quorum, clg, t);
        lemma_transfer_e(ds, ts, cert.commit, cert.quorum, clg, t);
        lemma_sibling_w(ds, cx, ts, cert.commit, cert.quorum, clg, t);
        // the candidate's log holds the sibling
        assert(lx[j - 1] == ds.term_log[ts][j - 1]);
        assert(clg[j - 1] == ds.term_log[ts][j - 1]);
        assert(is_conf_entry(lx, j));
        if j == kx {
            assert forall |k: int| #![trigger lx[k]] 0 <= k < kx implies lx[k] == ly[k] by {
                assert(lx[k] == ds.term_log[ts][k]);
                assert(clg[k] == ds.term_log[ts][k]);
            }
        }
    }

    /// The recorded parent is in the candidate's log, the candidate's parent is not in the
    /// recorded one: the candidate's log holds a committed configuration entry past the
    /// recorded parent, which the recorded election log then holds too.
    proof fn lemma_apart_y_parent_in(ds: RaftDistributedState, i: int)
        requires
            two_pre(ds, i),
            ({
                let t = ds.server_states[i].current_term;
                let lx = ds.server_states[i].log;
                let ly = elog_of(ds, t);
                let kx = wit_k(ds, t, Option::Some(i));
                let ky = wit_k(ds, t, Option::<int>::None);
                let px = conf_parent(lx, kx);
                let py = conf_parent(ly, ky);
                &&& kx > 0 && ky > 0
                &&& py <= lx.len() && prefix_eq(lx, ly, py)
                &&& !(px <= ly.len() && prefix_eq(ly, lx, px))
                &&& !(ky <= lx.len() && prefix_eq(ly, lx, ky))
                &&& px <= ds.commit_log.len() && prefix_eq(lx, ds.commit_log, px)
                &&& py <= ds.commit_log.len() && prefix_eq(ly, ds.commit_log, py)
            }),
        ensures false,
    {
        let t = ds.server_states[i].current_term;
        let cx = Option::Some(i);
        let cy = Option::<int>::None;
        let lx = wit_log(ds, t, cx);
        let ly = wit_log(ds, t, cy);
        let kx = wit_k(ds, t, cx);
        let ky = wit_k(ds, t, cy);
        let px = conf_parent(lx, kx);
        let py = conf_parent(ly, ky);
        lemma_wit_e(ds, t, cx);
        lemma_wit_e(ds, t, cy);
        lemma_candidate_facts_e(ds, i);
        lemma_conf_parent_facts(lx, kx);
        lemma_conf_parent_facts(ly, ky);
        lemma_last_conf_index_facts(lx);
        lemma_last_conf_index_facts(ly);
        assert(py < px) by {
            if px <= py {
                assert forall |k: int| #![trigger ly[k]] 0 <= k < px implies ly[k] == lx[k] by {
                    assert(lx[k] == ds.commit_log[k]);
                    assert(ly[k] == ds.commit_log[k]);
                }
            }
        }
        if py > 0 { assert(lx[py - 1] == ly[py - 1]); assert(is_conf_entry(lx, py)); }
        assert(is_conf_entry(lx, px));
        lemma_first_conf_entry_after(lx, py, px);
        let j = first_conf_entry_after(lx, py, px);
        assert(committed_in(ds, t, lx, j));
        assert(lx[j - 1] == ds.commit_log[j - 1]);
        assert(lx[j - 1].term <= last_term(lx)) by { assert(lx[j - 1].term <= lx[lx.len() - 1].term); }
        lemma_elog_has_committed(ds, t, j);
        assert(ly[j - 1] == lx[j - 1]);
        assert(is_conf_entry(ly, j));
        if j == ky {
            assert forall |k: int| #![trigger ly[k]] 0 <= k < ky implies ly[k] == lx[k] by {
                assert(ly[k] == ds.commit_log[k]);
                assert(lx[k] == ds.commit_log[k]);
            }
        }
    }

    // =====================================================================
    // The bundle, and a leader's commit step as a commit event
    // =====================================================================

    /// The eager transfer bundle from the election bundle.
    pub proof fn lemma_transfer_inv_e_of(ds: RaftDistributedState)
        requires election_inv(ds), conf_eager_of(ds),
        ensures transfer_inv_e(ds),
    {
        reveal(election_inv);
        reveal(transfer_inv_e);
        assert(chain(ds, 0) == init_config_of(ds));
    }

    /// A log whose own-term configuration entries are legal and whose older entries came from
    /// those terms' leaders: all its configuration entries are legal.
    pub proof fn lemma_entries_ok_mixed(ds: RaftDistributedState, lg: Seq<LLogEntry>, t: int)
        requires
            conf_eager_of(ds), EagerOk(ds), TermLogsWellFormed(ds),
            own_entries_ok(ds, lg, t),
            forall |i: int| #![trigger lg[i]] 0 <= i < lg.len() ==> lg[i].term <= t,
            forall |i: int| #![trigger lg[i]] 0 <= i < lg.len() && lg[i].term < t ==> {
                let ti = lg[i].term;
                &&& ds.term_log.dom().contains(ti)
                &&& ds.term_log[ti].len() > i
                &&& prefix_eq(lg, ds.term_log[ti], i + 1)
            },
        ensures entries_ok(ds, lg),
    {
        let cfg0 = init_config_of(ds);
        assert forall |j: int| #![trigger is_conf_entry(lg, j)] is_conf_entry(lg, j) implies entry_ok(ds, lg, j) by {
            let tau = lg[j - 1].term;
            if tau < t {
                let tl = ds.term_log[tau];
                assert(prefix_eq(lg, tl, j));
                assert(tl[j - 1] == lg[j - 1]);
                assert(is_conf_entry(tl, j) && tl[j - 1].term == tau);
                assert(own_entries_ok(ds, tl, tau));
                assert(entry_ok(ds, tl, j));
                lemma_agree_conf(cfg0, lg, tl, j);
                lemma_conf_parent_facts(lg, j);
                lemma_agree_conf(cfg0, lg, tl, conf_parent(lg, j));
            }
        }
    }

    /// The membership facts of the bundle, unfolded.
    pub proof fn lemma_election_inv_eager_facts(ds: RaftDistributedState)
        requires election_inv(ds),
        ensures
            ConfCommitted(ds), EagerOk(ds), ConfEntriesInUniverse(ds), ServerCommitPrefix(ds), ConfIndexOk(ds),
            ConfigsInUniverse(ds),
    {
        reveal(election_inv);
    }

    /// The leaders' term logs and the committed log, unfolded.
    pub proof fn lemma_ei_lot(ds: RaftDistributedState)
        requires election_inv(ds),
        ensures LeadersOwnTermLogs(ds), CommitLogOk(ds), TermLogsWellFormed(ds),
    {
        reveal(election_inv);
        reveal(transfer_inv);
    }

    /// The election records and the leaders' term logs, unfolded.
    pub proof fn lemma_ei_terms(ds: RaftDistributedState)
        requires election_inv(ds),
        ensures TermConfigOk(ds), TermVotersOk(ds), LeadersOwnTermLogs(ds), ConfIndexOk(ds),
    {
        reveal(election_inv);
        reveal(transfer_inv);
    }

    /// More of the bundle, unfolded.
    pub proof fn lemma_election_inv_misc(ds: RaftDistributedState)
        requires election_inv(ds),
        ensures
            CandidatesFrozen(ds), LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), CommitLogOk(ds), TermVotersOk(ds),
            LogTermsMonotonic(ds), ServerCommitPrefix(ds), TermConfigOk(ds), VoteLogsOk(ds), CommitQuorumsOk(ds),
    {
        reveal(election_inv);
        reveal(transfer_inv);
    }

    /// A leader's log, in the eager discipline: the facts a commit event reads.
    /// [S9] A log from leaders whose entries are of terms at most `t`: every configuration entry
    /// but the last was committed by a term at or below `t` (EagerCommitted on the term logs).
    pub proof fn lemma_lfl_conf_committed(ds: RaftDistributedState, log: Seq<LLogEntry>, t: int)
        requires
            conf_eager_of(ds), EagerOk(ds),
            log_from_leaders(ds, log),
            forall |k: int| #![trigger log[k]] 0 <= k < log.len() ==> log[k].term <= t,
        ensures conf_committed_by(ds, t, log),
    {
        reveal(EagerCommitted);
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(log, j1), is_conf_entry(log, j2)]
            is_conf_entry(log, j1) && is_conf_entry(log, j2) && j1 < j2 implies committed_in(ds, t, log, j1) by {
            let tau = log[j2 - 1].term;
            let tl = ds.term_log[tau];
            assert(ds.term_log.dom().contains(tau) && tl.len() > j2 - 1 && prefix_eq(log, tl, j2));
            assert(tl[j1 - 1] == log[j1 - 1] && tl[j2 - 1] == log[j2 - 1]);
            assert(is_conf_entry(tl, j1) && is_conf_entry(tl, j2));
            assert(conf_committed_by(ds, tau, tl));
            assert(committed_in(ds, tau, tl, j1));
            assert(prefix_eq(log, ds.commit_log, j1)) by {
                assert forall |k: int| #![trigger log[k]] 0 <= k < j1 implies log[k] == ds.commit_log[k] by {
                    assert(log[k] == tl[k]);
                }
            }
            if j1 > 0 {
                let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                    ds.term_log.dom().contains(tc) && tc <= tau && j1 <= ds.term_commit[tc];
                assert(tc <= t);
            }
        }
    }

    /// [S9] A server that is not a leader: its log's configuration entries but the last were
    /// committed by a term at or below its current term.
    pub proof fn lemma_server_conf_committed(ds: RaftDistributedState, i: int)
        requires
            election_inv(ds), conf_eager_of(ds),
            0 <= i < ds.num_servers,
            !(ds.server_states[i].role is Leader),
        ensures conf_committed_by(ds, ds.server_states[i].current_term, ds.server_states[i].log),
    {
        reveal(election_inv);
        let s = ds.server_states[i];
        assert(visible_log(ds, i) == s.log);
        assert(log_from_leaders(ds, s.log));
        assert forall |k: int| #![trigger s.log[k]] 0 <= k < s.log.len() implies s.log[k].term <= s.current_term by {
            assert(ds.server_states[i].log[k].term <= ds.server_states[i].current_term);
        }
        lemma_lfl_conf_committed(ds, s.log, s.current_term);
    }

    #[verifier::rlimit(30)]   // [2026-10-28] at the default limit's edge on Verus 0.2026.10.18 (it failed once after unrelated items were added)
    #[verifier::spinoff_prover]
    pub proof fn lemma_leader_event_facts(ds: RaftDistributedState, i: int)
        requires
            election_inv(ds), conf_eager_of(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
        ensures ({
            let s = ds.server_states[i];
            let t = s.current_term;
            let cfg0 = init_config_of(ds);
            &&& ds.term_log.dom().contains(t)
            &&& loaded(s)
            &&& s.config == last_config(cfg0, s.log)
            &&& s.outgoing == last_outgoing(cfg0, s.log)
            &&& s.conf_index == last_conf_index(s.log)
            &&& conf_committed_by(ds, t, s.log)
            &&& terms_monotone(s.log)
            &&& (forall |k: int| #![trigger s.log[k]] 0 <= k < s.log.len() ==> s.log[k].term <= t)
            &&& (forall |k: int| #![trigger s.log[k]] 0 <= k < s.log.len() && s.log[k].term < t ==> {
                    let tk = s.log[k].term;
                    &&& ds.term_log.dom().contains(tk)
                    &&& ds.term_log[tk].len() > k
                    &&& prefix_eq(s.log, ds.term_log[tk], k + 1)
                })
            &&& own_entries_ok(ds, s.log, t)
            &&& entries_ok(ds, s.log)
            &&& conf_entries_in_universe(s.log, ds.num_servers)
            &&& ds.term_commit[t] <= s.commit_index
            &&& prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int)
            &&& (forall |k: int| #![trigger s.log[k]] ds.term_log[t].len() <= k < s.log.len() ==> s.log[k].term == t)
            &&& (ds.term_barrier.dom().contains(t) ==> ds.term_barrier[t].commit <= ds.term_commit[t])
            &&& s.config.subset_of(Set::<int>::range(0, ds.num_servers))
            &&& s.outgoing.subset_of(Set::<int>::range(0, ds.num_servers))
        }),
    {
        lemma_election_inv_eager_facts(ds);
        lemma_election_inv_log_facts(ds);
        let s = ds.server_states[i];
        let t = s.current_term;
        let cfg0 = init_config_of(ds);
        assert(conf_srv_ok(cfg0, conf_eager_of(ds), s));
        assert(loaded(s));
        assert(ds.term_log.dom().contains(t));
        if ds.term_barrier.dom().contains(t) { assert(barrier_rec(ds, t)); }
        assert(terms_monotone(s.log)) by {
            assert forall |j: int, k: int| #![trigger s.log[j], s.log[k]] 0 <= j <= k < s.log.len() implies s.log[j].term <= s.log[k].term by {
                assert(ds.server_states[i].log[j].term <= ds.server_states[i].log[k].term);
            }
        }
        assert forall |k: int| #![trigger s.log[k]] 0 <= k < s.log.len() implies s.log[k].term <= t by {
            assert(ds.server_states[i].log[k].term <= ds.server_states[i].current_term);
        }
        let vis = visible_log(ds, i);
        assert(log_from_leaders(ds, vis));
        assert(vis == s.log.take(ds.term_log[t].len() as int));
        assert forall |k: int| #![trigger s.log[k]] 0 <= k < s.log.len() && s.log[k].term < t implies {
            let tk = s.log[k].term;
            &&& ds.term_log.dom().contains(tk)
            &&& ds.term_log[tk].len() > k
            &&& prefix_eq(s.log, ds.term_log[tk], k + 1)
        } by {
            assert(k < ds.term_log[t].len());
            assert(vis[k] == s.log[k]);
            let tk = s.log[k].term;
            assert(prefix_eq(vis, ds.term_log[tk], k + 1));
            assert forall |m: int| #![trigger s.log[m]] 0 <= m < k + 1 implies s.log[m] == ds.term_log[tk][m] by {
                assert(vis[m] == s.log[m]);
            }
        }
        assert(own_entries_ok(ds, s.log, t));
        lemma_entries_ok_mixed(ds, s.log, t);
        reveal(EagerCommitted);   // [S9] the leader's clause
        assert(conf_committed_by(ds, t, s.log));
        lemma_last_conf_index_facts(s.log);
        lemma_fold_config_flat(cfg0, s.log, s.conf_index, s.log.len() as int);
        lemma_last_config_whole(cfg0, s.log);
    }

    /// The transfer of a leader's commit step, eager: on the records with the committed
    /// position published, the step is a commit event, and every later recorded term holds it.
    pub proof fn lemma_advance_commit_transfer_e(ds: RaftDistributedState, i: int, nci: int, q: Set<int>)
        requires
            election_inv(ds), conf_eager_of(ds), ResponsesAgree(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            ds.server_states[i].commit_index < nci <= ds.server_states[i].log.len(),
            ds.server_states[i].log[nci - 1].term == ds.server_states[i].current_term,
            is_quorum_of(q, ds.server_states[i].config, ds.server_states[i].outgoing),
            forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers
                && replicated(ds, ds.server_states[i].current_term, nci, w),
        ensures ({
            let s = ds.server_states[i];
            forall |u: int| #![trigger ds.term_log.dom().contains(u)]
                ds.term_log.dom().contains(u) && u > s.current_term ==> prefix_eq(ds.term_log[u], s.log, nci)
        }),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let cfg0 = init_config_of(ds);
        lemma_leader_event_facts(ds, i);
        lemma_transfer_inv_e_of(ds);
        let old = ds.term_log[t].len() as int;
        let pub_log = s.log.take(if nci > old { nci } else { old });
        // the extension's preconditions: the leader's own entries, legal and in the universe
        assert(ext_pre(ds, t, pub_log)) by {
            assert forall |k: int| #![trigger pub_log[k]] 0 <= k < old implies pub_log[k] == ds.term_log[t][k] by {
                assert(pub_log[k] == s.log[k]);
            }
            assert forall |k: int| #![trigger pub_log[k]] old <= k < pub_log.len() implies pub_log[k].term == t by {
                assert(pub_log[k] == s.log[k]);
            }
        }
        assert(own_entries_ok(ds, pub_log, t)) by {
            assert forall |j: int| #![trigger is_conf_entry(pub_log, j)] is_conf_entry(pub_log, j) && pub_log[j - 1].term == t
                implies entry_ok(ds, pub_log, j) by {
                assert(pub_log[j - 1] == s.log[j - 1]);
                assert(is_conf_entry(s.log, j));
                assert(entry_ok(ds, s.log, j));
                assert(prefix_eq(pub_log, s.log, j)) by {
                    assert forall |k: int| #![trigger pub_log[k]] 0 <= k < j implies pub_log[k] == s.log[k] by {}
                }
                lemma_agree_conf(cfg0, pub_log, s.log, j);
                lemma_conf_parent_facts(pub_log, j);
                lemma_agree_conf(cfg0, pub_log, s.log, conf_parent(pub_log, j));
            }
        }
        assert(conf_entries_in_universe(pub_log, ds.num_servers)) by {
            assert forall |k: int| #![trigger pub_log[k]] 0 <= k < pub_log.len() implies change_in_universe_n(pub_log[k].change, ds.num_servers) by {
                assert(pub_log[k] == s.log[k]);
            }
        }
        let dsE = ext_state(ds, t, pub_log);
        lemma_ext_fields(ds, t, pub_log);
        lemma_ext_extend(ds, t, pub_log);
        crate::protocol::RaftOR::refinement_proof::eager_induction::lemma_cc_take(ds, t, s.log, pub_log.len() as int);   // [S9]
        lemma_ext_transfer_inv_e(ds, t, pub_log);
        lemma_advance_event_e(ds, i, nci, q, pub_log);
        assert forall |u: int| #![trigger ds.term_log.dom().contains(u)]
            ds.term_log.dom().contains(u) && u > t implies prefix_eq(ds.term_log[u], s.log, nci) by {
            assert(dsE.term_log.dom().contains(u));
            lemma_transfer_e(dsE, t, nci, q, s.log, u);
            assert(dsE.term_log[u] == ds.term_log[u]);
            assert forall |k: int| #![trigger ds.term_log[u][k]] 0 <= k < nci implies ds.term_log[u][k] == s.log[k] by {
                assert(ds.term_log[u][k] == pub_log[k]);
            }
        }
    }


    /// The commit step as a commit event on the records extended by its published log.
    proof fn lemma_advance_event_e(ds: RaftDistributedState, i: int, nci: int, q: Set<int>, pub_log: Seq<LLogEntry>)
        requires
            election_inv(ds), conf_eager_of(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            ds.server_states[i].commit_index < nci <= ds.server_states[i].log.len(),
            ds.server_states[i].log[nci - 1].term == ds.server_states[i].current_term,
            is_quorum_of(q, ds.server_states[i].config, ds.server_states[i].outgoing),
            forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers
                && replicated(ds, ds.server_states[i].current_term, nci, w),
            ({
                let s = ds.server_states[i];
                let t = s.current_term;
                let old = ds.term_log[t].len() as int;
                pub_log == s.log.take(if nci > old { nci } else { old })
            }),
            ext_pre(ds, ds.server_states[i].current_term, pub_log),
        ensures ({
            let s = ds.server_states[i];
            let t = s.current_term;
            let dsE = ext_state(ds, t, pub_log);
            &&& event_shape(dsE, t, nci, q, s.log)
            &&& (forall |w: int| #[trigger] q.contains(w) ==> replicated(dsE, t, nci, w))
        }),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let cfg0 = init_config_of(ds);
        lemma_leader_event_facts(ds, i);
        let dsE = ext_state(ds, t, pub_log);
        lemma_ext_fields(ds, t, pub_log);
        lemma_ext_extend(ds, t, pub_log);
        lemma_ext_grow(ds, t, pub_log);

        // the commit step is a commit event on the extended records
        lemma_election_inv_eager_facts(ds);
        assert(0 <= s.commit_index);
        let old = ds.term_log[t].len() as int;
        let m = if nci > old { nci } else { old };
        assert(old <= s.log.len());
        assert(0 <= m <= s.log.len());
        assert(pub_log == s.log.take(m));
        assert(pub_log.len() == m);
        assert(dsE.term_log[t] == pub_log);
        assert(s.log.take(m)[nci - 1] == s.log[nci - 1]);
        assert(pub_log[nci - 1] == s.log[nci - 1]);
        assert(prefix_eq(s.log, pub_log, nci)) by {
            assert forall |k: int| #![trigger s.log[k]] 0 <= k < nci implies s.log[k] == pub_log[k] by {
                assert(s.log.take(m)[k] == s.log[k]);
            }
        }
        assert(quorum_ok(q, last_config(cfg0, s.log), last_outgoing(cfg0, s.log)));
        lemma_conf_committed_by_grow(ds, dsE, t, s.log);
        lemma_entries_ok_grow(ds, dsE, s.log);
        assert forall |k: int| #![trigger s.log[k]] 0 <= k < s.log.len() && s.log[k].term < t implies {
            let tk = s.log[k].term;
            &&& dsE.term_log.dom().contains(tk)
            &&& dsE.term_log[tk].len() > k
            &&& prefix_eq(s.log, dsE.term_log[tk], k + 1)
        } by {
            let tk = s.log[k].term;
            assert(dsE.term_log[tk] == ds.term_log[tk]);
        }
        assert(init_config_of(dsE) == cfg0);
        assert(event_shape(dsE, t, nci, q, s.log));
        assert forall |w: int| #[trigger] q.contains(w) implies replicated(dsE, t, nci, w) by {
            assert(replicated(ds, t, nci, w));
            if exists |m: int| #![trigger success_response(ds, t, m, w)] m >= nci && success_response(ds, t, m, w) {
                let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= nci && success_response(ds, t, m, w);
                let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                    &&& success && term == t && follower == w && match_index == m
                };
                assert(dsE.network.contains(p));
                assert(success_response(dsE, t, m, w));
            }
        }
    }

} // verus!

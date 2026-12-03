//! [CS-3] The paper's IOMatch, the output half, for a commit's reply: a commit that succeeds at its transaction's
//! primary's store leaves the transaction committed there at the request's commit timestamp, so the reply's status is the
//! store's (`store::Reply::Status`, recorded with its `ObserveStatus` segment by the hosts).
//!
//! The case that needs care is TiKV's commit meeting the transaction's own pessimistic lock: the original removes the
//! lock, commits nothing and returns success (`actions/commit.rs`; findings.md T-3, the second variant). [fix T-3] At the
//! primary the fixed commit removes it only for a transaction committed there (`commit_outcome`), and a locker has no
//! record on its key (`store_facts`), so the case does not arise; before the fix it was excluded by the store's
//! `prim_lock_live` and the spec's `pess_wf`.

use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay, primary_home};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, axiom_kid, axiom_kof};
use crate::ports::tikv::surface::views::{MvccView, key_same, lock_at, write_at, has_version};
use crate::ports::tikv::surface::couple::{couple, store_facts, view_after, commit_chain, commit_outcome, installs, mine,
    is_pess_lock, lemma_commit_batch_view, commit_view, commit_bytes};
use crate::ports::tikv::surface::store::store_inv;
use crate::ports::tikv::surface::compose_bridge::{store_composed, lemma_run_wf, run_wf, run_wf_reply, lemma_run_wf_reply, authorized,
    ticketed, prim_authorized, prim_log};
use crate::ports::tikv::surface::ready::{cmd_stable, cmd_keys, log_frame, commit_static};
use crate::ports::tikv::surface::drivers::commit_evidence;
use crate::ports::tikv::surface::effects::{effect_cert, effect_ok, keys_carried};
use crate::ports::tikv::storage::txn::commands::{Command, Commit, WriteResult};
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock};
use vstd::iset::ISet;
use crate::protocol::TiKV::ghost_log::{action_seg, lemma_action_seg, log_inv, fully_closed};
use crate::ports::tikv::surface::compose_bridge::{observe_label, lemma_observe_composed, begun};
use crate::ports::tikv::surface::couple::decided_at;
use crate::ports::tikv::surface::store::{Reply, reply_matched};
use crate::ports::tikv::surface::segments::{extends, lemma_action_seg_extends};
use crate::ports::tikv::surface::onepc::onepc_prims_ok;
use crate::protocol::TiKV::ghost_log::Proj;
use crate::ports::tikv::surface::ready::cmd_ready;

verus! {

broadcast use axiom_kid, axiom_kof, crate::ports::tikv::surface::state_match::lemma_couple_format;

/// [CS-3] A commit's success at its transaction's primary's store: after the effect the transaction is committed there at
/// the request's commit timestamp. Either the request's evidence already authorized the commit (a secondary of the
/// request, or a decided transaction: `commit_auth`, kept by the effect's frame), or the request is the primary alone,
/// whose record is in the view after the batch — a commit record written, or the transaction's own found — which the
/// Couple turns into `installed`, and the spec's `wf` into the commit at the ticket.
pub proof fn lemma_commit_reply(cfg: TCfg, si: int, h: Seq<Entry>, vn: MvccView, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch: Seq<int>,
    dom: ISet<u64>, c: Commit, v0: MvccView, wr: WriteResult, log1: Seq<Entry>, sch1: Seq<int>)
    requires
        store_inv(cfg, si, h, vn), store_composed(cfg, si, h, env, others, sch),
        cmd_stable(cfg, si, h, env, others, Command::Commit(c)),
        keys_carried(Command::Commit(c), v0, vn, dom),
        effect_cert(Command::Commit(c), v0, wr),
        effect_ok(cfg, si, h, vn, env, others, sch, dom, Command::Commit(c), wr, log1, sch1),
        primary_home(cfg, c.lock_ts.0 as int) == si, c.keys@.len() > 0,
    ensures
        replay(log1).commits.dom().contains(c.lock_ts.0 as int) && replay(log1).commits[c.lock_ts.0 as int] == c.commit_ts.0 as int,
{
    let t = c.lock_ts.0 as int;
    let cts = c.commit_ts.0 as int;
    let keys = c.keys@;
    let p = cfg.c[t].primary;
    let s0 = replay(h);
    let s1 = replay(log1);
    let v1 = view_after(vn, wr.to_be_write.modifies@);
    assert(commit_static(cfg, si, c) && commit_evidence(cfg, si, h, env, others, c));
    assert(store_inv(cfg, si, log1, v1) && store_composed(cfg, si, log1, env, others, sch1));
    lemma_run_wf(cfg, si, h, env, others, sch);
    lemma_run_wf(cfg, si, log1, env, others, sch1);
    lemma_run_wf_reply(cfg, si, log1, env, others, sch1);
    assert(prim_log(cfg, si, h, env, others, t) == h);
    if exists|j: int| 0 <= j < keys.len() && kid(#[trigger] keys[j].0@) != p {
        // a secondary of the request: the primary's commit authorized it, at this store
        let j = choose|j: int| 0 <= j < keys.len() && kid(#[trigger] keys[j].0@) != p;
        assert(prim_authorized(cfg, si, h, env, others, t, cts));
        assert(authorized(h, t, cts));
        assert(s0.commit_auth.dom().contains(t));
        assert(log_frame(s0, s1, Command::Commit(c)));
        assert(s1.commit_auth.dom().contains(t) && s1.commit_auth[t] == cts);
        assert(store_facts(cfg, si, s1));
    } else {
        // the request is the transaction's primary alone (the keys are distinct)
        assert(kid(keys[0].0@) == p);
        let kb = keys[0].0@;
        assert(kof(p) == kb);
        assert(cfg.c[t].keys.contains(p));
        assert(mine(cfg, si, p));
        assert(cmd_keys(Command::Commit(c))[0] == keys[0]);
        assert(key_same(v0, vn, kb));
        lemma_run_wf_reply(cfg, si, h, env, others, sch);
        // the evidence: a decided transaction is authorized already; else the TSO's ticket
        if s0.decided.dom().contains(t) {
            assert(s0.commit_auth.dom().contains(t) && s0.commit_auth[t] == s0.decided[t]);
            assert(s0.decided[t] == cts);
            assert(log_frame(s0, s1, Command::Commit(c)));
            assert(s1.commit_auth.dom().contains(t) && s1.commit_auth[t] == cts);
            assert(store_facts(cfg, si, s1));
        } else {
            assert(ticketed(env, t, cts));
            let (states, outs) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                #[trigger] commit_chain(v0, keys, c.lock_ts, c.commit_ts, states, outs) && wr.to_be_write.modifies@ == states.last().modifies@;
            assert(commit_chain(v0, keys, c.lock_ts, c.commit_ts, states, outs));
            let j0: int = 0;
            assert(commit_outcome(v0, keys[j0].0@, c.lock_ts, c.commit_ts, states[j0], states[j0 + 1], outs[j0])); // the chain's step 0
            assert(states[j0 + 1] == states[1]);
            assert(commit_outcome(v0, kb, c.lock_ts, c.commit_ts, states[0], states[1], outs[0]));
            assert(states.last() == states[1]);
            // the primary's record in the view after the batch
            let wc: int = if outs[0] is None {
                let c2 = choose|c2: int| #[trigger] installs(v0, kb, t, c2);
                assert(states[1] == states[0]);
                assert(wr.to_be_write.modifies@.len() == 0);
                assert(v1 == vn);
                assert(has_version(vn, kb, c2) && write_at(vn, kb, c2) == write_at(v0, kb, c2));
                assert(installs(v1, kb, t, c2));
                c2
            } else {
                let lock = lock_at(v0, kb).unwrap();
                assert(lock_at(vn, kb) == lock_at(v0, kb));
                if is_pess_lock(lock) {
                    // [fix T-3] the transaction's own pessimistic lock at its primary: the commit removes it only for a
                    // transaction committed there (`commit_outcome`), and a locker has no record on its key
                    // (`store_facts`) — excluded
                    assert(couple(cfg, si, vn, s0));
                    assert(lock_at(v0, kb) is Some && lock.ts == c.lock_ts);
                    assert(lock_at(vn, kof(p)) == Some(lock));
                    assert(lock_at(vn, kof(p)) is Some);
                    assert(s0.locks.dom().contains(p));
                    assert(s0.locks[p] == crate::ports::tikv::surface::couple::lock_txn(lock_at(vn, kof(p)).unwrap()));
                    assert(s0.locks[p] == t);
                    assert(crate::ports::tikv::surface::codec::enc_key(lock.primary@) == kof(p));
                    let c2 = choose|c2: int| #[trigger] installs(v0, kb, t, c2);
                    assert(has_version(vn, kb, c2) && write_at(vn, kb, c2) == write_at(v0, kb, c2));
                    assert(installs(vn, kof(p), t, c2));
                    assert(s0.installed.dom().contains((t, p)));
                    assert(store_facts(cfg, si, s0));
                    assert(false);
                }
                lemma_commit_batch_view(vn, states[0].modifies@, states[1].modifies@, kb, cts);
                assert(view_after(vn, states[0].modifies@) == vn);
                assert(v1 == commit_view(vn, kb, cts, commit_bytes(states[0].modifies@, states[1].modifies@)));
                assert(has_version(v1, kb, cts));
                assert(installs(v1, kb, t, cts));
                cts
            };
            // the Couple after the effect: installed at the primary, so committed (`wf`), at the ticket
            assert(couple(cfg, si, v1, s1));
            assert(installs(v1, kof(p), t, wc));
            assert(s1.installed.dom().contains((t, p)));
            assert(run_wf_reply(cfg, si, log1, env, others));
            assert(s1.commits.dom().contains(t));
            assert(run_wf(cfg, si, log1, env, others));
        }
    }
}

/// [CS-3] The status reply of a commit at its transaction's primary's store, `t` committed there at `cts`: the
/// `ObserveStatus` segment appended keeps the store's run (`lemma_observe_composed`) and moves the commit authority alone
/// (`t` gains it at its commit; an authority already held is the commit's, `store_facts`), so the scheduler's store
/// value follows (`ghost_store_decide`'s frame); the reply is matched by the segment.
pub proof fn lemma_commit_observe(cfg: TCfg, si: int, log1: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch1: Seq<int>,
    v1: MvccView, t: int, cts: int)
    requires
        store_composed(cfg, si, log1, env, others, sch1), store_inv(cfg, si, log1, v1), onepc_prims_ok(cfg, replay(log1)),
        tx_known(cfg, t), primary_home(cfg, t) == si, begun(env, t),
        replay(log1).commits.dom().contains(t) && replay(log1).commits[t] == cts,
    ensures ({
        let log2 = action_seg(cfg, log1, observe_label(t));
        &&& store_inv(cfg, si, log2, v1) && store_composed(cfg, si, log2, env, others, sch1.push(0)) && onepc_prims_ok(cfg, replay(log2))
        &&& extends(log1, log2)
        &&& replay(log2).abort_auth == replay(log1).abort_auth
        &&& forall|u: int, c2: int| #[trigger] authorized(log1, u, c2) ==> authorized(log2, u, c2)
        &&& forall|u: int, c2: int| #[trigger] decided_at(replay(log1), u, c2) ==> decided_at(replay(log2), u, c2)
        &&& replay(log2).fence == replay(log1).fence && replay(log2).mins == replay(log1).mins && replay(log2).locks == replay(log1).locks
        &&& replay(log2) == (Proj { commit_auth: replay(log2).commit_auth, ..replay(log1) })
        &&& reply_matched(log2, Reply::Status { txn: t, cts, at: log2.len() as int })
    }),
{
    let label = observe_label(t);
    let log2 = action_seg(cfg, log1, label);
    let s1 = replay(log1);
    lemma_observe_composed(cfg, si, log1, env, others, sch1, v1, t);
    crate::ports::tikv::surface::compose_bridge::lemma_env_cert(cfg, si, log1, env, others, sch1);
    assert(log_inv(cfg, si, log1) && fully_closed(log1));
    lemma_action_seg(cfg, si, log1, label);
    let s2 = replay(log2);
    assert(s2 == crate::protocol::TiKV::ghost_log::local_apply(cfg, s1, label.ev, label.action));
    assert(s2.commit_auth == s1.commit_auth.insert(t, s1.commits[t]));
    assert(s2.abort_auth == s1.abort_auth && s2.decided == s1.decided && s2.mins == s1.mins);
    assert(store_facts(cfg, si, s1));
    assert forall|u: int, c2: int| #[trigger] authorized(log1, u, c2) implies authorized(log2, u, c2) by {
        if u == t { assert(s1.commit_auth[t] == s1.commits[t]); }
    }
    assert forall|u: int, c2: int| #[trigger] decided_at(s1, u, c2) implies decided_at(s2, u, c2) by {}
    lemma_action_seg_extends(cfg, log1, label);
    assert(log2[log2.len() - 1] == Entry::Close(label));
    assert(log2.take(log2.len() as int) =~= log2);
    assert(authorized(log2, t, cts));
}

/// [DS-W6] The status segment of any begun transaction at its primary's store, committed, rolled back or neither
/// (`lemma_commit_observe` without the commit): the history gains `ObserveStatus{t}`; the projection moves in the two
/// authorities alone, and both only grow. After a rollback at the primary the segment is what tells `Aborted`
/// (`msg_spec::reps_after`).
pub proof fn lemma_status_observe(cfg: TCfg, si: int, log1: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sch1: Seq<int>,
    v1: MvccView, t: int)
    requires
        store_composed(cfg, si, log1, env, others, sch1), store_inv(cfg, si, log1, v1), onepc_prims_ok(cfg, replay(log1)),
        tx_known(cfg, t), primary_home(cfg, t) == si, begun(env, t),
    ensures ({
        let log2 = action_seg(cfg, log1, observe_label(t));
        &&& store_inv(cfg, si, log2, v1) && store_composed(cfg, si, log2, env, others, sch1.push(0)) && onepc_prims_ok(cfg, replay(log2))
        &&& extends(log1, log2)
        &&& forall|u: int| #[trigger] replay(log1).abort_auth.contains(u) ==> replay(log2).abort_auth.contains(u)
        &&& forall|u: int, c2: int| #[trigger] authorized(log1, u, c2) ==> authorized(log2, u, c2)
        &&& forall|u: int, c2: int| #[trigger] decided_at(replay(log1), u, c2) ==> decided_at(replay(log2), u, c2)
        &&& replay(log2).fence == replay(log1).fence && replay(log2).mins == replay(log1).mins && replay(log2).locks == replay(log1).locks
        &&& replay(log2) == (Proj { commit_auth: replay(log2).commit_auth, abort_auth: replay(log2).abort_auth, ..replay(log1) })
        &&& (replay(log1).aborted.contains(t) && !replay(log1).commits.dom().contains(t) ==> replay(log2).abort_auth.contains(t))
    }),
{
    let label = observe_label(t);
    let log2 = action_seg(cfg, log1, label);
    let s1 = replay(log1);
    lemma_observe_composed(cfg, si, log1, env, others, sch1, v1, t);
    crate::ports::tikv::surface::compose_bridge::lemma_env_cert(cfg, si, log1, env, others, sch1);
    assert(log_inv(cfg, si, log1) && fully_closed(log1));
    lemma_action_seg(cfg, si, log1, label);
    let s2 = replay(log2);
    assert(s2 == crate::protocol::TiKV::ghost_log::local_apply(cfg, s1, label.ev, label.action));
    assert(store_facts(cfg, si, s1));
    assert forall|u: int, c2: int| #[trigger] authorized(log1, u, c2) implies authorized(log2, u, c2) by {
        if u == t && s1.commits.dom().contains(t) { assert(s1.commit_auth[t] == s1.commits[t]); }
    }
    assert forall|u: int, c2: int| #[trigger] decided_at(s1, u, c2) implies decided_at(s2, u, c2) by {}
    lemma_action_seg_extends(cfg, log1, label);
}

/// [DS-W6] The status segment of a transaction that holds the abort authority after it, and no commit, tells `Aborted`:
/// it is the last segment of the history, so a step that appended it has the reply in its told record
/// (`store::told_since`, whatever history the step started from that the segment is past).
pub proof fn lemma_status_tells_aborted(cfg: TCfg, log1: Seq<Entry>, t: int)
    requires ({
        let log2 = action_seg(cfg, log1, observe_label(t));
        replay(log2).abort_auth.contains(t) && !replay(log2).commit_auth.dom().contains(t)
    }),
    ensures ({
        let log2 = action_seg(cfg, log1, observe_label(t));
        let k = crate::protocol::ghost_log_compose::nsegs::<crate::protocol::TiKV::ghost_log::TikvP>(log1);
        &&& crate::ports::tikv::surface::store::seg_tells(log2, k, crate::protocol::TiKV::msg_spec::Rep::Aborted { txn: t })
        &&& forall|h: Seq<Entry>| crate::protocol::ghost_log_compose::nsegs::<crate::protocol::TiKV::ghost_log::TikvP>(h) <= k ==>
                (#[trigger] crate::ports::tikv::surface::store::told_since(h, log2)).contains(crate::protocol::TiKV::msg_spec::Rep::Aborted { txn: t })
    }),
{
    let label = observe_label(t);
    let log2 = action_seg(cfg, log1, label);
    let k = crate::protocol::ghost_log_compose::nsegs::<crate::protocol::TiKV::ghost_log::TikvP>(log1);
    crate::protocol::TiKV::t0_instance::lemma_action_seg_boundaries(cfg, log1, label);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<crate::protocol::TiKV::ghost_log::TikvP>(log1);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<crate::protocol::TiKV::ghost_log::TikvP>(log2);
    lemma_action_seg_extends(cfg, log1, label);
    assert(crate::protocol::ghost_log_compose::seg_hi::<crate::protocol::TiKV::ghost_log::TikvP>(log2, k) == log2.len());
    assert(log2[log2.len() - 1] == Entry::Close(label));
    assert(crate::protocol::ghost_log_compose::seg_label::<crate::protocol::TiKV::ghost_log::TikvP>(log2, k) == label);
    assert(log2.take(log2.len() as int) =~= log2);
    assert(crate::protocol::ghost_log_compose::seg_post_from::<crate::protocol::TiKV::ghost_log::TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), log2, k) == replay(log2));
    assert(crate::ports::tikv::surface::store::seg_tells(log2, k, crate::protocol::TiKV::msg_spec::Rep::Aborted { txn: t }));
}

/// [CS-3] A live command's readiness in the sequential host survives the `ObserveStatus` of a committed transaction: the
/// projection gains a commit authority and nothing else, and readiness reads the authority positively (the evidence of a
/// secondary's commit).
pub proof fn lemma_ready_observe(cfg: TCfg, si: int, log0: Seq<Entry>, log1: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, x: Command)
    requires
        cmd_ready(cfg, si, log0, env, others, x),
        // [DS-W6] the two authorities move, the abort authority growing
        replay(log1) == (Proj { commit_auth: replay(log1).commit_auth, abort_auth: replay(log1).abort_auth, ..replay(log0) }),
        forall|u: int| #[trigger] replay(log0).abort_auth.contains(u) ==> replay(log1).abort_auth.contains(u),
        forall|t: int, c: int| #[trigger] authorized(log0, t, c) ==> authorized(log1, t, c),
    ensures cmd_ready(cfg, si, log1, env, others, x),
{
    let s0 = replay(log0);
    let s1 = replay(log1);
    assert(s1.installed == s0.installed && s1.rollback == s0.rollback && s1.fence == s0.fence && s1.locks == s0.locks
        && s1.mins == s0.mins && s1.commits == s0.commits && s1.aborted == s0.aborted
        && s1.decided == s0.decided && s1.pess == s0.pess && s1.cp == s0.cp && s1.lock_min == s0.lock_min);
    // the evidence: `lemma_stable_decide`'s frame (the authority only grows)
    crate::ports::tikv::surface::ready::lemma_stable_of_ready(cfg, si, log0, env, others, x);
    assert forall|t: int, c: int| #[trigger] decided_at(s0, t, c) implies decided_at(s1, t, c) by {}
    crate::ports::tikv::storage::txn::sched_store::lemma_stable_decide(cfg, si, log0, log1, env, others, x);
    // the freshness: the fields it reads are the history's before
    match x {
        Command::Commit(c) => {
            assert forall|j: int| 0 <= j < c.keys@.len() implies
                crate::ports::tikv::surface::couple::fresh_at(s1, kid((#[trigger] c.keys@[j]).0@), c.commit_ts.0 as int) by {
                assert(crate::ports::tikv::surface::couple::fresh_at(s0, kid(c.keys@[j].0@), c.commit_ts.0 as int));
            }
        },
        _ => {},
    }
}

} // verus!

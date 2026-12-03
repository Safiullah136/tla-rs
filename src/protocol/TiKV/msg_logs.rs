//! [DS-M6c] The nodes' logs form a behaviour of the specification with messages (docs/ghost-log/tikv/dist-spec.md
//! §7.15).
//!
//! `dist_spec::theorem_logs_dist_behavior` reads certified logs under an admitted schedule as a behaviour of the
//! distributed specification, where a store's evidence is a premise of the step (`ev_ok`). Here the same logs and the
//! same schedule are read as a behaviour of `msg_spec.rs`, where a store acts on a request and the evidence is what the
//! request carries:
//!
//! * an environment segment is an `Env` step;
//! * a store's segment is two steps: `Send` of the request its label answers (`msgs::req_of`), then `Handle` of it.
//!
//! What has to be shown is that the request may be sent where the segment falls (`can_send`): the client's guard, at
//! the environment node's state and the replies sent so far. It follows from the evidence the schedule admits: a begun
//! transaction and an issued snapshot are the environment node's own state; a ticket is among the commit timestamps
//! issued (`tickets_issued`); a commit told by the primary was told in a reply, because the only step of the slice that
//! tells one is the status reply (`slice_inv`).
//!
//! The `Send` is placed right before its `Handle`. The client's real send was earlier (`surface/msg_run.rs`,
//! `theorem_recv_sent`), and its guard held of the client's own state then (`client_ok`); the guard is of facts that
//! stay true, so it holds where the segment falls too, which is what is proved here from the schedule.
//!
//! Scope: the first slice (`run::slice_run`), as the run theorem.
use vstd::prelude::*;
use super::model::*;
use super::ghost_log::*;
use super::compose::*;
use super::run::{slice_label, slice_run};
use super::dist_spec::*;
use super::msg_spec::*;
use super::msg_locks::*;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;

verus! {

/// What the slice's behaviours keep beyond `msg_inv`: a commit the primary told was told in a reply (the status reply
/// is the slice's only step that tells one); no async prewrite was requested.
pub open spec fn slice_inv(cfg: TCfg, ms: MsgState) -> bool {
    &&& forall|t: int| #[trigger] abs(cfg, ms.ds).commit_auth.dom().contains(t) ==>
        ms.reps.contains(Rep::Committed { txn: t, ts: abs(cfg, ms.ds).commit_auth[t] })
    &&& forall|t: int| !#[trigger] async_req(ms.reqs, t)
}

/// The state after a client sent `m`.
pub open spec fn sent(ms: MsgState, m: Req) -> MsgState {
    MsgState { reqs: ms.reqs.insert(m), ..ms }
}

/// The state after store `i` handled a request by action `a`, the nodes then `ds_`.
pub open spec fn handled(ms: MsgState, ds_: DistState, i: int, a: Action) -> MsgState {
    MsgState { ds: ds_, reps: reps_after(ms.reps, a, node_at(ds_, i)), ..ms }
}

/// The state after the environment node's action `a`, the nodes then `ds_`.
pub open spec fn env_done(ms: MsgState, ds_: DistState, a: Action) -> MsgState {
    MsgState { ds: ds_, issued: issued_after(ms.issued, a), ..ms }
}

/// The `Handle` step of a store's label.
pub open spec fn handle_of(i: int, lab: TLabel) -> MsgLabel {
    MsgLabel::Handle { node: i, req: req_of(lab)->Some_0, action: lab.action, ev: lab.ev }
}

/// A STORE'S STEP OF THE SLICE, BY MESSAGE: the request its label answers may be sent where the step falls, and the
/// step is the `Handle` of it.
pub proof fn lemma_slice_store_step(cfg: TCfg, ms: MsgState, ds_: DistState, dl: DistLabel)
    requires
        tcfg_ok(cfg), msg_inv(cfg, ms), slice_inv(cfg, ms),
        is_store(cfg, dl.node),
        dist_step(cfg, ms.ds, ds_, dl),
        slice_label(TLabel { action: dl.action, ev: dl.ev }),
    ensures ({
        let lab = TLabel { action: dl.action, ev: dl.ev };
        let m = req_of(lab)->Some_0;
        let mid = sent(ms, m);
        let post = handled(mid, ds_, dl.node, dl.action);
        &&& req_of(lab) is Some
        &&& msg_step(cfg, ms, mid, MsgLabel::Send(m))
        &&& msg_step(cfg, mid, post, handle_of(dl.node, lab))
        &&& msg_inv(cfg, post)
        &&& slice_inv(cfg, post)
    }),
{
    let lab = TLabel { action: dl.action, ev: dl.ev };
    let i = dl.node;
    let a = dl.action;
    let g = global(cfg, ms.ds);
    let s = node_at(ms.ds, i);
    let s_ = node_at(ds_, i);
    reveal(req_of);
    assert(local_cert(cfg, i, s, s_, lab));
    assert(ev_ok(cfg, g, lab));
    assert(req_of(lab) is Some);
    let m = req_of(lab)->Some_0;
    let mid = sent(ms, m);
    let post = handled(mid, ds_, i, a);
    lemma_global_chars(cfg, ms.ds);
    theorem_dist_step(cfg, ms.ds, ds_, dl);
    let g_ = global(cfg, ds_);
    assert(enabled(cfg.c, g, a) && g_ == apply(cfg.c, g, a));
    assert(s == ms.ds.stores[i]);

    // the request may be sent
    assert(can_send(cfg, ms, m)) by {
        match a {
            Action::Prewrite { txn: t, .. } => { assert(g.lower.dom().contains(t)); },
            Action::ObserveStatus { txn: t } => { assert(g.lower.dom().contains(t)); },
            Action::ReadKey { read: r } => { assert(g.snapshots.contains(r.ts)); },
            Action::CommitPrimary { txn: t } => {
                let ts = lab.ev.ticket->Some_0;
                assert(g.lower.dom().contains(t));
                assert(g.tickets.dom().contains(t) && g.tickets[t] == ts);
                if g.async_decided.contains(t) {
                    // a decided transaction is committed; the primary's store has no commit of it
                    assert(wf(cfg.c, g));
                    assert(authority_sound(g));
                    assert(g.commit_auth.dom().contains(t));
                    assert(g.commits.dom().contains(t));
                    assert(false);
                }
                assert(tickets_issued(g, ms.issued));
                assert(ms.issued.contains((t, ts)));
                assert(m == (Req::Commit { txn: t, ts }));
            },
            Action::ResolveCommit { txn: t, key: k } => {
                let v = lab.ev.commit->Some_0;
                assert(g.commit_auth.dom().contains(t) && g.commit_auth[t] == v);
                assert(ms.reps.contains(Rep::Committed { txn: t, ts: v }));
                assert(m == (Req::CommitKey { txn: t, ts: v, key: k }));
            },
            _ => { assert(false); },
        }
    }
    assert(msg_step(cfg, ms, mid, MsgLabel::Send(m)));
    theorem_msg_step(cfg, ms, mid, MsgLabel::Send(m));

    // the step is the `Handle` of it
    lemma_req_of(cfg, lab);
    assert(sp_promise(abs(cfg, mid.ds), lab));
    assert(handle_local(cfg, node_at(mid.ds, i), a, lab.ev));
    assert(node_action(cfg, i, node_at(mid.ds, i), node_at(post.ds, i), a, lab.ev));
    assert(mid.reqs.contains(m));
    assert(msg_step(cfg, mid, post, handle_of(i, lab)));
    theorem_msg_step(cfg, mid, post, handle_of(i, lab));

    // the slice's invariant
    assert forall|t: int| !#[trigger] async_req(post.reqs, t) by {
        lemma_async_req_sent(ms.reqs, m, t);
        assert(!async_req(ms.reqs, t));
    }
    lemma_global_chars(cfg, ds_);
    assert forall|t: int| #[trigger] g_.commit_auth.dom().contains(t) implies
        post.reps.contains(Rep::Committed { txn: t, ts: g_.commit_auth[t] }) by {
        if g.commit_auth.dom().contains(t) {
            assert(g_.commit_auth[t] == g.commit_auth[t]);
            assert(ms.reps.contains(Rep::Committed { txn: t, ts: g.commit_auth[t] }));
        } else {
            // told by this step: the status reply
            match a {
                Action::ObserveStatus { txn } => {
                    assert(txn == t);
                    assert(primary_home(cfg, t) == i);
                    assert(s_ == ds_.stores[i]);
                    assert(s_.commit_auth.dom().contains(t) && s_.commit_auth[t] == g_.commit_auth[t]);
                },
                _ => { assert(false); },
            }
        }
    }
}

/// THE ENVIRONMENT NODE'S STEP, BY MESSAGE: an `Env` step.
pub proof fn lemma_slice_env_step(cfg: TCfg, ms: MsgState, ds_: DistState, dl: DistLabel)
    requires
        tcfg_ok(cfg), msg_inv(cfg, ms), slice_inv(cfg, ms),
        dl.node == cfg.n,
        dist_step(cfg, ms.ds, ds_, dl),
    ensures ({
        let post = env_done(ms, ds_, dl.action);
        &&& msg_step(cfg, ms, post, MsgLabel::Env { action: dl.action, ev: dl.ev })
        &&& msg_inv(cfg, post)
        &&& slice_inv(cfg, post)
    }),
{
    let a = dl.action;
    let post = env_done(ms, ds_, a);
    let l = MsgLabel::Env { action: a, ev: dl.ev };
    let g = global(cfg, ms.ds);
    assert(dl == (DistLabel { node: cfg.n, action: a, ev: dl.ev }));
    match a { Action::Cancel { txn } => { assert(!async_req(ms.reqs, txn)); }, _ => {} }
    assert(msg_step(cfg, ms, post, l));
    theorem_msg_step(cfg, ms, post, l);
    theorem_dist_step(cfg, ms.ds, ds_, dl);
    let g_ = global(cfg, ds_);
    assert(g_ == apply(cfg.c, g, a));
    // the environment node tells no commit
    assert(local_cert(cfg, cfg.n, node_at(ms.ds, cfg.n), node_at(ds_, cfg.n), TLabel { action: a, ev: dl.ev }));
    assert(!(a is ObserveStatus) && !(a is DecideAsync));
    assert(g_.commit_auth == g.commit_auth);
    assert forall|t: int| !#[trigger] async_req(post.reqs, t) by { assert(!async_req(ms.reqs, t)); }
}

// ---------------------------------------------------------------------------------------------------
// The behaviour
// ---------------------------------------------------------------------------------------------------

/// The states and the steps of the specification with messages for the first `k` schedule entries: an environment
/// segment is one step, a store's segment two (the `Send` of its request, the `Handle`).
pub open spec fn mrun(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> (Seq<MsgState>, Seq<MsgLabel>)
    decreases k,
{
    if k <= 0 {
        (seq![msg_init(cfg)], Seq::<MsgLabel>::empty())
    } else {
        let r = mrun(cfg, logs, sched, k - 1);
        let ms = r.0.last();
        let dl = log_label(cfg, logs, sched, k - 1);
        let ds_ = gc::ds_at::<TikvP>(cfg, logs, sched, k);
        if dl.node == cfg.n {
            (r.0.push(env_done(ms, ds_, dl.action)), r.1.push(MsgLabel::Env { action: dl.action, ev: dl.ev }))
        } else {
            let lab = TLabel { action: dl.action, ev: dl.ev };
            let m = req_of(lab)->Some_0;
            let mid = sent(ms, m);
            (r.0.push(mid).push(handled(mid, ds_, dl.node, dl.action)), r.1.push(MsgLabel::Send(m)).push(handle_of(dl.node, lab)))
        }
    }
}

/// A behaviour and one more step are a behaviour.
proof fn lemma_behavior_push(cfg: TCfg, ss: Seq<MsgState>, ll: Seq<MsgLabel>, ms_: MsgState, l: MsgLabel)
    requires msg_behavior(cfg, ss, ll), msg_step(cfg, ss.last(), ms_, l),
    ensures msg_behavior(cfg, ss.push(ms_), ll.push(l)),
{
    let ss2 = ss.push(ms_);
    let ll2 = ll.push(l);
    assert(ss2[0] == ss[0]);
    assert forall|k: int| 0 <= k < ll2.len() implies msg_step(cfg, ss2[k], ss2[k + 1], #[trigger] ll2[k]) by {
        if k < ll.len() {
            assert(ss2[k] == ss[k] && ss2[k + 1] == ss[k + 1] && ll2[k] == ll[k]);
        } else {
            assert(ss2[k] == ss.last() && ss2[k + 1] == ms_ && ll2[k] == l);
        }
    }
}

/// The index of the state after the first `j` schedule entries.
pub open spec fn mpos(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, j: int) -> int {
    mrun(cfg, logs, sched, j).0.len() - 1
}

/// The induction along the schedule.
proof fn lemma_mrun(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires
        gc::certs_ok::<TikvP>(cfg, logs), gc::sched_ok::<TikvP>(cfg, logs, sched), gc::causal::<TikvP>(cfg, logs, sched),
        slice_run(cfg, logs),
        0 <= k <= sched.len(),
    ensures ({
        let r = mrun(cfg, logs, sched, k);
        &&& msg_behavior(cfg, r.0, r.1)
        &&& r.0.last().ds == gc::ds_at::<TikvP>(cfg, logs, sched, k)
        &&& msg_inv(cfg, r.0.last())
        &&& slice_inv(cfg, r.0.last())
        &&& forall|j: int| 0 <= j <= k ==> 0 <= #[trigger] mpos(cfg, logs, sched, j) < r.0.len()
            && r.0[mpos(cfg, logs, sched, j)].ds == gc::ds_at::<TikvP>(cfg, logs, sched, j)
    }),
    decreases k,
{
    let r = mrun(cfg, logs, sched, k);
    if k == 0 {
        lemma_msg_init(cfg);
        lemma_global_init(cfg);
        let ms = msg_init(cfg);
        assert(r.0.last() == ms);
        assert(abs(cfg, ms.ds) == initial());
        assert forall|t: int| !#[trigger] async_req(ms.reqs, t) by {}
        assert(slice_inv(cfg, ms));
        assert(msg_behavior(cfg, r.0, r.1));
    } else {
        lemma_mrun(cfg, logs, sched, k - 1);
        let r0 = mrun(cfg, logs, sched, k - 1);
        let ms = r0.0.last();
        let dl = log_label(cfg, logs, sched, k - 1);
        let ds_ = gc::ds_at::<TikvP>(cfg, logs, sched, k);
        // the scheduled segment is a step of the distributed specification
        theorem_logs_dist_behavior(cfg, logs, sched);
        let st = log_states(cfg, logs, sched);
        let lb = log_labels(cfg, logs, sched);
        assert(dist_step(cfg, st[k - 1], st[k - 1 + 1], lb[k - 1]));
        assert(st[k - 1] == ms.ds && st[k] == ds_ && lb[k - 1] == dl);
        assert(dist_step(cfg, ms.ds, ds_, dl));
        let i = sched[k - 1];
        assert(0 <= i < cfg.n + 1 && gc::count(sched, i, k - 1) < gc::nsegs::<TikvP>(logs[i]));
        gc::lemma_count_nonneg(sched, i, k - 1);
        if dl.node == cfg.n {
            lemma_slice_env_step(cfg, ms, ds_, dl);
            lemma_behavior_push(cfg, r0.0, r0.1, env_done(ms, ds_, dl.action), MsgLabel::Env { action: dl.action, ev: dl.ev });
        } else {
            let lab = TLabel { action: dl.action, ev: dl.ev };
            assert(lab == gc::seg_label::<TikvP>(logs[i], gc::count(sched, i, k - 1)));
            assert(slice_label(lab));
            lemma_slice_store_step(cfg, ms, ds_, dl);
            let m = req_of(lab)->Some_0;
            let mid = sent(ms, m);
            lemma_behavior_push(cfg, r0.0, r0.1, mid, MsgLabel::Send(m));
            assert(r0.0.push(mid).last() == mid);
            lemma_behavior_push(cfg, r0.0.push(mid), r0.1.push(MsgLabel::Send(m)), handled(mid, ds_, dl.node, dl.action), handle_of(dl.node, lab));
        }
        assert forall|j: int| 0 <= j <= k implies 0 <= #[trigger] mpos(cfg, logs, sched, j) < r.0.len()
            && r.0[mpos(cfg, logs, sched, j)].ds == gc::ds_at::<TikvP>(cfg, logs, sched, j) by {
            if j < k {
                let p = mpos(cfg, logs, sched, j);
                assert(0 <= p < r0.0.len());
                assert(r.0[p] == r0.0[p]);
            }
        }
    }
}

/// [M6c] FROM THE CODE'S LOGS, WITH MESSAGES: certified node logs of the first slice, interleaved by a schedule that
/// admits every segment's evidence where it falls, are a behaviour of the specification with messages: every
/// environment segment an `Env` step, every store segment the `Send` of the request its label answers and the `Handle`
/// of it. The nodes' states along it are the schedule's (`mpos`). With `theorem_msg_refines`, a behaviour of the
/// transaction model.
pub proof fn theorem_logs_msg_behavior(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires
        gc::certs_ok::<TikvP>(cfg, logs), gc::sched_ok::<TikvP>(cfg, logs, sched), gc::causal::<TikvP>(cfg, logs, sched),
        slice_run(cfg, logs),
    ensures ({
        let r = mrun(cfg, logs, sched, sched.len() as int);
        &&& msg_behavior(cfg, r.0, r.1)
        &&& forall|j: int| 0 <= j <= sched.len() ==> 0 <= #[trigger] mpos(cfg, logs, sched, j) < r.0.len()
            && r.0[mpos(cfg, logs, sched, j)].ds == gc::ds_at::<TikvP>(cfg, logs, sched, j)
    }),
{
    lemma_mrun(cfg, logs, sched, sched.len() as int);
}

} // verus!

//! [DS-M6a, M6b] The run theorem with the specification's messages (docs/ghost-log/tikv/dist-spec.md §7.5).
//!
//! `run_model.rs` derives the run theorem from one trusted premise for the client and the network together, `req_ok`:
//! a request handed to a store carries only facts that existed before it arrived. That premise speaks of the whole
//! system's history. Here it is derived from two premises that each speak of one party:
//!
//! * **the network** (`net_req`, `net_rep`): a request handed to a store was handed out by the client node in a call
//!   that began earlier; a reply handed to the client node was handed out by a store in a call that began earlier.
//!   This is the premise every message-passing case has (a delivered message was sent);
//! * **the client** (`client_ok`): the client hands out a request only when the specification lets it be sent
//!   (`msg_spec::can_send_at`), at the client node's own state and with the replies it has received. Nothing in it
//!   mentions a store's state or a time.
//!
//! `lemma_req_ok` is the derivation, and `theorem_exec_tikv_msg` the run theorem on the two premises. The client is
//! still not verified; what changed is what is asked of it: the specification's send guard, read from its own log and
//! its own receive record.
use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::*;
use crate::protocol::TiKV::run::*;
use crate::protocol::TiKV::msg_spec::{Req, Rep, MFact, req_facts, can_send_at, req_of, claims, msg_label};
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::msg_spec::msg_behavior;
use crate::protocol::TiKV::msg_logs::{mrun, mpos, theorem_logs_msg_behavior};
use crate::protocol::ghost_log_core::Entry as CEntry;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_core::boundaries;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_exec::{ncalls, final_log, finals, handed_in, handed_out, call_of, seg_stamp, exec_stamp,
    first_pos, lemma_first_pos, lemma_ts_mono};
use crate::protocol::ghost_log_run::nseg_seq;
use crate::ports::tikv::storage::txn::commands::Command;
use crate::ports::tikv::surface::codec::kid;
use crate::ports::tikv::surface::run_model::*;

verus! {

// ---------------------------------------------------------------------------------------------------
// A command as the specification's requests
// ---------------------------------------------------------------------------------------------------

/// The requests of the specification a command stands for: a commit command, the commit of its transaction at its
/// timestamp, and of each key it names other than the primary; a prewrite command, the prewrite of its transaction's
/// keys.
pub open spec fn cmd_reqs(cfg: TCfg, cmd: Command, m: Req) -> bool {
    match cmd {
        Command::Commit(c) => {
            let t = c.lock_ts.0 as int;
            let cts = c.commit_ts.0 as int;
            ||| m == (Req::Commit { txn: t, ts: cts })
            ||| (m matches Req::CommitKey { txn, ts, key } && txn == t && ts == cts && key != cfg.c[t].primary
                && exists|j: int| 0 <= j < c.keys@.len() && kid((#[trigger] c.keys@[j]).0@) == key)
        },
        Command::Prewrite(p) => m matches Req::Prewrite { txn, .. } && txn == p.start_ts.0 as int,
        _ => false,
    }
}

/// The command's transaction timestamp is a timestamp (positive): the slice's form of the clients' promise about the
/// safe point, which stays at its start in the slice.
pub open spec fn cmd_ts_pos(cmd: Command) -> bool {
    match cmd {
        Command::Commit(c) => c.lock_ts.0 as int > 0,
        Command::Prewrite(p) => p.start_ts.0 as int > 0,
        _ => true,
    }
}

/// A fact of the run theorem as a fact a message says.
pub open spec fn mfact(f: Fact) -> MFact {
    match f {
        Fact::Begun(t) => MFact::Begun(t),
        Fact::Snap(ts) => MFact::Snap(ts),
        Fact::Ticket(t, ts) => MFact::Ticket(t, ts),
        Fact::Commit(t, c) => MFact::Commit(t, c),
        Fact::AboveSp(t) => MFact::Begun(t),
    }
}

/// Every fact a command carries, but the safe point's, is said by one of its requests.
pub proof fn lemma_cmd_fact_req(cfg: TCfg, cmd: Command, f: Fact) -> (m: Req)
    requires cmd_facts(cfg, cmd, f), !(f is AboveSp),
    ensures cmd_reqs(cfg, cmd, m), req_facts(cfg, m, mfact(f)),
{
    match cmd {
        Command::Commit(c) => {
            let t = c.lock_ts.0 as int;
            let cts = c.commit_ts.0 as int;
            if f == Fact::Commit(t, cts) {
                let j = choose|j: int| 0 <= j < c.keys@.len() && kid((#[trigger] c.keys@[j]).0@) != cfg.c[t].primary;
                Req::CommitKey { txn: t, ts: cts, key: kid(c.keys@[j].0@) }
            } else {
                Req::Commit { txn: t, ts: cts }
            }
        },
        Command::Prewrite(p) => Req::Prewrite { txn: p.start_ts.0 as int, key: 0 },
        _ => Req::Status { txn: 0 },
    }
}

// ---------------------------------------------------------------------------------------------------
// The two premises
// ---------------------------------------------------------------------------------------------------

/// THE NETWORK, requests: a request handed to a store was handed out by the client node, in a call that began before
/// the store's call did.
pub open spec fn net_req(cfg: TCfg, runs: Seq<TRun>) -> bool {
    forall|i: int, x: int, u: int| 0 <= i < cfg.n && #[trigger] handed_in(runs[i], x, u) && runs[i].recvd[x + 1][u] is Req ==>
        exists|y: int, w: int| #[trigger] handed_out(runs[cfg.n], y, w)
            && runs[cfg.n].sent[y + 1][w] == runs[i].recvd[x + 1][u] && runs[cfg.n].ts[y] < runs[i].ts[x]
}

/// A store handed out this wire in a call that began before `at`.
pub open spec fn store_sent(cfg: TCfg, runs: Seq<TRun>, j: int, z: int, w: int, wire: TWire, at: int) -> bool {
    0 <= j < cfg.n && handed_out(runs[j], z, w) && runs[j].sent[z + 1][w] == wire && runs[j].ts[z] < at
}

/// THE NETWORK, replies: a reply handed to the client node was handed out by a store, in a call that began before the
/// client's call did.
pub open spec fn net_rep(cfg: TCfg, runs: Seq<TRun>) -> bool {
    forall|y: int, u: int| #[trigger] handed_in(runs[cfg.n], y, u) && runs[cfg.n].recvd[y + 1][u] is Rep ==>
        exists|j: int, z: int, w: int| #[trigger] store_sent(cfg, runs, j, z, w, runs[cfg.n].recvd[y + 1][u], runs[cfg.n].ts[y])
}

/// The client node received, in a call before `y`, a status reply saying `t` committed at `v`.
pub open spec fn got_status(r: TRun, y: int, y1: int, u: int, t: int, v: int) -> bool {
    handed_in(r, y1, u) && y1 < y && r.recvd[y1 + 1][u] is Rep && status_is(r.recvd[y1 + 1][u]->Rep_0, t, v)
}

/// The replies of the specification the client node has received before its call `y`.
pub open spec fn reps_before(r: TRun, y: int) -> spec_fn(Rep) -> bool {
    |p: Rep| match p {
        Rep::Committed { txn, ts } => exists|y1: int, u: int| #[trigger] got_status(r, y, y1, u, txn, ts),
        _ => false,
    }
}

/// The client node may send the command at its call `y`: after some closed segment of its log by then, its state and the
/// replies it has received let every request of the command be sent.
pub open spec fn sendable(cfg: TCfg, r: TRun, y: int, e1: int, cmd: Command) -> bool {
    &&& 0 <= e1 < gc::nsegs::<TikvP>(r.logs[y])
    &&& forall|m: Req| #[trigger] cmd_reqs(cfg, cmd, m) ==>
            can_send_at(cfg, gc::seg_post_from::<TikvP>(proj_init(), r.logs[y], e1), reps_before(r, y), m)
}

/// THE CLIENT: its log starts empty, and it hands out a commit or a prewrite only when the specification lets its
/// requests be sent (`can_send_at`), with a positive transaction timestamp.
pub open spec fn client_ok(cfg: TCfg, r: TRun) -> bool {
    &&& r.logs[0].len() == 0
    &&& forall|y: int, w: int| #[trigger] handed_out(r, y, w) && r.sent[y + 1][w] is Req ==> {
        let cmd = r.sent[y + 1][w]->Req_0;
        &&& cmd_ts_pos(cmd)
        &&& (cmd is Commit || cmd is Prewrite ==> exists|e1: int| #[trigger] sendable(cfg, r, y, e1, cmd))
    }
}

// ---------------------------------------------------------------------------------------------------
// The derivation of `req_ok`
// ---------------------------------------------------------------------------------------------------

/// A closed segment of the client node's log at the boundary before call `y` is a segment of its final log with the same
/// state after it, stamped no later than call `y`'s start.
proof fn lemma_client_seg(r: TRun, y: int, e1: int)
    requires run_shape(r), r.logs[0].len() == 0, 0 <= y < ncalls(r), 0 <= e1 < gc::nsegs::<TikvP>(r.logs[y]),
    ensures
        e1 < gc::nsegs::<TikvP>(final_log(r)),
        gc::seg_post_from::<TikvP>(proj_init(), final_log(r), e1) == gc::seg_post_from::<TikvP>(proj_init(), r.logs[y], e1),
        seg_stamp(r, e1) <= r.ts[y],
{
    let l = r.logs[y];
    let fin = final_log(r);
    assert(l.is_prefix_of(fin));
    assert(crate::ports::tikv::surface::segments::extends(l, fin));
    lemma_bounds_extends(l, fin);
    let bl = boundaries::<TikvP>(l);
    let b = boundaries::<TikvP>(fin);
    assert(bl[e1 + 1] == b[e1 + 1]);
    lemma_first_pos::<TikvP>(l, e1);
    lemma_first_pos::<TikvP>(fin, e1);
    let hi = gc::seg_hi::<TikvP>(l, e1);
    assert(gc::seg_hi::<TikvP>(fin, e1) == hi);
    assert(fin.take(hi) =~= l.take(hi));
    // the first boundary's log is empty, so a segment by boundary `y` means `y >= 1`
    if y == 0 {
        crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l);
        assert(false);
    }
    let pos = first_pos::<TikvP>(fin, e1);
    lemma_call_of_basic(r, pos);
    assert(pos < r.logs[(y - 1) + 1].len());
    assert(call_of(r, pos) <= y - 1);
    lemma_ts_mono(r, call_of(r, pos), y);
}

/// THE DERIVATION: the network delivers what was handed out, and the client sends what the specification lets it
/// send; so a request handed to a store carries only facts that existed before it arrived.
pub proof fn lemma_req_ok(cfg: TCfg, runs: Seq<TRun>)
    requires
        runs.len() == cfg.n + 1, cfg.n >= 0,
        forall|i: int| 0 <= i < runs.len() ==> run_shape(#[trigger] runs[i]),
        net_req(cfg, runs), net_rep(cfg, runs), client_ok(cfg, runs[cfg.n]),
    ensures req_ok(cfg, runs),
{
    let n = cfg.n;
    let re = runs[n];
    assert(run_shape(re));
    assert forall|i: int, x: int, u: int, f: Fact| 0 <= i < n && #[trigger] handed_in(runs[i], x, u) && runs[i].recvd[x + 1][u] is Req
        && #[trigger] cmd_facts(cfg, runs[i].recvd[x + 1][u]->Req_0, f) implies
        (f matches Fact::AboveSp(t) && t > 0)
        || (exists|e1: int| #[trigger] made(cfg, finals(runs), n, e1, f) && seg_stamp(runs[n], e1) < runs[i].ts[x])
        || (f is Commit && exists|j: int, y: int, w: int| 0 <= j < n && #[trigger] handed_out(runs[j], y, w)
            && runs[j].sent[y + 1][w] is Rep && status_is(runs[j].sent[y + 1][w]->Rep_0, f->Commit_0, f->Commit_1)
            && runs[j].ts[y] < runs[i].ts[x]) by {
        let ri = runs[i];
        let cmd = ri.recvd[x + 1][u]->Req_0;
        let (y, w) = choose|y: int, w: int| #[trigger] handed_out(re, y, w) && re.sent[y + 1][w] == ri.recvd[x + 1][u] && re.ts[y] < ri.ts[x];
        assert(re.sent[y + 1][w] is Req && re.sent[y + 1][w]->Req_0 == cmd);
        assert(cmd_ts_pos(cmd));
        assert(cmd is Commit || cmd is Prewrite);
        if f is AboveSp {
        } else {
            let m = lemma_cmd_fact_req(cfg, cmd, f);
            let e1 = choose|e1: int| #[trigger] sendable(cfg, re, y, e1, cmd);
            let e = gc::seg_post_from::<TikvP>(proj_init(), re.logs[y], e1);
            assert(can_send_at(cfg, e, reps_before(re, y), m));
            lemma_client_seg(re, y, e1);
            assert(finals(runs)[n] == final_log(re));
            if f is Commit {
                let t = f->Commit_0;
                let v = f->Commit_1;
                assert(reps_before(re, y)(Rep::Committed { txn: t, ts: v }));
                let (y1, u1) = choose|y1: int, u1: int| #[trigger] got_status(re, y, y1, u1, t, v);
                let wire = re.recvd[y1 + 1][u1];
                let (j, z, w2) = choose|j: int, z: int, w2: int| #[trigger] store_sent(cfg, runs, j, z, w2, wire, re.ts[y1]);
                lemma_ts_mono(re, y1, y);
                assert(handed_out(runs[j], z, w2) && runs[j].sent[z + 1][w2] is Rep
                    && status_is(runs[j].sent[z + 1][w2]->Rep_0, t, v) && runs[j].ts[z] < ri.ts[x]);
            } else {
                assert(node_holds(e, f));
                assert(made(cfg, finals(runs), n, e1, f));
                assert(seg_stamp(re, e1) < ri.ts[x]);
            }
        }
    }
}

/// THE RUN THEOREM ON THE SPECIFICATION'S MESSAGES (first slice): as `theorem_exec_tikv`, with the network's premise and
/// the client's send guard in place of `req_ok`.
pub proof fn theorem_exec_tikv_msg(cfg: TCfg, runs: Seq<TRun>) -> (sched: Seq<int>)
    requires
        tcfg_ok(cfg),
        runs.len() == cfg.n + 1,
        forall|i: int| 0 <= i < runs.len() ==> run_shape(#[trigger] runs[i]),
        gc::certs_ok::<TikvP>(cfg, finals(runs)),
        forall|i: int| 0 <= i < cfg.n ==> rx_seg(cfg, #[trigger] runs[i]),
        forall|i: int| 0 <= i < cfg.n ==> tx_ok(cfg, i, #[trigger] runs[i]),
        net_req(cfg, runs), net_rep(cfg, runs), client_ok(cfg, runs[cfg.n]),
        slice_run(cfg, finals(runs)),
        env_admitted(cfg, finals(runs), crate::protocol::ghost_log_run::stamp_sched(nseg_seq::<TikvP>(cfg, finals(runs)), exec_stamp(runs))),
    ensures
        gc::sched_ok::<TikvP>(cfg, finals(runs), sched),
        gc::causal::<TikvP>(cfg, finals(runs), sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(finals(runs)[i]),
{
    lemma_req_ok(cfg, runs);
    theorem_exec_tikv(cfg, runs)
}

/// [M6c] THE RUN IS A BEHAVIOUR OF THE SPECIFICATION WITH MESSAGES (first slice): under the premises of
/// `theorem_exec_tikv_msg`, the nodes' final logs in the order of the returned schedule are a behaviour of `msg_spec.rs`
/// (`msg_logs::mrun`): every environment segment an `Env` step, every store segment the `Send` of the request its label
/// answers and the `Handle` of it; the nodes' states along it are the schedule's.
pub proof fn theorem_exec_tikv_msg_behavior(cfg: TCfg, runs: Seq<TRun>) -> (sched: Seq<int>)
    requires
        tcfg_ok(cfg),
        runs.len() == cfg.n + 1,
        forall|i: int| 0 <= i < runs.len() ==> run_shape(#[trigger] runs[i]),
        gc::certs_ok::<TikvP>(cfg, finals(runs)),
        forall|i: int| 0 <= i < cfg.n ==> rx_seg(cfg, #[trigger] runs[i]),
        forall|i: int| 0 <= i < cfg.n ==> tx_ok(cfg, i, #[trigger] runs[i]),
        net_req(cfg, runs), net_rep(cfg, runs), client_ok(cfg, runs[cfg.n]),
        slice_run(cfg, finals(runs)),
        env_admitted(cfg, finals(runs), crate::protocol::ghost_log_run::stamp_sched(nseg_seq::<TikvP>(cfg, finals(runs)), exec_stamp(runs))),
    ensures ({
        let r = mrun(cfg, finals(runs), sched, sched.len() as int);
        &&& msg_behavior(cfg, r.0, r.1)
        &&& forall|j: int| 0 <= j <= sched.len() ==> 0 <= #[trigger] mpos(cfg, finals(runs), sched, j) < r.0.len()
            && r.0[mpos(cfg, finals(runs), sched, j)].ds == gc::ds_at::<TikvP>(cfg, finals(runs), sched, j)
        &&& forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(finals(runs)[i])
    }),
{
    let sched = theorem_exec_tikv_msg(cfg, runs);
    theorem_logs_msg_behavior(cfg, finals(runs), sched);
    sched
}

// ---------------------------------------------------------------------------------------------------
// [M6b] The `Recv` records of a store's log, and the commands the client node handed out
// ---------------------------------------------------------------------------------------------------

/// The command carries everything the request says: each fact of the request is a fact of the command.
pub open spec fn covers(cfg: TCfg, cmd: Command, m: Req) -> bool {
    forall|f: MFact| #[trigger] req_facts(cfg, m, f) ==>
        exists|f0: Fact| #[trigger] cmd_facts(cfg, cmd, f0) && !(f0 is AboveSp) && mfact(f0) == f
}

/// A classic-path label of a certified segment, whose evidence messages carry, claims everything its request says
/// (the local guard makes it claim them), so a command that carries the label's claims carries the request.
pub proof fn lemma_label_covers(cfg: TCfg, i: int, s: Proj, s_: Proj, l: TLabel, cmd: Command)
    requires
        local_cert(cfg, i, s, s_, l), slice_label(l), !(l.action is ReadKey),
        label_of_cmd(cfg, l, cmd),
        req_of(l) is Some,
    ensures covers(cfg, cmd, req_of(l)->Some_0),
{
    reveal(req_of);
    let m = req_of(l)->Some_0;
    assert forall|f: MFact| #[trigger] req_facts(cfg, m, f) implies
        exists|f0: Fact| #[trigger] cmd_facts(cfg, cmd, f0) && !(f0 is AboveSp) && mfact(f0) == f by {
        match l.action {
            Action::Prewrite { txn: t, .. } => {
                assert(claimed(l, Fact::Begun(t)));
                assert(cmd_facts(cfg, cmd, Fact::Begun(t)));
            },
            Action::CommitPrimary { txn: t } => {
                let ts = l.ev.ticket->Some_0;
                assert(claimed(l, Fact::Begun(t)));
                assert(claimed(l, Fact::Ticket(t, ts)));
                assert(cmd_facts(cfg, cmd, Fact::Begun(t)) && cmd_facts(cfg, cmd, Fact::Ticket(t, ts)));
            },
            Action::ResolveCommit { txn: t, .. } => {
                let c = l.ev.commit->Some_0;
                assert(claimed(l, Fact::Commit(t, c)));
                assert(cmd_facts(cfg, cmd, Fact::Commit(t, c)));
            },
            Action::ObserveStatus { txn: t } => {
                assert(claimed(l, Fact::Begun(t)));
                assert(cmd_facts(cfg, cmd, Fact::Begun(t)));
            },
            _ => {},
        }
    }
}

/// The client node handed out, in a call that began before `at`, a command that carries everything `m` says.
pub open spec fn client_sent(cfg: TCfg, runs: Seq<TRun>, y: int, w: int, m: Req, at: int) -> bool {
    &&& handed_out(runs[cfg.n], y, w)
    &&& runs[cfg.n].sent[y + 1][w] is Req
    &&& covers(cfg, runs[cfg.n].sent[y + 1][w]->Req_0, m)
    &&& runs[cfg.n].ts[y] < at
}

/// [M6b] EVERY `Recv` OF A STORE'S LOG IS A REQUEST THE CLIENT NODE SENT: a segment of a store's certified log whose
/// label's evidence messages carry opens with the `Recv` of the label's request (the log's certificate), and the client
/// node handed out, before the call that recorded the segment began, a command that carries everything the request
/// says (the store's receive record, `rx_seg`; the network, `net_req`).
pub proof fn theorem_recv_sent(cfg: TCfg, runs: Seq<TRun>, i: int, k: int)
    requires
        tcfg_ok(cfg), runs.len() == cfg.n + 1,
        forall|j: int| 0 <= j < runs.len() ==> run_shape(#[trigger] runs[j]),
        gc::certs_ok::<TikvP>(cfg, finals(runs)),
        slice_run(cfg, finals(runs)),
        0 <= i < cfg.n, rx_seg(cfg, runs[i]), net_req(cfg, runs),
        0 <= k < gc::nsegs::<TikvP>(final_log(runs[i])),
        req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k)) is Some,
        !(gc::seg_label::<TikvP>(final_log(runs[i]), k).action is ReadKey),
    ensures ({
        let fin = final_log(runs[i]);
        let m = req_of(gc::seg_label::<TikvP>(fin, k))->Some_0;
        &&& gc::seg_trig::<TikvP>(fin, k) matches Some(CEntry::Recv(_, m2)) && m2 == m
        &&& exists|y: int, w: int| #[trigger] client_sent(cfg, runs, y, w, m, seg_stamp(runs[i], k))
    }),
{
    let ri = runs[i];
    let fin = final_log(ri);
    let l = gc::seg_label::<TikvP>(fin, k);
    let m = req_of(l)->Some_0;
    assert(finals(runs)[i] == fin);
    assert(gc::node_cert_from::<TikvP>(TikvP::init_of(cfg, i), finals(runs)[i], TikvP::consts(cfg, i)));
    gc::lemma_seg_facts::<TikvP>(proj_init(), fin, (cfg, i), k);
    let pre = gc::seg_pre_from::<TikvP>(proj_init(), fin, k);
    let post = gc::seg_post_from::<TikvP>(proj_init(), fin, k);
    assert(local_cert(cfg, i, pre, post, l));
    assert(TikvP::label_compatible(l, gc::seg_trig::<TikvP>(fin, k)));
    assert(slice_label(l));
    assert(seg_served(cfg, ri, k));
    let (x, u) = choose|x: int, u: int| #[trigger] handed_in(ri, x, u) && x < call_of(ri, first_pos::<TikvP>(fin, k))
        && ri.recvd[x + 1][u] is Req
        && forall|f2: Fact| #[trigger] claimed(gc::seg_label::<TikvP>(fin, k), f2) ==> cmd_facts(cfg, ri.recvd[x + 1][u]->Req_0, f2);
    let cmd = ri.recvd[x + 1][u]->Req_0;
    assert(label_of_cmd(cfg, l, cmd));
    lemma_label_covers(cfg, i, pre, post, l, cmd);
    let (y, w) = choose|y: int, w: int| #[trigger] handed_out(runs[cfg.n], y, w)
        && runs[cfg.n].sent[y + 1][w] == ri.recvd[x + 1][u] && runs[cfg.n].ts[y] < ri.ts[x];
    let z = call_of(ri, first_pos::<TikvP>(fin, k));
    lemma_first_pos::<TikvP>(fin, k);
    lemma_call_of_basic(ri, first_pos::<TikvP>(fin, k));
    lemma_ts_mono(ri, x, z);
    assert(client_sent(cfg, runs, y, w, m, seg_stamp(ri, k)));
}

} // verus!

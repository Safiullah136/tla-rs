//! [DS-M1, M2] The distributed specification with messages (docs/ghost-log/tikv/dist-spec.md §7).
//!
//! `dist_spec.rs` lets a store act on evidence that is checked against the whole system (`ev_ok`). Here the system
//! also holds the requests the clients have sent and the replies the stores have sent, and a store acts on a request:
//! the evidence of its action is what the request carries. That the evidence is true is no longer a premise of the
//! step; it is proved, from two things the specification states:
//!
//! * a client sends a request only when it has what the request says (`can_send`: the TSO issued the timestamp, which
//!   is the environment node's own state; the primary's reply is among the replies sent);
//! * what a sent message says stays true (`lemma_good_stable`, for every action of the transaction model).
//!
//! The steps (`MsgLabel`):
//!
//! | Step | Who | Reads beyond the acting node |
//! |---|---|---|
//! | `Send(m)` | a client (the environment node) | the replies sent |
//! | `Handle{node, req, action, ev}` | a store, on a request | the request; the safe point, when the action needs one above it (`sp_promise`) |
//! | `Local{node, action}` | a store, on its own (no evidence) | nothing |
//! | `Env{action, ev}` | the environment node (TSO, PD, a client's decision) | its claims about the stores (`ev_ok`): the environment contract |
//! | `Assumed(l)` | a store, with evidence not yet carried by a message | `ev_ok`: the remainder (§7.3) |
//!
//! Five facts are carried by messages (`MFact`): a transaction was begun, a read timestamp was issued, a commit
//! timestamp was issued for a transaction, the primary told a transaction committed (M1); a transaction is decided
//! against, by the primary's abort reply or the client's cancellation (M2). They cover the prewrite, the commit at the
//! primary and at a secondary, the status reply, the read, the push, the plain rollback at the primary, the fence, the
//! rollback of a secondary and the pessimistic lock. The other evidence fields (the async minima and the fallback, the
//! GC safe point's value, a rollback justified by a fence) stay under `Assumed` (dist-spec.md §7.3).
//!
//! One read of the system's state is left in `Handle`: `sp_promise`, that the action's timestamp is above the GC safe
//! point. No message can carry it: a request in flight says nothing about a safe point that advances later. It is the
//! clients' promise P-GC1 / P-GC2 (a transaction's requests are done before the safe point passes its start), a
//! timing assumption in TiKV itself.
use vstd::prelude::*;
use super::model::*;
use super::safety::theorem_safety;
use super::ghost_log::*;
use super::compose::*;
use super::run::{Fact, lemma_step_keeps_fact};
use super::safety::step_monotone;
use super::dist_spec::*;

verus! {

// ---------------------------------------------------------------------------------------------------
// Messages
// ---------------------------------------------------------------------------------------------------

/// What a message can say of the rest of the system.
pub enum MFact {
    /// The transaction was begun (the TSO issued its start timestamp).
    Begun(int),
    /// The read timestamp was issued.
    Snap(int),
    /// The TSO issued this commit timestamp for the transaction.
    Ticket(int, int),
    /// The primary store told that the transaction committed at this timestamp.
    Commit(int, int),
    /// [M2] The transaction is decided against: its primary store told its abort, or its client cancelled it.
    Against(int),
}

/// A request a client sends to a store.
pub enum Req {
    /// Prewrite `key` for `txn` (the request's `start_ts` is `txn`).
    Prewrite { txn: int, key: int },
    /// Commit `key` of `txn` at `ts` (the request's `commit_ts`).
    Commit { txn: int, ts: int, key: int },
    /// Read `key` at `ts`.
    Read { ts: int, key: int },
    /// Ask `txn`'s primary store about it: its status, a push of its floor, its rollback, a fence of a secondary.
    Status { txn: int },
    /// [M2] Roll `txn` back on `key` (a resolver's or the client's rollback of a secondary).
    Rollback { txn: int, key: int },
    /// [M2] Lock `key` pessimistically for `txn`.
    Lock { txn: int, key: int },
}

/// A reply a store sends.
pub enum Rep {
    /// The primary store tells that `txn` committed at `ts`.
    Committed { txn: int, ts: int },
    /// [M2] The primary store tells that `txn` is aborted.
    Aborted { txn: int },
}

/// The system with its network: the nodes' states, the requests sent and the replies sent. Messages are never
/// removed: a message may be delayed, duplicated or never delivered.
pub struct MsgState {
    pub ds: DistState,
    pub reqs: Set<Req>,
    pub reps: Set<Rep>,
}

pub open spec fn msg_init(cfg: TCfg) -> MsgState {
    MsgState { ds: dist_init(cfg), reqs: Set::empty(), reps: Set::empty() }
}

/// What a request says of the rest of the system.
pub open spec fn req_facts(cfg: TCfg, m: Req, f: MFact) -> bool {
    match m {
        Req::Prewrite { txn: t, .. } => f == MFact::Begun(t),
        Req::Commit { txn: t, ts, key: k } => f == MFact::Begun(t) || f == MFact::Ticket(t, ts)
            || (k != cfg.c[t].primary && f == MFact::Commit(t, ts)),
        Req::Read { ts, .. } => f == MFact::Snap(ts),
        Req::Status { txn: t } => f == MFact::Begun(t),
        Req::Rollback { txn: t, .. } => f == MFact::Against(t),
        Req::Lock { txn: t, .. } => f == MFact::Begun(t),
    }
}

/// A client may send a request when it has what the request says: the timestamps from the TSO (the environment
/// node's own state `e`), the primary's status from a reply it has (`has`). It reads nothing else: this is the client's
/// own obligation, which the run model asks of the client at its own state (surface/msg_run.rs).
pub open spec fn can_send_at(cfg: TCfg, e: NodeState, has: spec_fn(Rep) -> bool, m: Req) -> bool {
    match m {
        Req::Prewrite { txn: t, .. } => e.initial_floor.dom().contains(t),
        Req::Commit { txn: t, ts, key: k } => {
            &&& e.initial_floor.dom().contains(t)
            &&& e.tickets.dom().contains(t) && e.tickets[t] == ts
            &&& (k != cfg.c[t].primary ==> has(Rep::Committed { txn: t, ts }))
        },
        Req::Read { ts, .. } => e.snapshots.contains(ts),
        Req::Status { txn: t } => e.initial_floor.dom().contains(t),
        // [M2] the primary's abort reply, or the client's own cancellation (the environment node's state)
        Req::Rollback { txn: t, .. } => has(Rep::Aborted { txn: t }) || e.cancelled.contains(t),
        Req::Lock { txn: t, .. } => e.initial_floor.dom().contains(t),
    }
}

pub open spec fn can_send(cfg: TCfg, ms: MsgState, m: Req) -> bool {
    can_send_at(cfg, ms.ds.env, |r: Rep| ms.reps.contains(r), m)
}

/// The actions a request asks a store for.
pub open spec fn serves(cfg: TCfg, m: Req, a: Action) -> bool {
    match m {
        Req::Prewrite { txn: t, key: k } => (a matches Action::Prewrite { txn, key } && txn == t && key == k)
            || (a matches Action::PrewriteAsync { txn, key, .. } && txn == t && key == k),
        Req::Commit { txn: t, key: k, .. } =>
            if k == cfg.c[t].primary {
                (a matches Action::CommitPrimary { txn } && txn == t) || (a matches Action::ObserveStatus { txn } && txn == t)
            } else {
                a matches Action::ResolveCommit { txn, key } && txn == t && key == k
            },
        Req::Read { ts, key: k } => a matches Action::ReadKey { read } && read.ts == ts && read.key == k,
        Req::Status { txn: t } => (a matches Action::ObserveStatus { txn } && txn == t)
            || (a matches Action::PushMin { txn, .. } && txn == t)
            || (a matches Action::AbortPrimary { txn } && txn == t)
            || (a matches Action::FenceSecondary { txn, .. } && txn == t),
        Req::Rollback { txn: t, key: k } => a matches Action::ResolveAbort { txn, key } && txn == t && key == k,
        Req::Lock { txn: t, key: k } => a matches Action::AcquirePessimistic { txn, key, .. } && txn == t && key == k,
    }
}

// ---------------------------------------------------------------------------------------------------
// The evidence a message can carry
// ---------------------------------------------------------------------------------------------------

/// The label's evidence is of the kinds M1 carries by messages: none of the other evidence fields the action reads
/// is claimed.
pub open spec fn msg_label(l: TLabel) -> bool {
    match l.action {
        Action::Prewrite { .. } => !l.ev.decided_against,
        Action::PrewriteAsync { .. } => !l.ev.decided_against && !l.ev.fallen_back,
        Action::CommitPrimary { .. } => true,
        Action::ResolveCommit { .. } => true,
        Action::ObserveStatus { .. } => true,
        Action::ReadKey { .. } => true,
        Action::AbortPrimary { .. } => !l.ev.not_all_mins && !l.ev.fenced,
        Action::PushMin { .. } => true,
        Action::FenceSecondary { .. } => true,
        Action::ResolveAbort { .. } => true, // [M2]
        Action::AcquirePessimistic { .. } => !l.ev.decided_against, // [M2]
        _ => false,
    }
}

/// The facts the label's evidence claims.
pub open spec fn claims(l: TLabel, f: MFact) -> bool {
    match l.action {
        Action::Prewrite { txn: t, .. } | Action::PrewriteAsync { txn: t, .. } | Action::ObserveStatus { txn: t }
        | Action::AbortPrimary { txn: t } | Action::PushMin { txn: t, .. } | Action::FenceSecondary { txn: t, .. }
        | Action::AcquirePessimistic { txn: t, .. } =>
            l.ev.begun && f == MFact::Begun(t),
        Action::CommitPrimary { txn: t } => (l.ev.begun && f == MFact::Begun(t))
            || (l.ev.ticket is Some && f == MFact::Ticket(t, l.ev.ticket->Some_0)),
        Action::ResolveCommit { txn: t, .. } => l.ev.commit is Some && f == MFact::Commit(t, l.ev.commit->Some_0),
        Action::ReadKey { read: r } => l.ev.snapshot && f == MFact::Snap(r.ts),
        Action::ResolveAbort { txn: t, .. } => l.ev.decided_against && f == MFact::Against(t), // [M2]
        _ => false,
    }
}

/// The timestamp an action needs above the GC safe point, when it claims so.
pub open spec fn sp_ts(a: Action) -> Option<int> {
    match a {
        Action::Prewrite { txn: t, .. } | Action::PrewriteAsync { txn: t, .. } | Action::AbortPrimary { txn: t }
        | Action::FenceSecondary { txn: t, .. } | Action::AcquirePessimistic { txn: t, .. } => Some(t),
        Action::ReadKey { read: r } => Some(r.ts),
        _ => None,
    }
}

/// THE CLIENTS' PROMISE (P-GC1 / P-GC2): the action's timestamp is above the safe point. The one fact a `Handle` step
/// reads from outside the store and the request.
pub open spec fn sp_promise(g: State, l: TLabel) -> bool {
    l.ev.above_sp && sp_ts(l.action) is Some ==> sp_ts(l.action)->Some_0 > g.safe_point
}

// ---------------------------------------------------------------------------------------------------
// What a sent message says, in the form that stays true
// ---------------------------------------------------------------------------------------------------

/// The fact as a sent message guarantees it. A begun transaction, an issued snapshot and a told commit hold for ever.
/// A commit timestamp can be replaced, but only once the transaction's floor has passed it (`IssueCommit`'s guard), and
/// the floor never comes back: the request says "this is `t`'s ticket, or it is below `t`'s floor". A store that finds
/// it at or above the floor (the primary's lock carries the floor) knows it is the ticket.
pub open spec fn good(s: State, f: MFact) -> bool {
    match f {
        MFact::Begun(t) => s.lower.dom().contains(t),
        MFact::Snap(ts) => s.snapshots.contains(ts),
        MFact::Ticket(t, ts) => s.tickets.dom().contains(t) && s.lower.dom().contains(t)
            && (s.tickets[t] == ts || ts < s.lower[t]),
        MFact::Commit(t, c) => s.commit_auth.dom().contains(t) && s.commit_auth[t] == c,
        MFact::Against(t) => s.abort_auth.contains(t) || s.cancelled.contains(t),
    }
}

/// A told abort stays told.
pub proof fn lemma_abort_auth_kept(c: Config, s: State, a: Action, t: int)
    requires s.abort_auth.contains(t),
    ensures apply(c, s, a).abort_auth.contains(t),
{
}

/// Every action of the transaction model keeps what a sent message says.
pub proof fn lemma_good_stable(c: Config, s: State, a: Action, f: MFact)
    requires config_ok(c), inv(c, s), enabled(c, s, a), good(s, f),
    ensures good(apply(c, s, a), f),
{
    let n = apply(c, s, a);
    match f {
        MFact::Ticket(t, ts) => {
            match a {
                Action::DecideAsync { txn, .. } => {
                    if txn == t {
                        // a ticketed transaction is decided already (then committed, not pending) or fell back
                        assert(s.tickets.dom().contains(t));
                        if s.async_decided.contains(t) {
                            assert(s.commits.dom().contains(t));
                        } else {
                            assert(!s.aborted.contains(t));
                            assert(!all_mins(c, s, t));
                        }
                        assert(false);
                    }
                },
                Action::Begin { txn } => {
                    // a begun transaction is at or below the clock: it is not begun again
                    assert(s.lower.dom().contains(t) ==> t <= s.clock);
                    assert(txn != t);
                },
                Action::PrewriteAsync { txn, key, min } => {
                    if key == c[txn].primary && txn == t { assert(n.lower[t] == raise(s.lower[t], min)); }
                },
                Action::PrewritePessimisticAsync { txn, key, min } => {
                    if key == c[txn].primary && txn == t { assert(n.lower[t] == raise(s.lower[t], min)); }
                },
                _ => {},
            }
        },
        MFact::Begun(t) => { lemma_step_keeps_fact(c, s, a, Fact::Begun(t)); },
        MFact::Snap(ts) => { lemma_step_keeps_fact(c, s, a, Fact::Snap(ts)); },
        MFact::Commit(t, v) => { lemma_step_keeps_fact(c, s, a, Fact::Commit(t, v)); },
        MFact::Against(t) => {
            step_monotone(c, s, a);
            if s.abort_auth.contains(t) { lemma_abort_auth_kept(c, s, a, t); }
        },
    }
}

/// What a reply says.
pub open spec fn rep_true(s: State, r: Rep) -> bool {
    match r {
        Rep::Committed { txn: t, ts } => good(s, MFact::Commit(t, ts)),
        Rep::Aborted { txn: t } => s.abort_auth.contains(t),
    }
}

// ---------------------------------------------------------------------------------------------------
// The steps
// ---------------------------------------------------------------------------------------------------

pub enum MsgLabel {
    /// A client sends a request.
    Send(Req),
    /// A store acts on a request; the evidence is what the request carries.
    Handle { node: int, req: Req, action: Action, ev: Ev },
    /// A store acts on its own state alone.
    Local { node: int, action: Action },
    /// The environment node acts (the TSO, PD, a client's decision); its claims about the stores are the environment
    /// contract.
    Env { action: Action, ev: Ev },
    /// A store acts on evidence no message carries yet (§7.3).
    Assumed(DistLabel),
}

/// The replies after a store's action: the primary's status reply when it tells a commit.
pub open spec fn reps_after(reps: Set<Rep>, a: Action, post: NodeState) -> Set<Rep> {
    match a {
        Action::ObserveStatus { txn: t } =>
            if post.commit_auth.dom().contains(t) { reps.insert(Rep::Committed { txn: t, ts: post.commit_auth[t] }) }
            else if post.abort_auth.contains(t) { reps.insert(Rep::Aborted { txn: t }) } else { reps },
        _ => reps,
    }
}

pub open spec fn msg_step(cfg: TCfg, ms: MsgState, ms_: MsgState, l: MsgLabel) -> bool {
    match l {
        MsgLabel::Send(m) => can_send(cfg, ms, m) && ms_ == (MsgState { reqs: ms.reqs.insert(m), ..ms }),
        MsgLabel::Handle { node: i, req: m, action: a, ev } => {
            let lab = TLabel { action: a, ev };
            &&& is_store(cfg, i)
            &&& ms.reqs.contains(m)
            &&& serves(cfg, m, a)
            &&& msg_label(lab)
            &&& forall|f: MFact| #[trigger] claims(lab, f) ==> req_facts(cfg, m, f)
            &&& sp_promise(abs(cfg, ms.ds), lab)
            &&& node_action(cfg, i, node_at(ms.ds, i), node_at(ms_.ds, i), a, ev)
            &&& ms_.ds == update_node(ms.ds, i, node_at(ms_.ds, i))
            &&& ms_.reqs == ms.reqs
            &&& ms_.reps == reps_after(ms.reps, a, node_at(ms_.ds, i))
        },
        MsgLabel::Local { node: i, action: a } => {
            &&& is_store(cfg, i)
            &&& node_action(cfg, i, node_at(ms.ds, i), node_at(ms_.ds, i), a, no_ev())
            &&& ms_.ds == update_node(ms.ds, i, node_at(ms_.ds, i))
            &&& ms_.reqs == ms.reqs && ms_.reps == ms.reps
        },
        MsgLabel::Env { action: a, ev } => {
            &&& dist_step(cfg, ms.ds, ms_.ds, DistLabel { node: cfg.n, action: a, ev })
            &&& ms_.reqs == ms.reqs && ms_.reps == ms.reps
        },
        MsgLabel::Assumed(dl) => {
            &&& is_store(cfg, dl.node)
            &&& dist_step(cfg, ms.ds, ms_.ds, dl)
            &&& ms_.reqs == ms.reqs && ms_.reps == ms.reps
        },
    }
}

pub open spec fn msg_behavior(cfg: TCfg, states: Seq<MsgState>, labels: Seq<MsgLabel>) -> bool {
    &&& states.len() == labels.len() + 1
    &&& states[0] == msg_init(cfg)
    &&& forall|k: int| 0 <= k < labels.len() ==> msg_step(cfg, states[k], states[k + 1], #[trigger] labels[k])
}

/// The transaction model's action a step is: a send is a stutter.
pub open spec fn model_action(l: MsgLabel) -> Action {
    match l {
        MsgLabel::Send(_) => Action::Stutter,
        MsgLabel::Handle { action, .. } | MsgLabel::Local { action, .. } | MsgLabel::Env { action, .. } => action,
        MsgLabel::Assumed(dl) => dl.action,
    }
}

// ---------------------------------------------------------------------------------------------------
// The invariant: what a sent message says is true
// ---------------------------------------------------------------------------------------------------

pub open spec fn msg_inv(cfg: TCfg, ms: MsgState) -> bool {
    &&& dist_inv(cfg, ms.ds)
    &&& forall|m: Req, f: MFact| ms.reqs.contains(m) && #[trigger] req_facts(cfg, m, f) ==> good(abs(cfg, ms.ds), f)
    &&& forall|r: Rep| #[trigger] ms.reps.contains(r) ==> rep_true(abs(cfg, ms.ds), r)
}

/// A request a client may send says what is true.
pub proof fn lemma_send_good(cfg: TCfg, ms: MsgState, m: Req, f: MFact)
    requires tcfg_ok(cfg), msg_inv(cfg, ms), can_send(cfg, ms, m), req_facts(cfg, m, f),
    ensures good(abs(cfg, ms.ds), f),
{
    let g = global(cfg, ms.ds);
    lemma_global_chars(cfg, ms.ds);
    match m {
        Req::Commit { txn: t, ts, key: k } => {
            assert(g.lower.dom().contains(t));
            if f == MFact::Ticket(t, ts) {
                assert(ms.ds.env.tickets.dom().contains(t));
                assert(!gdecided(cfg, ms.ds).dom().contains(t));
                assert(g.tickets.dom().contains(t));
                assert(g.tickets[t] == ts);
            }
            if k != cfg.c[t].primary && f == MFact::Commit(t, ts) {
                assert(ms.reps.contains(Rep::Committed { txn: t, ts }));
                assert(rep_true(g, Rep::Committed { txn: t, ts }));
            }
        },
        Req::Prewrite { txn: t, .. } => { assert(g.lower.dom().contains(t)); },
        Req::Status { txn: t } => { assert(g.lower.dom().contains(t)); },
        Req::Lock { txn: t, .. } => { assert(g.lower.dom().contains(t)); },
        Req::Read { ts, .. } => {},
        Req::Rollback { txn: t, .. } => {
            if ms.reps.contains(Rep::Aborted { txn: t }) { assert(rep_true(g, Rep::Aborted { txn: t })); }
        },
    }
}

/// THE POINT OF THE MESSAGES: a store that acts on a request, with evidence the request carries, acts on evidence that
/// is true of the system. The premise `ev_ok` of `dist_step` is a conclusion here.
pub proof fn lemma_handle_ev_ok(cfg: TCfg, ds: DistState, i: int, l: TLabel, s_: NodeState)
    requires
        tcfg_ok(cfg), dist_inv(cfg, ds), is_store(cfg, i),
        local_cert(cfg, i, node_at(ds, i), s_, l),
        msg_label(l),
        forall|f: MFact| #[trigger] claims(l, f) ==> good(abs(cfg, ds), f),
        sp_promise(abs(cfg, ds), l),
    ensures ev_ok(cfg, abs(cfg, ds), l),
{
    let g = global(cfg, ds);
    let s = ds.stores[i];
    assert(node_at(ds, i) == s);
    lemma_global_chars(cfg, ds);
    match l.action {
        Action::Prewrite { txn: t, .. } => { assert(claims(l, MFact::Begun(t)) ==> good(g, MFact::Begun(t))); },
        Action::PrewriteAsync { txn: t, .. } => { assert(claims(l, MFact::Begun(t)) ==> good(g, MFact::Begun(t))); },
        Action::ObserveStatus { txn: t } => { assert(claims(l, MFact::Begun(t)) ==> good(g, MFact::Begun(t))); },
        Action::AbortPrimary { txn: t } => { assert(claims(l, MFact::Begun(t)) ==> good(g, MFact::Begun(t))); },
        Action::PushMin { txn: t, .. } => { assert(claims(l, MFact::Begun(t)) ==> good(g, MFact::Begun(t))); },
        Action::FenceSecondary { txn: t, .. } => { assert(claims(l, MFact::Begun(t)) ==> good(g, MFact::Begun(t))); },
        Action::ReadKey { read: r } => { assert(claims(l, MFact::Snap(r.ts)) ==> good(g, MFact::Snap(r.ts))); },
        Action::ResolveCommit { txn: t, .. } => {
            if l.ev.commit is Some { assert(claims(l, MFact::Commit(t, l.ev.commit->Some_0))); }
        },
        Action::ResolveAbort { txn: t, .. } => { assert(claims(l, MFact::Against(t)) ==> good(g, MFact::Against(t))); },
        Action::AcquirePessimistic { txn: t, .. } => { assert(claims(l, MFact::Begun(t)) ==> good(g, MFact::Begun(t))); },
        Action::CommitPrimary { txn: t } => {
            assert(claims(l, MFact::Begun(t)) ==> good(g, MFact::Begun(t)));
            let p = cfg.c[t].primary;
            let ts = l.ev.ticket->Some_0;
            assert(claims(l, MFact::Ticket(t, ts)));
            assert(good(g, MFact::Ticket(t, ts)));
            // the primary's lock carries the floor (`partition_ok`), and the store found the ticket at or above it
            assert(s.locks.dom().contains(p) && s.locks[p] == t);
            assert(lock_min_ok(cfg, ds, i, p));
            assert(g.lower[t] == lower_of(cfg, ds, t));
            assert(ts >= g.lower[t]);
            assert(g.tickets[t] == ts);
        },
        _ => {},
    }
}

/// An action with no evidence owes nothing.
pub proof fn lemma_no_ev_ok(cfg: TCfg, g: State, a: Action)
    ensures ev_ok(cfg, g, TLabel { action: a, ev: no_ev() }),
{
}

// ---------------------------------------------------------------------------------------------------
// The specification with messages refines the distributed specification, and so the transaction model
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_msg_init(cfg: TCfg)
    requires tcfg_ok(cfg),
    ensures msg_inv(cfg, msg_init(cfg)),
{
    lemma_dist_init(cfg);
}

/// What a sent message says is kept by a step of the distributed specification.
proof fn lemma_msgs_kept(cfg: TCfg, ms: MsgState, ds_: DistState, dl: DistLabel)
    requires tcfg_ok(cfg), msg_inv(cfg, ms), dist_step(cfg, ms.ds, ds_, dl),
    ensures
        dist_inv(cfg, ds_),
        step(cfg.c, abs(cfg, ms.ds), abs(cfg, ds_), dl.action),
        forall|m: Req, f: MFact| ms.reqs.contains(m) && #[trigger] req_facts(cfg, m, f) ==> good(abs(cfg, ds_), f),
        forall|r: Rep| #[trigger] ms.reps.contains(r) ==> rep_true(abs(cfg, ds_), r),
{
    theorem_dist_step(cfg, ms.ds, ds_, dl);
    let g = abs(cfg, ms.ds);
    assert forall|m: Req, f: MFact| ms.reqs.contains(m) && #[trigger] req_facts(cfg, m, f) implies good(abs(cfg, ds_), f) by {
        lemma_good_stable(cfg.c, g, dl.action, f);
    }
    assert forall|r: Rep| #[trigger] ms.reps.contains(r) implies rep_true(abs(cfg, ds_), r) by {
        assert(rep_true(g, r));
        match r {
            Rep::Committed { txn: t, ts } => { lemma_good_stable(cfg.c, g, dl.action, MFact::Commit(t, ts)); },
            Rep::Aborted { txn: t } => { lemma_abort_auth_kept(cfg.c, g, dl.action, t); },
        }
    }
}

/// ONE STEP: a send changes no node; every other step is a step of the distributed specification, with its evidence
/// true (for `Handle` and `Local`, proved here; for `Env` and `Assumed`, the step's premise). The invariant is kept.
pub proof fn theorem_msg_step(cfg: TCfg, ms: MsgState, ms_: MsgState, l: MsgLabel)
    requires tcfg_ok(cfg), msg_inv(cfg, ms), msg_step(cfg, ms, ms_, l),
    ensures
        msg_inv(cfg, ms_),
        l is Send ==> ms_.ds == ms.ds,
        !(l is Send) ==> dist_step(cfg, ms.ds, ms_.ds, DistLabel { node: msg_node(cfg, l), action: model_action(l), ev: msg_ev(l) }),
        step(cfg.c, abs(cfg, ms.ds), abs(cfg, ms_.ds), model_action(l)),
{
    match l {
        MsgLabel::Send(m) => {
            assert forall|m2: Req, f: MFact| ms_.reqs.contains(m2) && #[trigger] req_facts(cfg, m2, f) implies good(abs(cfg, ms_.ds), f) by {
                if m2 == m { lemma_send_good(cfg, ms, m, f); }
            }
        },
        MsgLabel::Handle { node: i, req: m, action: a, ev } => {
            let lab = TLabel { action: a, ev };
            let post = node_at(ms_.ds, i);
            assert forall|f: MFact| #[trigger] claims(lab, f) implies good(abs(cfg, ms.ds), f) by {
                assert(req_facts(cfg, m, f));
            }
            lemma_handle_ev_ok(cfg, ms.ds, i, lab, post);
            let dl = DistLabel { node: i, action: a, ev };
            assert(dist_step(cfg, ms.ds, ms_.ds, dl));
            lemma_msgs_kept(cfg, ms, ms_.ds, dl);
            // the reply the step sends says what the primary now holds
            assert forall|r: Rep| #[trigger] ms_.reps.contains(r) implies rep_true(abs(cfg, ms_.ds), r) by {
                if ms.reps.contains(r) {
                    assert(rep_true(abs(cfg, ms_.ds), r));
                } else {
                    match a {
                        Action::ObserveStatus { txn: t } => {
                            assert(primary_home(cfg, t) == i);
                            assert(ms.ds.stores.len() == cfg.n);
                            assert(ms_.ds.stores[i] == post);
                            lemma_global_chars(cfg, ms_.ds);
                            let g_ = global(cfg, ms_.ds);
                            if post.commit_auth.dom().contains(t) {
                                assert(r == Rep::Committed { txn: t, ts: post.commit_auth[t] });
                                assert(g_.commit_auth.dom().contains(t));
                                assert(g_.commit_auth[t] == post.commit_auth[t]);
                            } else {
                                assert(post.abort_auth.contains(t));
                                assert(r == Rep::Aborted { txn: t });
                                assert(g_.abort_auth.contains(t));
                            }
                        },
                        _ => { assert(false); },
                    }
                }
            }
        },
        MsgLabel::Local { node: i, action: a } => {
            lemma_no_ev_ok(cfg, abs(cfg, ms.ds), a);
            let dl = DistLabel { node: i, action: a, ev: no_ev() };
            assert(dist_step(cfg, ms.ds, ms_.ds, dl));
            lemma_msgs_kept(cfg, ms, ms_.ds, dl);
        },
        MsgLabel::Env { action: a, ev } => {
            lemma_msgs_kept(cfg, ms, ms_.ds, DistLabel { node: cfg.n, action: a, ev });
        },
        MsgLabel::Assumed(dl) => {
            lemma_msgs_kept(cfg, ms, ms_.ds, dl);
        },
    }
}

/// The node a step moves, and the evidence of its action.
pub open spec fn msg_node(cfg: TCfg, l: MsgLabel) -> int {
    match l {
        MsgLabel::Handle { node, .. } | MsgLabel::Local { node, .. } => node,
        MsgLabel::Assumed(dl) => dl.node,
        _ => cfg.n,
    }
}

pub open spec fn msg_ev(l: MsgLabel) -> Ev {
    match l {
        MsgLabel::Handle { ev, .. } | MsgLabel::Env { ev, .. } => ev,
        MsgLabel::Assumed(dl) => dl.ev,
        _ => no_ev(),
    }
}

pub proof fn lemma_msg_inv_at(cfg: TCfg, states: Seq<MsgState>, labels: Seq<MsgLabel>, k: int)
    requires tcfg_ok(cfg), msg_behavior(cfg, states, labels), 0 <= k <= labels.len(),
    ensures msg_inv(cfg, states[k]),
    decreases k,
{
    if k == 0 {
        lemma_msg_init(cfg);
    } else {
        lemma_msg_inv_at(cfg, states, labels, k - 1);
        theorem_msg_step(cfg, states[k - 1], states[k], labels[k - 1]);
    }
}

pub open spec fn model_states(cfg: TCfg, states: Seq<MsgState>) -> Seq<State> {
    Seq::new(states.len(), |k: int| abs(cfg, states[k].ds))
}

pub open spec fn model_actions(labels: Seq<MsgLabel>) -> Seq<Action> {
    Seq::new(labels.len(), |k: int| model_action(labels[k]))
}

/// THE REFINEMENT: every behaviour of the specification with messages is a behaviour of the transaction model (a send
/// is a stutter), so the model's safety invariant holds at every state of it.
pub proof fn theorem_msg_refines(cfg: TCfg, states: Seq<MsgState>, labels: Seq<MsgLabel>)
    requires tcfg_ok(cfg), msg_behavior(cfg, states, labels),
    ensures
        behavior(cfg.c, model_states(cfg, states), model_actions(labels)),
        forall|k: int| 0 <= k < states.len() ==> inv(cfg.c, #[trigger] model_states(cfg, states)[k]),
{
    let ss = model_states(cfg, states);
    let aa = model_actions(labels);
    lemma_dist_init(cfg);
    assert(ss[0] == initial());
    assert forall|k: int| 0 <= k < aa.len() implies step(cfg.c, ss[k], ss[k + 1], aa[k]) by {
        lemma_msg_inv_at(cfg, states, labels, k);
        theorem_msg_step(cfg, states[k], states[k + 1], labels[k]);
    }
    assert forall|k: int| 0 <= k < states.len() implies inv(cfg.c, #[trigger] ss[k]) by {
        theorem_safety(cfg.c, ss, aa, k);
    }
}

} // verus!

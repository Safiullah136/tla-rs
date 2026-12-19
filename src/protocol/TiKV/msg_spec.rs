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
//!
//! Five facts are carried by messages (`MFact`): a transaction was begun, a read timestamp was issued, a commit
//! timestamp was issued for a transaction, the primary told a transaction committed (M1); a transaction is decided
//! against, by the primary's abort reply or the client's cancellation (M2). They cover the prewrite, the commit at the
//! primary and at a secondary, the status reply, the read, the push, the plain rollback at the primary, the fence, the
//! rollback of a secondary and the pessimistic lock. Two more say what replies say together, in the form that stays
//! true (`msg_locks.rs`): every key async-prewritten with the decided timestamp the largest minimum (M3-a), and a
//! fence standing on a secondary (M3-b); they cover the async decision and the rollback of an async-locked primary
//! under a fence. The client's own steps (`Issue` / `IssueVoid`, `Abandon`) read the replies and its own records
//! (M5). The rest followed (M3-c to M3-f, M4: a secondary's rollback on a fence, a prewrite over a rollback record or
//! after a fallback, the pessimistic prewrites, the GC safe point's value as a reading the GC request carries). No
//! evidence field of a store's action is left that a request does not carry or the store does not check on its own
//! state, and the step that took a store's evidence as given (`Assumed`) is gone: a store acts on a request (`Handle`)
//! or on its own state alone (`Local`) (dist-spec.md §7.3).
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
pub use super::msgs::*;
use super::msg_locks::*;

verus! {

// ---------------------------------------------------------------------------------------------------
// Messages
// ---------------------------------------------------------------------------------------------------

/// The system with its network: the nodes' states, the requests sent and the replies sent. Messages are never
/// removed: a message may be delayed, duplicated or never delivered.
pub struct MsgState {
    pub ds: DistState,
    pub reqs: Set<Req>,
    pub reps: Set<Rep>,
    /// [M5] The commit timestamps the clients were issued, by transaction: a client's own record.
    pub issued: Set<(int, int)>,
}

pub open spec fn msg_init(cfg: TCfg) -> MsgState {
    MsgState { ds: dist_init(cfg), reqs: Set::empty(), reps: Set::empty(), issued: Set::empty() }
}

/// A client may send a request at the system's state: `can_send_at`, at the environment node's state and the replies
/// sent.
pub open spec fn can_send(cfg: TCfg, ms: MsgState, m: Req) -> bool {
    can_send_at(cfg, ms.ds.env, |r: Rep| ms.reps.contains(r), m)
        // [M5] a commit request with a timestamp the client was issued, whether or not it became the ticket
        || (m matches Req::Commit { txn, ts } && ms.ds.env.initial_floor.dom().contains(txn) && ms.issued.contains((txn, ts)))
        // [M3] the async decision
        || (m matches Req::Decide { txn, ts } && decide_guard(cfg, ms, txn, ts))
        // [M3-e] the client's rollback of the primary after a fallback
        || (m matches Req::RollbackSync { txn } && sync_guard(cfg, ms, txn))
        // [DS-W9] a store sends to itself, on its own state
        || (exists|j: int| is_store(cfg, j) && #[trigger] own_send(cfg, node_at(ms.ds, j), m))
}

/// [DS-W9] AN OWN-STATE SEND: what a store may ask of itself, reading its own state alone. The async decision, when
/// the store holds every key of the transaction under an async lock and `ts` is the largest of their minima (a
/// one-phase commit: the prewrites and the decision are one call's). The commit of a key, when the store holds the
/// transaction's commit authority (the decided primary's store commits the keys it holds).
pub open spec fn own_send(cfg: TCfg, s: NodeState, m: Req) -> bool {
    match m {
        Req::Decide { txn: t, ts } => {
            &&& cfg.c.dom().contains(t)
            &&& forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==>
                s.locks.dom().contains(k) && s.locks[k] == t && s.mins.dom().contains(k) && s.mins[k] <= ts
            &&& exists|k: int| #[trigger] cfg.c[t].keys.contains(k) && s.mins[k] == ts
        },
        Req::CommitKey { txn: t, ts, .. } => s.commit_auth.dom().contains(t) && s.commit_auth[t] == ts,
        _ => false,
    }
}

/// [DS-W9] What a store's own state says of the system: its async locks are the system's; so is its commit authority.
pub proof fn lemma_own_send(cfg: TCfg, ms: MsgState, j: int, m: Req)
    requires tcfg_ok(cfg), msg_inv(cfg, ms), is_store(cfg, j), own_send(cfg, node_at(ms.ds, j), m),
    ensures
        m matches Req::Decide { txn: t, ts } ==> async_req(ms.reqs, t) && async_ready(cfg.c, abs(cfg, ms.ds), t, ts),
        m matches Req::CommitKey { txn: t, ts, .. } ==> good(cfg.c, abs(cfg, ms.ds), MFact::Commit(t, ts)),
{
    let g = global(cfg, ms.ds);
    let s = ms.ds.stores[j];
    assert(node_at(ms.ds, j) == s);
    lemma_global_chars(cfg, ms.ds);
    match m {
        Req::Decide { txn: t, ts } => {
            assert forall|k: int| #![trigger cfg.c[t].keys.contains(k)] cfg.c[t].keys.contains(k)
                implies owns(g, t, k) && g.mins.dom().contains(k) && g.mins[k] == s.mins[k] by {
                assert(s.locks.dom().contains(k) && s.mins.dom().contains(k));
                assert(hosted(cfg, k) && home_of(cfg, k) == j);
                assert(ms.ds.stores[home_of(cfg, k)] == s);
                assert(g.locks.dom().contains(k) && g.locks[k] == s.locks[k]);
                assert(g.mins.dom().contains(k) && g.mins[k] == s.mins[k]);
            }
            let kx = choose|k: int| #[trigger] cfg.c[t].keys.contains(k) && s.mins[k] == ts;
            assert(cfg.c[t].keys.contains(kx));
            assert(owns(g, t, kx) && g.mins.dom().contains(kx));
            assert(!async_free(g, t));
            assert(async_ok(cfg, g, ms.reqs, t));
            assert(async_req(ms.reqs, t));
            let k0 = choose|k: int| #[trigger] ms.reqs.contains(Req::PrewriteAsync { txn: t, key: k });
            assert(req_facts(cfg, Req::PrewriteAsync { txn: t, key: k0 }, MFact::Begun(t)));
            assert(g.lower.dom().contains(t));
            assert(all_locked(cfg.c, g, t));
            assert(all_mins(cfg.c, g, t));
            assert(g.mins[kx] == ts);
            assert(max_min(cfg.c, g, t, ts));
        },
        Req::CommitKey { txn: t, ts, .. } => {
            assert(s.commit_auth.dom().contains(t));
            assert(primary_home(cfg, t) == j);
            assert(g.commit_auth.dom().contains(t) && g.commit_auth[t] == ts);
        },
        _ => {},
    }
}

/// [M3-e] What a client reads before it rolls its transaction's primary back after a fallback: the environment node's
/// own state (begun) and the replies (a classic prewrite acknowledgement).
pub open spec fn sync_guard(cfg: TCfg, ms: MsgState, t: int) -> bool {
    &&& ms.ds.env.initial_floor.dom().contains(t)
    &&& exists|k: int| #[trigger] acked_classic(ms.reps, t, k)
}

/// [M3] What a client reads before it sends the async decision: the environment node's own state (the transaction
/// begun), its own sends (it asked for async prewrites, so it did not cancel) and the replies (every key's async
/// prewrite acknowledged, `ts` the largest minimum). Nothing of a store's state, and no timestamp from the TSO.
pub open spec fn decide_guard(cfg: TCfg, ms: MsgState, t: int, ts: int) -> bool {
    &&& ms.ds.env.initial_floor.dom().contains(t)
    &&& async_req(ms.reqs, t)
    &&& decide_ready(cfg.c, ms.reps, t, ts)
}

/// [M3] What a store checks on its own state, beyond the action's guard, when it acts on a request: the decision's
/// timestamp against the minimum its primary lock carries (TiKV's `commit_ts >= lock.min_commit_ts`).
pub open spec fn handle_local(cfg: TCfg, s: NodeState, a: Action, ev: Ev) -> bool {
    match a {
        // [M3-d] a prewrite over a rollback record: the record is the store's own
        Action::Prewrite { txn: t, key: k } => ev.decided_against ==> s.rollback.contains((t, k)),
        // [M3-d] the same; and the fallback: a classic lock of the transaction stands at this store (the batch's own)
        Action::PrewriteAsync { txn: t, key: k, .. } => {
            &&& (ev.decided_against ==> s.rollback.contains((t, k)))
            &&& (ev.fallen_back ==> exists|k2: int| #[trigger] s.locks.dom().contains(k2) && s.locks[k2] == t
                && !s.mins.dom().contains(k2) && !s.pess.dom().contains(k2) && cfg.c[t].keys.contains(k2))
        },
        // [M3-f] the same for the async prewrite of a pessimistic lock
        Action::PrewritePessimisticAsync { txn: t, .. } => {
            ev.fallen_back ==> exists|k2: int| #[trigger] s.locks.dom().contains(k2) && s.locks[k2] == t
                && !s.mins.dom().contains(k2) && !s.pess.dom().contains(k2) && cfg.c[t].keys.contains(k2)
        },
        // [M3-e] a rollback of the primary on the fallback: of a transaction the store has not aborted yet
        Action::AbortPrimary { txn: t } => ev.not_all_mins ==> !s.aborted.contains(t),
        Action::DecideAsync { txn: t, ts } => {
            let p = cfg.c[t].primary;
            s.locks.dom().contains(p) && s.locks[p] == t && s.lock_min.dom().contains(p) && ts >= s.lock_min[p]
        },
        _ => true,
    }
}

/// [M5] What a client reads before it asks the TSO for a commit timestamp: the environment node's own state (the
/// transaction begun, not cancelled; the clock), its own record (no timestamp issued to it for the transaction yet)
/// and the replies (every key's prewrite acknowledged). Nothing of a store's state.
pub open spec fn issue_guard(cfg: TCfg, ms: MsgState, t: int, ts: int) -> bool {
    let e = ms.ds.env;
    &&& cfg.c.dom().contains(t)
    &&& e.initial_floor.dom().contains(t)
    &&& ts > e.clock
    &&& !e.cancelled.contains(t)
    &&& forall|ts0: int| !#[trigger] ms.issued.contains((t, ts0))
    // [M3-b] classic, or async with a minimum the timestamp covers, or [M3-f] the classic prewrite of a pessimistic lock
    // with its conflict point below the timestamp; one of them classic (the fallback)
    &&& forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> ms.reps.contains(Rep::Prewritten { txn: t, key: k }) || acked_le(ms.reps, t, k, ts) || acked_at_lt(ms.reps, t, k, ts)
    &&& exists|k: int| #[trigger] cfg.c[t].keys.contains(k) && acked_classic(ms.reps, t, k)
}

/// [M5-b] What a client reads before it gives a transaction up (`Cancel`): the environment node's own state (begun),
/// its own record (no commit timestamp issued to it) and its own sends (no async prewrite requested). Nothing of a
/// store's state.
pub open spec fn abandon_guard(cfg: TCfg, ms: MsgState, t: int) -> bool {
    &&& cfg.c.dom().contains(t)
    &&& ms.ds.env.initial_floor.dom().contains(t)
    &&& forall|ts0: int| !#[trigger] ms.issued.contains((t, ts0))
    &&& !async_req(ms.reqs, t)
}

/// [M5-b] The evidence of the client's `Cancel`: both claims.
pub open spec fn abandon_ev() -> Ev {
    Ev { pending: true, no_mins: true, ..no_ev() }
}

/// [M5-b] Nothing async of `t` unless a request for it was sent ([M3-f] a pessimistic lock too is prewritten on a
/// request only).
pub open spec fn async_ok(cfg: TCfg, g: State, reqs: Set<Req>, t: int) -> bool {
    async_free(g, t) || async_req(reqs, t)
}

/// [M5] The evidence of an `IssueCommit` whose guard holds of the system: every claim.
pub open spec fn issue_ev() -> Ev {
    Ev { pending: true, all_locked: true, lower_ok: true, ticket_ok: true, mins_ok: true, not_all_mins: true, cp_ok: true, ..no_ev() }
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
pub open spec fn good(c: Config, s: State, f: MFact) -> bool {
    match f {
        MFact::Begun(t) => s.lower.dom().contains(t),
        MFact::Snap(ts) => s.snapshots.contains(ts),
        // [M5] or the transaction can no longer be committed by it at all (`msg_locks::ticket_good`)
        MFact::Ticket(t, ts) => ticket_good(s, t, ts),
        MFact::Commit(t, c) => s.commit_auth.dom().contains(t) && s.commit_auth[t] == c,
        MFact::Against(t) => s.abort_auth.contains(t) || s.cancelled.contains(t) || fence_told(c, s, t), // [M3-c] or a fence
        // [M3] the keys' async locks and their maximum, or no decision can be made any more
        MFact::AsyncReady(t, ts) => async_ready(c, s, t, ts),
        // [M3-b] a fence stands, or the transaction is below the safe point
        MFact::Fenced(t) => fence_told(c, s, t),
        MFact::FellBack(t) => fell_back_told(c, s, t), // [M3-e]
        MFact::SafePoint(v) => s.safe_point >= v, // [M4]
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
    requires config_ok(c), inv(c, s), enabled(c, s, a), good(c, s, f),
    ensures good(c, apply(c, s, a), f),
{
    let n = apply(c, s, a);
    match f {
        MFact::Ticket(t, ts) => { lemma_ticket_good_stable(c, s, a, t, ts); },
        MFact::AsyncReady(t, ts) => { lemma_async_ready_stable(c, s, a, t, ts); },
        MFact::Fenced(t) => { lemma_fence_told_stable(c, s, a, t); },
        MFact::FellBack(t) => { lemma_fell_back_told_stable(c, s, a, t); },
        MFact::SafePoint(v) => { step_monotone(c, s, a); assert(n.safe_point >= s.safe_point); },
        MFact::Begun(t) => { lemma_step_keeps_fact(c, s, a, Fact::Begun(t)); },
        MFact::Snap(ts) => { lemma_step_keeps_fact(c, s, a, Fact::Snap(ts)); },
        MFact::Commit(t, v) => { lemma_step_keeps_fact(c, s, a, Fact::Commit(t, v)); },
        MFact::Against(t) => {
            step_monotone(c, s, a);
            if s.abort_auth.contains(t) { lemma_abort_auth_kept(c, s, a, t); }
            else if !s.cancelled.contains(t) { lemma_fence_told_stable(c, s, a, t); }
        },
    }
}

/// What a reply says.
pub open spec fn rep_true(c: Config, s: State, r: Rep) -> bool {
    match r {
        Rep::Committed { txn: t, ts } => good(c, s, MFact::Commit(t, ts)),
        Rep::Aborted { txn: t } => s.abort_auth.contains(t),
        // [M5] an acknowledgement says nothing that stays true by itself; together they say `acks_kept`
        Rep::Prewritten { .. } => true,
        // [M3] the same: together they say `acks_kept`
        Rep::PrewrittenAsync { .. } => true,
        Rep::Fenced { txn: t } => good(c, s, MFact::Fenced(t)), // [M3-b]
        Rep::PrewrittenAt { .. } => true, // [M3-f] with the others: `acks_kept`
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
    /// [M5] A client that holds every key's prewrite acknowledgement is issued a commit timestamp, and the model's
    /// guard holds: the timestamp is the transaction's ticket (`IssueCommit`).
    Issue { txn: int, ts: int },
    /// [M5] The same client step when the model's guard does not hold (a resolver aborted the transaction meanwhile,
    /// its floor was pushed past the timestamp, ...): the client has the timestamp and no ticket was issued.
    IssueVoid { txn: int, ts: int },
    /// [M5-b] A client gives a transaction up (`Cancel`).
    Abandon { txn: int },
}

/// The replies after a store's action: the primary's status reply when it tells a commit.
pub open spec fn reps_after(reps: Set<Rep>, a: Action, post: NodeState) -> Set<Rep> {
    match a {
        Action::ObserveStatus { txn: t } =>
            if post.commit_auth.dom().contains(t) { reps.insert(Rep::Committed { txn: t, ts: post.commit_auth[t] }) }
            else if post.abort_auth.contains(t) { reps.insert(Rep::Aborted { txn: t }) } else { reps },
        // [M5] a classic prewrite is acknowledged
        Action::Prewrite { txn: t, key: k } => reps.insert(Rep::Prewritten { txn: t, key: k }),
        // [M3] an async prewrite is acknowledged with the minimum it recorded
        Action::PrewriteAsync { txn: t, key: k, min } => reps.insert(Rep::PrewrittenAsync { txn: t, key: k, min }),
        // [M3-b] a fence is told
        Action::FenceSecondary { txn: t, .. } => reps.insert(Rep::Fenced { txn: t }),
        // [M3-f] the prewrite of a pessimistic lock is acknowledged: classic, with the conflict point; async, as any
        Action::PrewritePessimistic { txn: t, key: k } => reps.insert(Rep::PrewrittenAt { txn: t, key: k, cp: post.cp[(t, k)] }),
        Action::PrewritePessimisticAsync { txn: t, key: k, min } => reps.insert(Rep::PrewrittenAsync { txn: t, key: k, min }),
        _ => reps,
    }
}

/// [M5] The clients' record after an action: `IssueCommit` adds its pair.
pub open spec fn issued_after(issued: Set<(int, int)>, a: Action) -> Set<(int, int)> {
    match a { Action::IssueCommit { txn, ts } => issued.insert((txn, ts)), _ => issued }
}

pub open spec fn msg_step(cfg: TCfg, ms: MsgState, ms_: MsgState, l: MsgLabel) -> bool {
    match l {
        MsgLabel::Send(m) => can_send(cfg, ms, m) && ms_ == (MsgState { reqs: ms.reqs.insert(m), ..ms }),
        // [M5] the client's step: `issue_guard`. Which of the two it is is not the client's to know
        // (`lemma_issue_always`): the timestamp is good either way (`msg_inv`)
        MsgLabel::Issue { txn: t, ts } => {
            let a = Action::IssueCommit { txn: t, ts };
            &&& issue_guard(cfg, ms, t, ts)
            &&& enabled(cfg.c, abs(cfg, ms.ds), a)
            &&& ms_.ds == update_node(ms.ds, cfg.n, local_apply(cfg, ms.ds.env, issue_ev(), a))
            &&& ms_.reqs == ms.reqs && ms_.reps == ms.reps && ms_.issued == ms.issued.insert((t, ts))
        },
        MsgLabel::IssueVoid { txn: t, ts } => {
            &&& issue_guard(cfg, ms, t, ts)
            &&& !enabled(cfg.c, abs(cfg, ms.ds), Action::IssueCommit { txn: t, ts })
            &&& ms_ == (MsgState { issued: ms.issued.insert((t, ts)), ..ms })
        },
        // [M5-b] the client's cancellation: its guard is its own, and the model's action is always enabled under it
        MsgLabel::Abandon { txn: t } => {
            &&& abandon_guard(cfg, ms, t)
            &&& ms_ == (MsgState { ds: update_node(ms.ds, cfg.n, local_apply(cfg, ms.ds.env, abandon_ev(), Action::Cancel { txn: t })), ..ms })
        },
        MsgLabel::Handle { node: i, req: m, action: a, ev } => {
            let lab = TLabel { action: a, ev };
            &&& is_store(cfg, i)
            &&& ms.reqs.contains(m)
            &&& serves(cfg, m, a)
            &&& msg_label(lab)
            &&& forall|f: MFact| #[trigger] claims(lab, f) ==> req_facts(cfg, m, f)
            &&& sp_promise(abs(cfg, ms.ds), lab)
            &&& handle_local(cfg, node_at(ms.ds, i), a, ev) // [M3]
            &&& node_action(cfg, i, node_at(ms.ds, i), node_at(ms_.ds, i), a, ev)
            &&& ms_.ds == update_node(ms.ds, i, node_at(ms_.ds, i))
            &&& ms_.reqs == ms.reqs && ms_.issued == ms.issued
            &&& ms_.reps == reps_after(ms.reps, a, node_at(ms_.ds, i))
        },
        MsgLabel::Local { node: i, action: a } => {
            &&& is_store(cfg, i)
            &&& !(a is PrewritePessimistic) && !(a is PrewritePessimisticAsync) // [M3-f] a prewrite is on a request
            &&& node_action(cfg, i, node_at(ms.ds, i), node_at(ms_.ds, i), a, no_ev())
            &&& ms_.ds == update_node(ms.ds, i, node_at(ms_.ds, i))
            &&& ms_.reqs == ms.reqs && ms_.reps == ms.reps && ms_.issued == ms.issued
        },
        MsgLabel::Env { action: a, ev } => {
            &&& dist_step(cfg, ms.ds, ms_.ds, DistLabel { node: cfg.n, action: a, ev })
            // [M3] a client that asked for an async prewrite of a transaction does not cancel it
            &&& (a matches Action::Cancel { txn } ==> !async_req(ms.reqs, txn))
            &&& ms_.reqs == ms.reqs && ms_.reps == ms.reps
            // [M5] a commit timestamp issued on the environment's claims is the client's too
            &&& ms_.issued == issued_after(ms.issued, a)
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
        MsgLabel::Send(_) | MsgLabel::IssueVoid { .. } => Action::Stutter,
        MsgLabel::Handle { action, .. } | MsgLabel::Local { action, .. } | MsgLabel::Env { action, .. } => action,
        MsgLabel::Issue { txn, ts } => Action::IssueCommit { txn, ts },
        MsgLabel::Abandon { txn } => Action::Cancel { txn },
    }
}

/// A step that moves no node: a send, and a commit timestamp that did not become the ticket.
pub open spec fn quiet(l: MsgLabel) -> bool { l is Send || l is IssueVoid }

/// [M5] THE CLIENT'S STEP IS ITS OWN: whenever `issue_guard` holds, one of the two steps is taken, to this state.
pub open spec fn issue_label(cfg: TCfg, ms: MsgState, t: int, ts: int) -> MsgLabel {
    if enabled(cfg.c, abs(cfg, ms.ds), Action::IssueCommit { txn: t, ts }) { MsgLabel::Issue { txn: t, ts } } else { MsgLabel::IssueVoid { txn: t, ts } }
}

pub open spec fn issue_post(cfg: TCfg, ms: MsgState, t: int, ts: int) -> MsgState {
    let a = Action::IssueCommit { txn: t, ts };
    if enabled(cfg.c, abs(cfg, ms.ds), a) {
        MsgState { ds: update_node(ms.ds, cfg.n, local_apply(cfg, ms.ds.env, issue_ev(), a)), issued: ms.issued.insert((t, ts)), ..ms }
    } else {
        MsgState { issued: ms.issued.insert((t, ts)), ..ms }
    }
}

pub proof fn lemma_issue_always(cfg: TCfg, ms: MsgState, t: int, ts: int)
    requires issue_guard(cfg, ms, t, ts),
    ensures msg_step(cfg, ms, issue_post(cfg, ms, t, ts), issue_label(cfg, ms, t, ts)),
{
}

// ---------------------------------------------------------------------------------------------------
// The invariant: what a sent message says is true
// ---------------------------------------------------------------------------------------------------

pub open spec fn msg_inv(cfg: TCfg, ms: MsgState) -> bool {
    &&& dist_inv(cfg, ms.ds)
    &&& forall|m: Req, f: MFact| ms.reqs.contains(m) && #[trigger] req_facts(cfg, m, f) ==> good(cfg.c, abs(cfg, ms.ds), f)
    &&& forall|r: Rep| #[trigger] ms.reps.contains(r) ==> rep_true(cfg.c, abs(cfg, ms.ds), r)
    // [M5] the prewrite acknowledgements, together; the issued commit timestamps; the TSO's tickets are among them
    &&& forall|t: int| #[trigger] acks_kept(abs(cfg, ms.ds), ms.reps, t)
    &&& forall|p: (int, int)| #[trigger] ms.issued.contains(p) ==> ticket_good(abs(cfg, ms.ds), p.0, p.1)
    &&& tickets_issued(abs(cfg, ms.ds), ms.issued)
    // [M5-b] nothing async of a transaction unless a request for it was sent
    &&& forall|t: int| #[trigger] async_ok(cfg, abs(cfg, ms.ds), ms.reqs, t)
    // [M3] a cancelled transaction has no async prewrite request; a decision request is of a transaction with one
    &&& forall|t: int| #[trigger] abs(cfg, ms.ds).cancelled.contains(t) ==> !async_req(ms.reqs, t)
    &&& forall|t: int, ts: int| #[trigger] ms.reqs.contains(Req::Decide { txn: t, ts }) ==> async_req(ms.reqs, t)
}

/// A request a client may send says what is true.
pub proof fn lemma_send_good(cfg: TCfg, ms: MsgState, m: Req, f: MFact)
    requires tcfg_ok(cfg), msg_inv(cfg, ms), can_send(cfg, ms, m), req_facts(cfg, m, f),
    ensures good(cfg.c, abs(cfg, ms.ds), f),
{
    let g = global(cfg, ms.ds);
    lemma_global_chars(cfg, ms.ds);
    match m {
        Req::Commit { txn: t, ts } => {
            assert(g.lower.dom().contains(t));
            if f == MFact::Ticket(t, ts) {
                if ms.issued.contains((t, ts)) && !(ms.ds.env.tickets.dom().contains(t) && ms.ds.env.tickets[t] == ts) {
                    assert(ticket_good(g, (t, ts).0, (t, ts).1));
                } else if gdecided(cfg, ms.ds).dom().contains(t) {
                    // an async decision is a commit
                    assert(g.async_decided.contains(t));
                    assert(g.commits.dom().contains(t));
                } else {
                    assert(ms.ds.env.tickets.dom().contains(t));
                    assert(g.tickets.dom().contains(t));
                    assert(g.tickets[t] == ts);
                }
            }
        },
        Req::CommitKey { txn: t, ts, .. } => {
            if ms.reps.contains(Rep::Committed { txn: t, ts }) {
                assert(rep_true(cfg.c, g, Rep::Committed { txn: t, ts }));
            } else {
                // [DS-W9] the store's own commit authority
                let j = choose|j: int| is_store(cfg, j) && #[trigger] own_send(cfg, node_at(ms.ds, j), m);
                lemma_own_send(cfg, ms, j, m);
            }
        },
        Req::Prewrite { txn: t, .. } => { assert(g.lower.dom().contains(t)); },
        Req::Status { txn: t } => { assert(g.lower.dom().contains(t)); },
        Req::Lock { txn: t, .. } => { assert(g.lower.dom().contains(t)); },
        Req::PrewriteAsync { txn: t, .. } => { assert(g.lower.dom().contains(t)); },
        Req::Decide { txn: t, ts } => {
            if decide_guard(cfg, ms, t, ts) {
                assert(g.lower.dom().contains(t));
                assert(acks_kept(g, ms.reps, t));
                lemma_decide_ready(cfg.c, g, ms.reps, t, ts);
            } else {
                // [DS-W9] the store's own async locks
                let j = choose|j: int| is_store(cfg, j) && #[trigger] own_send(cfg, node_at(ms.ds, j), m);
                lemma_own_send(cfg, ms, j, m);
            }
        },
        Req::RollbackSync { txn: t } => {
            assert(sync_guard(cfg, ms, t));
            assert(g.lower.dom().contains(t));
            let k = choose|k: int| #[trigger] acked_classic(ms.reps, t, k);
            assert(acks_kept(g, ms.reps, t));
            lemma_fell_back(cfg.c, g, ms.reps, t, k);
        },
        Req::RollbackFenced { txn: t } => {
            assert(ms.reps.contains(Rep::Fenced { txn: t }));
            assert(rep_true(cfg.c, g, Rep::Fenced { txn: t }));
        },
        Req::Read { ts, .. } => {},
        Req::Gc { sp } => { assert(g.safe_point == ms.ds.env.safe_point); },
        Req::Rollback { txn: t, .. } => {
            if ms.reps.contains(Rep::Aborted { txn: t }) { assert(rep_true(cfg.c, g, Rep::Aborted { txn: t })); }
            else if ms.reps.contains(Rep::Fenced { txn: t }) { assert(rep_true(cfg.c, g, Rep::Fenced { txn: t })); }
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
        forall|f: MFact| #[trigger] claims(l, f) ==> good(cfg.c, abs(cfg, ds), f),
        sp_promise(abs(cfg, ds), l),
        handle_local(cfg, node_at(ds, i), l.action, l.ev),
        l.action matches Action::DecideAsync { txn, .. } ==> !abs(cfg, ds).cancelled.contains(txn),
        l.action matches Action::AbortPrimary { txn } ==> l.ev.not_all_mins ==> !abs(cfg, ds).cancelled.contains(txn) || async_free(abs(cfg, ds), txn),
    ensures ev_ok(cfg, abs(cfg, ds), l),
{
    let g = global(cfg, ds);
    let s = ds.stores[i];
    assert(node_at(ds, i) == s);
    lemma_global_chars(cfg, ds);
    match l.action {
        Action::Prewrite { txn: t, key: k } => {
            assert(claims(l, MFact::Begun(t)) ==> good(cfg.c, g, MFact::Begun(t)));
            // [M3-d] the store's rollback record has a ground (`wf`), and above the safe point it is one of three
            if l.ev.decided_against {
                assert(hosted(cfg, k) && home_of(cfg, k) == i);
                assert(g.rollback.contains((t, k)));
                assert(t > g.safe_point);
            }
        },
        Action::PrewriteAsync { txn: t, key: k, .. } => {
            assert(claims(l, MFact::Begun(t)) ==> good(cfg.c, g, MFact::Begun(t)));
            if l.ev.decided_against {
                assert(hosted(cfg, k) && home_of(cfg, k) == i);
                assert(g.rollback.contains((t, k)));
                assert(t > g.safe_point);
            }
            if l.ev.fallen_back {
                let k2 = choose|k2: int| #[trigger] s.locks.dom().contains(k2) && s.locks[k2] == t
                    && !s.mins.dom().contains(k2) && !s.pess.dom().contains(k2) && cfg.c[t].keys.contains(k2);
                assert(hosted(cfg, k2) && home_of(cfg, k2) == i);
                assert(ds.stores[home_of(cfg, k2)] == s);
                assert(ds.stores[home_of(cfg, k2)].locks.dom().contains(k2));
                assert(g.locks.dom().contains(k2));
                assert(g.locks[k2] == ds.stores[home_of(cfg, k2)].locks[k2]);
                assert(g.locks[k2] == t);
                assert(owns(g, t, k2));
                assert(!g.mins.dom().contains(k2) && !g.pess.dom().contains(k2));
                assert(fallen_back(cfg.c, g, t));
            }
        },
        Action::ObserveStatus { txn: t } => { assert(claims(l, MFact::Begun(t)) ==> good(cfg.c, g, MFact::Begun(t))); },
        Action::AbortPrimary { txn: t } => {
            assert(claims(l, MFact::Begun(t)) ==> good(cfg.c, g, MFact::Begun(t)));
            // [M3-b] the fence's reply, above the safe point (the promise)
            assert(claims(l, MFact::Fenced(t)) ==> good(cfg.c, g, MFact::Fenced(t)));
            // [M3-e] the fallback: the escapes of `fell_back_told` refuted on the store's own state, by the promise, and
            // (cancelled) by the client's discipline — a cancelled transaction has nothing async at all
            if l.ev.not_all_mins {
                assert(claims(l, MFact::FellBack(t)));
                assert(good(cfg.c, g, MFact::FellBack(t)));
                assert(!g.aborted.contains(t) && !g.commits.dom().contains(t));
                assert(t > g.safe_point);
                if g.cancelled.contains(t) {
                    assert(async_free(g, t));
                    assert(cfg.c[t].keys.contains(cfg.c[t].primary));
                    assert(!(owns(g, t, cfg.c[t].primary) && g.mins.dom().contains(cfg.c[t].primary)));
                } else {
                    lemma_fell_back_no_mins(cfg.c, g, t);
                }
            }
        },
        Action::PushMin { txn: t, .. } => { assert(claims(l, MFact::Begun(t)) ==> good(cfg.c, g, MFact::Begun(t))); },
        Action::FenceSecondary { txn: t, .. } => { assert(claims(l, MFact::Begun(t)) ==> good(cfg.c, g, MFact::Begun(t))); },
        Action::ReadKey { read: r } => { assert(claims(l, MFact::Snap(r.ts)) ==> good(cfg.c, g, MFact::Snap(r.ts))); },
        Action::ResolveCommit { txn: t, .. } => {
            if l.ev.commit is Some { assert(claims(l, MFact::Commit(t, l.ev.commit->Some_0))); }
        },
        Action::ResolveAbort { txn: t, .. } => { assert(claims(l, MFact::Against(t)) ==> good(cfg.c, g, MFact::Against(t))); },
        Action::AcquirePessimistic { txn: t, .. } => { assert(claims(l, MFact::Begun(t)) ==> good(cfg.c, g, MFact::Begun(t))); },
        Action::CommitPrimary { txn: t } => {
            assert(claims(l, MFact::Begun(t)) ==> good(cfg.c, g, MFact::Begun(t)));
            let p = cfg.c[t].primary;
            let ts = l.ev.ticket->Some_0;
            assert(claims(l, MFact::Ticket(t, ts)));
            assert(good(cfg.c, g, MFact::Ticket(t, ts)));
            // the primary's lock carries the floor (`partition_ok`), and the store found the ticket at or above it
            assert(s.locks.dom().contains(p) && s.locks[p] == t);
            assert(lock_min_ok(cfg, ds, i, p));
            assert(g.lower[t] == lower_of(cfg, ds, t));
            assert(ts >= g.lower[t]);
            // [M5] the escapes of `ticket_good`, each refuted on the store's own state
            assert(!g.aborted.contains(t) && !g.commits.dom().contains(t));
            assert(cfg.c[t].keys.contains(p));
            assert(hosted(cfg, p) && home_of(cfg, p) == i);
            assert(ds.stores[home_of(cfg, p)] == s);
            assert(ds.stores[home_of(cfg, p)].locks.dom().contains(p));
            assert(g.locks.dom().contains(p));
            assert(g.locks[p] == ds.stores[home_of(cfg, p)].locks[p]);
            assert(g.locks[p] == t);
            assert(t > g.safe_point);
            assert(g.tickets.dom().contains(t) && g.tickets[t] == ts);
        },
        // [M3-f] the fallback claim of a pessimistic lock's async prewrite: the store's own classic lock
        Action::PrewritePessimisticAsync { txn: t, .. } => {
            if l.ev.fallen_back {
                let k2 = choose|k2: int| #[trigger] s.locks.dom().contains(k2) && s.locks[k2] == t
                    && !s.mins.dom().contains(k2) && !s.pess.dom().contains(k2) && cfg.c[t].keys.contains(k2);
                assert(hosted(cfg, k2) && home_of(cfg, k2) == i);
                assert(ds.stores[home_of(cfg, k2)] == s);
                assert(ds.stores[home_of(cfg, k2)].locks.dom().contains(k2));
                assert(g.locks.dom().contains(k2));
                assert(g.locks[k2] == ds.stores[home_of(cfg, k2)].locks[k2]);
                assert(g.locks[k2] == t);
                assert(owns(g, t, k2));
                assert(!g.mins.dom().contains(k2) && !g.pess.dom().contains(k2));
                assert(fallen_back(cfg.c, g, t));
            }
        },
        // [M3] the decision: the request says `async_ready`; the primary refutes its escapes on its own state
        Action::DecideAsync { txn: t, ts } => {
            assert(claims(l, MFact::Begun(t)) ==> good(cfg.c, g, MFact::Begun(t)));
            let p = cfg.c[t].primary;
            assert(claims(l, MFact::AsyncReady(t, ts)));
            assert(good(cfg.c, g, MFact::AsyncReady(t, ts)));
            assert(async_ready(cfg.c, g, t, ts));
            assert(!g.aborted.contains(t) && !g.commits.dom().contains(t));
            assert(cfg.c[t].keys.contains(p));
            assert(hosted(cfg, p) && home_of(cfg, p) == i);
            assert(ds.stores[home_of(cfg, p)] == s);
            assert(ds.stores[home_of(cfg, p)].locks.dom().contains(p));
            assert(g.locks.dom().contains(p));
            assert(g.locks[p] == ds.stores[home_of(cfg, p)].locks[p]);
            assert(g.locks[p] == t);
            assert(t > g.safe_point);
            assert(!settled(g, t));
            assert(all_locked(cfg.c, g, t) && all_mins(cfg.c, g, t) && max_min(cfg.c, g, t, ts));
            // the primary's lock carries the floor
            assert(lock_min_ok(cfg, ds, i, p));
            assert(g.lower[t] == lower_of(cfg, ds, t));
            assert(ts >= g.lower[t]);
        },
        // [M4] a collection: the request says the safe point reached the value the store used
        Action::GcVersion { .. } | Action::GcDelete { .. } | Action::GcNeutral { .. } | Action::GcFence { .. } => {
            if l.ev.safe_point is Some {
                assert(claims(l, MFact::SafePoint(l.ev.safe_point->Some_0)));
                assert(good(cfg.c, g, MFact::SafePoint(l.ev.safe_point->Some_0)));
            }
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
        dl.action matches Action::PrewriteAsync { txn, key, .. } ==> ms.reqs.contains(Req::PrewriteAsync { txn, key }),
        dl.action matches Action::Cancel { txn } ==> !async_req(ms.reqs, txn),
        dl.action matches Action::PrewritePessimisticAsync { txn, key, .. } ==> ms.reqs.contains(Req::PrewriteAsync { txn, key }),
    ensures
        forall|t: int| #[trigger] abs(cfg, ds_).cancelled.contains(t) ==> !async_req(ms.reqs, t),
        forall|t: int| #[trigger] async_ok(cfg, abs(cfg, ds_), ms.reqs, t),
        dist_inv(cfg, ds_),
        step(cfg.c, abs(cfg, ms.ds), abs(cfg, ds_), dl.action),
        forall|m: Req, f: MFact| ms.reqs.contains(m) && #[trigger] req_facts(cfg, m, f) ==> good(cfg.c, abs(cfg, ds_), f),
        forall|r: Rep| #[trigger] ms.reps.contains(r) ==> rep_true(cfg.c, abs(cfg, ds_), r),
        forall|t: int| #[trigger] acks_kept(abs(cfg, ds_), ms.reps, t),
        forall|p: (int, int)| #[trigger] ms.issued.contains(p) ==> ticket_good(abs(cfg, ds_), p.0, p.1),
        tickets_issued(abs(cfg, ds_), issued_after(ms.issued, dl.action)),
        abs(cfg, ds_) == apply(cfg.c, abs(cfg, ms.ds), dl.action), enabled(cfg.c, abs(cfg, ms.ds), dl.action),
{
    theorem_dist_step(cfg, ms.ds, ds_, dl);
    let g = abs(cfg, ms.ds);
    assert forall|t: int| #[trigger] acks_kept(abs(cfg, ds_), ms.reps, t) by {
        assert(acks_kept(g, ms.reps, t));
        lemma_acks_kept_stable(cfg.c, g, dl.action, ms.reps, t);
    }
    assert forall|p: (int, int)| #[trigger] ms.issued.contains(p) implies ticket_good(abs(cfg, ds_), p.0, p.1) by {
        lemma_ticket_good_stable(cfg.c, g, dl.action, p.0, p.1);
    }
    lemma_tickets_issued_stable(cfg.c, g, dl.action, ms.issued);
    assert forall|t: int| #[trigger] abs(cfg, ds_).cancelled.contains(t) implies !async_req(ms.reqs, t) by {
        if !g.cancelled.contains(t) { assert(dl.action == Action::Cancel { txn: t }); }
    }
    lemma_global_chars(cfg, ms.ds);
    assert forall|t: int| #[trigger] async_ok(cfg, abs(cfg, ds_), ms.reqs, t) by {
        assert(async_ok(cfg, g, ms.reqs, t));
        match dl.action {
            Action::PrewriteAsync { txn, key, .. } => {
                if txn == t { assert(ms.reqs.contains(Req::PrewriteAsync { txn: t, key })); assert(async_req(ms.reqs, t)); }
                else if async_free(g, t) { lemma_async_free_stable(cfg.c, g, dl.action, t); }
            },
            Action::PrewritePessimisticAsync { txn, key, .. } => {
                if txn == t { assert(ms.reqs.contains(Req::PrewriteAsync { txn: t, key })); assert(async_req(ms.reqs, t)); }
                else if async_free(g, t) { lemma_async_free_stable(cfg.c, g, dl.action, t); }
            },
            _ => { if async_free(g, t) { lemma_async_free_stable(cfg.c, g, dl.action, t); } },
        }
    }
    assert forall|m: Req, f: MFact| ms.reqs.contains(m) && #[trigger] req_facts(cfg, m, f) implies good(cfg.c, abs(cfg, ds_), f) by {
        lemma_good_stable(cfg.c, g, dl.action, f);
    }
    assert forall|r: Rep| #[trigger] ms.reps.contains(r) implies rep_true(cfg.c, abs(cfg, ds_), r) by {
        assert(rep_true(cfg.c, g, r));
        match r {
            Rep::Committed { txn: t, ts } => { lemma_good_stable(cfg.c, g, dl.action, MFact::Commit(t, ts)); },
            Rep::Aborted { txn: t } => { lemma_abort_auth_kept(cfg.c, g, dl.action, t); },
            Rep::Prewritten { .. } => {},
            Rep::PrewrittenAsync { .. } => {},
            Rep::Fenced { txn: t } => { lemma_good_stable(cfg.c, g, dl.action, MFact::Fenced(t)); },
            Rep::PrewrittenAt { .. } => {},
        }
    }
}

/// ONE STEP: a send changes no node; every other step is a step of the distributed specification, with its evidence
/// true (for `Handle` and `Local`, proved here; for `Env`, the step's premise). The invariant is kept.
pub proof fn theorem_msg_step(cfg: TCfg, ms: MsgState, ms_: MsgState, l: MsgLabel)
    requires tcfg_ok(cfg), msg_inv(cfg, ms), msg_step(cfg, ms, ms_, l),
    ensures
        msg_inv(cfg, ms_),
        quiet(l) ==> ms_.ds == ms.ds,
        !quiet(l) ==> dist_step(cfg, ms.ds, ms_.ds, DistLabel { node: msg_node(cfg, l), action: model_action(l), ev: msg_ev(l) }),
        step(cfg.c, abs(cfg, ms.ds), abs(cfg, ms_.ds), model_action(l)),
{
    match l {
        MsgLabel::Send(m) => {
            assert forall|m2: Req, f: MFact| ms_.reqs.contains(m2) && #[trigger] req_facts(cfg, m2, f) implies good(cfg.c, abs(cfg, ms_.ds), f) by {
                if m2 == m { lemma_send_good(cfg, ms, m, f); }
            }
            assert forall|t: int| #[trigger] async_ok(cfg, abs(cfg, ms_.ds), ms_.reqs, t) by {
                assert(async_ok(cfg, abs(cfg, ms.ds), ms.reqs, t));
                if async_req(ms.reqs, t) {
                    let k = choose|k: int| #[trigger] ms.reqs.contains(Req::PrewriteAsync { txn: t, key: k });
                    assert(ms_.reqs.contains(Req::PrewriteAsync { txn: t, key: k }));
                }
            }
            // [M3]
            lemma_global_chars(cfg, ms.ds);
            assert forall|t: int| #[trigger] abs(cfg, ms_.ds).cancelled.contains(t) implies !async_req(ms_.reqs, t) by {
                lemma_async_req_sent(ms.reqs, m, t);
                assert(ms.ds.env.cancelled.contains(t));
            }
            assert forall|t: int, ts: int| #[trigger] ms_.reqs.contains(Req::Decide { txn: t, ts }) implies async_req(ms_.reqs, t) by {
                lemma_async_req_sent(ms.reqs, m, t);
                if !ms.reqs.contains(Req::Decide { txn: t, ts }) && !decide_guard(cfg, ms, t, ts) {
                    // [DS-W9] an own-state decision: the store's async locks were asked for
                    let j = choose|j: int| is_store(cfg, j) && #[trigger] own_send(cfg, node_at(ms.ds, j), m);
                    lemma_own_send(cfg, ms, j, m);
                }
            }

        },
        MsgLabel::Issue { txn: t, ts } => {
            let a = Action::IssueCommit { txn: t, ts };
            let g = abs(cfg, ms.ds);
            lemma_global_chars(cfg, ms.ds);
            assert(ms.ds.stores.len() == cfg.n);
            let dl = DistLabel { node: cfg.n, action: a, ev: issue_ev() };
            assert(node_at(ms.ds, cfg.n) == ms.ds.env);
            assert(node_at(ms_.ds, cfg.n) == local_apply(cfg, ms.ds.env, issue_ev(), a));
            assert(ev_ok(cfg, g, TLabel { action: a, ev: issue_ev() }));
            assert(dist_step(cfg, ms.ds, ms_.ds, dl));
            lemma_msgs_kept(cfg, ms, ms_.ds, dl);
            let g_ = abs(cfg, ms_.ds);
            assert(ticket_good(g_, t, ts));
            assert forall|p: (int, int)| #[trigger] ms_.issued.contains(p) implies ticket_good(g_, p.0, p.1) by {
                if p != (t, ts) { assert(ms.issued.contains(p)); }
            }
        },
        MsgLabel::Abandon { txn: t } => {
            let a = Action::Cancel { txn: t };
            let g = abs(cfg, ms.ds);
            lemma_global_chars(cfg, ms.ds);
            assert(ms.ds.stores.len() == cfg.n);
            assert(async_ok(cfg, g, ms.reqs, t));
            assert(abandon_ready(cfg.c, g, ms.issued, t));
            lemma_abandon_enabled(cfg.c, g, ms.issued, t);
            let dl = DistLabel { node: cfg.n, action: a, ev: abandon_ev() };
            assert(node_at(ms.ds, cfg.n) == ms.ds.env);
            assert(node_at(ms_.ds, cfg.n) == local_apply(cfg, ms.ds.env, abandon_ev(), a));
            // the environment's own ticket would be the model's
            assert(!ms.ds.env.tickets.dom().contains(t)) by {
                if ms.ds.env.tickets.dom().contains(t) { assert(g.tickets.dom().contains(t)); }
            }
            assert(ev_ok(cfg, g, TLabel { action: a, ev: abandon_ev() }));
            assert(dist_step(cfg, ms.ds, ms_.ds, dl));
            lemma_msgs_kept(cfg, ms, ms_.ds, dl);
        },
        MsgLabel::IssueVoid { txn: t, ts } => {
            let g = abs(cfg, ms.ds);
            lemma_global_chars(cfg, ms.ds);
            assert(acks_kept(g, ms.reps, t));
            assert(issue_ready(cfg.c, g, ms.reps, ms.issued, t, ts));
            lemma_issue_void(cfg.c, g, ms.reps, ms.issued, t, ts);
            assert forall|p: (int, int)| #[trigger] ms_.issued.contains(p) implies ticket_good(g, p.0, p.1) by {
                if p != (t, ts) { assert(ms.issued.contains(p)); }
            }
            assert(step(cfg.c, g, g, Action::Stutter));
        },
        MsgLabel::Handle { node: i, req: m, action: a, ev } => {
            let lab = TLabel { action: a, ev };
            let post = node_at(ms_.ds, i);
            assert forall|f: MFact| #[trigger] claims(lab, f) implies good(cfg.c, abs(cfg, ms.ds), f) by {
                assert(req_facts(cfg, m, f));
            }
            // [M3] a decision request is of a transaction its client did not cancel
            if a is DecideAsync {
                let t = a->DecideAsync_txn;
                assert(m == Req::Decide { txn: t, ts: a->DecideAsync_ts });
                assert(async_req(ms.reqs, t));
            }
            assert(!(a is Cancel));
            // [M3-e] a rollback on the fallback: its transaction is optimistic, so cancelled means nothing async
            if a is AbortPrimary && ev.not_all_mins {
                let t = a->AbortPrimary_txn;
                assert(claims(lab, MFact::FellBack(t)));
                assert(async_ok(cfg, abs(cfg, ms.ds), ms.reqs, t));
            }
            lemma_handle_ev_ok(cfg, ms.ds, i, lab, post);
            let dl = DistLabel { node: i, action: a, ev };
            assert(dist_step(cfg, ms.ds, ms_.ds, dl));
            lemma_msgs_kept(cfg, ms, ms_.ds, dl);
            assert(!(a is IssueCommit));
            // [M5] [M3] the acknowledgement the step sends joins the others
            let g_ = abs(cfg, ms_.ds);
            assert forall|t: int| #[trigger] acks_kept(g_, ms_.reps, t) by {
                assert(acks_kept(g_, ms.reps, t));
                match a {
                    Action::Prewrite { txn: u, key: k } => {
                        if u == t {
                            assert(acks_kept(abs(cfg, ms.ds), ms.reps, t));
                            lemma_acks_kept_reply(cfg.c, abs(cfg, ms.ds), ms.reps, t, k);
                        } else {
                            lemma_acks_kept_other(g_, ms.reps, Rep::Prewritten { txn: u, key: k }, t);
                        }
                    },
                    Action::PrewriteAsync { txn: u, key: k, min } => {
                        if u == t {
                            assert(acks_kept(abs(cfg, ms.ds), ms.reps, t));
                            lemma_acks_kept_reply_async(cfg.c, abs(cfg, ms.ds), a, ms.reps, t, k, min);
                        } else {
                            lemma_acks_kept_other(g_, ms.reps, Rep::PrewrittenAsync { txn: u, key: k, min }, t);
                        }
                    },
                    // [M3-f] the prewrites of a pessimistic lock
                    Action::PrewritePessimisticAsync { txn: u, key: k, min } => {
                        if u == t {
                            assert(acks_kept(abs(cfg, ms.ds), ms.reps, t));
                            lemma_acks_kept_reply_async(cfg.c, abs(cfg, ms.ds), a, ms.reps, t, k, min);
                        } else {
                            lemma_acks_kept_other(g_, ms.reps, Rep::PrewrittenAsync { txn: u, key: k, min }, t);
                        }
                    },
                    Action::PrewritePessimistic { txn: u, key: k } => {
                        if u == t {
                            assert(acks_kept(abs(cfg, ms.ds), ms.reps, t));
                            lemma_acks_kept_reply_at(cfg.c, abs(cfg, ms.ds), ms.reps, t, k);
                            // the conflict point in the reply is the store's, which is the system's
                            lemma_global_chars(cfg, ms_.ds);
                            assert(ms.ds.stores.len() == cfg.n);
                            assert(ms_.ds.stores[i] == post);
                            assert(hosted(cfg, k) && home_of(cfg, k) == i);
                            assert(g_.cp.dom().contains((t, k)));
                            assert(g_.cp[(t, k)] == post.cp[(t, k)]);
                        } else {
                            lemma_acks_kept_other(g_, ms.reps, Rep::PrewrittenAt { txn: u, key: k, cp: post.cp[(u, k)] }, t);
                        }
                    },
                    Action::ObserveStatus { txn: u } => {
                        if post.commit_auth.dom().contains(u) { lemma_acks_kept_other(g_, ms.reps, Rep::Committed { txn: u, ts: post.commit_auth[u] }, t); }
                        else if post.abort_auth.contains(u) { lemma_acks_kept_other(g_, ms.reps, Rep::Aborted { txn: u }, t); }
                    },
                    Action::FenceSecondary { txn: u, .. } => { lemma_acks_kept_other(g_, ms.reps, Rep::Fenced { txn: u }, t); },
                    _ => {},
                }
            }
            // the reply the step sends says what the primary now holds
            assert forall|r: Rep| #[trigger] ms_.reps.contains(r) implies rep_true(cfg.c, abs(cfg, ms_.ds), r) by {
                if ms.reps.contains(r) {
                    assert(rep_true(cfg.c, abs(cfg, ms_.ds), r));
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
                        Action::Prewrite { .. } => {},
                        Action::PrewriteAsync { .. } => {},
                        Action::PrewritePessimistic { .. } => {},
                        Action::PrewritePessimisticAsync { .. } => {},
                        // [M3-b] the fence the step wrote stands
                        Action::FenceSecondary { txn: t, key: k } => {
                            assert(r == Rep::Fenced { txn: t });
                            assert(claims(lab, MFact::Begun(t)));
                            assert(abs(cfg, ms.ds).lower.dom().contains(t));
                            assert(abs(cfg, ms_.ds).fence.contains((t, k)));
                            assert(inv(cfg.c, abs(cfg, ms_.ds)));
                            assert(!abs(cfg, ms_.ds).commits.dom().contains(t));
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
            assert(!(a is Cancel));
            lemma_msgs_kept(cfg, ms, ms_.ds, dl);
            assert(!(a is IssueCommit));
        },
        MsgLabel::Env { action: a, ev } => {
            lemma_msgs_kept(cfg, ms, ms_.ds, DistLabel { node: cfg.n, action: a, ev });
        },
    }
}

/// The node a step moves, and the evidence of its action.
pub open spec fn msg_node(cfg: TCfg, l: MsgLabel) -> int {
    match l {
        MsgLabel::Handle { node, .. } | MsgLabel::Local { node, .. } => node,
        _ => cfg.n,
    }
}

pub open spec fn msg_ev(l: MsgLabel) -> Ev {
    match l {
        MsgLabel::Handle { ev, .. } | MsgLabel::Env { ev, .. } => ev,
        MsgLabel::Issue { .. } => issue_ev(),
        MsgLabel::Abandon { .. } => abandon_ev(),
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

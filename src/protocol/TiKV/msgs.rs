//! [DS-M] The messages of the TiKV specification (docs/ghost-log/tikv/dist-spec.md §7): the requests a client sends a
//! store, the replies a store sends, what each says of the rest of the system, and the request a store's action
//! answers. `ghost_log.rs` reads this file for the record that opens a store's segment (`Recv` of the request, M6b);
//! `msg_spec.rs` builds the specification with messages on it.
use vstd::prelude::*;
use super::model::*;
use super::ghost_log::{TCfg, TLabel, Proj};

verus! {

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
    /// [M2] The transaction is decided against: its primary store told its abort, or its client cancelled it; [M3-c]
    /// or a fence was told for it (`msg_locks::fence_told`).
    Against(int),
    /// [M3] Every key of the transaction was async-prewritten and the timestamp is the maximum of the minima, in the
    /// form that stays true (`msg_locks::async_ready`).
    AsyncReady(int, int),
    /// [M3-b] A secondary of the transaction carries a fence (or the transaction is below the safe point).
    Fenced(int),
    /// [M3-e] The transaction fell back from the async commit: a key of it is locked classically
    /// (`msg_locks::fell_back_told`).
    FellBack(int),
    /// [M4] The GC safe point is at or above this value (the safe point never comes back).
    SafePoint(int),
}

/// A request a client sends to a store.
pub enum Req {
    /// Prewrite `key` for `txn` (the request's `start_ts` is `txn`).
    Prewrite { txn: int, key: int },
    /// Commit `txn` at `ts` (the request's `commit_ts`), at its primary.
    Commit { txn: int, ts: int },
    /// Commit `key` of `txn` at `ts`, the primary having told the commit.
    CommitKey { txn: int, ts: int, key: int },
    /// Read `key` at `ts`.
    Read { ts: int, key: int },
    /// Ask `txn`'s primary store about it: its status, a push of its floor, its rollback, a fence of a secondary.
    Status { txn: int },
    /// [M2] Roll `txn` back on `key` (a resolver's or the client's rollback of a secondary).
    Rollback { txn: int, key: int },
    /// [M2] Lock `key` pessimistically for `txn`.
    Lock { txn: int, key: int },
    /// [M5] Prewrite `key` for `txn` as an async commit (the request carries the secondaries): the store may record a
    /// minimum on the lock. A client that sent one for `txn` does not cancel `txn`.
    PrewriteAsync { txn: int, key: int },
    /// [M3] The async decision, told to `txn`'s primary: `ts` is the maximum of the minima the prewrite replies carried.
    Decide { txn: int, ts: int },
    /// [M3-b] Roll `txn` back at its primary, a fence standing on a secondary (the resolver's rollback after
    /// `check_secondary_locks` found a secondary's lock missing).
    RollbackFenced { txn: int },
    /// [M3-e] Roll `txn` back at its primary after a fallback (the client's own rollback of a transaction it holds a
    /// classic prewrite acknowledgement for): the primary's async lock may go.
    RollbackSync { txn: int },
    /// [M4] Collect what is at or below the safe point `sp` (the GC worker's request, which carries the safe point it
    /// read from PD).
    Gc { sp: int },
}

/// A reply a store sends.
pub enum Rep {
    /// The primary store tells that `txn` committed at `ts`.
    Committed { txn: int, ts: int },
    /// [M2] The primary store tells that `txn` is aborted.
    Aborted { txn: int },
    /// [M5] A store acknowledges the classic prewrite of `key` for `txn`: it left the transaction's lock there.
    Prewritten { txn: int, key: int },
    /// [M3] A store acknowledges the async prewrite of `key` for `txn`: its lock there carries the minimum `min`.
    PrewrittenAsync { txn: int, key: int, min: int },
    /// [M3-b] A store wrote a fence on a secondary of `txn`.
    Fenced { txn: int },
    /// [M3-f] A store acknowledges the classic prewrite of `txn`'s pessimistic lock on `key`: the lock is a prewrite
    /// lock now, and `cp` is the conflict point it carries (the lock's `for_update_ts`).
    PrewrittenAt { txn: int, key: int, cp: int },
}

/// What a request says of the rest of the system.
pub open spec fn req_facts(cfg: TCfg, m: Req, f: MFact) -> bool {
    match m {
        Req::Prewrite { txn: t, .. } => f == MFact::Begun(t),
        Req::Commit { txn: t, ts } => f == MFact::Begun(t) || f == MFact::Ticket(t, ts),
        Req::CommitKey { txn: t, ts, .. } => f == MFact::Commit(t, ts),
        Req::Read { ts, .. } => f == MFact::Snap(ts),
        Req::Status { txn: t } => f == MFact::Begun(t),
        Req::Rollback { txn: t, .. } => f == MFact::Against(t),
        Req::Lock { txn: t, .. } => f == MFact::Begun(t),
        Req::PrewriteAsync { txn: t, .. } => f == MFact::Begun(t),
        Req::Decide { txn: t, ts } => f == MFact::Begun(t) || f == MFact::AsyncReady(t, ts),
        Req::RollbackFenced { txn: t } => f == MFact::Begun(t) || f == MFact::Fenced(t),
        Req::RollbackSync { txn: t } => f == MFact::Begun(t) || f == MFact::FellBack(t),
        Req::Gc { sp } => f == MFact::SafePoint(sp),
    }
}

/// A client may send a request when it has what the request says: the timestamps from the TSO (the environment
/// node's own state `e`), the primary's status from a reply it has (`has`). It reads nothing else: this is the client's
/// own obligation, which the run model asks of the client at its own state (surface/msg_run.rs).
pub open spec fn can_send_at(cfg: TCfg, e: Proj, has: spec_fn(Rep) -> bool, m: Req) -> bool {
    match m {
        Req::Prewrite { txn: t, .. } => e.initial_floor.dom().contains(t),
        Req::Commit { txn: t, ts } => e.initial_floor.dom().contains(t) && e.tickets.dom().contains(t) && e.tickets[t] == ts,
        Req::CommitKey { txn: t, ts, .. } => has(Rep::Committed { txn: t, ts }),
        Req::Read { ts, .. } => e.snapshots.contains(ts),
        Req::Status { txn: t } => e.initial_floor.dom().contains(t),
        // [M2] the primary's abort reply, or the client's own cancellation (the environment node's state)
        // [M3-c] or a fence's reply
        Req::Rollback { txn: t, .. } => has(Rep::Aborted { txn: t }) || e.cancelled.contains(t) || has(Rep::Fenced { txn: t }),
        Req::Lock { txn: t, .. } => e.initial_floor.dom().contains(t),
        // [M5] not for a transaction the client cancelled
        Req::PrewriteAsync { txn: t, .. } => e.initial_floor.dom().contains(t) && !e.cancelled.contains(t),
        // [M3] sent on the prewrite replies' minima and the client's own sends: `msg_spec::decide_guard`
        Req::Decide { .. } => false,
        // [M3-b] the fence's reply
        Req::RollbackFenced { txn: t } => has(Rep::Fenced { txn: t }),
        // [M3-e] sent on a classic prewrite acknowledgement: `msg_spec::sync_guard`
        Req::RollbackSync { .. } => false,
        // [M4] a safe point the environment node reached (PD's; a reading of it, maybe an old one)
        Req::Gc { sp } => e.safe_point >= sp,
    }
}

/// The actions a request asks a store for.
pub open spec fn serves(cfg: TCfg, m: Req, a: Action) -> bool {
    match m {
        // [M3-f] also of a key the transaction locked pessimistically
        Req::Prewrite { txn: t, key: k } => (a matches Action::Prewrite { txn, key } && txn == t && key == k)
            || (a matches Action::PrewritePessimistic { txn, key } && txn == t && key == k),
        Req::PrewriteAsync { txn: t, key: k } => (a matches Action::PrewriteAsync { txn, key, .. } && txn == t && key == k)
            || (a matches Action::PrewritePessimisticAsync { txn, key, .. } && txn == t && key == k),
        Req::Commit { txn: t, .. } => a matches Action::CommitPrimary { txn } && txn == t,
        Req::CommitKey { txn: t, key: k, .. } => a matches Action::ResolveCommit { txn, key } && txn == t && key == k,
        Req::Read { ts, key: k } => a matches Action::ReadKey { read } && read.ts == ts && read.key == k,
        Req::Status { txn: t } => (a matches Action::ObserveStatus { txn } && txn == t)
            || (a matches Action::PushMin { txn, .. } && txn == t)
            || (a matches Action::AbortPrimary { txn } && txn == t)
            || (a matches Action::FenceSecondary { txn, .. } && txn == t),
        Req::Rollback { txn: t, key: k } => a matches Action::ResolveAbort { txn, key } && txn == t && key == k,
        Req::Lock { txn: t, key: k } => a matches Action::AcquirePessimistic { txn, key, .. } && txn == t && key == k,
        Req::Decide { txn: t, ts: v } => a matches Action::DecideAsync { txn, ts } && txn == t && ts == v,
        Req::RollbackFenced { txn: t } => a matches Action::AbortPrimary { txn } && txn == t,
        Req::RollbackSync { txn: t } => a matches Action::AbortPrimary { txn } && txn == t,
        // [M4] any collection: which records go is the store's own to find
        Req::Gc { .. } => a is GcVersion || a is GcDelete || a is GcNeutral || a is GcFence,
    }
}

// ---------------------------------------------------------------------------------------------------
// The evidence a message can carry
// ---------------------------------------------------------------------------------------------------

/// The label's evidence is of the kinds carried by messages: none of the other evidence fields the action reads is
/// claimed.
pub open spec fn msg_label(l: TLabel) -> bool {
    match l.action {
        // [M3-d] the decision against the transaction and the fallback are no claims of the request: the store has the
        // rollback record, and the classic lock of the batch, itself (`msg_spec::handle_local`)
        Action::Prewrite { .. } => true,
        Action::PrewriteAsync { .. } => true,
        Action::CommitPrimary { .. } => true,
        Action::ResolveCommit { .. } => true,
        Action::ObserveStatus { .. } => true,
        Action::ReadKey { .. } => true,
        Action::AbortPrimary { .. } => true, // [M3-b] the fence is carried by `RollbackFenced`, [M3-e] the fallback by `RollbackSync`
        Action::PushMin { .. } => true,
        Action::FenceSecondary { .. } => true,
        Action::ResolveAbort { .. } => true, // [M2]
        Action::AcquirePessimistic { .. } => !l.ev.decided_against, // [M2]
        Action::DecideAsync { .. } => true, // [M3]
        // [M3-f] the prewrite of a pessimistic lock: no claim (the lock is the store's own)
        Action::PrewritePessimistic { .. } => true,
        Action::PrewritePessimisticAsync { .. } => true,
        // [M4] a collection: the safe point is the request's
        Action::GcVersion { .. } | Action::GcDelete { .. } | Action::GcNeutral { .. } | Action::GcFence { .. } => true,
        _ => false,
    }
}

/// The facts the label's evidence claims.
pub open spec fn claims(l: TLabel, f: MFact) -> bool {
    match l.action {
        Action::Prewrite { txn: t, .. } | Action::PrewriteAsync { txn: t, .. } | Action::ObserveStatus { txn: t }
        | Action::PushMin { txn: t, .. } | Action::FenceSecondary { txn: t, .. }
        | Action::AcquirePessimistic { txn: t, .. } =>
            l.ev.begun && f == MFact::Begun(t),
        Action::AbortPrimary { txn: t } => (l.ev.begun && f == MFact::Begun(t))
            || (l.ev.fenced && f == MFact::Fenced(t)) // [M3-b]
            || (l.ev.not_all_mins && f == MFact::FellBack(t)), // [M3-e]
        Action::CommitPrimary { txn: t } => (l.ev.begun && f == MFact::Begun(t))
            || (l.ev.ticket is Some && f == MFact::Ticket(t, l.ev.ticket->Some_0)),
        Action::ResolveCommit { txn: t, .. } => l.ev.commit is Some && f == MFact::Commit(t, l.ev.commit->Some_0),
        Action::ReadKey { read: r } => l.ev.snapshot && f == MFact::Snap(r.ts),
        Action::ResolveAbort { txn: t, .. } => l.ev.decided_against && f == MFact::Against(t), // [M2]
        // [M3] the keys' locks, their minima and the maximum are one fact; the floor is the primary's own to check
        Action::DecideAsync { txn: t, ts } => (l.ev.begun && f == MFact::Begun(t))
            || ((l.ev.all_locked || l.ev.all_mins || l.ev.max_min) && f == MFact::AsyncReady(t, ts)),
        // [M4] the safe point the collection read
        Action::GcVersion { .. } | Action::GcDelete { .. } | Action::GcNeutral { .. } | Action::GcFence { .. } =>
            l.ev.safe_point is Some && f == MFact::SafePoint(l.ev.safe_point->Some_0),
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------------
// [M6b] The request a store's action answers
// ---------------------------------------------------------------------------------------------------

/// The request a label's action answers, when its evidence is of the kinds messages carry: the request that says
/// exactly what the label claims. A store's segment for such a label opens with the `Recv` of this request
/// (`ghost_log::opener`), and the log's certificate holds a label to it (`label_compatible`).
#[verifier::opaque]
pub open spec fn req_of(l: TLabel) -> Option<Req> {
    if !msg_label(l) { None } else {
        match l.action {
            Action::Prewrite { txn, key } => Some(Req::Prewrite { txn, key }),
            Action::PrewriteAsync { txn, key, .. } => Some(Req::PrewriteAsync { txn, key }),
            Action::CommitPrimary { txn } => if l.ev.ticket is Some { Some(Req::Commit { txn, ts: l.ev.ticket->Some_0 }) } else { None },
            Action::ResolveCommit { txn, key } => if l.ev.commit is Some { Some(Req::CommitKey { txn, ts: l.ev.commit->Some_0, key }) } else { None },
            Action::ObserveStatus { txn } => Some(Req::Status { txn }),
            Action::PushMin { txn, .. } => Some(Req::Status { txn }),
            // [M3] the rollback of the primary: on a status request, under a fence, or after a fallback (one ground a
            // request)
            Action::AbortPrimary { txn } =>
                if l.ev.fenced && l.ev.not_all_mins { None }
                else if l.ev.fenced { Some(Req::RollbackFenced { txn }) }
                else if l.ev.not_all_mins { Some(Req::RollbackSync { txn }) }
                else { Some(Req::Status { txn }) },
            Action::FenceSecondary { txn, .. } => Some(Req::Status { txn }),
            Action::ReadKey { read } => Some(Req::Read { ts: read.ts, key: read.key }),
            Action::ResolveAbort { txn, key } => Some(Req::Rollback { txn, key }),
            Action::AcquirePessimistic { txn, key, .. } => Some(Req::Lock { txn, key }),
            Action::DecideAsync { txn, ts } => Some(Req::Decide { txn, ts }), // [M3]
            Action::PrewritePessimistic { txn, key } => Some(Req::Prewrite { txn, key }), // [M3-f]
            Action::PrewritePessimisticAsync { txn, key, .. } => Some(Req::PrewriteAsync { txn, key }),
            // [M4] a collection answers the GC request with the safe point it used
            Action::GcVersion { .. } | Action::GcDelete { .. } | Action::GcNeutral { .. } | Action::GcFence { .. } =>
                if l.ev.safe_point is Some { Some(Req::Gc { sp: l.ev.safe_point->Some_0 }) } else { None },
            _ => None,
        }
    }
}

/// The request of a label asks for the label's action and says everything the label claims.
pub proof fn lemma_req_of(cfg: TCfg, l: TLabel)
    requires req_of(l) is Some,
    ensures
        msg_label(l),
        serves(cfg, req_of(l)->Some_0, l.action),
        forall|f: MFact| #[trigger] claims(l, f) ==> req_facts(cfg, req_of(l)->Some_0, f),
{    reveal(req_of);
}

} // verus!

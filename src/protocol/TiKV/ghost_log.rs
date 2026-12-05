//! [T0, T-slice] The ghost log of one TiKV node, spec side (docs/ghost-log/tikv/roadmap.md §3.1–§3.4).
//!
//! The spec (`model.rs`) is global: one `State` for every key, every transaction and the TSO's clock. No
//! single store holds that state, and requests reach a store in an order unrelated to their timestamps,
//! so the nodes of the composition are the stores **and one environment node** (the TSO and the
//! clients), each holding a *projection* of the spec's state (`Proj`): a store holds the per-key fields
//! of the keys it hosts and the per-transaction fields of the transactions whose primary it hosts; the
//! environment node holds the clock, the snapshots, the commit tickets, the cancellations, the bypass
//! authorizations and each transaction's initial commit floor. The spec's `lower[t]` belongs to no
//! projection: it is derived, `max(initial_floor[t], pushed[t])` (`compose.rs`).
//!
//! A node's log records its own actions as closed segments whose label is the spec action plus the
//! **evidence** the request carried (`Ev`): the facts of the guard that live outside the node's
//! projection, which the composition checks against the global state (`admits`) and which the local
//! certificate takes as given. `action_holds` is the local certificate (`local_cert`): the local guard
//! with evidence in place of the non-local facts, and the post-state equal to the action's effect on the
//! projection (the frame is implied: `local_apply` is a function). Actions not yet carried by the line
//! are not supported (`supported` is false of them): a log cannot certify them, and the gate widens
//! with the steps of the roadmap (§5).
//!
//! Fields are per key, per transaction or per record, never a whole map: a certificate computed on an
//! older snapshot must not overwrite another command's entry when it takes effect (roadmap §3.4).
//!
//! T-slice adds the actions of the minimal chain (roadmap §5): `IssueCommit` (environment),
//! `CommitPrimary`, `ResolveCommit`, `ObserveStatus` (the primary's reply, which makes the commit
//! observable to the secondaries' resolvers) and `ReadKey`; and one store field, `lock_min`: the
//! minimum commit timestamp a lock record carries. The spec's `lower[t]` lives in no store, but every
//! store reads its own lock records' `min_commit_ts`: a commit checks `commit_ts >= lock.min_commit_ts`
//! and a read lets a lock with `min_commit_ts > read_ts` through. The composition ties the two
//! (`compose.rs`, `partition_ok`): a primary's `lock_min` *is* `lower[t]`, a secondary's is at most it.
//!
//! [T4a] Pessimistic locks (`pessimistic.md`): a store's lock record may be a pessimistic one (`pess`), and a lock
//! record of a pessimistic transaction carries its conflict point (`cp`, its `for_update_ts`). A prewrite lock record
//! of an optimistic write carries none (a `Lock` set resets it); a pessimistic lock goes with the lock or by the
//! prewrite that converts it. Which transactions are pessimistic is the client's choice (`TCfg::pessimistic`).
use vstd::prelude::*;
use super::model::*;
use super::msgs::{Req, req_of};
use crate::protocol::ghost_log_core::{LogProtocol, Entry as CEntry, replay_from, fully_closed as cfully_closed,
    lemma_empty_log_refines_from};
use crate::protocol::ghost_log_local::{LocalInv, group_ok_from, seg_state_from, seg_sends, seg_dsts_ok,
    lemma_group_open_from, lemma_group_set_from, lemma_group_close_from, lemma_routed_empty};

verus! {

// ---------------------------------------------------------------------------------------------------
// Projections
// ---------------------------------------------------------------------------------------------------

/// One node's projection of the spec's state. A store uses the first two groups (for the keys and the
/// primaries it hosts), the environment node the third; the other fields stay at their initial values
/// (`compose.rs`'s `dinv`).
pub struct Proj {
    // ---- store projection: the keys this store hosts ----
    /// `key -> txn`: the lock on a hosted key (the spec's `locks` restricted to this store).
    pub locks: Map<int, int>,
    /// `(txn, key) -> commit ts`: an installed write record and the commit timestamp it carries. The spec
    /// has `installed: Set<(txn, key)>` and reads `commits[txn]` separately; the store knows the commit
    /// timestamp from the record itself, and `dinv` ties the two.
    pub installed: Map<(int, int), int>,
    pub rollback: Set<(int, int)>,
    pub reads: Set<Read>,
    /// `key -> min commit ts`: what the lock record on a hosted key says the transaction's commit timestamp
    /// must at least be (`Lock::min_commit_ts`, floored at `ts + 1`). Present exactly for the locked keys.
    pub lock_min: Map<int, int>,
    /// [T3b] `key -> min`: the minimum the async lock on a hosted key carries (the spec's `mins` restricted to this
    /// store); present exactly for the async-locked keys, and gone with the lock (`Field::Lock(k)` removed).
    pub mins: Map<int, int>,
    /// [T3b-3] `(txn, key)`: the fences on hosted keys (the spec's `fence` restricted to this store): a protected
    /// rollback record `check_secondary_locks` wrote at a secondary.
    pub fence: Set<(int, int)>,
    /// [T4a] `key -> for_update_ts`: the pessimistic lock on a hosted key (the spec's `pess` restricted to this store):
    /// present exactly for the keys whose lock record is a pessimistic one; gone with the lock (`Field::Lock(k)`
    /// removed) or by the prewrite that converts it.
    pub pess: Map<int, int>,
    /// [T4a] `(txn, key) -> for_update_ts`: the conflict point a lock record of `txn` on a hosted key carried (the
    /// spec's `cp` restricted to this store): reset by a lock record written by a prewrite (`Field::Lock(k)` set: an
    /// optimistic lock carries none), set with a pessimistic lock, kept after the lock goes.
    pub cp: Map<(int, int), int>,
    // ---- primary-store projection: the transactions whose primary this store hosts ----
    pub commits: Map<int, int>,
    /// [T3b-4] `txn -> ts`: the async decisions recorded at the primary (the spec's `tickets` of `async_decided`
    /// transactions; `commits` holds them too). The decision is the client's or the resolver's, told to the primary.
    pub decided: Map<int, int>,
    pub aborted: Set<int>,
    /// [PL-2] The transactions whose own client rolled them back here (`BatchRollback` on the primary, an `AbortPrimary`
    /// whose evidence says so): TiKV leaves that record unprotected ("called only if the transaction is known to fail"),
    /// so it may be collapsed and the transaction's late acquire granted (pessimistic.md §5.9). Not a spec field: the
    /// client contract that no commit follows the client's own rollback reads it.
    pub gave_up: Set<int>,
    /// The minimum `PushMin` has raised the transaction to; absent until the first push.
    pub pushed: Map<int, int>,
    pub commit_auth: Map<int, int>,
    pub abort_auth: Set<int>,
    // ---- environment projection: the TSO and the clients ----
    pub clock: int,
    pub snapshots: Set<int>,
    pub tickets: Map<int, int>,
    pub cancelled: Set<int>,
    pub bypass: Set<(int, int)>,
    /// `Begin{t}`'s contribution to the spec's `lower[t]`.
    pub initial_floor: Map<int, int>,
    /// [GC] The environment's safe point (`AdvanceSafePoint`); a store's stays 0.
    pub safe_point: int,
}

pub open spec fn proj_init() -> Proj {
    Proj {
        locks: Map::empty(), installed: Map::empty(), rollback: Set::empty(), reads: Set::empty(),
        lock_min: Map::empty(), mins: Map::empty(), fence: Set::empty(), pess: Map::empty(), cp: Map::empty(),
        commits: Map::empty(), decided: Map::empty(), aborted: Set::empty(), gave_up: Set::empty(), pushed: Map::empty(),
        commit_auth: Map::empty(), abort_auth: Set::empty(),
        clock: 0, snapshots: Set::empty(), tickets: Map::empty(), cancelled: Set::empty(),
        bypass: Set::empty(), initial_floor: Map::empty(),
        safe_point: 0,
    }
}

/// One field of a projection: a single key, transaction or record, never a whole map.
pub enum Field {
    Lock(int),
    LockMin(int),
    /// [T3b] `key`: the async lock's minimum
    Min(int),
    Installed(int, int),
    Rollback(int, int),
    /// [T3b-3] `(txn, key)`: a fence
    Fence(int, int),
    /// [T4a] `key`: the pessimistic lock's `for_update_ts`
    Pess(int),
    /// [T4a] `(txn, key)`: the conflict point
    Cp(int, int),
    Read(Read),
    Commit(int),
    /// [T3b-4] `txn`: an async decision (its commit timestamp)
    Decided(int),
    Aborted(int),
    /// [PL-2] `txn`: its client rolled it back on its primary
    GaveUp(int),
    Pushed(int),
    CommitAuth(int),
    AbortAuth(int),
    Clock,
    Snapshot(int),
    Ticket(int),
    Cancelled(int),
    Bypass(int, int),
    InitialFloor(int),
    /// [GC] the environment's safe point
    SafePoint,
}

/// The new value of a field: present with its payload, or removed (`None`; only a lock is ever removed).
pub type Value = Option<int>;

pub open spec fn apply_set(s: Proj, f: Field, v: Value) -> Proj {
    match f {
        Field::Lock(k) => match v {
            // [T4a] a lock record written by a prewrite carries no conflict point (an optimistic write's)
            Some(t) => Proj { locks: s.locks.insert(k, t), cp: s.cp.remove((t, k)), ..s },
            // [T3b] the minimum goes with the lock; [T4a] the pessimistic mark too
            None => Proj { locks: s.locks.remove(k), mins: s.mins.remove(k), pess: s.pess.remove(k), ..s },
        },
        Field::LockMin(k) => match v {
            Some(m) => Proj { lock_min: s.lock_min.insert(k, m), ..s },
            None => Proj { lock_min: s.lock_min.remove(k), ..s },
        },
        Field::Min(k) => match v {
            Some(m) => Proj { mins: s.mins.insert(k, m), ..s },
            None => Proj { mins: s.mins.remove(k), ..s },
        },
        Field::Installed(t, k) => match v {
            Some(c) => Proj { installed: s.installed.insert((t, k), c), ..s },
            None => Proj { installed: s.installed.remove((t, k)), ..s }, // [GC] a collection
        },
        Field::Rollback(t, k) => match v {
            Some(_) => Proj { rollback: s.rollback.insert((t, k)), ..s },
            None => Proj { rollback: s.rollback.remove((t, k)), ..s },
        },
        Field::Fence(t, k) => match v {
            Some(_) => Proj { fence: s.fence.insert((t, k)), ..s },
            None => Proj { fence: s.fence.remove((t, k)), ..s },
        },
        Field::Pess(k) => match v {
            Some(f) => Proj { pess: s.pess.insert(k, f), ..s },
            None => Proj { pess: s.pess.remove(k), ..s },
        },
        Field::Cp(t, k) => match v {
            Some(f) => Proj { cp: s.cp.insert((t, k), f), ..s },
            None => Proj { cp: s.cp.remove((t, k)), ..s },
        },
        Field::Read(r) => Proj { reads: s.reads.insert(r), ..s },
        Field::Commit(t) => match v {
            Some(c) => Proj { commits: s.commits.insert(t, c), ..s },
            None => s,
        },
        Field::Decided(t) => match v {
            Some(ts) => Proj { decided: s.decided.insert(t, ts), ..s },
            None => Proj { decided: s.decided.remove(t), ..s },
        },
        Field::Aborted(t) => Proj { aborted: s.aborted.insert(t), ..s },
        Field::GaveUp(t) => Proj { gave_up: s.gave_up.insert(t), ..s }, // [PL-2]
        Field::Pushed(t) => match v {
            Some(m) => Proj { pushed: s.pushed.insert(t, m), ..s },
            None => s,
        },
        Field::CommitAuth(t) => match v {
            Some(c) => Proj { commit_auth: s.commit_auth.insert(t, c), ..s },
            None => s,
        },
        Field::AbortAuth(t) => Proj { abort_auth: s.abort_auth.insert(t), ..s },
        Field::Clock => match v {
            Some(ts) => Proj { clock: ts, ..s },
            None => s,
        },
        Field::Snapshot(ts) => Proj { snapshots: s.snapshots.insert(ts), ..s },
        Field::Ticket(t) => match v {
            Some(ts) => Proj { tickets: s.tickets.insert(t, ts), ..s },
            None => s,
        },
        Field::Cancelled(t) => Proj { cancelled: s.cancelled.insert(t), ..s },
        Field::Bypass(t, r) => Proj { bypass: s.bypass.insert((t, r)), ..s },
        Field::InitialFloor(t) => match v {
            Some(f) => Proj { initial_floor: s.initial_floor.insert(t, f), ..s },
            None => s,
        },
        Field::SafePoint => match v {
            Some(sp) => Proj { safe_point: sp, ..s },
            None => s,
        },
    }
}

// ---------------------------------------------------------------------------------------------------
// The composition's configuration, shared by every node (the node's own index is in `Consts`)
// ---------------------------------------------------------------------------------------------------

/// The configuration of a composed system: the spec's transaction intents, the number of stores, and
/// which store hosts each key. Node `n` is the environment.
pub struct TCfg {
    pub c: Config,
    pub n: int,
    pub home: Map<int, int>,
    /// [1PC-3] The transactions that commit in one phase (the client's choice, per transaction: TiDB sends a one-phase
    /// prewrite with all of a transaction's keys, or prewrites it otherwise). A client contract the hosts read at a
    /// prewrite's arrival; the port's Couple reads it to tell a one-phase fallback's classic records (`raised_classic`).
    pub one_pc: Set<int>,
    /// [T4a] The pessimistic transactions (the client's choice, per transaction: a request of one carries a non-zero
    /// `for_update_ts`). Only they lock pessimistically; an optimistic transaction's commit timestamp needs no claim
    /// about conflict points.
    pub pessimistic: Set<int>,
}

pub open spec fn tcfg_ok(cfg: TCfg) -> bool {
    &&& config_ok(cfg.c)
    &&& cfg.n >= 1
    &&& forall|t: int, k: int| cfg.c.dom().contains(t) && #[trigger] cfg.c[t].keys.contains(k) ==>
        cfg.home.dom().contains(k) && 0 <= cfg.home[k] < cfg.n
    // [T4a] a lockable key is hosted too
    &&& forall|t: int, k: int| cfg.c.dom().contains(t) && #[trigger] cfg.c[t].lockable.contains(k) ==>
        cfg.home.dom().contains(k) && 0 <= cfg.home[k] < cfg.n
}

/// Which store hosts key `k` (meaningful for hosted keys).
pub open spec fn home_of(cfg: TCfg, k: int) -> int { cfg.home[k] }

/// Which store hosts transaction `t`'s primary.
pub open spec fn primary_home(cfg: TCfg, t: int) -> int { cfg.home[cfg.c[t].primary] }

pub open spec fn is_env(cfg: TCfg, i: int) -> bool { i == cfg.n }

// ---------------------------------------------------------------------------------------------------
// Labels: the action, and the evidence the request carried
// ---------------------------------------------------------------------------------------------------

/// The facts of an action's guard that live outside the acting node's projection, as the request
/// carried them. The composition's `admits` checks them against the global state; the local certificate
/// takes them as given. Only the fields an action uses are meaningful for it.
pub struct Ev {
    /// `lower[t]` exists: `Begin{t}` has happened (the request's `start_ts` is the evidence).
    pub begun: bool,
    /// The transaction is aborted or cancelled (a resolver's or the client's knowledge).
    pub decided_against: bool,
    /// `tickets[t] == ts`: `IssueCommit{t, ts}` has happened (a commit request's `commit_ts`).
    pub ticket: Option<int>,
    /// `commit_auth[t] == c`: the primary has replied that `t` committed at `c` (a secondary's commit
    /// request carries the client's knowledge of it).
    pub commit: Option<int>,
    /// `snapshots.contains(ts)`: `Snapshot{ts}` has happened (a read's `read_ts`).
    pub snapshot: bool,
    // ---- the environment node's claims when it issues a commit timestamp (the TSO / client host) ----
    /// `pending(t)`: not committed, not aborted (the primary store's fields).
    pub pending: bool,
    /// Every key of `t` is locked by `t` (the stores' fields: the prewrite replies).
    pub all_locked: bool,
    /// `ts >= lower[t]` (the primary store's pushes, as the prewrite replies reported them).
    pub lower_ok: bool,
    /// No ticket yet, or the ticket is fenced below `lower[t]`.
    pub ticket_ok: bool,
    /// [T3b] `fallen_back(t)`: `t` holds a lock without a minimum (the batch's own classic record of the key whose
    /// async prewrite fell back; checked on the composed state).
    pub fallen_back: bool,
    /// [T3b] the commit request's timestamp is at or above every minimum recorded for `t` (the client's aggregate)
    pub mins_ok: bool,
    /// [T3b] some key of `t` has no recorded minimum (the client fell back; `IssueCommit`, `AbortPrimary`)
    pub not_all_mins: bool,
    /// [T3b] no key of `t` has a recorded minimum (`Cancel`)
    pub no_mins: bool,
    /// [T3b-4] `DecideAsync`'s claims: `t` not cancelled; every key of `t` locked by `t` with a minimum; the decided
    /// timestamp is the minima's maximum
    pub not_cancelled: bool,
    pub all_mins: bool,
    pub max_min: bool,
    /// [T3b-4 step 2b-3] `fenced(t)`: a secondary of `t` carries a fence record (the resolver's knowledge from
    /// `check_secondary_locks`); the primary's async lock may then be rolled back
    pub fenced: bool,
    /// [GC] `AdvanceSafePoint`'s claim: every standing lock's transaction is above the new safe point (the GC
    /// worker's resolve phase, P-GC3)
    pub locks_above: bool,
    /// [GC] a collection's reading of the environment's safe point: `g.safe_point == sp`
    pub safe_point: Option<int>,
    /// [GC] the action's transaction (a read's timestamp) is above the environment's safe point: P-GC1 / P-GC2, the
    /// clients' promise, carried as evidence by every prewrite, abort decision, fence and read
    pub above_sp: bool,
    /// [T4a] `IssueCommit`'s claim for a pessimistic transaction: every key of `t` prewritten (no pessimistic lock of
    /// it stands) and the commit timestamp above `t`'s conflict points (the prewrite replies, and the TSO's order
    /// over the `for_update_ts` the client locked at)
    pub cp_ok: bool,
    /// [PL-2] `AbortPrimary` by the transaction's own client (`BatchRollback` with the primary's lock missing: the record
    /// it leaves is unprotected); recorded for a transaction not aborted before
    pub gave_up: bool,
}

pub open spec fn no_ev() -> Ev {
    Ev { begun: false, decided_against: false, ticket: None, commit: None, snapshot: false,
         pending: false, all_locked: false, lower_ok: false, ticket_ok: false, fallen_back: false,
         mins_ok: false, not_all_mins: false, no_mins: false, not_cancelled: false, all_mins: false, max_min: false, fenced: false, locks_above: false, safe_point: None, above_sp: false,
         cp_ok: false, gave_up: false }
}

/// The label of a closed segment: the spec action and the evidence.
pub struct TLabel {
    pub action: Action,
    pub ev: Ev,
}

/// A passive host mark: a request's evidence as it arrived (for the causal schedule to read; it positions
/// no environment action, roadmap §3.1), a snapshot taken, a batch's effect, a reply.
pub enum TMark {
    Evidence(Action),
    SnapshotTaken,
    Applied,
    Replied,
}

/// The actions the line carries so far (roadmap §5): T0 `Begin`, `Snapshot`, `Prewrite`; T-slice
/// `IssueCommit`, `CommitPrimary`, `ResolveCommit`, `ObserveStatus`, `ReadKey`.
pub open spec fn supported(a: Action) -> bool {
    match a {
        Action::Begin { .. } => true,
        Action::Snapshot { .. } => true,
        Action::Prewrite { .. } => true,
        Action::IssueCommit { .. } => true,
        Action::CommitPrimary { .. } => true,
        Action::ResolveCommit { .. } => true,
        Action::ObserveStatus { .. } => true,
        Action::ReadKey { .. } => true,
        // [T1c] the abort side and the floor push
        Action::AbortPrimary { .. } => true,
        Action::ResolveAbort { .. } => true,
        Action::PushMin { .. } => true,
        Action::Collapse { .. } => true,
        // [T1c] the client's cancellation (the environment node)
        Action::Cancel { .. } => true,
        // [T3b] the async prewrite
        Action::PrewriteAsync { .. } => true,
        // [T3b-3] the fence of a secondary (`check_secondary_locks`)
        Action::FenceSecondary { .. } => true,
        // [T3b-4] the async decision, recorded at the primary
        Action::DecideAsync { .. } => true,
        // [GC-3] the safe point's advance and the collections
        Action::AdvanceSafePoint { .. } => true,
        Action::GcVersion { .. } => true,
        Action::GcDelete { .. } => true,
        Action::GcNeutral { .. } => true,
        Action::GcFence { .. } => true,
        // [T4a] the pessimistic actions
        Action::AcquirePessimistic { .. } => true,
        Action::PrewritePessimistic { .. } => true,
        Action::PrewritePessimisticAsync { .. } => true,
        Action::PessimisticRollback { .. } => true,
        _ => false,
    }
}

/// Which node kind runs an action: the environment node for the TSO's and the clients' actions, a store
/// for the rest.
pub open spec fn env_action(a: Action) -> bool {
    match a {
        Action::Begin { .. } | Action::Snapshot { .. } | Action::IssueCommit { .. }
        | Action::Cancel { .. } | Action::AuthorizeBypass { .. } | Action::Stutter
        | Action::AdvanceSafePoint { .. } => true, // [GC]
        _ => false,
    }
}

/// The store an action belongs to (its key's home, or its transaction's primary home).
pub open spec fn action_home(cfg: TCfg, a: Action) -> int {
    match a {
        Action::Prewrite { key, .. } | Action::ResolveCommit { key, .. } | Action::ResolveAbort { key, .. }
        | Action::Collapse { key, .. } | Action::PrewriteAsync { key, .. } | Action::FenceSecondary { key, .. }
        | Action::GcVersion { key, .. } | Action::GcDelete { key, .. } | Action::GcNeutral { key, .. } | Action::GcFence { key, .. } // [GC]
        | Action::AcquirePessimistic { key, .. } | Action::PrewritePessimistic { key, .. } // [T4a]
        | Action::PrewritePessimisticAsync { key, .. } | Action::PessimisticRollback { key, .. } => home_of(cfg, key),
        Action::ReadKey { read } | Action::ReadThrough { read } => home_of(cfg, read.key),
        Action::CommitPrimary { txn } | Action::AbortPrimary { txn } | Action::PushMin { txn, .. } | Action::DecideAsync { txn, .. }
        | Action::ObserveStatus { txn } => primary_home(cfg, txn),
        _ => cfg.n,
    }
}

// ---------------------------------------------------------------------------------------------------
// The local certificate: guard with evidence, effect on the projection
// ---------------------------------------------------------------------------------------------------

/// The guard of action `a` on node `i`'s projection `s`, with the non-local facts replaced by the
/// evidence `ev` (roadmap §3.4). Mirrors `model::enabled` clause by clause.
pub open spec fn local_guard(cfg: TCfg, i: int, s: Proj, ev: Ev, a: Action) -> bool {
    let c = cfg.c;
    match a {
        Action::Begin { txn: t } => is_env(cfg, i) && c.dom().contains(t) && t > s.clock,
        Action::Snapshot { ts } => is_env(cfg, i) && ts > s.clock && ts > s.safe_point, // [GC] P-GC2
        Action::Prewrite { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && c[t].keys.contains(k) && home_of(cfg, k) == i
            &&& ev.above_sp // [GC] P-GC1
            &&& ev.begun                                   // `s.lower.dom().contains(t)`: evidence
            &&& !s.locks.dom().contains(k)                 // local
            &&& !s.installed.dom().contains((t, k))         // local
            &&& (!s.rollback.contains((t, k))               // local, or evidence of the decision against `t`
                || (ev.decided_against && k != c[t].primary))
            &&& !s.fence.contains((t, k))                   // [T3b-3] local: a fence is never written over
            // [T1c] on the primary, `t` not aborted (its own field; the rollback record may have been collapsed)
            &&& (k == c[t].primary ==> !s.aborted.contains(t))
            // every installed version of `k` committed at or before `t`: local, from the commit timestamps the
            // records carry (`dinv` ties them to the spec's `commits`); [T3b-5] at `t` itself admitted (the spec's
            // `prewrite_ok`: a commit decided from minima may sit at the next writer's start timestamp)
            &&& forall|u: int| s.installed.dom().contains((u, k)) ==> #[trigger] s.installed[(u, k)] <= t
        },
        // [T3b] the async prewrite: `Prewrite`'s guard; the minimum above the start and, on a data key, above every
        // read the store served at `k` (local: the reads of a hosted key are the store's) unless `t` fell back (the
        // request's evidence, checked on the composed state); on the primary, at least the initial floor (the
        // record's minimum is `max(request's, computed)`), so that the primary's `lock_min` is `lower[t]`
        Action::PrewriteAsync { txn: t, key: k, min } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && c[t].keys.contains(k) && home_of(cfg, k) == i
            &&& ev.above_sp // [GC] P-GC1
            &&& ev.begun
            &&& !s.locks.dom().contains(k)
            &&& !s.installed.dom().contains((t, k))
            &&& (!s.rollback.contains((t, k)) || (ev.decided_against && k != c[t].primary))
            &&& !s.fence.contains((t, k)) // [T3b-3]
            &&& (k == c[t].primary ==> !s.aborted.contains(t))
            &&& forall|u: int| s.installed.dom().contains((u, k)) ==> #[trigger] s.installed[(u, k)] <= t // [T3b-5]
            &&& min > t
            &&& (c[t].data_keys.contains(k) ==>
                (forall|r: Read| #[trigger] s.reads.contains(r) && r.key == k ==> min > r.ts) || ev.fallen_back)
            &&& (k == c[t].primary ==> min >= c[t].initial_floor)
        },
        Action::IssueCommit { txn: t, ts } => {
            // the environment node: the clock and the cancellations are its own; the rest are its claims
            // about the stores, checked by the composition (`ev_ok`)
            &&& is_env(cfg, i) && c.dom().contains(t)
            &&& ev.pending && !s.cancelled.contains(t) && ev.ticket_ok && ev.all_locked
            &&& ts > s.clock && ev.lower_ok
            // [T3b] the client's aggregate covers the minima, and it fell back (some key has none)
            &&& ev.mins_ok && ev.not_all_mins
            // [T4a] a pessimistic transaction's prewrites converted its locks, below the commit timestamp
            &&& (cfg.pessimistic.contains(t) ==> ev.cp_ok)
        },
        Action::CommitPrimary { txn: t } => {
            // the primary's store: the lock, the status and the lock's minimum are its own; the ticket is
            // the request's evidence. `tickets[t] >= lower[t]` is `commit_ts >= lock.min_commit_ts`
            // (the composition's `partition_ok`: a primary's `lock_min` is `lower[t]`)
            &&& !is_env(cfg, i) && c.dom().contains(t) && primary_home(cfg, t) == i
            &&& ev.begun
            &&& !s.commits.dom().contains(t) && !s.aborted.contains(t)
            &&& s.locks.dom().contains(c[t].primary) && s.locks[c[t].primary] == t
            &&& ev.ticket.is_some()
            &&& s.lock_min.dom().contains(c[t].primary) && ev.ticket.unwrap() >= s.lock_min[c[t].primary]
        },
        Action::ResolveCommit { txn: t, key: k } => {
            // a secondary's store: the lock is its own; the primary's commit is the request's evidence
            &&& !is_env(cfg, i) && c.dom().contains(t) && c[t].keys.contains(k) && home_of(cfg, k) == i
            &&& ev.commit.is_some()
            &&& s.locks.dom().contains(k) && s.locks[k] == t
        },
        Action::ObserveStatus { txn: t } => {
            // the primary's store replies with the status it holds
            &&& !is_env(cfg, i) && c.dom().contains(t) && primary_home(cfg, t) == i
            &&& ev.begun
        },
        Action::ReadKey { read: r } => {
            &&& !is_env(cfg, i) && home_of(cfg, r.key) == i && cfg.home.dom().contains(r.key)
            &&& ev.above_sp // [GC] P-GC2
            &&& ev.snapshot
            &&& readable_local(cfg, s, r)
            &&& latest_local(cfg, s, r)
        },
        // [T1c] the primary's store aborts `t`: not committed (its own field); the lock, if `t`'s, goes
        Action::AbortPrimary { txn: t } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && primary_home(cfg, t) == i
            &&& ev.above_sp // [GC] P-GC1: the primary's records may be collected below the safe point
            &&& ev.begun
            &&& !s.commits.dom().contains(t)
            // [T3b] an async-locked primary (its own fields) is not rolled back, unless `t` fell back (evidence)
            &&& (!(s.mins.dom().contains(c[t].primary) && s.locks.dom().contains(c[t].primary) && s.locks[c[t].primary] == t)
                || ev.not_all_mins || ev.fenced) // [T3b-4 step 2b-3] or fenced: the resolver's rollback under the fence
        },
        // [T1c] a store rolls `t` back on `k`: the decision against `t` is the request's evidence (the primary's
        // abort reply or the client's cancellation); on the primary itself the abort is the store's own field
        Action::ResolveAbort { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && c[t].keys.contains(k) && home_of(cfg, k) == i
            &&& ev.decided_against
            &&& (k != c[t].primary || s.aborted.contains(t))
        },
        // [T1c] the primary's store raises `t`'s floor: `t` uncommitted ([PL-2] aborted or not) and holding its primary
        // (its own fields); the new floor at least the lock record's minimum, which is `lower[t]` on the primary
        // (`lock_min_ok`)
        Action::PushMin { txn: t, lower } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && primary_home(cfg, t) == i
            &&& ev.begun
            &&& !s.commits.dom().contains(t)
            &&& s.locks.dom().contains(c[t].primary) && s.locks[c[t].primary] == t
            &&& !s.pess.dom().contains(c[t].primary) // [T4b] a push on a pessimistic lock is physical only (pessimistic.md §4)
            &&& s.lock_min.dom().contains(c[t].primary) && lower >= s.lock_min[c[t].primary]
        },
        // [GC] the environment advances the safe point: that the stores' locks are above it is the event's claim
        // (the GC worker's resolve phase, checked on the composed state by `ev_ok`)
        Action::AdvanceSafePoint { sp } => is_env(cfg, i) && sp >= s.safe_point && ev.locks_above,
        // [GC] a store collects a data version it holds: at or below the safe point (the environment's, carried as
        // evidence), shadowed by a newer installed data version at or below it (local: a record carries its commit
        // timestamp)
        Action::GcVersion { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && home_of(cfg, k) == i && cfg.home.dom().contains(k)
            &&& ev.safe_point is Some
            &&& s.installed.dom().contains((t, k)) && c[t].data_keys.contains(k) && s.installed[(t, k)] <= ev.safe_point.unwrap()
            &&& exists|u: int| #[trigger] s.installed.dom().contains((u, k)) && c.dom().contains(u) && c[u].data_keys.contains(k)
                && s.installed[(t, k)] < s.installed[(u, k)] && s.installed[(u, k)] <= ev.safe_point.unwrap()
        },
        // [GC] a store collects a `Delete` it holds: at or below the safe point it read, the only installed data version
        // at or below it (so the oldest installed one: the model's guard, [DS-M4])
        Action::GcDelete { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && home_of(cfg, k) == i && cfg.home.dom().contains(k)
            &&& ev.safe_point is Some
            &&& s.installed.dom().contains((t, k)) && c[t].deletes.contains(k) && s.installed[(t, k)] <= ev.safe_point.unwrap()
            &&& forall|u: int| #[trigger] s.installed.dom().contains((u, k)) && c.dom().contains(u) && c[u].data_keys.contains(k) && u != t
                ==> s.installed[(u, k)] > ev.safe_point.unwrap()
        },
        // [GC] a store collects a neutral record it holds, at or below the safe point
        Action::GcNeutral { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && home_of(cfg, k) == i && cfg.home.dom().contains(k)
            &&& ev.safe_point is Some
            &&& s.installed.dom().contains((t, k)) && !c[t].data_keys.contains(k) && s.installed[(t, k)] <= ev.safe_point.unwrap()
        },
        // [GC] a store collects a fence it holds, its transaction at or below the safe point
        Action::GcFence { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && home_of(cfg, k) == i && cfg.home.dom().contains(k)
            &&& ev.safe_point is Some
            &&& s.fence.contains((t, k)) && t <= ev.safe_point.unwrap()
        },
        // [T1c] a store collapses a rollback record it holds (local)
        Action::Collapse { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && home_of(cfg, k) == i && cfg.home.dom().contains(k)
            &&& s.rollback.contains((t, k))
        },
        // [T3b-3] the fence of a secondary (`check_secondary_locks` finds neither the lock nor a record and writes a
        // protected rollback): `t` begun (the request's evidence), `k` a secondary of `t`, not locked by `t`, no
        // record of `t` on it (both local)
        Action::FenceSecondary { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && c[t].keys.contains(k) && home_of(cfg, k) == i
            &&& ev.above_sp // [GC] P-GC1
            &&& ev.begun
            &&& k != c[t].primary
            &&& !(s.locks.dom().contains(k) && s.locks[k] == t)
            &&& !s.installed.dom().contains((t, k))
        },
        // [T3b-4] the async decision, recorded at `t`'s primary store: `t` begun and not cancelled (evidence), not
        // committed nor aborted (its own fields); every key locked by `t` with a minimum and `ts` their maximum, at or
        // above the floor (the client's aggregate of the prewrite replies: claims checked by the composition)
        Action::DecideAsync { txn: t, ts } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && primary_home(cfg, t) == i
            &&& ev.begun && ev.not_cancelled
            &&& !s.commits.dom().contains(t) && !s.aborted.contains(t)
            &&& ev.all_locked && ev.all_mins && ev.max_min && ev.lower_ok
        },
        // [T1c] the client cancels `t`: the environment node; `t` pending is its claim about the stores (`ev_ok`), the
        // ticket's absence its own field
        Action::Cancel { txn: t } => {
            &&& is_env(cfg, i) && c.dom().contains(t)
            &&& ev.pending && !s.tickets.dom().contains(t)
            &&& ev.no_mins // [T3b] no minimum recorded for `t` (the stores' fields: evidence)
        },
        // [T4a] a pessimistic lock (`acquire_pessimistic_lock`): a pessimistic transaction's request on a lockable key
        // of its home; the key unlocked, or locked pessimistically by `t` (a re-lock); every installed version at or
        // below the lock's `for_update_ts` (local, from the records' commit timestamps)
        Action::AcquirePessimistic { txn: t, key: k, fut: f } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && c[t].lockable.contains(k) && home_of(cfg, k) == i
            &&& cfg.pessimistic.contains(t)
            &&& ev.above_sp // [GC] P-GC1
            &&& ev.begun
            &&& (!s.locks.dom().contains(k) || (s.locks[k] == t && s.pess.dom().contains(k)))
            // a fresh lock: `Prewrite`'s record checks; [T4b] a re-lock makes none (TiKV checks nothing there; the spec's
            // clauses follow from `wf` on the composed state, the lock being `t`'s). [PL-2] On the primary no more: the
            // spec's `acquire_ok` asks nothing of `t`'s status (TiKV grants a late acquire once the client's rollback record
            // is collapsed, pessimistic.md §5.9)
            &&& (!s.locks.dom().contains(k) ==> {
                &&& !s.installed.dom().contains((t, k))
                &&& !s.rollback.contains((t, k)) // [T4c] TiKV refuses after the transaction's rollback at the key (`PessimisticLockRolledBack`)
                &&& !s.fence.contains((t, k))
                // [PL-2] on the primary: not committed and not pushed (the store's own fields: a pushed transaction holds its
                // primary, or committed, or was aborted over its lock, which leaves a protected record the acquire refuses)
                &&& (k == c[t].primary ==> !s.commits.dom().contains(t) && !s.pushed.dom().contains(t))
                // [T4c] every installed version at or below the lock's `for_update_ts`; a re-lock's from `lock_order`
                &&& forall|u: int| s.installed.dom().contains((u, k)) ==> #[trigger] s.installed[(u, k)] <= f
            })
            &&& f >= t
        },
        // [T4a] the prewrite of a key `t` locked pessimistically (local)
        Action::PrewritePessimistic { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && c[t].keys.contains(k) && home_of(cfg, k) == i
            &&& s.locks.dom().contains(k) && s.locks[k] == t && s.pess.dom().contains(k)
        },
        // [T4a] the same, async: `PrewriteAsync`'s minimum, above the conflict point too, and at least the lock's own
        // minimum, which the prewrite inherits (`prewrite.rs:528, :945`: the primary's is `lower[t]`)
        Action::PrewritePessimisticAsync { txn: t, key: k, min } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && c[t].keys.contains(k) && home_of(cfg, k) == i
            &&& s.locks.dom().contains(k) && s.locks[k] == t && s.pess.dom().contains(k)
            &&& min > s.pess[k] && min > t
            &&& s.lock_min.dom().contains(k) && min >= s.lock_min[k]
            &&& (c[t].data_keys.contains(k) ==>
                (forall|r: Read| #[trigger] s.reads.contains(r) && r.key == k ==> min > r.ts) || ev.fallen_back)
        },
        // [T4a] the client's pessimistic rollback of `t`'s pessimistic lock (local); not of a pushed primary, whose push
        // the lock carries (a later lock would not: left to T4b)
        Action::PessimisticRollback { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && home_of(cfg, k) == i && cfg.home.dom().contains(k)
            &&& s.locks.dom().contains(k) && s.locks[k] == t && s.pess.dom().contains(k)
            // [T4c] not of a pushed primary: `store_ok` (a push skips a pessimistic primary), read by the lift
        },
        _ => false,
    }
}

/// [T4a] The `for_update_ts` an acquire leaves on the lock (the spec's `acquired_fut`, as the store sees it).
pub open spec fn acquired_fut_local(s: Proj, t: int, k: int, f: int) -> int {
    if s.locks.dom().contains(k) && s.locks[k] == t && s.pess.dom().contains(k) { raise(s.pess[k], f) } else { f }
}

/// The spec's `readable`, as a store sees it: no lock, a lock of a later transaction, a lock carrying no
/// data, or a lock whose record's minimum commit timestamp is above the read (`lock_min[k] <= lower[t]`
/// by the composition, so the spec's `lower[t] > r.ts` follows). The abort-authority and bypass cases
/// are not in the slice.
pub open spec fn readable_local(cfg: TCfg, s: Proj, r: Read) -> bool {
    let c = cfg.c;
    ||| !s.locks.dom().contains(r.key)
    ||| s.locks[r.key] > r.ts
    ||| !c[s.locks[r.key]].data_keys.contains(r.key)
    ||| (s.lock_min.dom().contains(r.key) && s.lock_min[r.key] > r.ts)
    ||| s.pess.dom().contains(r.key) // [T4a] a pessimistic lock does not block a read
}

/// The spec's `local_latest`, as a store sees it: the installed records of the key carry their commit
/// timestamps (`installed[(t, k)] == commits[t]` by the composition).
pub open spec fn latest_local(cfg: TCfg, s: Proj, r: Read) -> bool {
    let c = cfg.c;
    &&& (r.writer == 0 || (s.installed.dom().contains((r.writer, r.key))
        && c[r.writer].data_keys.contains(r.key) && s.installed[(r.writer, r.key)] <= r.ts))
    &&& forall|t: int| #![auto] s.installed.dom().contains((t, r.key))
        && c[t].data_keys.contains(r.key) && s.installed[(t, r.key)] <= r.ts ==>
        r.writer != 0 && s.installed[(t, r.key)] <= s.installed[(r.writer, r.key)]
}

/// The effect of action `a` with evidence `ev` on the acting node's projection (the spec's `apply`,
/// restricted; the values the spec reads from other components are the evidence).
/// [T3b] The primary's push raised to `min` (absent: `min`).
pub open spec fn pushed_raise(s: Proj, t: int, min: int) -> int {
    if s.pushed.dom().contains(t) && s.pushed[t] > min { s.pushed[t] } else { min }
}

pub open spec fn local_apply(cfg: TCfg, s: Proj, ev: Ev, a: Action) -> Proj {
    let c = cfg.c;
    match a {
        Action::Begin { txn: t } => Proj {
            clock: t, initial_floor: s.initial_floor.insert(t, c[t].initial_floor),
            snapshots: s.snapshots.insert(t), ..s
        },
        Action::Snapshot { ts } => Proj { clock: ts, snapshots: s.snapshots.insert(ts), ..s },
        Action::Prewrite { txn: t, key: k } => Proj {
            locks: s.locks.insert(k, t), lock_min: s.lock_min.insert(k, c[t].initial_floor), cp: s.cp.remove((t, k)), ..s
        },
        // [T3b] the lock, its minimum, the recorded minimum; on the primary the floor is raised to the minimum
        // (`pushed`: the spec's `lower[t] := raise(lower[t], min)`, with `lower = max(initial_floor, pushed)`)
        Action::PrewriteAsync { txn: t, key: k, min } => Proj {
            locks: s.locks.insert(k, t), lock_min: s.lock_min.insert(k, min), mins: s.mins.insert(k, min), cp: s.cp.remove((t, k)),
            pushed: if k == c[t].primary { s.pushed.insert(t, pushed_raise(s, t, min)) } else { s.pushed }, ..s
        },
        Action::IssueCommit { txn: t, ts } => Proj { clock: ts, tickets: s.tickets.insert(t, ts), ..s },
        Action::CommitPrimary { txn: t } => Proj {
            locks: s.locks.remove(c[t].primary), lock_min: s.lock_min.remove(c[t].primary), mins: s.mins.remove(c[t].primary),
            pess: s.pess.remove(c[t].primary),
            installed: s.installed.insert((t, c[t].primary), ev.ticket.unwrap()),
            commits: s.commits.insert(t, ev.ticket.unwrap()), ..s
        },
        Action::ResolveCommit { txn: t, key: k } => Proj {
            locks: s.locks.remove(k), lock_min: s.lock_min.remove(k), mins: s.mins.remove(k), pess: s.pess.remove(k),
            installed: s.installed.insert((t, k), ev.commit.unwrap()), ..s
        },
        Action::ObserveStatus { txn: t } => {
            if s.commits.dom().contains(t) {
                Proj { commit_auth: s.commit_auth.insert(t, s.commits[t]), ..s }
            } else if s.aborted.contains(t) {
                Proj { abort_auth: s.abort_auth.insert(t), ..s }
            } else { s }
        },
        Action::ReadKey { read: r } => Proj { reads: s.reads.insert(r), ..s },
        Action::AbortPrimary { txn: t } => {
            let p = c[t].primary;
            // [PL-2] the client's own rollback with the primary's lock missing is recorded, for a transaction not aborted
            // before (with the lock there, the record is protected: nothing to record)
            if s.locks.dom().contains(p) && s.locks[p] == t {
                Proj { locks: s.locks.remove(p), lock_min: s.lock_min.remove(p), mins: s.mins.remove(p), pess: s.pess.remove(p), aborted: s.aborted.insert(t), rollback: s.rollback.insert((t, p)), ..s }
            } else {
                let g = if ev.gave_up && !s.aborted.contains(t) { s.gave_up.insert(t) } else { s.gave_up };
                Proj { aborted: s.aborted.insert(t), rollback: s.rollback.insert((t, p)), gave_up: g, ..s }
            }
        },
        Action::ResolveAbort { txn: t, key: k } => {
            if s.locks.dom().contains(k) && s.locks[k] == t {
                Proj { locks: s.locks.remove(k), lock_min: s.lock_min.remove(k), mins: s.mins.remove(k), pess: s.pess.remove(k), rollback: s.rollback.insert((t, k)), ..s }
            } else {
                Proj { rollback: s.rollback.insert((t, k)), ..s }
            }
        },
        Action::PushMin { txn: t, lower } => Proj {
            pushed: s.pushed.insert(t, lower), lock_min: s.lock_min.insert(c[t].primary, lower), ..s
        },
        Action::Collapse { txn: t, key: k } => Proj { rollback: s.rollback.remove((t, k)), ..s },
        // [GC]
        Action::AdvanceSafePoint { sp } => Proj { safe_point: sp, ..s },
        Action::GcVersion { txn: t, key: k } => Proj { installed: s.installed.remove((t, k)), ..s },
        Action::GcDelete { txn: t, key: k } => Proj { installed: s.installed.remove((t, k)), ..s },
        Action::GcNeutral { txn: t, key: k } => Proj { installed: s.installed.remove((t, k)), ..s },
        Action::GcFence { txn: t, key: k } => Proj { fence: s.fence.remove((t, k)), ..s },
        Action::FenceSecondary { txn: t, key: k } => Proj { fence: s.fence.insert((t, k)), ..s }, // [T3b-3]
        Action::DecideAsync { txn: t, ts } => Proj { commits: s.commits.insert(t, ts), decided: s.decided.insert(t, ts), commit_auth: s.commit_auth.insert(t, ts), ..s }, // [T3b-4] [step 2b] the decision is its own authority
        Action::Cancel { txn: t } => Proj { cancelled: s.cancelled.insert(t), ..s },
        // [T4a] a fresh pessimistic lock carries the start's floor as its minimum; a re-lock keeps the lock's
        Action::AcquirePessimistic { txn: t, key: k, fut: f } => {
            if s.locks.dom().contains(k) {
                Proj { pess: s.pess.insert(k, acquired_fut_local(s, t, k, f)), cp: s.cp.insert((t, k), acquired_fut_local(s, t, k, f)), ..s }
            } else {
                Proj { locks: s.locks.insert(k, t), lock_min: s.lock_min.insert(k, c[t].initial_floor),
                    pess: s.pess.insert(k, f), cp: s.cp.insert((t, k), f), ..s }
            }
        },
        Action::PrewritePessimistic { txn: t, key: k } => Proj { pess: s.pess.remove(k), ..s },
        Action::PrewritePessimisticAsync { txn: t, key: k, min } => Proj {
            pess: s.pess.remove(k), lock_min: s.lock_min.insert(k, min), mins: s.mins.insert(k, min),
            pushed: if k == c[t].primary { s.pushed.insert(t, pushed_raise(s, t, min)) } else { s.pushed }, ..s
        },
        Action::PessimisticRollback { txn: t, key: k } => Proj {
            locks: s.locks.remove(k), lock_min: s.lock_min.remove(k), mins: s.mins.remove(k), pess: s.pess.remove(k), ..s
        },
        _ => s,
    }
}

/// The fields a supported action writes, as the log records them (one `Set` per field), from the
/// projection `s` it acts on and the evidence of its label.
pub open spec fn local_sets(cfg: TCfg, s: Proj, label: TLabel) -> Seq<(Field, Value)> {
    let c = cfg.c;
    let ev = label.ev;
    match label.action {
        Action::Begin { txn: t } => seq![
            (Field::Clock, Some(t)),
            (Field::InitialFloor(t), Some(c[t].initial_floor)),
            (Field::Snapshot(t), Some(0int)),
        ],
        Action::Snapshot { ts } => seq![(Field::Clock, Some(ts)), (Field::Snapshot(ts), Some(0int))],
        Action::Prewrite { txn: t, key: k } => seq![
            (Field::Lock(k), Some(t)),
            (Field::LockMin(k), Some(c[t].initial_floor)),
        ],
        // [T3b] four sets; off the primary the push set is a no-op (`None`)
        Action::PrewriteAsync { txn: t, key: k, min } => seq![
            (Field::Lock(k), Some(t)),
            (Field::LockMin(k), Some(min)),
            (Field::Min(k), Some(min)),
            (Field::Pushed(t), if k == c[t].primary { Some(pushed_raise(s, t, min)) } else { None }),
        ],
        Action::IssueCommit { txn: t, ts } => seq![(Field::Clock, Some(ts)), (Field::Ticket(t), Some(ts))],
        Action::CommitPrimary { txn: t } => seq![
            (Field::Lock(c[t].primary), None),
            (Field::LockMin(c[t].primary), None),
            (Field::Installed(t, c[t].primary), ev.ticket),
            (Field::Commit(t), ev.ticket),
        ],
        Action::ResolveCommit { txn: t, key: k } => seq![
            (Field::Lock(k), None),
            (Field::LockMin(k), None),
            (Field::Installed(t, k), ev.commit),
        ],
        Action::ObserveStatus { txn: t } => {
            if s.commits.dom().contains(t) { seq![(Field::CommitAuth(t), Some(s.commits[t]))] }
            else if s.aborted.contains(t) { seq![(Field::AbortAuth(t), Some(0int))] }
            else { Seq::empty() }
        },
        Action::ReadKey { read: r } => seq![(Field::Read(r), Some(0int))],
        Action::AbortPrimary { txn: t } => {
            let p = c[t].primary;
            if s.locks.dom().contains(p) && s.locks[p] == t {
                seq![(Field::Lock(p), None), (Field::LockMin(p), None), (Field::Aborted(t), Some(0int)), (Field::Rollback(t, p), Some(0int))]
            } else {
                // [PL-2] the client's own rollback with the lock missing writes its give-up last
                let g: Seq<(Field, Value)> = if ev.gave_up && !s.aborted.contains(t) { seq![(Field::GaveUp(t), Some(0int))] } else { Seq::empty() };
                seq![(Field::Aborted(t), Some(0int)), (Field::Rollback(t, p), Some(0int))] + g
            }
        },
        Action::ResolveAbort { txn: t, key: k } => {
            if s.locks.dom().contains(k) && s.locks[k] == t {
                seq![(Field::Lock(k), None), (Field::LockMin(k), None), (Field::Rollback(t, k), Some(0int))]
            } else {
                seq![(Field::Rollback(t, k), Some(0int))]
            }
        },
        Action::PushMin { txn: t, lower } => seq![(Field::Pushed(t), Some(lower)), (Field::LockMin(c[t].primary), Some(lower))],
        Action::Collapse { txn: t, key: k } => seq![(Field::Rollback(t, k), None)],
        // [GC]
        Action::AdvanceSafePoint { sp } => seq![(Field::SafePoint, Some(sp))],
        Action::GcVersion { txn: t, key: k } => seq![(Field::Installed(t, k), None)],
        Action::GcDelete { txn: t, key: k } => seq![(Field::Installed(t, k), None)],
        Action::GcNeutral { txn: t, key: k } => seq![(Field::Installed(t, k), None)],
        Action::GcFence { txn: t, key: k } => seq![(Field::Fence(t, k), None)],
        Action::FenceSecondary { txn: t, key: k } => seq![(Field::Fence(t, k), Some(0int))], // [T3b-3]
        Action::DecideAsync { txn: t, ts } => seq![(Field::Commit(t), Some(ts)), (Field::Decided(t), Some(ts)), (Field::CommitAuth(t), Some(ts))], // [T3b-4] [step 2b]
        Action::Cancel { txn: t } => seq![(Field::Cancelled(t), Some(0int))],
        // [T4a]
        Action::AcquirePessimistic { txn: t, key: k, fut: f } => {
            if s.locks.dom().contains(k) {
                seq![(Field::Pess(k), Some(acquired_fut_local(s, t, k, f))), (Field::Cp(t, k), Some(acquired_fut_local(s, t, k, f)))]
            } else {
                seq![(Field::Lock(k), Some(t)), (Field::LockMin(k), Some(c[t].initial_floor)), (Field::Pess(k), Some(f)), (Field::Cp(t, k), Some(f))]
            }
        },
        Action::PrewritePessimistic { txn: t, key: k } => seq![(Field::Pess(k), None)],
        Action::PrewritePessimisticAsync { txn: t, key: k, min } => seq![
            (Field::Pess(k), None),
            (Field::LockMin(k), Some(min)),
            (Field::Min(k), Some(min)),
            (Field::Pushed(t), if k == c[t].primary { Some(pushed_raise(s, t, min)) } else { None }),
        ],
        Action::PessimisticRollback { txn: t, key: k } => seq![(Field::Lock(k), None), (Field::LockMin(k), None)],
        _ => Seq::empty(),
    }
}

/// The local certificate of one action: supported, guarded, and the post-projection is its effect
/// (which fixes the frame: nothing else of the projection changes).
pub open spec fn local_cert(cfg: TCfg, i: int, s: Proj, s_: Proj, label: TLabel) -> bool {
    &&& supported(label.action)
    &&& local_guard(cfg, i, s, label.ev, label.action)
    &&& s_ == local_apply(cfg, s, label.ev, label.action)
}

/// [DS-W4] What a store's segment holds beyond the local certificate: the check the store makes on its own state when
/// it acts (`msg_spec::handle_local`: the rollback record a prewrite goes over, the classic lock of a fallback, the
/// primary lock's minimum under a decision), and that an action no request asks for carries no evidence (`no_req_ok`).
/// The environment node's segments hold nothing more.
pub open spec fn own_ok(cfg: TCfg, i: int, s: Proj, label: TLabel) -> bool {
    !is_env(cfg, i) ==> super::msg_spec::handle_local(cfg, s, label.action, label.ev) && no_req_ok(label)
}

/// [DS-W4] The store's actions that answer no request (`msgs::req_of`) carry no evidence; the others carry evidence a
/// request can say.
pub open spec fn no_req_ok(label: TLabel) -> bool {
    match label.action {
        Action::Collapse { .. } | Action::PessimisticRollback { .. } => label.ev == no_ev(),
        Action::AbortPrimary { .. } => !(label.ev.fenced && label.ev.not_all_mins),
        Action::AcquirePessimistic { .. } => !label.ev.decided_against,
        _ => true,
    }
}

/// [DS-W4] A store's certified segment, read as the message specification reads it: with a request, the store's own
/// check; with none, no evidence and not a pessimistic prewrite.
pub proof fn lemma_own_ok(cfg: TCfg, i: int, s: Proj, s_: Proj, label: TLabel)
    requires local_cert(cfg, i, s, s_, label), own_ok(cfg, i, s, label), !is_env(cfg, i),
    ensures
        req_of(label) is Some ==> super::msg_spec::handle_local(cfg, s, label.action, label.ev),
        req_of(label) is None ==> label.ev == no_ev() && !(label.action is PrewritePessimistic) && !(label.action is PrewritePessimisticAsync),
{
    reveal(req_of);
}

// ---------------------------------------------------------------------------------------------------
// The protocol, for the core
// ---------------------------------------------------------------------------------------------------

/// The node log's protocol. `Consts` is the configuration with the node's own index: a store's log can
/// only certify its own keys' actions, the environment node's only the TSO's and the clients'.
pub struct TikvP;

impl LogProtocol for TikvP {
    type State = Proj;
    type Field = Field;
    type Value = Value;
    type Label = TLabel;
    type Msg = Req;
    type Consts = (TCfg, int);
    type Mark = TMark;
    /// [A26-6] `Expose`: a reply handed to the client. `Confirm`: what arrives from the outside or is reported by it
    /// (a request's evidence, a snapshot taken from the engine, a batch applied by it).
    open spec fn mark_expose(m: TMark) -> bool { m is Replied }

    open spec fn init() -> Proj { proj_init() }
    open spec fn apply(s: Proj, f: Field, v: Value) -> Proj { apply_set(s, f, v) }
    open spec fn enabled(s: Proj, e: CEntry<Self>) -> bool { true }
    open spec fn action_holds(label: TLabel, s: Proj, s_: Proj, c: (TCfg, int), sent: Seq<Req>) -> bool {
        local_cert(c.0, c.1, s, s_, label) && own_ok(c.0, c.1, s, label) // [DS-W4]
    }
    open spec fn init_ok(s: Proj, c: (TCfg, int)) -> bool { s == proj_init() }
    open spec fn next(s: Proj, s_: Proj, c: (TCfg, int)) -> bool {
        exists|label: TLabel| #[trigger] local_cert(c.0, c.1, s, s_, label)
    }
    proof fn lemma_init_ok(c: (TCfg, int)) {}
    proof fn lemma_action_next(label: TLabel, s: Proj, s_: Proj, c: (TCfg, int), sent: Seq<Req>) {
        assert(local_cert(c.0, c.1, s, s_, label));
    }
}

/// The shape conditions: a segment opens with the `Recv` of the request its label answers ([M6b], `msgs::req_of`) or,
/// when no message carries its evidence, with a `Tick`; its evidence is in the label, and nothing is sent in the log
/// (the stores do not message each other in the model; replies are marks).
impl LocalInv for TikvP {
    /// [M6b] A segment whose label's evidence messages carry opens with the `Recv` of the label's request; any other
    /// opens with a `Tick`.
    open spec fn label_compatible(label: TLabel, trigger: Option<CEntry<Self>>) -> bool {
        match trigger {
            Some(CEntry::Recv(_, m)) => req_of(label) == Some(m),
            _ => req_of(label) is None,
        }
    }
    open spec fn dst_ok(label: TLabel, trigger: Option<CEntry<Self>>, dst: int) -> bool { true }
}

/// A record of a node's log.
pub type Entry = CEntry<TikvP>;

/// The projection the log reaches from the initial projection.
pub open spec fn replay(log: Seq<Entry>) -> Proj {
    replay_from::<TikvP>(proj_init(), log)
}

/// What node `i` certifies: every closed segment is one supported action's local certificate, with the
/// library's shape conditions.
pub open spec fn log_inv(cfg: TCfg, i: int, log: Seq<Entry>) -> bool {
    group_ok_from::<TikvP>(proj_init(), log, (cfg, i))
}

pub open spec fn fully_closed(log: Seq<Entry>) -> bool {
    cfully_closed::<TikvP>(log)
}

pub proof fn lemma_empty_log(cfg: TCfg, i: int)
    ensures log_inv(cfg, i, Seq::<Entry>::empty()), fully_closed(Seq::<Entry>::empty()),
        replay(Seq::<Entry>::empty()) == proj_init(),
{
    lemma_empty_log_refines_from::<TikvP>(proj_init(), (cfg, i));
    lemma_routed_empty::<TikvP>();
}

// ---------------------------------------------------------------------------------------------------
// One segment: open, the action's writes, close
// ---------------------------------------------------------------------------------------------------

pub open spec fn apply_sets(s: Proj, fs: Seq<(Field, Value)>) -> Proj
    decreases fs.len(),
{
    if fs.len() == 0 { s } else { apply_set(apply_sets(s, fs.drop_last()), fs.last().0, fs.last().1) }
}

pub open spec fn push_sets(log: Seq<Entry>, fs: Seq<(Field, Value)>) -> Seq<Entry>
    decreases fs.len(),
{
    if fs.len() == 0 { log } else { push_sets(log, fs.drop_last()).push(Entry::Set(fs.last().0, fs.last().1)) }
}

/// [M6b] The record that opens a segment for `label`: the request the label answers, received from the client node
/// (`msgs::req_of`), or a `Tick` when no message carries the label's evidence.
#[verifier::opaque]
pub open spec fn opener(cfg: TCfg, label: TLabel) -> Entry {
    match req_of(label) {
        Some(m) => Entry::Recv(cfg.n, m),
        None => Entry::Tick,
    }
}

/// [M6b] The opener opens a group (it is a `Recv` or a `Tick`: no `Close`, no `Set`, no mark).
pub proof fn lemma_opener(cfg: TCfg, label: TLabel)
    ensures
        crate::protocol::ghost_log_core::is_opener::<TikvP>(opener(cfg, label)),
        !crate::protocol::ghost_log_core::is_close::<TikvP>(opener(cfg, label)),
        opener(cfg, label) is Recv || opener(cfg, label) is Tick,
{
    reveal(opener);
}

/// The log after one segment for `label`: its opener, the action's writes, `Close(label)`.
pub open spec fn action_seg(cfg: TCfg, log: Seq<Entry>, label: TLabel) -> Seq<Entry> {
    push_sets(log.push(opener(cfg, label)), local_sets(cfg, replay(log), label)).push(Entry::Close(label))
}

proof fn lemma_push_sets(cfg: TCfg, i: int, log: Seq<Entry>, fs: Seq<(Field, Value)>)
    requires log_inv(cfg, i, log),
    ensures
        log_inv(cfg, i, push_sets(log, fs)),
        push_sets(log, fs).len() == log.len() + fs.len(),
        replay(push_sets(log, fs)) == apply_sets(replay(log), fs),
        seg_state_from::<TikvP>(proj_init(), push_sets(log, fs)) == seg_state_from::<TikvP>(proj_init(), log),
        seg_sends::<TikvP>(push_sets(log, fs)) == seg_sends::<TikvP>(log),
        crate::protocol::ghost_log_local::seg_trigger::<TikvP>(push_sets(log, fs)) == crate::protocol::ghost_log_local::seg_trigger::<TikvP>(log),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let l1 = push_sets(log, fs.drop_last());
        lemma_push_sets(cfg, i, log, fs.drop_last());
        lemma_group_set_from::<TikvP>(proj_init(), l1, fs.last().0, fs.last().1, (cfg, i));
    }
}

/// Four writes in a row: their fold, spelled out.
proof fn lemma_apply_sets_4(s: Proj, fs: Seq<(Field, Value)>)
    requires fs.len() == 4,
    ensures apply_sets(s, fs) == apply_set(apply_set(apply_set(apply_set(s, fs[0].0, fs[0].1), fs[1].0, fs[1].1), fs[2].0, fs[2].1), fs[3].0, fs[3].1),
{
    let f2 = fs.drop_last();
    let f1 = f2.drop_last();
    let f0 = f1.drop_last();
    assert(f0.drop_last() =~= Seq::<(Field, Value)>::empty());
    assert(apply_sets(s, f0.drop_last()) == s);
    assert(f0.last() == fs[0] && f1.last() == fs[1] && f2.last() == fs[2] && fs.last() == fs[3]);
    let s1 = apply_set(s, fs[0].0, fs[0].1);
    let s2 = apply_set(s1, fs[1].0, fs[1].1);
    let s3 = apply_set(s2, fs[2].0, fs[2].1);
    assert(apply_sets(s, f0) == s1);
    assert(apply_sets(s, f1) == s2);
    assert(apply_sets(s, f2) == s3);
    assert(apply_sets(s, fs) == apply_set(s3, fs[3].0, fs[3].1));
}

proof fn lemma_apply_sets_3(s: Proj, fs: Seq<(Field, Value)>)
    requires fs.len() == 3,
    ensures apply_sets(s, fs) == apply_set(apply_set(apply_set(s, fs[0].0, fs[0].1), fs[1].0, fs[1].1), fs[2].0, fs[2].1),
{
    let f1 = fs.drop_last();
    let f0 = f1.drop_last();
    assert(f0.drop_last() =~= Seq::<(Field, Value)>::empty());
    assert(apply_sets(s, f0.drop_last()) == s);
    assert(f0.last() == fs[0] && f1.last() == fs[1] && fs.last() == fs[2]);
    let s1 = apply_set(s, fs[0].0, fs[0].1);
    let s2 = apply_set(s1, fs[1].0, fs[1].1);
    assert(apply_sets(s, f0) == s1);
    assert(apply_sets(s, f1) == s2);
    assert(apply_sets(s, fs) == apply_set(s2, fs[2].0, fs[2].1));
}

proof fn lemma_apply_sets_2(s: Proj, fs: Seq<(Field, Value)>)
    requires fs.len() == 2,
    ensures apply_sets(s, fs) == apply_set(apply_set(s, fs[0].0, fs[0].1), fs[1].0, fs[1].1),
{
    let f0 = fs.drop_last();
    assert(f0.drop_last() =~= Seq::<(Field, Value)>::empty());
    assert(apply_sets(s, f0.drop_last()) == s);
    assert(f0.last() == fs[0] && fs.last() == fs[1]);
    let s1 = apply_set(s, fs[0].0, fs[0].1);
    assert(apply_sets(s, f0) == s1);
    assert(apply_sets(s, fs) == apply_set(s1, fs[1].0, fs[1].1));
}

proof fn lemma_apply_sets_1(s: Proj, fs: Seq<(Field, Value)>)
    requires fs.len() == 1,
    ensures apply_sets(s, fs) == apply_set(s, fs[0].0, fs[0].1),
{
    assert(fs.drop_last() =~= Seq::<(Field, Value)>::empty());
    assert(apply_sets(s, fs.drop_last()) == s);
    assert(fs.last() == fs[0]);
}

/// The writes of a supported, guarded action produce its effect (the guard supplies the evidence values
/// the writes carry: a commit's ticket, a resolve's commit timestamp).
pub proof fn lemma_local_sets(cfg: TCfg, i: int, s: Proj, label: TLabel)
    requires supported(label.action), local_guard(cfg, i, s, label.ev, label.action),
    ensures apply_sets(s, local_sets(cfg, s, label)) == local_apply(cfg, s, label.ev, label.action),
{
    let fs = local_sets(cfg, s, label);
    let a = label.action;
    let ev = label.ev;
    match a {
        Action::Begin { txn: t } => {
            let f1 = fs.drop_last();
            let f0 = f1.drop_last();
            assert(f0.drop_last() =~= Seq::<(Field, Value)>::empty());
            assert(apply_sets(s, f0.drop_last()) == s);
            assert(f0.last() == fs[0] && f1.last() == fs[1] && fs.last() == fs[2]);
            let s1 = apply_set(s, Field::Clock, Some(t));
            let s2 = apply_set(s1, Field::InitialFloor(t), Some(cfg.c[t].initial_floor));
            let s3 = apply_set(s2, Field::Snapshot(t), Some(0int));
            assert(apply_sets(s, f0) == s1);
            assert(apply_sets(s, f1) == s2);
            assert(apply_sets(s, fs) == s3);
            assert(s3 == local_apply(cfg, s, ev, a));
        },
        Action::Snapshot { ts } => {
            let f0 = fs.drop_last();
            assert(f0.drop_last() =~= Seq::<(Field, Value)>::empty());
            assert(apply_sets(s, f0.drop_last()) == s);
            assert(f0.last() == fs[0] && fs.last() == fs[1]);
            let s1 = apply_set(s, Field::Clock, Some(ts));
            let s2 = apply_set(s1, Field::Snapshot(ts), Some(0int));
            assert(apply_sets(s, f0) == s1);
            assert(apply_sets(s, fs) == s2);
            assert(s2 == local_apply(cfg, s, ev, a));
        },
        Action::Prewrite { txn: t, key: k } => {
            lemma_apply_sets_2(s, fs);
        },
        Action::PrewriteAsync { txn: t, key: k, min } => {
            lemma_apply_sets_4(s, fs);
            let s1 = apply_set(s, Field::Lock(k), Some(t));
            let s2 = apply_set(s1, Field::LockMin(k), Some(min));
            let s3 = apply_set(s2, Field::Min(k), Some(min));
            let s4 = apply_set(s3, Field::Pushed(t), if k == cfg.c[t].primary { Some(pushed_raise(s, t, min)) } else { None });
            assert(apply_sets(s, fs) == s4);
            assert(s4 == local_apply(cfg, s, ev, a));
        },
        Action::IssueCommit { txn: t, ts } => {
            lemma_apply_sets_2(s, fs);
        },
        Action::CommitPrimary { txn: t } => {
            lemma_apply_sets_4(s, fs);
            let p = cfg.c[t].primary;
            let s1 = apply_set(s, Field::Lock(p), None);
            let s2 = apply_set(s1, Field::LockMin(p), None);
            let s3 = apply_set(s2, Field::Installed(t, p), ev.ticket);
            let s4 = apply_set(s3, Field::Commit(t), ev.ticket);
            assert(apply_sets(s, fs) == s4);
            assert(ev.ticket.is_some());
            assert(s4 == local_apply(cfg, s, ev, a));
        },
        Action::ResolveCommit { txn: t, key: k } => {
            lemma_apply_sets_3(s, fs);
            assert(ev.commit.is_some());
        },
        Action::ObserveStatus { txn: t } => {
            if s.commits.dom().contains(t) {
                lemma_apply_sets_1(s, fs);
            } else if s.aborted.contains(t) {
                lemma_apply_sets_1(s, fs);
            } else {
                assert(fs =~= Seq::<(Field, Value)>::empty());
            }
        },
        Action::ReadKey { read: r } => {
            lemma_apply_sets_1(s, fs);
        },
        Action::AbortPrimary { txn: t } => {
            let p = cfg.c[t].primary;
            if s.locks.dom().contains(p) && s.locks[p] == t {
                lemma_apply_sets_4(s, fs);
            } else {
                if label.ev.gave_up && !s.aborted.contains(t) { lemma_apply_sets_3(s, fs); } else { lemma_apply_sets_2(s, fs); }
            }
        },
        Action::ResolveAbort { txn: t, key: k } => {
            if s.locks.dom().contains(k) && s.locks[k] == t {
                lemma_apply_sets_3(s, fs);
            } else {
                lemma_apply_sets_1(s, fs);
            }
        },
        Action::PushMin { txn: t, lower } => {
            lemma_apply_sets_2(s, fs);
        },
        Action::Collapse { txn: t, key: k } => {
            lemma_apply_sets_1(s, fs);
        },
        // [GC]
        Action::AdvanceSafePoint { sp } => { lemma_apply_sets_1(s, fs); },
        Action::GcVersion { txn: t, key: k } => { lemma_apply_sets_1(s, fs); },
        Action::GcDelete { txn: t, key: k } => { lemma_apply_sets_1(s, fs); },
        Action::GcNeutral { txn: t, key: k } => { lemma_apply_sets_1(s, fs); },
        Action::GcFence { txn: t, key: k } => { lemma_apply_sets_1(s, fs); },
        Action::Cancel { txn: t } => {
            lemma_apply_sets_1(s, fs);
        },
        Action::FenceSecondary { txn: t, key: k } => {
            lemma_apply_sets_1(s, fs);
        },
        Action::DecideAsync { txn: t, ts } => {
            lemma_apply_sets_3(s, fs);
        },
        // [T4a]
        Action::AcquirePessimistic { txn: t, key: k, fut: f } => {
            if s.locks.dom().contains(k) {
                lemma_apply_sets_2(s, fs);
            } else {
                lemma_apply_sets_4(s, fs);
                let s1 = apply_set(s, Field::Lock(k), Some(t));
                let s2 = apply_set(s1, Field::LockMin(k), Some(cfg.c[t].initial_floor));
                let s3 = apply_set(s2, Field::Pess(k), Some(f));
                let s4 = apply_set(s3, Field::Cp(t, k), Some(f));
                assert(s4.cp =~= s.cp.insert((t, k), f));
                assert(s4 == local_apply(cfg, s, ev, a));
            }
        },
        Action::PrewritePessimistic { txn: t, key: k } => { lemma_apply_sets_1(s, fs); },
        Action::PrewritePessimisticAsync { txn: t, key: k, min } => {
            lemma_apply_sets_4(s, fs);
            let s1 = apply_set(s, Field::Pess(k), None);
            let s2 = apply_set(s1, Field::LockMin(k), Some(min));
            let s3 = apply_set(s2, Field::Min(k), Some(min));
            let s4 = apply_set(s3, Field::Pushed(t), if k == cfg.c[t].primary { Some(pushed_raise(s, t, min)) } else { None });
            assert(apply_sets(s, fs) == s4);
            assert(s4 == local_apply(cfg, s, ev, a));
        },
        Action::PessimisticRollback { txn: t, key: k } => { lemma_apply_sets_2(s, fs); },
        _ => {},
    }
}

/// Appending one certified segment keeps the node's certificate: the action is supported and its local
/// guard holds, with the request's evidence, on the projection the log has reached.
pub proof fn lemma_action_seg(cfg: TCfg, i: int, log: Seq<Entry>, label: TLabel)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        supported(label.action),
        local_guard(cfg, i, replay(log), label.ev, label.action),
        own_ok(cfg, i, replay(log), label), // [DS-W4]
    ensures
        log_inv(cfg, i, action_seg(cfg, log, label)),
        fully_closed(action_seg(cfg, log, label)),
        replay(action_seg(cfg, log, label)) == local_apply(cfg, replay(log), label.ev, label.action),
{
    let s0 = proj_init();
    let c = (cfg, i);
    reveal(opener);
    let l1 = log.push(opener(cfg, label));
    lemma_group_open_from::<TikvP>(s0, log, opener(cfg, label), c);
    let fs = local_sets(cfg, replay(log), label);
    lemma_push_sets(cfg, i, l1, fs);
    let l2 = push_sets(l1, fs);
    assert(replay(l1) == replay(log));
    lemma_local_sets(cfg, i, replay(log), label);
    assert(replay(l2) == local_apply(cfg, replay(log), label.ev, label.action));
    assert(seg_state_from::<TikvP>(s0, l2) == replay(log));
    assert(TikvP::action_holds(label, seg_state_from::<TikvP>(s0, l2), replay_from::<TikvP>(s0, l2), c, seg_sends::<TikvP>(l2)));
    assert(seg_dsts_ok::<TikvP>(l2, label));
    lemma_group_close_from::<TikvP>(s0, l2, label, c);
}

/// [T3b-4] The sets of any action but the decision leave `decided` alone.
proof fn lemma_apply_sets_decided(s: Proj, fs: Seq<(Field, Value)>)
    requires forall|j: int| 0 <= j < fs.len() ==> !((#[trigger] fs[j]).0 is Decided),
    ensures apply_sets(s, fs).decided == s.decided,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert forall|j: int| 0 <= j < fs.drop_last().len() implies !((#[trigger] fs.drop_last()[j]).0 is Decided) by { assert(fs.drop_last()[j] == fs[j]); }
        lemma_apply_sets_decided(s, fs.drop_last());
        assert(fs.last() == fs[fs.len() - 1]);
        assert(!(fs.last().0 is Decided));
    }
}

/// [T3b-4] No action but the decision writes `Field::Decided`.
proof fn lemma_local_sets_decided(cfg: TCfg, s: Proj, label: TLabel)
    requires !(label.action is DecideAsync),
    ensures forall|j: int| 0 <= j < local_sets(cfg, s, label).len() ==> !((#[trigger] local_sets(cfg, s, label)[j]).0 is Decided),
{
    let fs = local_sets(cfg, s, label);
    assert forall|j: int| 0 <= j < fs.len() implies !((#[trigger] fs[j]).0 is Decided) by {
        match label.action {
            Action::Begin { .. } => {}, Action::Snapshot { .. } => {}, Action::Prewrite { .. } => {}, Action::IssueCommit { .. } => {},
            Action::CommitPrimary { .. } => {}, Action::ResolveCommit { .. } => {}, Action::ObserveStatus { .. } => {}, Action::ReadKey { .. } => {},
            Action::AbortPrimary { .. } => {}, Action::ResolveAbort { .. } => {}, Action::PushMin { .. } => {}, Action::Collapse { .. } => {},
            Action::Cancel { .. } => {}, Action::PrewriteAsync { .. } => {}, Action::FenceSecondary { .. } => {},
            _ => {},
        }
    }
}

/// [T3b-4] A segment of any action but the decision leaves the replay's `decided` alone (the classic run's clause of
/// the composition bridge).
pub proof fn lemma_action_seg_decided(cfg: TCfg, i: int, log: Seq<Entry>, label: TLabel)
    requires log_inv(cfg, i, log), fully_closed(log), !(label.action is DecideAsync),
    ensures replay(action_seg(cfg, log, label)).decided == replay(log).decided,
{
    let s0 = proj_init();
    let c = (cfg, i);
    reveal(opener);
    let l1 = log.push(opener(cfg, label));
    lemma_group_open_from::<TikvP>(s0, log, opener(cfg, label), c);
    let fs = local_sets(cfg, replay(log), label);
    lemma_push_sets(cfg, i, l1, fs);
    let l2 = push_sets(l1, fs);
    assert(replay(l1) == replay(log));
    lemma_local_sets_decided(cfg, replay(log), label);
    lemma_apply_sets_decided(replay(log), fs);
    assert(replay(l2).decided == replay(log).decided);
    let l3 = l2.push(Entry::Close(label));
    assert(l3.drop_last() =~= l2);
    assert(l3.last() == Entry::Close(label));
    assert(replay(l3) == replay(l2));
    assert(action_seg(cfg, log, label) == l3);
}

/// A passive mark keeps the certificate (it is not an event of any segment, roadmap §3.1).
pub proof fn lemma_mark(cfg: TCfg, i: int, log: Seq<Entry>, m: TMark)
    requires log_inv(cfg, i, log), fully_closed(log),
    ensures
        log_inv(cfg, i, log.push(crate::protocol::ghost_log_core::mark_entry(m))),
        fully_closed(log.push(crate::protocol::ghost_log_core::mark_entry(m))),
        replay(log.push(crate::protocol::ghost_log_core::mark_entry(m))) == replay(log),
{
    crate::protocol::ghost_log_local::lemma_push_mark_from::<TikvP>(proj_init(), log, m, (cfg, i));
    crate::protocol::ghost_log_local::lemma_routed_push_non_close::<TikvP>(log, crate::protocol::ghost_log_core::mark_entry(m));
}

} // verus!

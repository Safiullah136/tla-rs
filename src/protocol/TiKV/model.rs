//! The Percolator transaction model: work/tikv-2pc's classic optimistic 2PC (its model-plan.md), with Collapse,
//! async commit, GC and pessimistic transactions added (docs/ghost-log/tikv/roadmap.md); a spec, not a port.
//! Timestamps identify transactions; values are represented by their writer.
//! Primary decisions are logical commits; physical secondary installation is lazy.
//! [T4] Pessimistic transactions: a key is locked during execution at a `for_update_ts` and its write conflicts are
//! checked there (the conflict point `cp`), not at the start; a pessimistic lock does not block reads and is converted
//! by the prewrite.
//! [T3a] Async commit: a participant records a minimum above every read it served
//! (`PrewriteAsync`); the commit is decided from the minima alone (`DecideAsync`),
//! and the primary installs lazily like a secondary. Commit timestamps decided this
//! way are not TSO values: they may equal a begun transaction's timestamp.
use vstd::prelude::*;

verus! {

pub struct Intent {
    pub primary: int,
    pub keys: Set<int>,
    /// Participants carrying Put/Delete/Insert, excluding neutral Lock mutations.
    pub data_keys: Set<int>,
    /// Immutable client aggregate of the participants' initial commit minima.
    pub initial_floor: int,
    /// [GC] The data keys the transaction deletes (a `Delete` mutation): a version that reads as no value, and
    /// the one version GC removes together with everything older (gc.md §2.1).
    pub deletes: Set<int>,
    /// [T4] The keys the transaction may lock pessimistically: its keys, and keys a statement locked that the
    /// transaction did not write (a stale pessimistic lock, released after the commit).
    pub lockable: Set<int>,
}

pub type Config = Map<int, Intent>;

pub open spec fn config_ok(c: Config) -> bool {
    forall|t: int| #![auto] c.dom().contains(t) ==> t > 0 && c[t].keys.contains(c[t].primary)
        && c[t].data_keys.subset_of(c[t].keys) && c[t].initial_floor > t
        && c[t].deletes.subset_of(c[t].data_keys)
        && c[t].keys.subset_of(c[t].lockable) // [T4]
}

pub struct Read {
    pub ts: int,
    pub key: int,
    /// Zero means no version; positive values identify the committed writer.
    pub writer: int,
}

pub struct State {
    pub clock: int,
    /// Aggregate initial floor, raised monotonically by primary min-ts pushes.
    pub lower: Map<int, int>,
    pub snapshots: Set<int>,
    pub locks: Map<int, int>,
    /// Issued commit requests. Allocation is separate from primary application.
    pub tickets: Map<int, int>,
    pub commits: Map<int, int>,
    pub aborted: Set<int>,
    /// Irrevocable client cancellation before any commit request is issued.
    /// This permits secondary cleanup without inventing a primary observation.
    pub cancelled: Set<int>,
    /// Append-only sent status evidence, independently replayable by resolvers.
    pub commit_auth: Map<int, int>,
    pub abort_auth: Set<int>,
    pub bypass: Set<(int, int)>,
    /// (transaction, key); records never disappear in this history model.
    pub installed: Set<(int, int)>,
    pub rollback: Set<(int, int)>,
    pub reads: Set<Read>,
    /// [T3a] key -> the minimum the async lock on it carries (`lock.min_commit_ts`); present exactly for the
    /// keys locked by an async prewrite, and gone with the lock (the spec's `locks[k]` is its transaction).
    pub mins: Map<int, int>,
    /// [T3a] Transactions whose commit was decided from the minima (no TSO ticket).
    pub async_decided: Set<int>,
    /// [T3a] (transaction, key): a protected rollback an observer wrote at an unlocked secondary
    /// (`check_secondary_locks`). Never collapsed; the transaction never commits.
    pub fence: Set<(int, int)>,
    /// [GC] The safe point (gc.md §3): the environment's (PD's) timestamp below which records may be collected.
    /// Advanced only when no lock at or below it stands (the GC worker's resolve phase, P-GC3); no transaction at
    /// or below it writes a record or decides an abort, no read at or below it is served (P-GC1, P-GC2: the
    /// clients' promises, the guards below).
    pub safe_point: int,
    /// [T4] key -> the `for_update_ts` of the pessimistic lock standing there (present exactly for the keys whose lock
    /// is a pessimistic one, not yet prewritten; the owner is `locks[k]`).
    pub pess: Map<int, int>,
    /// [T4] (transaction, key) -> the conflict point of the transaction's lock on the key: the `for_update_ts` it
    /// locked the key at, raised to a newer commit under fair locking; absent: the start (an optimistic write). Kept
    /// after the commit (a history field, as `installed`).
    pub cp: Map<(int, int), int>,
}

pub enum Action {
    Begin { txn: int },
    Snapshot { ts: int },
    Prewrite { txn: int, key: int },
    IssueCommit { txn: int, ts: int },
    CommitPrimary { txn: int },
    AbortPrimary { txn: int },
    Cancel { txn: int },
    ResolveCommit { txn: int, key: int },
    ResolveAbort { txn: int, key: int },
    PushMin { txn: int, lower: int },
    ObserveStatus { txn: int },
    AuthorizeBypass { txn: int, snapshot: int },
    ReadKey { read: Read },
    /// An authenticated committed lock supplies data before secondary installation.
    ReadThrough { read: Read },
    /// [T1c] A rollback record of `t` on `k` is collapsed (TiKV: an unprotected rollback removed by a later
    /// rollback on the key). The decision stands: `aborted` / `cancelled` are not touched, only the record.
    Collapse { txn: int, key: int },
    /// [T3a] A prewrite recording its minimum `min` (above every read served at the key and the start;
    /// the code's `max_ts`, pushed before each read's lock check, bounds the served reads).
    PrewriteAsync { txn: int, key: int, min: int },
    /// [T3a] The async commit point: every key locked with a minimum, `ts` their maximum.
    DecideAsync { txn: int, ts: int },
    /// [T3a] An observer finds a secondary unlocked and uninstalled: a protected rollback.
    FenceSecondary { txn: int, key: int },
    /// [GC] The environment advances the safe point: no lock at or below `sp` stands (every transaction at or
    /// below it was resolved first, gc.md §3.3 step 1).
    AdvanceSafePoint { sp: int },
    /// [GC] A collected data version: committed at or below the safe point, shadowed by a newer installed data
    /// version at or below it (the `gc` action keeps the newest and removes the older, gc.md §2.1).
    GcVersion { txn: int, key: int },
    /// [GC] A collected `Delete`: the newest data version at or below the safe point, nothing older left — the
    /// key then has no version at or below the safe point and reads as deleted (the bottommost case).
    GcDelete { txn: int, key: int },
    /// [GC] A collected neutral record (a `Lock` mutation's) at or below the safe point: removed unconditionally.
    GcNeutral { txn: int, key: int },
    /// [GC] A collected fence (a protected rollback record at or below the safe point). A plain rollback record's
    /// collection is `Collapse`.
    GcFence { txn: int, key: int },
    /// [T4] A pessimistic lock on `key` at `fut` (the request's `for_update_ts`, raised to the newest commit under
    /// fair locking; a re-lock keeps the larger): every installed version at or below it.
    AcquirePessimistic { txn: int, key: int, fut: int },
    /// [T4] The transaction's pessimistic lock on one of its keys becomes a prewrite lock.
    PrewritePessimistic { txn: int, key: int },
    /// [T4] The same, async: the minimum above the conflict point and every read served at the key.
    PrewritePessimisticAsync { txn: int, key: int, min: int },
    /// [T4] The transaction's pessimistic lock released, no record (the client's pessimistic rollback; a commit or a
    /// resolve meeting a stale pessimistic lock).
    PessimisticRollback { txn: int, key: int },
    /// Retries with no new effect, loss, and errors without durable effects.
    Stutter,
}

pub open spec fn initial() -> State {
    State {
        clock: 0, lower: Map::empty(), snapshots: Set::empty(), locks: Map::empty(),
        tickets: Map::empty(), commits: Map::empty(), aborted: Set::empty(), cancelled: Set::empty(),
        installed: Set::empty(), rollback: Set::empty(), reads: Set::empty(),
        commit_auth: Map::empty(), abort_auth: Set::empty(), bypass: Set::empty(),
        mins: Map::empty(), async_decided: Set::empty(), fence: Set::empty(),
        safe_point: 0,
        pess: Map::empty(), cp: Map::empty(),
    }
}

/// [T4] The conflict point of `t`'s lock on `k`: recorded for a pessimistic lock, the start otherwise.
pub open spec fn cpt(s: State, t: int, k: int) -> int {
    if s.cp.dom().contains((t, k)) { s.cp[(t, k)] } else { t }
}

pub open spec fn owns(s: State, t: int, k: int) -> bool {
    s.locks.dom().contains(k) && s.locks[k] == t
}

pub open spec fn pending(s: State, t: int) -> bool {
    s.lower.dom().contains(t) && !s.commits.dom().contains(t) && !s.aborted.contains(t)
}

pub open spec fn all_locked(c: Config, s: State, t: int) -> bool {
    forall|k: int| #![auto] c[t].keys.contains(k) ==> owns(s, t, k)
}

/// [T3a] Some secondary of `t` carries a fence.
pub open spec fn fenced(c: Config, s: State, t: int) -> bool {
    exists|k: int| #[trigger] s.fence.contains((t, k))
}

/// [T3a] `t` holds a lock without a minimum: it fell back to a TSO commit (a classic lock stays until the
/// transaction is decided, so this is stable while `t` is pending), and no async decision can be made for it.
pub open spec fn fallen_back(c: Config, s: State, t: int) -> bool {
    exists|k: int| c[t].keys.contains(k) && #[trigger] owns(s, t, k) && !s.mins.dom().contains(k)
        && !s.pess.dom().contains(k) // [T4] a pessimistic lock is not a fallback: it may still become async
}

/// [T3a] Every key of `t` is locked by `t` with an async minimum.
pub open spec fn all_mins(c: Config, s: State, t: int) -> bool {
    forall|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k) ==> owns(s, t, k) && s.mins.dom().contains(k)
}

/// [T3a] `ts` is the maximum of `t`'s keys' minima.
pub open spec fn max_min(c: Config, s: State, t: int, ts: int) -> bool {
    &&& forall|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k) ==> s.mins[k] <= ts
    &&& exists|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k) && s.mins[k] == ts
}

/// [T3a] The guard shared by `Prewrite` and `PrewriteAsync`.
pub open spec fn prewrite_ok(c: Config, s: State, t: int, k: int) -> bool {
    &&& s.lower.dom().contains(t)
    &&& t > s.safe_point // [GC] P-GC1: no record of a transaction at or below the safe point (the client's promise)
    &&& c[t].keys.contains(k)
    &&& !s.locks.dom().contains(k)
    &&& !s.installed.contains((t, k))
    &&& (!s.rollback.contains((t, k))
        || ((s.aborted.contains(t) || s.cancelled.contains(t) || fenced(c, s, t)) && k != c[t].primary)) // [DS-M3] or fenced: it never commits either
    // [T3a] a fence is never written over; a commit at the start timestamp is not a conflict
    &&& !s.fence.contains((t, k))
    &&& forall|u: int| #![auto] s.installed.contains((u, k)) ==> s.commits[u] <= t
}

/// [T4] The guard of `AcquirePessimistic`: `prewrite_ok`'s with the key lockable, unlocked or the transaction's own
/// pessimistic lock, and the conflict check at the effective `for_update_ts`.
pub open spec fn acquire_ok(c: Config, s: State, t: int, k: int, f: int) -> bool {
    &&& s.lower.dom().contains(t)
    &&& t > s.safe_point // [GC] P-GC1
    &&& c[t].lockable.contains(k)
    &&& (!s.locks.dom().contains(k) || (owns(s, t, k) && s.pess.dom().contains(k)))
    &&& !s.installed.contains((t, k))
    &&& (!s.rollback.contains((t, k))
        || ((s.aborted.contains(t) || s.cancelled.contains(t) || fenced(c, s, t)) && k != c[t].primary)) // [DS-M3] or fenced: it never commits either
    &&& !s.fence.contains((t, k))
    &&& f >= t
    &&& forall|u: int| #![auto] s.installed.contains((u, k)) ==> s.commits[u] <= acquired_fut(s, t, k, f)
}

/// [T4] The `for_update_ts` an acquire leaves on the lock: a re-lock keeps the larger.
pub open spec fn acquired_fut(s: State, t: int, k: int, f: int) -> int {
    if owns(s, t, k) && s.pess.dom().contains(k) { raise(s.pess[k], f) } else { f }
}

/// A logical version exists as soon as its primary commits.
pub open spec fn visible(c: Config, s: State, r: int, k: int, t: int) -> bool {
    s.commits.dom().contains(t) && c[t].data_keys.contains(k) && s.commits[t] <= r
}

/// [GC] A read with no value: every visible version is at or below a visible `Delete` (the newest visible
/// version is a `Delete`, whether its record is installed or was collected), or there is none.
pub open spec fn latest(c: Config, s: State, r: Read) -> bool {
    if r.writer == 0 {
        forall|t: int| #[trigger] visible(c, s, r.ts, r.key, t) ==>
            exists|d: int| #[trigger] visible(c, s, r.ts, r.key, d) && c[d].deletes.contains(r.key) && s.commits[t] <= s.commits[d]
    } else {
        &&& visible(c, s, r.ts, r.key, r.writer)
        &&& forall|t: int| #[trigger] visible(c, s, r.ts, r.key, t) ==> s.commits[t] <= s.commits[r.writer]
    }
}

/// The executable reader searches installed CF_WRITE versions, not a global oracle.
pub open spec fn local_latest(c: Config, s: State, r: Read) -> bool {
    if r.writer == 0 {
        // [GC] no installed data version at or below the read, or the newest one is a `Delete`
        forall|t: int| #![auto] s.installed.contains((t, r.key))
            && c[t].data_keys.contains(r.key) && s.commits[t] <= r.ts ==>
            exists|d: int| #![auto] s.installed.contains((d, r.key)) && c[d].deletes.contains(r.key)
                && s.commits[d] <= r.ts && s.commits[t] <= s.commits[d]
    } else {
        &&& s.installed.contains((r.writer, r.key))
        &&& c[r.writer].data_keys.contains(r.key)
        &&& s.commits.dom().contains(r.writer) && s.commits[r.writer] <= r.ts
        &&& forall|t: int| #![auto] s.installed.contains((t, r.key))
            && c[t].data_keys.contains(r.key) && s.commits[t] <= r.ts ==>
            s.commits[t] <= s.commits[r.writer]
    }
}

/// Neutral locks do not hide data. A local min-ts check or authentic primary
/// evidence can justify the logical bound bypass; coupling proves its provenance.
pub open spec fn readable(c: Config, s: State, r: Read) -> bool {
    !s.locks.dom().contains(r.key) || s.locks[r.key] > r.ts
        || !c[s.locks[r.key]].data_keys.contains(r.key) || s.lower[s.locks[r.key]] > r.ts
        || s.abort_auth.contains(s.locks[r.key]) || s.bypass.contains((s.locks[r.key], r.ts))
        // [T3a] the lock's own minimum fences the commit
        || (s.mins.dom().contains(r.key) && s.mins[r.key] > r.ts)
        // [T4] a pessimistic lock does not block a read (`check_ts_conflict`)
        || s.pess.dom().contains(r.key)
}

pub open spec fn enabled(c: Config, s: State, a: Action) -> bool {
    match a {
        Action::Begin { txn: t } => c.dom().contains(t) && t > s.clock,
        Action::Snapshot { ts } => ts > s.clock && ts > s.safe_point, // [GC] P-GC2
        Action::Prewrite { txn: t, key: k } => prewrite_ok(c, s, t, k),
        Action::IssueCommit { txn: t, ts } => {
            &&& pending(s, t)
            &&& !s.cancelled.contains(t)
            // Only a permanently min-fenced attempt may be replaced. A still
            // valid or uncertain request must retain its original ticket.
            &&& (!s.tickets.dom().contains(t) || s.tickets[t] < s.lower[t])
            &&& all_locked(c, s, t)
            &&& ts > s.clock
            &&& ts >= s.lower[t]
            // [T3a] the client's aggregate covers the recorded minima; it asks the TSO only after a
            // fallback (an all-async transaction is decided from the minima by anyone who sees them)
            &&& forall|k: int| #![trigger s.mins.dom().contains(k)] owns(s, t, k) && s.mins.dom().contains(k) ==> ts >= s.mins[k]
            &&& !all_mins(c, s, t)
            // [T4] every key prewritten, the ticket above every conflict point
            &&& forall|k: int| #![trigger c[t].keys.contains(k)] c[t].keys.contains(k) ==> !s.pess.dom().contains(k) && ts > cpt(s, t, k)
        },
        Action::CommitPrimary { txn: t } => pending(s, t)
            && owns(s, t, c[t].primary) && s.tickets.dom().contains(t)
            && s.tickets[t] >= s.lower[t]
            && !s.pess.dom().contains(c[t].primary), // [T4] a pessimistic lock is never committed
        // [T3a] an async-locked primary is rolled back only after a fence or the client's fallback
        // (`check_txn_status` never rolls back an async lock; `force_sync_commit` follows a fallback)
        Action::AbortPrimary { txn: t } => s.lower.dom().contains(t)
            && t > s.safe_point // [GC] P-GC1: the primary's records of an older transaction may be collected; nobody asks
            && !s.commits.dom().contains(t)
            && (!(s.mins.dom().contains(c[t].primary) && owns(s, t, c[t].primary))
                || fenced(c, s, t) || !all_mins(c, s, t)),
        // [T3a] only a transaction without minima; an async abandonment is a fence or the primary's rollback
        // [DS-M5] an uncommitted transaction, not only a pending one: the client cannot know that a resolver rolled the
        // primary back a moment ago, and cancelling an aborted transaction changes nothing that can still commit
        Action::Cancel { txn: t } => s.lower.dom().contains(t) && !s.commits.dom().contains(t) && !s.tickets.dom().contains(t)
            && (forall|k: int| !(owns(s, t, k) && #[trigger] s.mins.dom().contains(k))),
        Action::ResolveCommit { txn: t, key: k } => s.commit_auth.dom().contains(t)
            && c[t].keys.contains(k) && owns(s, t, k)
            && !s.pess.dom().contains(k), // [T4]
        // [DS-M3] or an uncommitted transaction below the safe point: no lock of it stands and none can be written, so
        // it can never commit, and a rollback record of it changes nothing (a fence's collection leaves this ground)
        Action::ResolveAbort { txn: t, key: k } =>
            (s.abort_auth.contains(t) || s.cancelled.contains(t) || fenced(c, s, t)
                || (t <= s.safe_point && s.lower.dom().contains(t) && !s.commits.dom().contains(t)))
                && c[t].keys.contains(k) && (k != c[t].primary || s.aborted.contains(t)),
        // [PL-2] an uncommitted transaction, not only a pending one: TiKV pushes the lock it finds on a primary, and an
        // aborted transaction's lock can stand there again once its client's rollback record is collapsed (pessimistic.md
        // §5.9); raising an aborted transaction's floor changes nothing that can still commit
        Action::PushMin { txn: t, lower } => s.lower.dom().contains(t) && !s.commits.dom().contains(t)
            && owns(s, t, c[t].primary) && lower >= s.lower[t],
        Action::ObserveStatus { txn: t } => s.lower.dom().contains(t),
        Action::AuthorizeBypass { txn: t, snapshot: r } =>
            s.snapshots.contains(r) && s.lower.dom().contains(t) && (
                s.abort_auth.contains(t)
                || (s.commit_auth.dom().contains(t) && s.commit_auth[t] > r)
                // A sent pushed-floor reply remains usable after the primary
                // decides. The lower bound never decreases or disappears.
                || s.lower[t] > r),
        Action::ReadKey { read } => s.snapshots.contains(read.ts) && read.ts > s.safe_point // [GC] P-GC2
            && readable(c, s, read) && local_latest(c, s, read),
        Action::ReadThrough { read } => s.snapshots.contains(read.ts) && read.ts > s.safe_point // [GC] P-GC2
            && owns(s, read.writer, read.key) && s.commit_auth.dom().contains(read.writer)
            && c[read.writer].data_keys.contains(read.key) && s.commit_auth[read.writer] <= read.ts,
        Action::Collapse { txn: t, key: k } => s.rollback.contains((t, k)),
        // the read fence is for data locks: the code lets a read through a neutral lock whatever its minimum;
        // and a fallen-back transaction's record needs no fence (the code drops its memory locks at the fallback
        // and the batch still carries the computed minima; no async decision can follow)
        Action::PrewriteAsync { txn: t, key: k, min } => prewrite_ok(c, s, t, k)
            && min > t && (c[t].data_keys.contains(k) ==>
                (forall|r: Read| #[trigger] s.reads.contains(r) && r.key == k ==> min > r.ts) || fallen_back(c, s, t)),
        Action::DecideAsync { txn: t, ts } => pending(s, t) && !s.cancelled.contains(t)
            && all_locked(c, s, t) && all_mins(c, s, t) && max_min(c, s, t, ts)
            && ts >= s.lower[t],
        Action::FenceSecondary { txn: t, key: k } => s.lower.dom().contains(t)
            && t > s.safe_point // [GC] P-GC1
            && c[t].keys.contains(k) && k != c[t].primary
            && (!owns(s, t, k) || s.pess.dom().contains(k)) // [T4] or over the transaction's pessimistic lock, which goes
            && !s.installed.contains((t, k)),
        // [GC] the safe point advances past no standing lock (P-GC3)
        Action::AdvanceSafePoint { sp } => sp >= s.safe_point
            && (forall|k: int| #[trigger] s.locks.dom().contains(k) ==> s.locks[k] > sp),
        // [GC] a data version at or below the safe point with a newer installed data version at or below it
        Action::GcVersion { txn: t, key: k } => s.installed.contains((t, k)) && c[t].data_keys.contains(k)
            && s.commits[t] <= s.safe_point
            && (exists|u: int| #[trigger] s.installed.contains((u, k)) && c[u].data_keys.contains(k)
                && s.commits[t] < s.commits[u] && s.commits[u] <= s.safe_point),
        // [GC] a `Delete` at or below the safe point, the oldest installed data version ([DS-M4] not "the only one at
        // or below the safe point": what a store finds under an older reading of the safe point stays true)
        Action::GcDelete { txn: t, key: k } => s.installed.contains((t, k)) && c[t].deletes.contains(k)
            && s.commits[t] <= s.safe_point
            && (forall|u: int| #[trigger] s.installed.contains((u, k)) && c[u].data_keys.contains(k) && u != t ==> s.commits[u] > s.commits[t]),
        Action::GcNeutral { txn: t, key: k } => s.installed.contains((t, k)) && !c[t].data_keys.contains(k)
            && s.commits[t] <= s.safe_point,
        Action::GcFence { txn: t, key: k } => s.fence.contains((t, k)) && t <= s.safe_point,
        Action::AcquirePessimistic { txn: t, key: k, fut: f } => acquire_ok(c, s, t, k, f),
        Action::PrewritePessimistic { txn: t, key: k } => owns(s, t, k) && s.pess.dom().contains(k) && c[t].keys.contains(k),
        // the async minimum above the conflict point (`max(max_ts, start, for_update_ts) + 1`) and the reads served
        Action::PrewritePessimisticAsync { txn: t, key: k, min } => owns(s, t, k) && s.pess.dom().contains(k)
            && c[t].keys.contains(k) && min > s.pess[k] && min > t
            && (c[t].data_keys.contains(k) ==>
                (forall|r: Read| #[trigger] s.reads.contains(r) && r.key == k ==> min > r.ts) || fallen_back(c, s, t)),
        Action::PessimisticRollback { txn: t, key: k } => owns(s, t, k) && s.pess.dom().contains(k),
        Action::Stutter => true,
    }
}

pub open spec fn raise(a: int, b: int) -> int { if a >= b { a } else { b } }

/// Rollback of a missing/mismatching lock must preserve the other owner's lock.
pub open spec fn unlock(s: State, t: int, k: int) -> Map<int, int> {
    if owns(s, t, k) { s.locks.remove(k) } else { s.locks }
}

/// [T3a] The minimum goes with the lock.
pub open spec fn unmin(s: State, t: int, k: int) -> Map<int, int> {
    if owns(s, t, k) { s.mins.remove(k) } else { s.mins }
}

/// [T4] A pessimistic lock goes with the lock.
pub open spec fn unpess(s: State, t: int, k: int) -> Map<int, int> {
    if owns(s, t, k) { s.pess.remove(k) } else { s.pess }
}

pub open spec fn apply(c: Config, s: State, a: Action) -> State {
    match a {
        Action::Begin { txn: t } => State { clock: t,
            lower: s.lower.insert(t, c[t].initial_floor), snapshots: s.snapshots.insert(t), ..s },
        Action::Snapshot { ts } => State { clock: ts, snapshots: s.snapshots.insert(ts), ..s },
        // [T4] an optimistic write's conflict point is the start
        Action::Prewrite { txn: t, key: k } => State { locks: s.locks.insert(k, t), cp: s.cp.remove((t, k)), ..s },
        Action::IssueCommit { txn: t, ts } => State { clock: ts, tickets: s.tickets.insert(t, ts), ..s },
        Action::CommitPrimary { txn: t } => State {
            commits: s.commits.insert(t, s.tickets[t]),
            locks: s.locks.remove(c[t].primary), mins: s.mins.remove(c[t].primary),
            installed: s.installed.insert((t, c[t].primary)), ..s },
        Action::AbortPrimary { txn: t } => State {
            aborted: s.aborted.insert(t), locks: unlock(s, t, c[t].primary), mins: unmin(s, t, c[t].primary),
            pess: unpess(s, t, c[t].primary), // [T4]
            rollback: s.rollback.insert((t, c[t].primary)), ..s },
        Action::Cancel { txn: t } => State { cancelled: s.cancelled.insert(t), ..s },
        Action::ResolveCommit { txn: t, key: k } => State {
            locks: s.locks.remove(k), mins: s.mins.remove(k), installed: s.installed.insert((t, k)), ..s },
        Action::ResolveAbort { txn: t, key: k } => State {
            locks: unlock(s, t, k), mins: unmin(s, t, k), pess: unpess(s, t, k), rollback: s.rollback.insert((t, k)), ..s },
        Action::PushMin { txn: t, lower } => State { lower: s.lower.insert(t, lower), ..s },
        Action::ObserveStatus { txn: t } => {
            if s.commits.dom().contains(t) {
                State { commit_auth: s.commit_auth.insert(t, s.commits[t]), ..s }
            } else if s.aborted.contains(t) {
                State { abort_auth: s.abort_auth.insert(t), ..s }
            } else { s }
        },
        Action::AuthorizeBypass { txn: t, snapshot: r } =>
            State { bypass: s.bypass.insert((t, r)), ..s },
        Action::ReadKey { read } => State { reads: s.reads.insert(read), ..s },
        Action::ReadThrough { read } => State { reads: s.reads.insert(read), ..s },
        Action::Collapse { txn: t, key: k } => State { rollback: s.rollback.remove((t, k)), ..s },
        Action::PrewriteAsync { txn: t, key: k, min } => State {
            locks: s.locks.insert(k, t), mins: s.mins.insert(k, min), cp: s.cp.remove((t, k)), // [T4]
            lower: if k == c[t].primary { s.lower.insert(t, raise(s.lower[t], min)) } else { s.lower }, ..s },
        Action::DecideAsync { txn: t, ts } => State {
            commits: s.commits.insert(t, ts), tickets: s.tickets.insert(t, ts),
            // [T3b-4 step 2b] the decision is the status: the decider (the client, or a resolver computing the same
            // maximum) commits every key, the primary's included, under it (`ResolveCommit`)
            commit_auth: s.commit_auth.insert(t, ts),
            async_decided: s.async_decided.insert(t), ..s },
        Action::FenceSecondary { txn: t, key: k } => State { fence: s.fence.insert((t, k)),
            locks: unlock(s, t, k), pess: unpess(s, t, k), ..s }, // [T4] over a pessimistic lock, which goes
        // [GC]
        Action::AdvanceSafePoint { sp } => State { safe_point: sp, ..s },
        Action::GcVersion { txn: t, key: k } => State { installed: s.installed.remove((t, k)), ..s },
        Action::GcDelete { txn: t, key: k } => State { installed: s.installed.remove((t, k)), ..s },
        Action::GcNeutral { txn: t, key: k } => State { installed: s.installed.remove((t, k)), ..s },
        Action::GcFence { txn: t, key: k } => State { fence: s.fence.remove((t, k)), ..s },
        Action::AcquirePessimistic { txn: t, key: k, fut: f } => State {
            locks: s.locks.insert(k, t), pess: s.pess.insert(k, acquired_fut(s, t, k, f)),
            cp: s.cp.insert((t, k), acquired_fut(s, t, k, f)), ..s },
        Action::PrewritePessimistic { txn: t, key: k } => State { pess: s.pess.remove(k), ..s },
        Action::PrewritePessimisticAsync { txn: t, key: k, min } => State {
            pess: s.pess.remove(k), mins: s.mins.insert(k, min),
            lower: if k == c[t].primary { s.lower.insert(t, raise(s.lower[t], min)) } else { s.lower }, ..s },
        Action::PessimisticRollback { txn: t, key: k } => State { locks: s.locks.remove(k), pess: s.pess.remove(k), ..s },
        Action::Stutter => s,
    }
}

pub open spec fn step(c: Config, s: State, n: State, a: Action) -> bool {
    enabled(c, s, a) && n == apply(c, s, a)
}

pub open spec fn wf(c: Config, s: State) -> bool {
    &&& s.clock >= 0
    // [GC] the safe point is a timestamp; every standing lock is above it (`AdvanceSafePoint`'s guard, the
    // prewrites' guard): what makes the record collections invisible to the live transactions
    &&& s.safe_point >= 0
    &&& forall|k: int| #[trigger] s.locks.dom().contains(k) ==> s.locks[k] > s.safe_point
    &&& s.lower.dom().subset_of(c.dom())
    &&& forall|t: int| #[trigger] s.lower.dom().contains(t) ==>
        0 < t <= s.clock && s.lower[t] >= c[t].initial_floor && s.lower[t] > t
    &&& forall|r: int| #[trigger] s.snapshots.contains(r) ==> 0 < r <= s.clock
    &&& forall|t: int| #[trigger] s.tickets.dom().contains(t) ==>
        s.lower.dom().contains(t) && t < s.tickets[t]
    // [T3a] TSO tickets are clock values, distinct and never a begun transaction's; async decisions are not
    &&& forall|t: int| #[trigger] s.tickets.dom().contains(t) && !s.async_decided.contains(t) ==>
        s.tickets[t] <= s.clock
    &&& forall|t: int, u: int| #![auto] s.tickets.dom().contains(t) && !s.async_decided.contains(t)
        && s.lower.dom().contains(u) ==> s.tickets[t] != u
    &&& forall|t: int, u: int| #![auto] s.tickets.dom().contains(t) && !s.async_decided.contains(t)
        && s.tickets.dom().contains(u) && !s.async_decided.contains(u) && t != u ==> s.tickets[t] != s.tickets[u]
    &&& forall|t: int| #[trigger] s.commits.dom().contains(t) ==>
        s.tickets.dom().contains(t) && s.commits[t] == s.tickets[t]
            && s.commits[t] >= s.lower[t] && !s.aborted.contains(t)
            // [GC] or the primary's record was collected
            && (s.installed.contains((t, c[t].primary)) || s.async_decided.contains(t) || s.commits[t] <= s.safe_point)
    // [T3a] an async decision is of a committed transaction; while its locks all stand (as at the decision), their
    // minima are all there and the commit is their maximum
    &&& forall|t: int| #[trigger] s.async_decided.contains(t) ==>
        s.commits.dom().contains(t) && (all_locked(c, s, t) ==> all_mins(c, s, t) && max_min(c, s, t, s.commits[t]))
    // [T3b-4 step 2] a decided transaction's primary, while it holds it, carries its minimum (set with the lock, gone
    // with it): what the implementation reads to keep the abort side off a decided transaction
    &&& forall|t: int| #[trigger] s.async_decided.contains(t) && owns(s, t, c[t].primary) ==> s.mins.dom().contains(c[t].primary)
    // [T3b-4 step 2b] a decided transaction's status is its own authority (set by the decision, never removed)
    &&& forall|t: int| #[trigger] s.async_decided.contains(t) ==> s.commit_auth.dom().contains(t)
    // [T3a] a TSO ticket is of a transaction that fell back: some key has no minimum (while unaborted)
    &&& forall|t: int| #[trigger] s.tickets.dom().contains(t) && !s.async_decided.contains(t)
        && !s.aborted.contains(t) ==> !all_mins(c, s, t)
    // [T3a] a minimum is an async lock's, above its transaction's start
    &&& forall|k: int| #[trigger] s.mins.dom().contains(k) ==> s.locks.dom().contains(k) && s.mins[k] > s.locks[k]
    // [T3a] a fenced key is a begun transaction's secondary, never owned or installed by it; it never commits
    &&& forall|p: (int, int)| #[trigger] s.fence.contains(p) ==>
        s.lower.dom().contains(p.0) && c[p.0].keys.contains(p.1) && p.1 != c[p.0].primary
            && !owns(s, p.0, p.1) && !s.installed.contains(p) && !s.commits.dom().contains(p.0)
    // [T1c] an aborted transaction began; its primary's rollback record may have been collapsed since
    &&& forall|t: int| #[trigger] s.aborted.contains(t) ==> s.lower.dom().contains(t)
    &&& forall|t: int| #[trigger] s.cancelled.contains(t) ==> s.lower.dom().contains(t)
        && !s.tickets.dom().contains(t) && !s.commits.dom().contains(t)
    &&& forall|p: (int, int)| #[trigger] s.installed.contains(p) ==>
        s.commits.dom().contains(p.0) && c[p.0].keys.contains(p.1)
    // [GC] a rollback justified by a fence keeps its justification until the fence is collected (the transaction
    // is then at or below the safe point)
    &&& forall|p: (int, int)| #[trigger] s.rollback.contains(p) ==>
        (s.aborted.contains(p.0) || s.cancelled.contains(p.0) || fenced(c, s, p.0)
            || (p.0 <= s.safe_point && !s.commits.dom().contains(p.0))) && c[p.0].keys.contains(p.1)
            && (p.1 == c[p.0].primary ==> s.aborted.contains(p.0))
            && s.lower.dom().contains(p.0) // [GC] a rollback's transaction began (stated: its fence may be collected)
    &&& forall|k: int| #[trigger] s.locks.dom().contains(k) ==>
        s.lower.dom().contains(s.locks[k])
            // [T4] a prewrite lock is on one of the transaction's keys, a pessimistic lock on a lockable key
            && (s.pess.dom().contains(k) || c[s.locks[k]].keys.contains(k)) && c[s.locks[k]].lockable.contains(k)
            && !s.installed.contains((s.locks[k], k))
            && (!s.rollback.contains((s.locks[k], k))
                || ((s.aborted.contains(s.locks[k]) || s.cancelled.contains(s.locks[k]) || fenced(c, s, s.locks[k]))
                    && k != c[s.locks[k]].primary))
}

/// [T4] The pessimistic locks and the conflict points: a pessimistic lock is a lock without a minimum, its
/// `for_update_ts` its owner's conflict point on the key, at or above the start, and not on a key of a ticketed
/// unaborted transaction (every key of one is prewritten); a conflict point is a begun transaction's on a lockable key;
/// an async minimum, and an unaborted transaction's ticket (a commit's, `wf`), are above the conflict points on its
/// keys.
pub open spec fn pess_wf(c: Config, s: State) -> bool {
    &&& forall|k: int| #[trigger] s.pess.dom().contains(k) ==> s.locks.dom().contains(k) && !s.mins.dom().contains(k)
        && s.cp.dom().contains((s.locks[k], k)) && s.cp[(s.locks[k], k)] == s.pess[k] && s.pess[k] >= s.locks[k]
        && (s.tickets.dom().contains(s.locks[k]) && !s.aborted.contains(s.locks[k]) ==> !c[s.locks[k]].keys.contains(k))
    &&& forall|p: (int, int)| #[trigger] s.cp.dom().contains(p) ==> s.lower.dom().contains(p.0) && s.cp[p] >= p.0
        && c[p.0].lockable.contains(p.1)
    &&& forall|k: int| #[trigger] s.mins.dom().contains(k) && s.cp.dom().contains((s.locks[k], k))
        ==> s.mins[k] > s.cp[(s.locks[k], k)]
    &&& forall|t: int, k: int| #![trigger s.cp.dom().contains((t, k)), s.tickets.dom().contains(t)]
        s.tickets.dom().contains(t) && !s.aborted.contains(t) && c[t].keys.contains(k) && s.cp.dom().contains((t, k))
            ==> s.tickets[t] > s.cp[(t, k)]
}

/// These are invariants to prove, never action guards.
pub open spec fn commit_ready(c: Config, s: State) -> bool {
    &&& forall|t: int| #![auto] s.tickets.dom().contains(t) && pending(s, t) ==> all_locked(c, s, t)
    &&& forall|t: int, k: int| #![auto] s.commits.dom().contains(t) && c[t].keys.contains(k) ==>
        s.installed.contains((t, k)) || owns(s, t, k) || s.commits[t] <= s.safe_point // [GC] or collected
}

/// [GC] A committed data version that is neither installed nor still owned was collected: it is at or below the
/// safe point, and it is shadowed — by an installed data version newer than it and at or below the safe point
/// (`GcVersion`), or by a collected `Delete` at or above it with no installed data version at or below that
/// `Delete` (`GcDelete`: the key reads as deleted). What makes a read's local answer the logical one.
pub open spec fn gc_sound(c: Config, s: State) -> bool {
    forall|t: int, k: int| #![trigger s.commits.dom().contains(t), c[t].data_keys.contains(k)]
        s.commits.dom().contains(t) && c[t].data_keys.contains(k) && !s.installed.contains((t, k)) && !owns(s, t, k) ==>
        s.commits[t] <= s.safe_point
        && ((exists|u: int| #[trigger] s.installed.contains((u, k)) && c[u].data_keys.contains(k)
                && s.commits[t] < s.commits[u] && s.commits[u] <= s.safe_point)
            || (exists|d: int| #[trigger] s.commits.dom().contains(d) && c[d].deletes.contains(k)
                && s.commits[t] <= s.commits[d] && s.commits[d] <= s.safe_point && !s.installed.contains((d, k))
                && (forall|u: int| #[trigger] s.installed.contains((u, k)) && c[u].data_keys.contains(k) ==> s.commits[u] > s.commits[d])))
}

/// [T3a] `<=`: a commit decided from minima may sit at the next writer's start timestamp. [T4] At or below the
/// locker's conflict point (its start for an optimistic lock).
pub open spec fn lock_order(s: State) -> bool {
    forall|k: int, u: int| s.locks.dom().contains(k) && s.installed.contains((u, k)) ==>
        s.commits[u] <= cpt(s, s.locks[k], k)
}

/// [T4] Two committed writers of a key: one commits at or below the other's conflict point on it (its start for an
/// optimistic write: snapshot isolation's rule).
pub open spec fn write_conflict_free(c: Config, s: State) -> bool {
    forall|t: int, u: int, k: int| #![auto] s.commits.dom().contains(t) && s.commits.dom().contains(u)
        && t != u && c[t].keys.contains(k) && c[u].keys.contains(k) ==>
        s.commits[t] <= cpt(s, u, k) || s.commits[u] <= cpt(s, t, k)
}

pub open spec fn snapshot_safe(c: Config, s: State) -> bool {
    forall|r: Read| #[trigger] s.reads.contains(r) ==> s.snapshots.contains(r.ts) && latest(c, s, r)
}

/// A delayed request that could backdate a completed read is fenced by a min-ts
/// push or an abort. Future requests get a timestamp greater than the snapshot.
pub open spec fn read_fences(c: Config, s: State) -> bool {
    forall|r: Read, t: int| s.reads.contains(r) && s.tickets.dom().contains(t)
        && pending(s, t) && c[t].data_keys.contains(r.key) && s.tickets[t] <= r.ts ==>
        s.lower[t] > r.ts
}

pub open spec fn authority_sound(s: State) -> bool {
    &&& forall|t: int| #[trigger] s.commit_auth.dom().contains(t) ==>
        s.commits.dom().contains(t) && s.commit_auth[t] == s.commits[t]
    &&& s.abort_auth.subset_of(s.aborted)
    &&& forall|p: (int, int)| #[trigger] s.bypass.contains(p) ==>
        s.lower.dom().contains(p.0) && (s.aborted.contains(p.0) || s.lower[p.0] > p.1
            || (s.commits.dom().contains(p.0) && s.commits[p.0] > p.1))
}

/// [T3a] A minimum at or below a completed read's timestamp, on a data key of a transaction that may
/// still commit, is fenced by the floor (the read found the lock and was allowed through the floor).
pub open spec fn async_fences(c: Config, s: State) -> bool {
    forall|r: Read, t: int| #![trigger s.reads.contains(r), owns(s, t, r.key)]
        s.reads.contains(r) && pending(s, t) && !s.cancelled.contains(t) && !fenced(c, s, t) && !fallen_back(c, s, t)
        && c[t].data_keys.contains(r.key) && owns(s, t, r.key) && s.mins.dom().contains(r.key)
        && s.mins[r.key] <= r.ts ==> s.lower[t] > r.ts
}

/// [T3a] A ticket of an unaborted transaction is at or above each of its async locks' minima.
pub open spec fn min_sound(s: State) -> bool {
    forall|k: int| #[trigger] s.mins.dom().contains(k) && s.tickets.dom().contains(s.locks[k])
        && !s.aborted.contains(s.locks[k]) ==> s.tickets[s.locks[k]] >= s.mins[k]
}

pub open spec fn inv(c: Config, s: State) -> bool {
    wf(c, s) && pess_wf(c, s) && commit_ready(c, s) && lock_order(s)
        && write_conflict_free(c, s) && snapshot_safe(c, s) && read_fences(c, s)
        && authority_sound(s)
        && async_fences(c, s) && min_sound(s)
        && gc_sound(c, s) // [GC]
}

pub open spec fn behavior(c: Config, states: Seq<State>, actions: Seq<Action>) -> bool {
    &&& states.len() == actions.len() + 1
    &&& states[0] == initial()
    &&& forall|i: int| 0 <= i < actions.len() ==> step(c, states[i], states[i + 1], actions[i])
}

} // verus!

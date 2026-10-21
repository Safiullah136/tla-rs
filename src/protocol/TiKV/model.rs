//! Independent classic optimistic 2PC model, not a port or a code certificate.
//! Protocol source and abstraction boundaries: docs/ghost-log/tikv-2pc/model-plan.md.
//! Timestamps identify transactions; values are represented by their writer.
//! Primary decisions are logical commits; physical secondary installation is lazy.
use vstd::prelude::*;

verus! {

pub struct Intent {
    pub primary: int,
    pub keys: Set<int>,
    /// Participants carrying Put/Delete/Insert, excluding neutral Lock mutations.
    pub data_keys: Set<int>,
    /// Immutable client aggregate of the participants' initial commit minima.
    pub initial_floor: int,
}

pub type Config = Map<int, Intent>;

pub open spec fn config_ok(c: Config) -> bool {
    forall|t: int| #![auto] c.dom().contains(t) ==> t > 0 && c[t].keys.contains(c[t].primary)
        && c[t].data_keys.subset_of(c[t].keys) && c[t].initial_floor > t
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
    /// Retries with no new effect, loss, and errors without durable effects.
    Stutter,
}

pub open spec fn initial() -> State {
    State {
        clock: 0, lower: Map::empty(), snapshots: Set::empty(), locks: Map::empty(),
        tickets: Map::empty(), commits: Map::empty(), aborted: Set::empty(), cancelled: Set::empty(),
        installed: Set::empty(), rollback: Set::empty(), reads: Set::empty(),
        commit_auth: Map::empty(), abort_auth: Set::empty(), bypass: Set::empty(),
    }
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

/// A logical version exists as soon as its primary commits.
pub open spec fn visible(c: Config, s: State, r: int, k: int, t: int) -> bool {
    s.commits.dom().contains(t) && c[t].data_keys.contains(k) && s.commits[t] <= r
}

pub open spec fn latest(c: Config, s: State, r: Read) -> bool {
    &&& (r.writer == 0 || visible(c, s, r.ts, r.key, r.writer))
    &&& forall|t: int| #[trigger] visible(c, s, r.ts, r.key, t) ==>
        r.writer != 0 && s.commits[t] <= s.commits[r.writer]
}

/// The executable reader searches installed CF_WRITE versions, not a global oracle.
pub open spec fn local_latest(c: Config, s: State, r: Read) -> bool {
    &&& (r.writer == 0 || (s.installed.contains((r.writer, r.key))
        && c[r.writer].data_keys.contains(r.key)
        && s.commits.dom().contains(r.writer) && s.commits[r.writer] <= r.ts))
    &&& forall|t: int| #![auto] s.installed.contains((t, r.key))
        && c[t].data_keys.contains(r.key) && s.commits[t] <= r.ts ==>
        r.writer != 0 && s.commits[t] <= s.commits[r.writer]
}

/// Neutral locks do not hide data. A local min-ts check or authentic primary
/// evidence can justify the logical bound bypass; coupling proves its provenance.
pub open spec fn readable(c: Config, s: State, r: Read) -> bool {
    !s.locks.dom().contains(r.key) || s.locks[r.key] > r.ts
        || !c[s.locks[r.key]].data_keys.contains(r.key) || s.lower[s.locks[r.key]] > r.ts
        || s.abort_auth.contains(s.locks[r.key]) || s.bypass.contains((s.locks[r.key], r.ts))
}

pub open spec fn enabled(c: Config, s: State, a: Action) -> bool {
    match a {
        Action::Begin { txn: t } => c.dom().contains(t) && t > s.clock,
        Action::Snapshot { ts } => ts > s.clock,
        Action::Prewrite { txn: t, key: k } => {
            &&& s.lower.dom().contains(t)
            &&& c[t].keys.contains(k)
            &&& !s.locks.dom().contains(k)
            &&& !s.installed.contains((t, k))
            &&& (!s.rollback.contains((t, k))
                || ((s.aborted.contains(t) || s.cancelled.contains(t)) && k != c[t].primary))
            &&& forall|u: int| #![auto] s.installed.contains((u, k)) ==> s.commits[u] < t
        },
        Action::IssueCommit { txn: t, ts } => {
            &&& pending(s, t)
            &&& !s.cancelled.contains(t)
            // Only a permanently min-fenced attempt may be replaced. A still
            // valid or uncertain request must retain its original ticket.
            &&& (!s.tickets.dom().contains(t) || s.tickets[t] < s.lower[t])
            &&& all_locked(c, s, t)
            &&& ts > s.clock
            &&& ts >= s.lower[t]
        },
        Action::CommitPrimary { txn: t } => pending(s, t)
            && owns(s, t, c[t].primary) && s.tickets.dom().contains(t)
            && s.tickets[t] >= s.lower[t],
        Action::AbortPrimary { txn: t } => s.lower.dom().contains(t)
            && !s.commits.dom().contains(t),
        Action::Cancel { txn: t } => pending(s, t) && !s.tickets.dom().contains(t),
        Action::ResolveCommit { txn: t, key: k } => s.commit_auth.dom().contains(t)
            && c[t].keys.contains(k) && owns(s, t, k),
        Action::ResolveAbort { txn: t, key: k } =>
            (s.abort_auth.contains(t) || s.cancelled.contains(t))
                && c[t].keys.contains(k) && (k != c[t].primary || s.aborted.contains(t)),
        Action::PushMin { txn: t, lower } => pending(s, t)
            && owns(s, t, c[t].primary) && lower >= s.lower[t],
        Action::ObserveStatus { txn: t } => s.lower.dom().contains(t),
        Action::AuthorizeBypass { txn: t, snapshot: r } =>
            s.snapshots.contains(r) && s.lower.dom().contains(t) && (
                s.abort_auth.contains(t)
                || (s.commit_auth.dom().contains(t) && s.commit_auth[t] > r)
                // A sent pushed-floor reply remains usable after the primary
                // decides. The lower bound never decreases or disappears.
                || s.lower[t] > r),
        Action::ReadKey { read } => s.snapshots.contains(read.ts)
            && readable(c, s, read) && local_latest(c, s, read),
        Action::ReadThrough { read } => s.snapshots.contains(read.ts)
            && owns(s, read.writer, read.key) && s.commit_auth.dom().contains(read.writer)
            && c[read.writer].data_keys.contains(read.key) && s.commit_auth[read.writer] <= read.ts,
        Action::Collapse { txn: t, key: k } => s.rollback.contains((t, k)),
        Action::Stutter => true,
    }
}

/// Rollback of a missing/mismatching lock must preserve the other owner's lock.
pub open spec fn unlock(s: State, t: int, k: int) -> Map<int, int> {
    if owns(s, t, k) { s.locks.remove(k) } else { s.locks }
}

pub open spec fn apply(c: Config, s: State, a: Action) -> State {
    match a {
        Action::Begin { txn: t } => State { clock: t,
            lower: s.lower.insert(t, c[t].initial_floor), snapshots: s.snapshots.insert(t), ..s },
        Action::Snapshot { ts } => State { clock: ts, snapshots: s.snapshots.insert(ts), ..s },
        Action::Prewrite { txn: t, key: k } => State { locks: s.locks.insert(k, t), ..s },
        Action::IssueCommit { txn: t, ts } => State { clock: ts, tickets: s.tickets.insert(t, ts), ..s },
        Action::CommitPrimary { txn: t } => State {
            commits: s.commits.insert(t, s.tickets[t]),
            locks: s.locks.remove(c[t].primary),
            installed: s.installed.insert((t, c[t].primary)), ..s },
        Action::AbortPrimary { txn: t } => State {
            aborted: s.aborted.insert(t), locks: unlock(s, t, c[t].primary),
            rollback: s.rollback.insert((t, c[t].primary)), ..s },
        Action::Cancel { txn: t } => State { cancelled: s.cancelled.insert(t), ..s },
        Action::ResolveCommit { txn: t, key: k } => State {
            locks: s.locks.remove(k), installed: s.installed.insert((t, k)), ..s },
        Action::ResolveAbort { txn: t, key: k } => State {
            locks: unlock(s, t, k), rollback: s.rollback.insert((t, k)), ..s },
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
        Action::Stutter => s,
    }
}

pub open spec fn step(c: Config, s: State, n: State, a: Action) -> bool {
    enabled(c, s, a) && n == apply(c, s, a)
}

pub open spec fn wf(c: Config, s: State) -> bool {
    &&& s.clock >= 0
    &&& s.lower.dom().subset_of(c.dom())
    &&& forall|t: int| #[trigger] s.lower.dom().contains(t) ==>
        0 < t <= s.clock && s.lower[t] >= c[t].initial_floor && s.lower[t] > t
    &&& forall|r: int| #[trigger] s.snapshots.contains(r) ==> 0 < r <= s.clock
    &&& forall|t: int| #[trigger] s.tickets.dom().contains(t) ==>
        s.lower.dom().contains(t) && t < s.tickets[t] <= s.clock
    &&& forall|t: int, u: int| #![auto] s.tickets.dom().contains(t) && s.lower.dom().contains(u) ==>
        s.tickets[t] != u
    &&& forall|t: int, u: int| #![auto] s.tickets.dom().contains(t) && s.tickets.dom().contains(u)
        && t != u ==> s.tickets[t] != s.tickets[u]
    &&& forall|t: int| #[trigger] s.commits.dom().contains(t) ==>
        s.tickets.dom().contains(t) && s.commits[t] == s.tickets[t]
            && s.commits[t] >= s.lower[t] && !s.aborted.contains(t)
            && s.installed.contains((t, c[t].primary))
    // [T1c] an aborted transaction began; its primary's rollback record may have been collapsed since
    &&& forall|t: int| #[trigger] s.aborted.contains(t) ==> s.lower.dom().contains(t)
    &&& forall|t: int| #[trigger] s.cancelled.contains(t) ==> s.lower.dom().contains(t)
        && !s.tickets.dom().contains(t) && !s.commits.dom().contains(t)
    &&& forall|p: (int, int)| #[trigger] s.installed.contains(p) ==>
        s.commits.dom().contains(p.0) && c[p.0].keys.contains(p.1)
    &&& forall|p: (int, int)| #[trigger] s.rollback.contains(p) ==>
        (s.aborted.contains(p.0) || s.cancelled.contains(p.0)) && c[p.0].keys.contains(p.1)
            && (p.1 == c[p.0].primary ==> s.aborted.contains(p.0))
    &&& forall|k: int| #[trigger] s.locks.dom().contains(k) ==>
        s.lower.dom().contains(s.locks[k]) && c[s.locks[k]].keys.contains(k)
            && !s.installed.contains((s.locks[k], k))
            && (!s.rollback.contains((s.locks[k], k))
                || ((s.aborted.contains(s.locks[k]) || s.cancelled.contains(s.locks[k]))
                    && k != c[s.locks[k]].primary))
}

/// These are invariants to prove, never action guards.
pub open spec fn commit_ready(c: Config, s: State) -> bool {
    &&& forall|t: int| #![auto] s.tickets.dom().contains(t) && pending(s, t) ==> all_locked(c, s, t)
    &&& forall|t: int, k: int| #![auto] s.commits.dom().contains(t) && c[t].keys.contains(k) ==>
        s.installed.contains((t, k)) || owns(s, t, k)
}

pub open spec fn lock_order(s: State) -> bool {
    forall|k: int, u: int| s.locks.dom().contains(k) && s.installed.contains((u, k)) ==>
        s.commits[u] < s.locks[k]
}

pub open spec fn write_conflict_free(c: Config, s: State) -> bool {
    forall|t: int, u: int, k: int| #![auto] s.commits.dom().contains(t) && s.commits.dom().contains(u)
        && t != u && c[t].keys.contains(k) && c[u].keys.contains(k) ==>
        s.commits[t] < u || s.commits[u] < t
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

pub open spec fn inv(c: Config, s: State) -> bool {
    wf(c, s) && commit_ready(c, s) && lock_order(s)
        && write_conflict_free(c, s) && snapshot_safe(c, s) && read_fences(c, s)
        && authority_sound(s)
}

pub open spec fn behavior(c: Config, states: Seq<State>, actions: Seq<Action>) -> bool {
    &&& states.len() == actions.len() + 1
    &&& states[0] == initial()
    &&& forall|i: int| 0 <= i < actions.len() ==> step(c, states[i], states[i + 1], actions[i])
}

} // verus!

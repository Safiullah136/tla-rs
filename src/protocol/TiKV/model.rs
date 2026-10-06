//! Independent classic optimistic 2PC model, not a port or a code certificate.
//! Protocol source and abstraction boundaries: docs/ghost-log/tikv-2pc/model-plan.md.
//! Timestamps identify transactions; values are represented by their writer.
//! Primary decisions are logical commits; physical secondary installation is lazy.
use vstd::prelude::*;

verus! {

pub struct Intent {
    pub primary: int,
    pub keys: Set<int>,
}

pub type Config = Map<int, Intent>;

pub open spec fn config_ok(c: Config) -> bool {
    forall|t: int| c.dom().contains(t) ==> t > 0 && c[t].keys.contains(c[t].primary)
}

pub struct Read {
    pub ts: int,
    pub key: int,
    /// Zero means no version; positive values identify the committed writer.
    pub writer: int,
}

pub struct State {
    pub clock: int,
    /// Issued transactions and their primary's monotone commit lower bound.
    pub lower: Map<int, int>,
    pub snapshots: Set<int>,
    pub locks: Map<int, int>,
    /// Issued commit requests. Allocation is separate from primary application.
    pub tickets: Map<int, int>,
    pub commits: Map<int, int>,
    pub aborted: Set<int>,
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
    ResolveCommit { txn: int, key: int },
    ResolveAbort { txn: int, key: int },
    PushMin { txn: int, lower: int },
    ObserveStatus { txn: int },
    AuthorizeBypass { txn: int, snapshot: int },
    ReadKey { read: Read },
    /// Retries with no new effect, loss, and errors without durable effects.
    Stutter,
}

pub open spec fn initial() -> State {
    State {
        clock: 0, lower: Map::empty(), snapshots: Set::empty(), locks: Map::empty(),
        tickets: Map::empty(), commits: Map::empty(), aborted: Set::empty(),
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
    forall|k: int| c[t].keys.contains(k) ==> owns(s, t, k)
}

/// A logical version exists as soon as its primary commits.
pub open spec fn visible(c: Config, s: State, r: int, k: int, t: int) -> bool {
    s.commits.dom().contains(t) && c[t].keys.contains(k) && s.commits[t] <= r
}

pub open spec fn latest(c: Config, s: State, r: Read) -> bool {
    &&& (r.writer == 0 || visible(c, s, r.ts, r.key, r.writer))
    &&& forall|t: int| #[trigger] visible(c, s, r.ts, r.key, t) ==>
        r.writer != 0 && s.commits[t] <= s.commits[r.writer]
}

/// The executable reader searches installed CF_WRITE versions, not a global oracle.
pub open spec fn local_latest(s: State, r: Read) -> bool {
    &&& (r.writer == 0 || (s.installed.contains((r.writer, r.key))
        && s.commits.dom().contains(r.writer) && s.commits[r.writer] <= r.ts))
    &&& forall|t: int| s.installed.contains((t, r.key)) && s.commits[t] <= r.ts ==>
        r.writer != 0 && s.commits[t] <= s.commits[r.writer]
}

/// Bypassing a lock needs an authentic primary status/min-ts certificate.
/// Its transport/provenance is a composition obligation, not trusted server logic.
pub open spec fn readable(s: State, r: Read) -> bool {
    !s.locks.dom().contains(r.key) || s.locks[r.key] > r.ts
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
            &&& !s.rollback.contains((t, k))
            &&& forall|u: int| s.installed.contains((u, k)) ==> s.commits[u] < t
        },
        Action::IssueCommit { txn: t, ts } => {
            &&& pending(s, t)
            &&& all_locked(c, s, t)
            &&& ts > s.clock
            &&& ts >= s.lower[t]
        },
        Action::CommitPrimary { txn: t } => pending(s, t)
            && owns(s, t, c[t].primary) && s.tickets.dom().contains(t)
            && s.tickets[t] >= s.lower[t],
        Action::AbortPrimary { txn: t } => s.lower.dom().contains(t)
            && !s.commits.dom().contains(t),
        Action::ResolveCommit { txn: t, key: k } => s.commit_auth.dom().contains(t)
            && c[t].keys.contains(k) && owns(s, t, k),
        Action::ResolveAbort { txn: t, key: k } => s.abort_auth.contains(t)
            && c[t].keys.contains(k),
        Action::PushMin { txn: t, lower } => pending(s, t)
            && owns(s, t, c[t].primary) && lower >= s.lower[t],
        Action::ObserveStatus { txn: t } => s.lower.dom().contains(t),
        Action::AuthorizeBypass { txn: t, snapshot: r } =>
            s.snapshots.contains(r) && s.lower.dom().contains(t) && (
                s.abort_auth.contains(t)
                || (s.commit_auth.dom().contains(t) && s.commit_auth[t] > r)
                || (pending(s, t) && owns(s, t, c[t].primary) && s.lower[t] > r)),
        Action::ReadKey { read } => s.snapshots.contains(read.ts)
            && readable(s, read) && local_latest(s, read),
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
            lower: s.lower.insert(t, t + 1), snapshots: s.snapshots.insert(t), ..s },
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
        Action::Stutter => s,
    }
}

pub open spec fn step(c: Config, s: State, n: State, a: Action) -> bool {
    enabled(c, s, a) && n == apply(c, s, a)
}

pub open spec fn wf(c: Config, s: State) -> bool {
    &&& s.clock >= 0
    &&& s.lower.dom().subset_of(c.dom())
    &&& forall|t: int| #[trigger] s.lower.dom().contains(t) ==> 0 < t <= s.clock && s.lower[t] > t
    &&& forall|r: int| #[trigger] s.snapshots.contains(r) ==> 0 < r <= s.clock
    &&& forall|t: int| #[trigger] s.tickets.dom().contains(t) ==>
        s.lower.dom().contains(t) && t < s.tickets[t] <= s.clock
    &&& forall|t: int| #[trigger] s.commits.dom().contains(t) ==>
        s.tickets.dom().contains(t) && s.commits[t] == s.tickets[t]
            && s.commits[t] >= s.lower[t] && !s.aborted.contains(t)
    &&& forall|t: int| #[trigger] s.aborted.contains(t) ==> s.lower.dom().contains(t)
        && s.rollback.contains((t, c[t].primary))
    &&& forall|p: (int, int)| #[trigger] s.installed.contains(p) ==>
        s.commits.dom().contains(p.0) && c[p.0].keys.contains(p.1)
    &&& forall|p: (int, int)| #[trigger] s.rollback.contains(p) ==>
        s.aborted.contains(p.0) && c[p.0].keys.contains(p.1)
    &&& forall|k: int| #[trigger] s.locks.dom().contains(k) ==>
        s.lower.dom().contains(s.locks[k]) && c[s.locks[k]].keys.contains(k)
            && !s.installed.contains((s.locks[k], k)) && !s.rollback.contains((s.locks[k], k))
}

/// These are invariants to prove, never action guards.
pub open spec fn commit_ready(c: Config, s: State) -> bool {
    &&& forall|t: int| s.tickets.dom().contains(t) && pending(s, t) ==> all_locked(c, s, t)
    &&& forall|t: int, k: int| s.commits.dom().contains(t) && c[t].keys.contains(k) ==>
        s.installed.contains((t, k)) || owns(s, t, k)
}

pub open spec fn lock_order(s: State) -> bool {
    forall|k: int, u: int| s.locks.dom().contains(k) && s.installed.contains((u, k)) ==>
        s.commits[u] < s.locks[k]
}

pub open spec fn write_conflict_free(c: Config, s: State) -> bool {
    forall|t: int, u: int, k: int| s.commits.dom().contains(t) && s.commits.dom().contains(u)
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
        && pending(s, t) && c[t].keys.contains(r.key) && s.tickets[t] <= r.ts ==>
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

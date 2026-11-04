//! [C-2] The client's lock resolver — client-go `txnkv/txnlock/lock_resolver.go` (`tidb-8.5`): `getTxnStatus` with
//! its cache of determined statuses, `getTxnStatusFromLock`, the `resolve` closure of `resolveLocks`,
//! `resolveAsyncCommitLock` / `checkAllSecondaries` / `addKeys`, `resolveLock` / `resolveRegionLocks`, and the GC
//! worker's `BatchResolveLocks` — translated into spec functions (the ledger of every departure is
//! docs/ghost-log/tikv/client-model.md §6). What is proved: every rollback-resolve the resolver issues for a
//! transaction `t` (`ResolveLock` with `commit_version = 0`, at `t`'s primary or anywhere) is issued with the store's
//! abort authority for `t` or a fence of `t` in hand — the arrival evidence the port asks of a resolver's command
//! (`compose_bridge.rs: resolver_abort_evidence_keys`, `resolve_evidence_at`), which no later effect takes away. That
//! is the client's half of what 6c-2 had to assume at the effect (`effect_disjoint`, withdrawn with this step). The
//! two facts taken from TiKV are its replies' meanings (`check_reply_sound`, `sec_reply_sound`): the port's
//! `CheckTxnStatus` and `CheckSecondaryLocks` certificates are their proofs on the server's side.
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------------------------------------------
// client-go's types
// ---------------------------------------------------------------------------------------------------------------

/// `kvrpcpb.Action`: what `CheckTxnStatus` did.
pub enum Act { NoAction, LockNotExistRollback, TtlExpireRollback, MinCommitTsPushed, LockNotExistDoNothing }

/// The primary lock a reply carries (`LockInfo`): whether it is an async-commit lock, its secondaries, its minimum.
pub struct PrimaryLockInfo { pub use_async_commit: bool, pub secondaries: Seq<int>, pub min_commit_ts: int }

/// `TxnStatus` (lock_resolver.go:114).
pub struct TxnStatus { pub ttl: int, pub commit_ts: int, pub action: Act, pub primary_lock: Option<PrimaryLockInfo> }

/// `IsCommitted`, `IsRolledBack`, `IsStatusDetermined` (lock_resolver.go:124–136).
pub open spec fn is_committed(s: TxnStatus) -> bool { s.commit_ts > 0 }
pub open spec fn rollback_action(a: Act) -> bool { a is NoAction || a is LockNotExistRollback || a is TtlExpireRollback }
pub open spec fn is_rolled_back(s: TxnStatus) -> bool { s.ttl == 0 && s.commit_ts == 0 && rollback_action(s.action) }
pub open spec fn is_determined(s: TxnStatus) -> bool { is_rolled_back(s) || is_committed(s) }

/// The lock the resolver met (`Lock`): its transaction, its key, its primary, pessimistic or not.
pub struct Lock { pub txn: int, pub key: int, pub primary: int, pub pessimistic: bool, pub ttl: int }

/// A `CheckTxnStatus` reply as `getTxnStatus` reads it: `LockTtl`, `CommitVersion`, `Action`, `LockInfo`.
pub struct CheckReply { pub lock_ttl: int, pub commit_version: int, pub action: Act, pub lock_info: Option<PrimaryLockInfo> }

/// `getTxnStatus`'s reading of a reply (lock_resolver.go:884–897): a live lock's TTL, else the commit version
/// (0 = rolled back) — the action and the primary lock as replied.
pub open spec fn status_of_reply(r: CheckReply) -> TxnStatus {
    TxnStatus {
        ttl: r.lock_ttl,
        commit_ts: if r.lock_ttl != 0 { 0 } else { r.commit_version },
        action: r.action,
        primary_lock: r.lock_info,
    }
}

/// A `CheckSecondaryLocks` reply over one region's keys, as `addKeys` reads it (lock_resolver.go:929–973): how many
/// locks of `t` were found of how many asked (fewer: a key without a lock — TiKV wrote the rollback there or found a
/// record), the commit timestamp if a commit record was found, whether every lock found is async-commit, the
/// largest `min_commit_ts` among them.
pub struct SecReply { pub locks_found: int, pub expected: int, pub commit_ts: int, pub all_async: bool, pub max_min_commit_ts: int }

/// The resolver: its cache of determined statuses (`lr.mu.resolved`; the LRU bound is dropped — a smaller cache
/// only forgets, which `cache_sound` tolerates).
pub struct Resolver { pub cache: Map<int, TxnStatus> }

/// A command the resolver issues: `ResolveLock` for `txn` over `keys` (empty = the region's locks of `txn`, found
/// by TiKV's scan) with `commit_ts` (0 = a rollback-resolve).
pub struct Issue { pub txn: int, pub keys: Seq<int>, pub commit_ts: int }

// ---------------------------------------------------------------------------------------------------------------
// what TiKV's replies mean: the evidence fields of the store's history (compose_bridge.rs: `abort_auth`,
// `commit_auth`, `fenced_at`), which only grow
// ---------------------------------------------------------------------------------------------------------------

pub struct Facts { pub abort_auth: Set<int>, pub commit_auth: Map<int, int>, pub fenced: Set<int> }

/// The evidence fields are monotone over the store's history (`log_frame` keeps the authorities, the fences grow).
pub open spec fn facts_grow(a: Facts, b: Facts) -> bool {
    &&& forall|t: int| #[trigger] a.abort_auth.contains(t) ==> b.abort_auth.contains(t)
    &&& forall|t: int| #[trigger] a.commit_auth.dom().contains(t) ==> b.commit_auth.dom().contains(t) && b.commit_auth[t] == a.commit_auth[t]
    &&& forall|t: int| #[trigger] a.fenced.contains(t) ==> b.fenced.contains(t)
}

/// [interface] A `CheckTxnStatus` reply's meaning at the store's history when it was sent (the port's
/// `CheckTxnStatus` certificate: a rolled-back answer is `AbortPrimary` then `ObserveStatus`, or `ObserveStatus` of
/// an aborted transaction — `abort_auth` gains `t`; a committed answer is `ObserveStatus` of a committed one —
/// `commit_auth`). `MinCommitTsPushed` and `LockNotExistDoNothing` come with a live lock or no decision.
pub open spec fn check_reply_sound(f: Facts, t: int, r: CheckReply) -> bool {
    &&& r.lock_ttl == 0 && r.commit_version == 0 && rollback_action(r.action) ==> f.abort_auth.contains(t)
    &&& r.lock_ttl == 0 && r.commit_version != 0 ==> f.commit_auth.dom().contains(t) && f.commit_auth[t] == r.commit_version
}

/// [interface] A `CheckSecondaryLocks` reply's meaning: a key of `t` without its lock and without a commit record is
/// one where TiKV wrote the rollback (`FenceSecondary`: a fence of `t`) or found one — a record a resolver or the
/// client wrote under the abort authority or a fence (`resolve_evidence_at`, `abort_evidence_keys`; `t` is
/// async-commit here, so never a cancelled transaction's); a commit record found is the commit authority.
pub open spec fn sec_reply_sound(f: Facts, t: int, r: SecReply) -> bool {
    &&& r.locks_found < r.expected && r.commit_ts == 0 ==> f.fenced.contains(t) || f.abort_auth.contains(t)
    &&& r.locks_found < r.expected && r.commit_ts != 0 ==> f.commit_auth.dom().contains(t) && f.commit_auth[t] == r.commit_ts
}

pub open spec fn sec_replies_sound(f: Facts, t: int, rs: Seq<SecReply>) -> bool {
    forall|i: int| 0 <= i < rs.len() ==> sec_reply_sound(f, t, #[trigger] rs[i])
}

/// The cache holds determined statuses (`saveResolved` panics on an undetermined one) whose rolled-back ones the
/// facts bear out. (A committed entry is the commit side's: the commit authority, or the client's own async decision
/// from `checkAllSecondaries` — `DecideAsync`, the environment's event — which is not this theorem's claim.)
pub open spec fn cache_sound(f: Facts, res: Resolver) -> bool {
    forall|t: int| #[trigger] res.cache.dom().contains(t) ==> {
        &&& is_determined(res.cache[t])
        &&& (is_rolled_back(res.cache[t]) ==> f.abort_auth.contains(t) || f.fenced.contains(t))
    }
}

// ---------------------------------------------------------------------------------------------------------------
// the procedures
// ---------------------------------------------------------------------------------------------------------------

/// `saveResolved` (lock_resolver.go:236): a determined status is cached (an existing entry is kept: the Go panics
/// if it differs).
pub open spec fn save_resolved(res: Resolver, t: int, s: TxnStatus) -> Resolver {
    if is_determined(s) && !res.cache.dom().contains(t) { Resolver { cache: res.cache.insert(t, s) } } else { res }
}

/// `getTxnStatus` (lock_resolver.go:802): the cache first; else the reply, cached when determined. The RPC's
/// arguments (`callerStartTS`, `currentTS`, `rollbackIfNotExist`, `forceSyncCommit`) shape TiKV's answer, not the
/// client's reading of it: they are in the reply.
pub open spec fn get_txn_status(res: Resolver, t: int, r: CheckReply) -> (TxnStatus, Resolver) {
    if res.cache.dom().contains(t) { (res.cache[t], res) }
    else { let s = status_of_reply(r); (s, save_resolved(res, t, s)) }
}

/// `getTxnStatusFromLock` (lock_resolver.go:711): `getTxnStatus` in a loop — a `TxnNotFound` answer is retried,
/// with `rollbackIfNotExist` once the lock's TTL has expired (TiKV then writes the rollback), or returned as a live
/// TTL for a pessimistic lock. The loop's exit is one reply `r` (an answer, not an error), or no status at all
/// (`None`: the error path, which issues nothing).
pub open spec fn get_txn_status_from_lock(res: Resolver, l: Lock, r: Option<CheckReply>) -> (Option<TxnStatus>, Resolver) {
    match r {
        Some(r) => { let (s, res1) = get_txn_status(res, l.txn, r); (Some(s), res1) },
        None => (None, res),
    }
}

/// `addKeys` over the regions' replies (lock_resolver.go:929): a missing lock anywhere decides the transaction by
/// the commit record found there (0 = rolled back); otherwise the commit timestamp is the largest minimum seen,
/// starting from the primary's.
pub open spec fn all_secondaries_commit_ts(rs: Seq<SecReply>, primary_min: int) -> int
    decreases rs.len(),
{
    if rs.len() == 0 { primary_min }
    else {
        let last = rs[rs.len() - 1];
        if last.locks_found < last.expected { last.commit_ts }
        else {
            let rest = all_secondaries_commit_ts(rs.drop_last(), primary_min);
            if missing_lock(rs.drop_last()) { rest } else if last.max_min_commit_ts > rest { last.max_min_commit_ts } else { rest }
        }
    }
}
pub open spec fn missing_lock(rs: Seq<SecReply>) -> bool { exists|i: int| 0 <= i < rs.len() && (#[trigger] rs[i]).locks_found < rs[i].expected }
pub open spec fn non_async_lock_seen(rs: Seq<SecReply>) -> bool { exists|i: int| 0 <= i < rs.len() && !(#[trigger] rs[i]).all_async }

/// `resolveAsyncCommitLock` (lock_resolver.go:1062): a determined status resolves the secondaries and the primary
/// with it; otherwise `checkAllSecondaries` decides (`nonAsyncCommitLock` sends the caller back to the classic
/// route: `None`), the status is cached, and the keys found plus the primary are resolved — by one `ResolveLock`
/// per region with the status's commit timestamp (`resolveRegionLocks`: 0 = rollback).
pub open spec fn resolve_async_commit_lock(res: Resolver, l: Lock, s: TxnStatus, rs: Seq<SecReply>) -> (Option<Issue>, Resolver) {
    let pl = s.primary_lock.unwrap();
    if is_determined(s) {
        (Some(Issue { txn: l.txn, keys: pl.secondaries.push(l.primary), commit_ts: s.commit_ts }), res)
    } else if non_async_lock_seen(rs) {
        (None, res)
    } else {
        let cts = all_secondaries_commit_ts(rs, pl.min_commit_ts);
        let s1 = TxnStatus { commit_ts: cts, ..s };
        (Some(Issue { txn: l.txn, keys: pl.secondaries.push(l.primary), commit_ts: cts }), save_resolved(res, l.txn, s1))
    }
}

/// `resolveLock` (lock_resolver.go:1204): a lite resolve of the primary itself is skipped; otherwise `ResolveLock`
/// with the status's commit timestamp over the key (lite) or the region (`keys` empty).
pub open spec fn resolve_lock(l: Lock, s: TxnStatus, lite: bool) -> Option<Issue> {
    if lite && l.key == l.primary { None }
    else { Some(Issue { txn: l.txn, keys: if lite { seq![l.key] } else { Seq::empty() }, commit_ts: s.commit_ts }) }
}

/// The `resolve` closure of `resolveLocks` (lock_resolver.go:518–579) for one lock: the status from the lock; a live
/// lock that is not an expired async-commit one is left alone; an expired async-commit lock goes the async route
/// (`force_sync` is the retry after `nonAsyncCommitLock`); a pessimistic lock is `PessimisticRollback` (not a
/// `ResolveLock`: `None` here); otherwise `resolveLock`. `ttl_expired` is the oracle's verdict on the status's TTL.
pub open spec fn resolve_one(res: Resolver, l: Lock, r: Option<CheckReply>, rs: Seq<SecReply>, force_sync: bool, ttl_expired: bool, lite: bool)
    -> (Option<Issue>, Resolver)
{
    let (so, res1) = get_txn_status_from_lock(res, l, r);
    match so {
        None => (None, res1),
        Some(s) => {
            let expired_async = s.primary_lock is Some && s.primary_lock.unwrap().use_async_commit && !force_sync && ttl_expired;
            if s.ttl != 0 && !expired_async { (None, res1) }
            else if expired_async { resolve_async_commit_lock(res1, l, s, rs) }
            else if l.pessimistic { (None, res1) }
            else { (resolve_lock(l, s, lite), res1) }
        },
    }
}

/// `BatchResolveLocks` (lock_resolver.go:275), one lock: `getTxnStatus` with `currentTS = MaxUint64` and
/// `rollbackIfNotExist` (TiKV treats every lock as expired); a pessimistic lock is `PessimisticRollback`; an
/// async-commit primary goes through `checkAllSecondaries` (a non-async lock seen: the status re-read with
/// `forceSyncCommit`, `r2`); a live TTL is a protocol error (nothing issued); the transaction's entry in the batch
/// is its commit timestamp (0 = rollback), sent as one `ResolveLock` over the region.
pub open spec fn batch_resolve_one(res: Resolver, l: Lock, r: CheckReply, rs: Seq<SecReply>, r2: CheckReply) -> (Option<Issue>, Resolver) {
    let (s, res1) = get_txn_status(res, l.txn, r);
    if l.pessimistic { (None, res1) }
    else if s.primary_lock is Some && s.primary_lock.unwrap().use_async_commit {
        if non_async_lock_seen(rs) {
            let (s2, res2) = get_txn_status(res1, l.txn, r2);
            if s2.ttl != 0 { (None, res2) } else { (Some(Issue { txn: l.txn, keys: Seq::empty(), commit_ts: s2.commit_ts }), res2) }
        } else {
            let cts = all_secondaries_commit_ts(rs, s.primary_lock.unwrap().min_commit_ts);
            (Some(Issue { txn: l.txn, keys: Seq::empty(), commit_ts: cts }), res1)
        }
    }
    else if s.ttl != 0 { (None, res1) }
    else { (Some(Issue { txn: l.txn, keys: Seq::empty(), commit_ts: s.commit_ts }), res1) }
}

// ---------------------------------------------------------------------------------------------------------------
// the theorems
// ---------------------------------------------------------------------------------------------------------------

/// A status the resolver holds for `t` is borne out by the facts: read from a sound reply or a sound cache.
pub open spec fn status_sound(f: Facts, t: int, s: TxnStatus) -> bool {
    is_rolled_back(s) ==> f.abort_auth.contains(t) || f.fenced.contains(t)
}

/// `getTxnStatus` yields a sound status and keeps the cache sound.
pub proof fn lemma_get_txn_status_sound(f: Facts, res: Resolver, t: int, r: CheckReply)
    requires cache_sound(f, res), check_reply_sound(f, t, r),
    ensures ({
        let (s, res1) = get_txn_status(res, t, r);
        status_sound(f, t, s) && cache_sound(f, res1)
    }),
{
    let (s, res1) = get_txn_status(res, t, r);
    if res.cache.dom().contains(t) {
    } else {
        assert(status_sound(f, t, s));
        assert forall|u: int| #[trigger] res1.cache.dom().contains(u) implies ({
            &&& is_determined(res1.cache[u])
            &&& (is_rolled_back(res1.cache[u]) ==> f.abort_auth.contains(u) || f.fenced.contains(u))
        }) by {
            if u != t { assert(res.cache.dom().contains(u)); }
        }
    }
}

/// A rolled-back verdict of `checkAllSecondaries` (commit timestamp 0 with no non-async lock seen) rests on a fence
/// or the abort authority: the 0 comes from a missing lock's region, whose reply is sound.
pub proof fn lemma_all_secondaries_rollback(f: Facts, t: int, rs: Seq<SecReply>, primary_min: int)
    requires sec_replies_sound(f, t, rs), primary_min > 0, all_secondaries_commit_ts(rs, primary_min) == 0,
    ensures f.fenced.contains(t) || f.abort_auth.contains(t),
    decreases rs.len(),
{
    if rs.len() == 0 {
    } else {
        let last = rs[rs.len() - 1];
        if last.locks_found < last.expected {
            assert(sec_reply_sound(f, t, last));
        } else {
            let rest = rs.drop_last();
            assert forall|i: int| 0 <= i < rest.len() implies sec_reply_sound(f, t, #[trigger] rest[i]) by { assert(rest[i] == rs[i]); }
            let rc = all_secondaries_commit_ts(rest, primary_min);
            if missing_lock(rest) {
                assert(rc == 0);
                lemma_all_secondaries_rollback(f, t, rest, primary_min);
            } else {
                // without a missing lock the result is at least the primary's minimum, above 0
                lemma_no_missing_positive(rest, primary_min);
                assert(rc > 0);
                assert(false);
            }
        }
    }
}

/// Without a missing lock, `addKeys`'s result is a maximum over minima from the primary's: positive.
pub proof fn lemma_no_missing_positive(rs: Seq<SecReply>, primary_min: int)
    requires !missing_lock(rs), primary_min > 0,
    ensures all_secondaries_commit_ts(rs, primary_min) >= primary_min,
    decreases rs.len(),
{
    if rs.len() > 0 {
        let rest = rs.drop_last();
        assert(!missing_lock(rest)) by {
            if missing_lock(rest) {
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).locks_found < rest[i].expected;
                assert(rs[i] == rest[i]);
            }
        }
        assert(!(rs[rs.len() - 1].locks_found < rs[rs.len() - 1].expected));
        lemma_no_missing_positive(rest, primary_min);
    }
}

/// **C-2.** Every rollback-resolve the `resolve` closure issues carries the abort authority or a fence of its
/// transaction, and the cache stays sound. The three routes: a cached status (`cache_sound`), a `CheckTxnStatus`
/// answer (`check_reply_sound`: TiKV wrote or found the rollback), a `checkAllSecondaries` verdict
/// (`sec_reply_sound`: TiKV fenced a secondary or found the record). No route issues one on bare `begun`.
pub proof fn theorem_resolver_evidence(f: Facts, res: Resolver, l: Lock, r: Option<CheckReply>, rs: Seq<SecReply>, force_sync: bool, ttl_expired: bool, lite: bool)
    requires
        cache_sound(f, res),
        r is Some ==> check_reply_sound(f, l.txn, r.unwrap()),
        sec_replies_sound(f, l.txn, rs),
        // a primary lock's minimum is a timestamp (`min_commit_ts > 0` on every async-commit lock: the prewrite's)
        r is Some && r.unwrap().lock_info is Some ==> r.unwrap().lock_info.unwrap().min_commit_ts > 0,
        forall|u: int| #[trigger] res.cache.dom().contains(u) && res.cache[u].primary_lock is Some ==> res.cache[u].primary_lock.unwrap().min_commit_ts > 0,
        // [interface] a reply with no TTL and no commit carries a rollback action (TiKV's `CheckTxnStatus` reply shapes)
        r is Some && r.unwrap().lock_ttl == 0 && r.unwrap().commit_version == 0 ==> rollback_action(r.unwrap().action),
    ensures ({
        let (iss, res1) = resolve_one(res, l, r, rs, force_sync, ttl_expired, lite);
        &&& cache_sound(f, res1)
        &&& iss is Some && iss.unwrap().commit_ts == 0 ==> f.abort_auth.contains(l.txn) || f.fenced.contains(l.txn)
    }),
{
    let t = l.txn;
    let (iss, res1) = resolve_one(res, l, r, rs, force_sync, ttl_expired, lite);
    match r {
        None => {},
        Some(rr) => {
            lemma_get_txn_status_sound(f, res, t, rr);
            let (s, resa) = get_txn_status(res, t, rr);
            assert(status_sound(f, t, s));
            let expired_async = s.primary_lock is Some && s.primary_lock.unwrap().use_async_commit && !force_sync && ttl_expired;
            if s.ttl != 0 && !expired_async {
            } else if expired_async {
                let pl = s.primary_lock.unwrap();
                assert(pl.min_commit_ts > 0) by {
                    if res.cache.dom().contains(t) { assert(s == res.cache[t]); } else { assert(s.primary_lock == rr.lock_info); }
                }
                if is_determined(s) {
                    // the status is the cache's or the reply's: sound either way
                    if s.commit_ts == 0 { assert(is_rolled_back(s)); }
                } else if non_async_lock_seen(rs) {
                } else {
                    let cts = all_secondaries_commit_ts(rs, pl.min_commit_ts);
                    if cts == 0 { lemma_all_secondaries_rollback(f, t, rs, pl.min_commit_ts); }
                    // the cache gains the verdict, which the facts bear out
                    let s1 = TxnStatus { commit_ts: cts, ..s };
                    let resb = save_resolved(resa, t, s1);
                    assert forall|u: int| #[trigger] resb.cache.dom().contains(u) implies ({
                        &&& is_determined(resb.cache[u])
                        &&& (is_rolled_back(resb.cache[u]) ==> f.abort_auth.contains(u) || f.fenced.contains(u))
                    }) by {
                        if is_determined(s1) && !resa.cache.dom().contains(t) && u == t {
                            if is_rolled_back(s1) { lemma_all_secondaries_rollback(f, t, rs, pl.min_commit_ts); }
                        } else { assert(resa.cache.dom().contains(u)); }
                    }
                }
            } else if l.pessimistic {
            } else {
                if iss is Some && iss.unwrap().commit_ts == 0 { assert(s.ttl == 0 && s.commit_ts == 0); lemma_status_zero_is_rollback(f, t, s, res, rr); }
            }
        },
    }
}

/// A status with TTL 0 and commit 0 that `resolveLock` acts on is a rolled-back one: the actions a reply can carry
/// with TTL 0 and no commit are the three rollback actions (TiKV's `CheckTxnStatus`: `LockNotExistDoNothing` and
/// `MinCommitTsPushed` come with a TTL or a cached determined status).
pub proof fn lemma_status_zero_is_rollback(f: Facts, t: int, s: TxnStatus, res: Resolver, r: CheckReply)
    requires
        cache_sound(f, res), check_reply_sound(f, t, r), s == get_txn_status(res, t, r).0,
        s.ttl == 0, s.commit_ts == 0,
        // [interface] a reply with no TTL and no commit carries a rollback action (TiKV's `CheckTxnStatus` reply shapes)
        r.lock_ttl == 0 && r.commit_version == 0 ==> rollback_action(r.action),
    ensures f.abort_auth.contains(t) || f.fenced.contains(t),
{
    if res.cache.dom().contains(t) {
        assert(is_determined(s));
        assert(is_rolled_back(s));
    } else {
        assert(s == status_of_reply(r));
        assert(r.lock_ttl == 0 && r.commit_version == 0);
        assert(f.abort_auth.contains(t));
    }
}

/// **C-2, the GC worker's batch.** Every rollback entry of a `BatchResolveLocks` batch carries the abort authority
/// or a fence of its transaction.
pub proof fn theorem_batch_resolve_evidence(f: Facts, res: Resolver, l: Lock, r: CheckReply, rs: Seq<SecReply>, r2: CheckReply)
    requires
        cache_sound(f, res), check_reply_sound(f, l.txn, r), check_reply_sound(f, l.txn, r2), sec_replies_sound(f, l.txn, rs),
        r.lock_info is Some ==> r.lock_info.unwrap().min_commit_ts > 0,
        forall|u: int| #[trigger] res.cache.dom().contains(u) && res.cache[u].primary_lock is Some ==> res.cache[u].primary_lock.unwrap().min_commit_ts > 0,
        r.lock_ttl == 0 && r.commit_version == 0 ==> rollback_action(r.action),
        r2.lock_ttl == 0 && r2.commit_version == 0 ==> rollback_action(r2.action),
    ensures ({
        let (iss, res1) = batch_resolve_one(res, l, r, rs, r2);
        &&& cache_sound(f, res1)
        &&& iss is Some && iss.unwrap().commit_ts == 0 ==> f.abort_auth.contains(l.txn) || f.fenced.contains(l.txn)
    }),
{
    let t = l.txn;
    lemma_get_txn_status_sound(f, res, t, r);
    let (s, res1) = get_txn_status(res, t, r);
    if l.pessimistic {
    } else if s.primary_lock is Some && s.primary_lock.unwrap().use_async_commit {
        let pl = s.primary_lock.unwrap();
        assert(pl.min_commit_ts > 0) by {
            if res.cache.dom().contains(t) { assert(s == res.cache[t]); } else { assert(s.primary_lock == r.lock_info); }
        }
        if non_async_lock_seen(rs) {
            lemma_get_txn_status_sound(f, res1, t, r2);
            let (s2, res2) = get_txn_status(res1, t, r2);
            if s2.ttl != 0 {} else if s2.commit_ts == 0 { lemma_status_zero_is_rollback(f, t, s2, res1, r2); }
        } else {
            let cts = all_secondaries_commit_ts(rs, pl.min_commit_ts);
            if cts == 0 { lemma_all_secondaries_rollback(f, t, rs, pl.min_commit_ts); }
        }
    } else if s.ttl != 0 {
    } else {
        if s.commit_ts == 0 { lemma_status_zero_is_rollback(f, t, s, res, r); }
    }
}

/// The evidence, once held, is held at every later history: the arrival evidence of the port
/// (`resolver_abort_evidence_keys`) is stable without any premise on the other commands — what 6c-2's
/// `effect_disjoint` stood in for.
pub proof fn theorem_evidence_kept(f0: Facts, f1: Facts, t: int)
    requires facts_grow(f0, f1), f0.abort_auth.contains(t) || f0.fenced.contains(t),
    ensures f1.abort_auth.contains(t) || f1.fenced.contains(t),
{
}

} // verus!

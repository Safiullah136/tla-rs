//! [T-slice] The applied MVCC state as a `Snapshot` reads it (roadmap §3.2, `coupling.md` §2): three column
//! families, each a map from encoded key to value bytes. `Snapshot` and `Cursor` (the store's read interface,
//! trusted hosts) are specified over this view; the readers' contracts and the local certificates are stated
//! over the lock and write records it decodes to (`surface/codec.rs`), and `proj_of` (to come) reads it as the
//! spec's store projection.
use vstd::prelude::*;
use crate::ports::tikv::shims::engine_traits::{CfName, CF_LOCK, CF_WRITE};
use crate::ports::tikv::surface::codec::{lex_lt, lock_of, write_of, with_ts, ts_of, user_of, is_encoded, short_len, key_hash};
use crate::ports::tikv::txn_types::{Lock, LockType, Write, WriteType, LastChange};

verus! {

pub struct MvccView {
    /// CF_LOCK: encoded user key -> lock record bytes
    pub lock: Map<Seq<u8>, Seq<u8>>,
    /// CF_WRITE: encoded user key with the commit timestamp appended -> write record bytes
    pub write: Map<Seq<u8>, Seq<u8>>,
    /// CF_DEFAULT: encoded user key with the start timestamp appended -> the value
    pub default: Map<Seq<u8>, Seq<u8>>,
}

/// [T2] The slice of a view that one latch hash owns: the lock, write and default entries whose user key hashes to
/// `h`. It is the value of the hash's ownership token (`storage/txn/latch.rs`): the store keeps every token equal to
/// the applied view's slice, so a command holding its latches reads, from its tokens, that its keys are as its
/// snapshot showed them (roadmap §3.5).
pub struct HashSlice {
    pub lock: Map<Seq<u8>, Seq<u8>>,
    pub write: Map<Seq<u8>, Seq<u8>>,
    pub default: Map<Seq<u8>, Seq<u8>>,
}

pub open spec fn slice_of(v: MvccView, h: u64) -> HashSlice {
    HashSlice {
        lock: v.lock.restrict(v.lock.dom().filter(|k: Seq<u8>| key_hash(k) == h)),
        write: v.write.restrict(v.write.dom().filter(|p: Seq<u8>| key_hash(user_of(p)) == h)),
        default: v.default.restrict(v.default.dom().filter(|p: Seq<u8>| key_hash(user_of(p)) == h)),
    }
}

/// [T2] `v` and `v2` agree on user key `kb`: its lock entry, and its versions at every timestamp (what a command's
/// certificate reads of its keys; `lemma_untouched` gives the same four facts from a batch that does not concern `kb`).
pub open spec fn key_same(v: MvccView, v2: MvccView, kb: Seq<u8>) -> bool {
    &&& v2.lock.dom().contains(kb) == v.lock.dom().contains(kb)
    &&& lock_at(v2, kb) == lock_at(v, kb)
    &&& forall|c: int| #[trigger] has_version(v2, kb, c) == has_version(v, kb, c)
    &&& forall|c: int| #[trigger] write_at(v2, kb, c) == write_at(v, kb, c)
}

/// [T2] Equal slices at a key's hash make two views agree on the key: the frame a held token gives.
pub proof fn lemma_slice_frame(v: MvccView, v2: MvccView, kb: Seq<u8>)
    requires slice_of(v, key_hash(kb)) == slice_of(v2, key_hash(kb)),
    ensures key_same(v, v2, kb),
{
    broadcast use crate::ports::tikv::surface::codec::axiom_with_ts;
    let h = key_hash(kb);
    let s1 = slice_of(v, h);
    let s2 = slice_of(v2, h);
    assert(s1.lock.dom().contains(kb) == v.lock.dom().contains(kb));
    assert(s2.lock.dom().contains(kb) == v2.lock.dom().contains(kb));
    if v.lock.dom().contains(kb) {
        assert(s1.lock[kb] == v.lock[kb]);
        assert(s2.lock[kb] == v2.lock[kb]);
    }
    assert forall|c: int| #[trigger] has_version(v2, kb, c) == has_version(v, kb, c) by {
        let p = with_ts(kb, c);
        crate::ports::tikv::surface::codec::axiom_with_ts(kb, c);
        assert(user_of(p) == kb);
        assert(s1.write.dom().contains(p) == v.write.dom().contains(p));
        assert(s2.write.dom().contains(p) == v2.write.dom().contains(p));
    }
    assert forall|c: int| #[trigger] write_at(v2, kb, c) == write_at(v, kb, c) by {
        let p = with_ts(kb, c);
        crate::ports::tikv::surface::codec::axiom_with_ts(kb, c);
        assert(user_of(p) == kb);
        assert(s1.write.dom().contains(p) == v.write.dom().contains(p));
        assert(s2.write.dom().contains(p) == v2.write.dom().contains(p));
        if v.write.dom().contains(p) {
            assert(s1.write[p] == v.write[p]);
            assert(s2.write[p] == v2.write[p]);
        }
    }
}

pub open spec fn cf_of(v: MvccView, cf: CfName) -> Map<Seq<u8>, Seq<u8>> {
    if cf@ == CF_LOCK@ { v.lock } else if cf@ == CF_WRITE@ { v.write } else { v.default }
}

/// An optional owned value reads as an optional byte string.
pub open spec fn opt_bytes_eq(r: Option<Vec<u8>>, s: Option<Seq<u8>>) -> bool {
    &&& (r is Some <==> s is Some)
    &&& (r is Some ==> r.unwrap()@ == s.unwrap())
}

pub open spec fn opt_slice_eq(r: Option<&[u8]>, s: Option<Seq<u8>>) -> bool {
    &&& (r is Some <==> s is Some)
    &&& (r is Some ==> r.unwrap()@ == s.unwrap())
}

/// A key is inside the half-open range `[lower, upper)` (an absent bound is unbounded).
pub open spec fn in_range(k: Seq<u8>, lower: Option<Seq<u8>>, upper: Option<Seq<u8>>) -> bool {
    &&& (lower is Some ==> !lex_lt(k, lower.unwrap()))
    &&& (upper is Some ==> lex_lt(k, upper.unwrap()))
}

pub open spec fn restrict(m: Map<Seq<u8>, Seq<u8>>, lower: Option<Seq<u8>>, upper: Option<Seq<u8>>) -> Map<Seq<u8>, Seq<u8>> {
    m.restrict(m.dom().filter(|k: Seq<u8>| in_range(k, lower, upper)))
}

/// The least key of `m` at or above `target` in the engine's order (`None` when there is none).
pub uninterp spec fn least_ge(m: Map<Seq<u8>, Seq<u8>>, target: Seq<u8>) -> Option<Seq<u8>>;
/// The least key of `m` strictly above `target`.
pub uninterp spec fn least_gt(m: Map<Seq<u8>, Seq<u8>>, target: Seq<u8>) -> Option<Seq<u8>>;

pub broadcast proof fn axiom_least_ge(m: Map<Seq<u8>, Seq<u8>>, target: Seq<u8>)
    ensures
        #[trigger] least_ge(m, target) is Some ==> {
            let k = least_ge(m, target).unwrap();
            &&& m.dom().contains(k) && !lex_lt(k, target)
            &&& forall|k2: Seq<u8>| #[trigger] m.dom().contains(k2) && !lex_lt(k2, target) ==> !lex_lt(k2, k)
        },
        least_ge(m, target) is None ==> forall|k2: Seq<u8>| #[trigger] m.dom().contains(k2) ==> lex_lt(k2, target),
{ admit(); }

pub broadcast proof fn axiom_least_gt(m: Map<Seq<u8>, Seq<u8>>, target: Seq<u8>)
    ensures
        #[trigger] least_gt(m, target) is Some ==> {
            let k = least_gt(m, target).unwrap();
            &&& m.dom().contains(k) && lex_lt(target, k)
            &&& forall|k2: Seq<u8>| #[trigger] m.dom().contains(k2) && lex_lt(target, k2) ==> !lex_lt(k2, k)
        },
        least_gt(m, target) is None ==> forall|k2: Seq<u8>| #[trigger] m.dom().contains(k2) ==> !lex_lt(target, k2),
{ admit(); }

// ---- the records a view holds, decoded ----

/// The lock record on user key `k`, if any (decoded; `None` also when the bytes are not a lock record).
pub open spec fn lock_at(v: MvccView, k: Seq<u8>) -> Option<Lock> {
    if v.lock.dom().contains(k) { lock_of(v.lock[k]) } else { None }
}

/// The write record of user key `k` at commit timestamp `ts`, if any.
pub open spec fn write_at(v: MvccView, k: Seq<u8>, ts: int) -> Option<Write> {
    if v.write.dom().contains(with_ts(k, ts)) { write_of(v.write[with_ts(k, ts)]) } else { None }
}

/// `k` has a version at `ts`.
pub open spec fn has_version(v: MvccView, k: Seq<u8>, ts: int) -> bool {
    v.write.dom().contains(with_ts(k, ts))
}

/// [T1c] The bound on a lock's TTL the gate assumes (`gate.md` G7): below 2^63, so that `physical + ttl` (46 bits
/// plus the TTL, `cleanup` / `check_txn_status`) does not overflow.
pub spec const TTL_BOUND: u64 = 0x8000_0000_0000_0000;

/// [T-slice] The gate's reading of a store's state (`roadmap.md` §2, `coupling.md` §2): what the slice's
/// certificates assume of the applied MVCC state. Every lock and write key is well formed and decodes; the
/// records carry none of the excluded features (shared / pessimistic / async-commit / 1PC locks, GC fences,
/// last-change hints, overlapped rollbacks). A rely on the host and on the excluded commands (`gate.md`).
/// [T3b-2] The lock at `kb`, if any, is a classic one: not async-commit, no secondaries (the premise of the abort-side
/// commands until T3b-4 brings the async locks' resolution: `check_txn_status` never rolls back an async lock).
pub open spec fn classic_lock(v: MvccView, kb: Seq<u8>) -> bool {
    lock_at(v, kb) is Some ==> !lock_at(v, kb).unwrap().use_async_commit && lock_at(v, kb).unwrap().secondaries@.len() == 0
}

pub open spec fn view_ok(v: MvccView) -> bool {
    &&& forall|k: Seq<u8>| #[trigger] v.lock.dom().contains(k) ==> is_encoded(k) && {
        let l = lock_of(v.lock[k]);
        &&& l is Some
        &&& l.unwrap().lock_type != LockType::Shared && l.unwrap().lock_type != LockType::Pessimistic
        // [T3b-2] async-commit records admitted (`use_async_commit`, the secondaries); still no 1PC
        &&& !l.unwrap().use_one_pc
        &&& l.unwrap().for_update_ts.0 == 0
        &&& l.unwrap().rollback_ts@.len() == 0
        &&& l.unwrap().last_change == LastChange::Unknown
        &&& l.unwrap().generation == 0
        // a lock's short value is short (`SHORT_VALUE_MAX_LEN`, `txn_types/types.rs`: the prewrite inlines values of
        // at most 255 bytes)
        &&& short_len(l.unwrap().short_value) <= 255
        // a lock's transaction is a TSO timestamp (positive)
        &&& l.unwrap().ts.0 > 0
        // [T1c] a lock's TTL is bounded (the client contract: TiDB caps it; `cleanup` adds it to the physical time)
        &&& l.unwrap().ttl < TTL_BOUND
        // [T3b-2] an async-commit record's minimum is above its start (`async_commit_timestamps`: `max_ts + 1 > start_ts`)
        &&& (l.unwrap().use_async_commit ==> l.unwrap().min_commit_ts.0 > l.unwrap().ts.0)
    }
    &&& forall|p: Seq<u8>| #[trigger] v.write.dom().contains(p) ==> ts_of(p) is Some && is_encoded(user_of(p))
        && p == with_ts(user_of(p), ts_of(p).unwrap()) && 0 < ts_of(p).unwrap() <= u64::MAX && {
        let w = write_of(v.write[p]);
        &&& w is Some
        // [T3b-5] a commit record may carry an overlapped rollback (`has_overlapped_rollback`: the rollback of the
        // transaction whose start timestamp is the record's version), and only such a record a GC fence
        &&& (w.unwrap().gc_fence is Some ==> w.unwrap().has_overlapped_rollback)
        &&& (w.unwrap().has_overlapped_rollback ==> w.unwrap().write_type != WriteType::Rollback)
        // [T3b-5] a GC fence names the next data version above the record (the reader's `gc_fence` when the record was
        // flagged); the slice has no GC, so that version stands: a read never lands on the record from above it
        &&& (w.unwrap().gc_fence is Some && w.unwrap().gc_fence.unwrap().0 != 0 ==>
            fence_target(v, user_of(p), ts_of(p).unwrap(), w.unwrap().gc_fence.unwrap().0 as int))
        &&& w.unwrap().last_change == LastChange::Unknown
        // a commit record sits above its start timestamp (`commit_ts > start_ts`, the command's check), a
        // rollback record at its own
        &&& (w.unwrap().write_type == WriteType::Rollback ==> w.unwrap().start_ts.0 == ts_of(p).unwrap())
        &&& (w.unwrap().write_type != WriteType::Rollback ==> w.unwrap().start_ts.0 < ts_of(p).unwrap())
        // a record's transaction is a TSO timestamp (positive)
        &&& w.unwrap().start_ts.0 > 0
    }
}

/// [T3b-5] What a record's GC fence `c` names: a data version of the key above the record's own version `c0`.
pub open spec fn fence_target(v: MvccView, kb: Seq<u8>, c0: int, c: int) -> bool {
    has_version(v, kb, c) && c > c0 && is_data(write_at(v, kb, c).unwrap())
}

/// A data record: a `Put` or a `Delete` (the others, `Lock` and `Rollback`, are skipped by the readers).
pub open spec fn is_data(w: Write) -> bool {
    w.write_type == WriteType::Put || w.write_type == WriteType::Delete
}

/// Version `t` of `k` is the newest data version at or below `ts`: the versions between it and `ts` are `Lock`
/// or `Rollback` records.
pub open spec fn is_newest_data(v: MvccView, k: Seq<u8>, ts: int, t: int) -> bool {
    &&& has_version(v, k, t) && t <= ts
    &&& is_data(write_at(v, k, t).unwrap())
    &&& forall|t2: int| #[trigger] has_version(v, k, t2) && t < t2 <= ts ==> !is_data(write_at(v, k, t2).unwrap())
}

/// No data version of `k` at or below `ts`.
pub open spec fn no_data_below(v: MvccView, k: Seq<u8>, ts: int) -> bool {
    forall|t: int| #[trigger] has_version(v, k, t) && t <= ts ==> !is_data(write_at(v, k, t).unwrap())
}

/// The spec's `Read.writer` for a read of `k` at `ts`: the newest data version's start timestamp, 0 when there is
/// none.
pub open spec fn newest_writer(v: MvccView, k: Seq<u8>, ts: int) -> int {
    if exists|c: int| #[trigger] is_newest_data(v, k, ts, c) {
        write_at(v, k, choose|c: int| #[trigger] is_newest_data(v, k, ts, c)).unwrap().start_ts.0 as int
    } else {
        0
    }
}

/// An owned write record read back from the store: the record's fields, the short value by bytes.
pub open spec fn write_matches(w: Write, v: Write) -> bool {
    &&& w.write_type == v.write_type
    &&& w.start_ts == v.start_ts
    &&& (w.short_value is Some <==> v.short_value is Some)
    &&& (w.short_value is Some ==> w.short_value.unwrap()@ == v.short_value.unwrap()@)
    &&& w.has_overlapped_rollback == v.has_overlapped_rollback
    &&& w.gc_fence == v.gc_fence
    &&& w.last_change == v.last_change
    &&& w.txn_source == v.txn_source
}

} // verus!

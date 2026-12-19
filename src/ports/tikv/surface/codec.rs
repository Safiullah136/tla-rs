//! [T-slice] The codec contract (roadmap §0, §3.6 (c)): what the proof takes on faith about TiKV's key,
//! lock-record and write-record encodings, stated over uninterpreted functions and used as the contracts of
//! the verbatim codec functions (`Key::from_raw`, `append_ts`, `decode_ts_from`, `Lock::parse`/`to_bytes`,
//! `WriteRef::parse`/`to_bytes`: `external_body` in their files, each `ensures` naming a function here).
//! Trusted, listed in `trusted.txt`. The facts are the ones the slice's reads need: a user key's versions
//! are contiguous in the engine's byte order and descend by commit timestamp (`seek_write`), and the two
//! record codecs invert each other (the store's state reads back as what was written).
use vstd::prelude::*;
use crate::ports::tikv::txn_types::{Lock, Write, PessimisticLock, LockType}; // [T4b] the pessimistic lock's record

verus! {

// ---- keys ----

/// `Key::from_raw`: the memcomparable encoding of a raw key.
pub uninterp spec fn enc_key(raw: Seq<u8>) -> Seq<u8>;
/// `Key::to_raw`: the raw key an encoded key came from (`None`: not an encoding).
pub uninterp spec fn dec_key(enc: Seq<u8>) -> Option<Seq<u8>>;
/// `Key::append_ts`: the encoded key with a commit / start timestamp appended (eight bytes, descending).
pub uninterp spec fn with_ts(enc: Seq<u8>, ts: int) -> Seq<u8>;
/// `Key::decode_ts_from`: the timestamp a timestamped key carries.
pub uninterp spec fn ts_of(k: Seq<u8>) -> Option<int>;
/// `Key::truncate_ts`: the user key of a timestamped key.
pub uninterp spec fn user_of(k: Seq<u8>) -> Seq<u8>;
/// The engine's byte order on keys (lexicographic, shorter-prefix-first).
pub uninterp spec fn lex_lt(a: Seq<u8>, b: Seq<u8>) -> bool;
/// `Key::gen_hash`: farmhash's fingerprint of the raw key (the latch slot of T2). Any function of the key serves
/// the latch proof; this names the one the code computes.
pub uninterp spec fn key_hash(enc: Seq<u8>) -> u64;

/// [T2-3c] A latch lock's hashes cover a request's keys (`Lock::new(&keys)`: every key's hash is among them).
pub open spec fn keys_covered(keys: Seq<crate::ports::tikv::txn_types::Key>, hs: Seq<u64>) -> bool {
    forall|j: int| 0 <= j < keys.len() ==> hs.contains(key_hash((#[trigger] keys[j]).0@))
}

pub open spec fn is_encoded(k: Seq<u8>) -> bool { dec_key(k) is Some }

pub broadcast proof fn axiom_enc_dec(raw: Seq<u8>)
    ensures #[trigger] dec_key(enc_key(raw)) == Some(raw),
{ admit(); }

pub broadcast proof fn axiom_with_ts(k: Seq<u8>, ts: int)
    ensures
        #[trigger] ts_of(with_ts(k, ts)) == Some(ts),
        user_of(with_ts(k, ts)) == k,
        with_ts(k, ts).len() == k.len() + 8,
{ admit(); }

/// A user key sits before its own versions (the memcomparable encoding is a prefix of its timestamped keys; the
/// engine's order is shorter-prefix-first).
pub broadcast proof fn axiom_with_ts_prefix(k: Seq<u8>, ts: int)
    ensures #[trigger] lex_lt(k, with_ts(k, ts)),
{ admit(); }

/// Same user key: the versions descend by timestamp in the engine's order.
pub broadcast proof fn axiom_with_ts_order_same(k: Seq<u8>, t1: int, t2: int)
    ensures #[trigger] lex_lt(with_ts(k, t1), with_ts(k, t2)) <==> t1 > t2,
{ admit(); }

/// Different encoded user keys: their timestamped keys are ordered as the user keys are (the memcomparable
/// encoding is prefix-free, so no timestamp byte takes part in the comparison).
pub broadcast proof fn axiom_with_ts_order_diff(k1: Seq<u8>, t1: int, k2: Seq<u8>, t2: int)
    requires is_encoded(k1), is_encoded(k2), k1 != k2,
    ensures #[trigger] lex_lt(with_ts(k1, t1), with_ts(k2, t2)) <==> lex_lt(k1, k2),
{ admit(); }

/// The engine's order is a strict total order: irreflexive and total ...
pub broadcast proof fn axiom_lex_lt_order(a: Seq<u8>, b: Seq<u8>)
    ensures
        !(#[trigger] lex_lt(a, a)),
        a != b ==> (#[trigger] lex_lt(a, b) || lex_lt(b, a)),
{ admit(); }

/// ... and transitive.
pub broadcast proof fn axiom_lex_lt_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    ensures #[trigger] lex_lt(a, b) && #[trigger] lex_lt(b, c) ==> lex_lt(a, c),
{ admit(); }

// ---- records ----

/// `Lock::parse`: the lock record a byte string encodes (`None`: not a lock record, or a shared-locks record).
pub uninterp spec fn lock_of(b: Seq<u8>) -> Option<Lock>;
/// The length of a lock record's encoding (`Lock::to_bytes`), named for the write buffer's byte counter.
pub uninterp spec fn lock_bytes_len(l: Lock) -> nat;
/// `WriteRef::parse`: the write record a byte string encodes.
pub uninterp spec fn write_of(b: Seq<u8>) -> Option<Write>;


// ---- the spec's keys (`coupling.md` §2: `kid`) ----

/// The spec's key for an encoded user key: a bijection between the encoded keys and the integers (both countably
/// infinite), `kof` its inverse. Only injectivity on the encoded keys is used; `kof` names the representative of a
/// spec key in the proofs.
pub uninterp spec fn kid(enc: Seq<u8>) -> int;
pub uninterp spec fn kof(k: int) -> Seq<u8>;

pub broadcast proof fn axiom_kid(enc: Seq<u8>)
    requires is_encoded(enc),
    ensures #[trigger] kof(kid(enc)) == enc,
{ admit(); }

pub broadcast proof fn axiom_kof(k: int)
    ensures #[trigger] kid(kof(k)) == k, is_encoded(kof(k)),
{ admit(); }

// ---- record sizes (the write buffer's byte counter) ----

/// The length of a write record's encoding (`WriteRef::to_bytes`).
pub uninterp spec fn write_bytes_len(w: Write) -> nat;

/// The length of an optional short value.
pub open spec fn short_len(v: Option<Vec<u8>>) -> int {
    if v is Some { v.unwrap()@.len() as int } else { 0 }
}

/// The bytes of a write record besides its short value: the flag, the start timestamp (a varint, at most 10), the
/// short value's prefix and length, the overlapped-rollback flag, the GC fence (1 + 8), the last change (1 + 8 +
/// 10), the transaction source (1 + 10): at most 53; 64 as a round bound (`WriteRef::to_bytes`).
pub spec const WRITE_BYTES_OVERHEAD: int = 64;

/// The bytes of a lock record besides its primary and short value, without secondaries or rollback timestamps
/// (`Lock::to_bytes`): the kind, the primary's length prefix, the start timestamp and TTL (varints), the short
/// value's prefix and length, `for_update_ts`, the size, the minimum (9 each), the last change (19), the source
/// and the generation (11 each): at most 103; 128 as a round bound.
pub spec const LOCK_BYTES_OVERHEAD: int = 128;

/// [T3b-2] The bytes the secondaries add to a lock record: a length prefix (at most 10 bytes) and the key, each.
pub open spec fn sec_bytes(s: Seq<Vec<u8>>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sec_bytes(s.drop_last()) + 10 + s.last()@.len() }
}

pub proof fn lemma_sec_bytes_nonneg(s: Seq<Vec<u8>>)
    ensures sec_bytes(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 { lemma_sec_bytes_nonneg(s.drop_last()); }
}

/// [T3b-5] The rollback marks' bytes (`Lock::to_bytes`: a one-byte prefix, a varint count, a varint per timestamp, at
/// most ten bytes each).
pub open spec fn rb_bytes(s: Seq<crate::ports::tikv::txn_types::TimeStamp>) -> int {
    if s.len() == 0 { 0 } else { 11 + 10 * (s.len() as int) }
}

/// [T3b-5 step 3c-ii] The bytes a lock record has at most once one more mark is pushed (`rb_bytes` grows by a varint,
/// or by the prefix and the count from nothing).
pub open spec fn mark_lock_bytes(l: Lock) -> int {
    LOCK_BYTES_OVERHEAD + l.primary@.len() + short_len(l.short_value) + sec_bytes(l.secondaries@) + rb_bytes(l.rollback_ts@) + 21
}

/// [T3b-5 step 3c-ii] The marked lock's record fits the bound computed from the lock before the mark.
pub proof fn lemma_mark_lock_bytes(l0: Lock, l1: Lock, t: int)
    requires crate::ports::tikv::surface::views::marks_lock(l0, l1, t),
    ensures lock_bytes_len(l1) <= mark_lock_bytes(l0),
{
    axiom_lock_bytes_len(l1);
    assert(l1.rollback_ts@.len() == l0.rollback_ts@.len() + 1);
    assert(rb_bytes(l1.rollback_ts@) <= rb_bytes(l0.rollback_ts@) + 21);
}

/// The lock record's length: the overhead, the primary, a short value, [T3b-2] the secondaries, [T3b-5] the rollback
/// marks (a trusted codec bound).
pub broadcast proof fn axiom_lock_bytes_len(l: Lock)
    ensures #[trigger] lock_bytes_len(l) <= LOCK_BYTES_OVERHEAD + l.primary@.len() + short_len(l.short_value) + sec_bytes(l.secondaries@) + rb_bytes(l.rollback_ts@),
{ admit(); }

/// [1PC-3b] `Lock::to_bytes`'s image: every lock record has an encoding that `lock_of` reads back (the codec's round
/// trip). Used for the one-phase write's virtual lock, which the code keeps in memory and never encodes.
pub uninterp spec fn lock_enc(l: Lock) -> Seq<u8>;
pub broadcast proof fn axiom_lock_enc(l: Lock)
    ensures #[trigger] lock_of(lock_enc(l)) == Some(l),
{ admit(); }

/// [T4b] The record a pessimistic lock becomes (`PessimisticLock::into_lock`: `Lock::new(Pessimistic, ..)` with the
/// lock's last change): its fields, as a predicate (the record's vectors have no spec constructor).
pub open spec fn pess_record(l: Lock, pl: PessimisticLock) -> bool {
    &&& l.lock_type == LockType::Pessimistic && l.primary@ == pl.primary@ && l.ts == pl.start_ts && l.ttl == pl.ttl
    &&& l.short_value is None && l.for_update_ts == pl.for_update_ts && l.txn_size == 0 && l.min_commit_ts == pl.min_commit_ts
    &&& !l.use_async_commit && !l.use_one_pc && l.secondaries@.len() == 0 && l.rollback_ts@.len() == 0
    &&& l.last_change == pl.last_change && l.txn_source == 0 && l.is_locked_with_conflict == pl.is_locked_with_conflict
    &&& l.generation == 0
}

/// [T4b] The bytes the engine writes into CF_LOCK for a `Modify::PessimisticLock` entry (`lock.into_lock().to_bytes()`,
/// `tikv_kv/src/lib.rs:159-166, 821-824`), which read back as the pessimistic record (the codec's round trip).
pub uninterp spec fn pess_lock_bytes(pl: PessimisticLock) -> Seq<u8>;
pub broadcast proof fn axiom_pess_lock_bytes(pl: PessimisticLock)
    ensures lock_of(#[trigger] pess_lock_bytes(pl)) is Some && pess_record(lock_of(pess_lock_bytes(pl)).unwrap(), pl),
{ admit(); }

pub broadcast proof fn axiom_write_bytes_len(w: Write)
    ensures #[trigger] write_bytes_len(w) <= WRITE_BYTES_OVERHEAD + short_len(w.short_value),
{ admit(); }

} // verus!

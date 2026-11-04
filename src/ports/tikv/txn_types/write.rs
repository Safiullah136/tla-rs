//! Port of TiKV `components/txn_types/src/write.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2016 TiKV Project Authors. Licensed under Apache-2.0.

use std::mem::size_of;

use crate::ports::tikv::shims::codec::prelude::NumberDecoder;
use crate::ports::tikv::shims::tikv_util::codec::number::{self, MAX_VAR_U64_LEN, NumberEncoder};

use vstd::prelude::*;
use crate::ports::tikv::surface::codec::{write_of, write_bytes_len};
use crate::ports::tikv::txn_types::{
    Error, ErrorInner, LastChange, Result,
    lock::LockType,
    timestamp::TimeStamp,
    types::{SHORT_VALUE_PREFIX, Value},
};

verus! { // [port, T-slice]

#[derive(Debug, Clone, Copy, PartialEq, Eq, Structural)] // [port, T-slice] `Structural`: `==` is the specification's
pub enum WriteType {
    Put,
    Delete,
    Lock,
    Rollback,
}

// [port, T-slice, T9-vis] the flag constants are `pub`: the public specifications of `from_u8` / `to_u8` name them
pub const FLAG_PUT: u8 = b'P';
pub const FLAG_DELETE: u8 = b'D';
pub const FLAG_LOCK: u8 = b'L';
pub const FLAG_ROLLBACK: u8 = b'R';

pub const FLAG_OVERLAPPED_ROLLBACK: u8 = b'R';

const GC_FENCE_PREFIX: u8 = b'F';
const LAST_CHANGE_PREFIX: u8 = b'l';

const TXN_SOURCE_PREFIX: u8 = b'S';

/// The short value for rollback records which are protected from being
/// collapsed.

impl WriteType {
    pub fn from_lock_type(tp: LockType) -> (r: Option<WriteType>)
        ensures r == match tp {
            LockType::Put => Some(WriteType::Put), LockType::Delete => Some(WriteType::Delete),
            LockType::Lock => Some(WriteType::Lock), LockType::Pessimistic => None::<WriteType>, LockType::Shared => None::<WriteType>,
        }
    {
        match tp {
            LockType::Put => Some(WriteType::Put),
            LockType::Delete => Some(WriteType::Delete),
            LockType::Lock => Some(WriteType::Lock),
            LockType::Pessimistic => None,
            LockType::Shared => None,
        }
    }

    pub fn from_u8(b: u8) -> (r: Option<WriteType>)
        ensures r == if b == FLAG_PUT { Some(WriteType::Put) } else if b == FLAG_DELETE { Some(WriteType::Delete) }
            else if b == FLAG_LOCK { Some(WriteType::Lock) } else if b == FLAG_ROLLBACK { Some(WriteType::Rollback) } else { None::<WriteType> }
    {
        match b {
            FLAG_PUT => Some(WriteType::Put),
            FLAG_DELETE => Some(WriteType::Delete),
            FLAG_LOCK => Some(WriteType::Lock),
            FLAG_ROLLBACK => Some(WriteType::Rollback),
            _ => None,
        }
    }

    fn to_u8(self) -> (r: u8)
        ensures r == match self { WriteType::Put => FLAG_PUT, WriteType::Delete => FLAG_DELETE, WriteType::Lock => FLAG_LOCK, WriteType::Rollback => FLAG_ROLLBACK }
    {
        match self {
            WriteType::Put => FLAG_PUT,
            WriteType::Delete => FLAG_DELETE,
            WriteType::Lock => FLAG_LOCK,
            WriteType::Rollback => FLAG_ROLLBACK,
        }
    }
}

#[derive(PartialEq, Clone)]
#[verifier::allow(autoderive_clone_without_spec)] // [port, T-slice] the clone is not on the slice's paths
pub struct Write {
    pub write_type: WriteType,
    pub start_ts: TimeStamp,
    pub short_value: Option<Value>,

    /// The `commit_ts` of transactions can be non-globally-unique. But since we
    /// store Rollback records in the same CF where Commit records is, and
    /// Rollback records are saved with `user_key{start_ts}` as the internal
    /// key, the collision between Commit and Rollback records can't be avoided.
    /// In this case, we keep the Commit record, and set the
    /// `has_overlapped_rollback` flag to indicate that there's also a Rollback
    /// record. Also note that `has_overlapped_rollback` field is only necessary
    /// when the Rollback record should be protected.
    pub has_overlapped_rollback: bool,

    /// Records the next version after this version when overlapping rollback
    /// happens on an already existed commit record.
    ///
    /// When a rollback flag is written on an already-written commit record, it
    /// causes rewriting the commit record. It may cause problems with the
    /// GC compaction filter. Consider this case:
    ///
    /// ```text
    /// Key_100_put, Key_120_del
    /// ```
    ///
    /// and a rollback on `100` happens:
    ///
    /// ```text
    /// Key_100_put_R, Key_120_del
    /// ```
    ///
    /// Then GC with safepoint = 130 may happen. However a follower may not have
    /// finished applying the change. So on the follower, it's possible
    /// that:
    ///
    /// 1. `Key_100_put`, `Key_120_del` applied
    /// 2. GC with safepoint = 130 started and `Key_100_put`, `Key_120_del` are
    ///    deleted 3. Finished applying `Key_100_put_R`, which means to rewrite
    ///    `Key_100_put` 4. Read at `140` should get nothing (since it's
    ///    MVCC-deleted at 120) but finds `Key_100_put`
    ///
    /// To solve the problem, when marking `has_overlapped_rollback` on an
    /// already-existed commit record, add a special field `gc_fence` on it. If
    /// there is a newer version after the record being rewritten, the next
    /// version's `commit_ts` will be recorded. When MVCC reading finds a commit
    /// record with a GC fence timestamp but the corresponding version
    /// that matches that ts doesn't exist, the current version will be
    /// believed to be already GC-ed and ignored.
    ///
    /// Therefore, for the example above, in the 3rd step it will record the
    /// version `120` to the `gc_fence` field:
    ///
    /// ```text
    /// Key_100_put_R_120, Key_120_del
    /// ```
    ///
    /// And when the reading in the 4th step finds the `PUT` record but the
    /// version at 120 doesn't exist, it will be regarded as already GC-ed
    /// and ignored.
    ///
    /// For CDC and TiFlash, when they receives a commit record with `gc_fence`
    /// field set, it can determine that it must be caused by an overlapped
    /// rollback instead of an actual commit.
    ///
    /// Note: GC fence will only be written on `PUT` and `DELETE` versions, and
    /// may only point to a `PUT` or `DELETE` version. If there are other `Lock`
    /// and `Rollback` records after the record that's being rewritten, they
    /// will be skipped. For example, in this case:
    ///
    /// ```text
    /// Key_100_put, Key_105_lock, Key_110_rollback, Key_120_del
    /// ```
    ///
    /// If overlapped rollback happens at 100, the `Key_100_put` will be
    /// rewritten as `Key_100_put_R_120`. It points to version 120 instead
    /// of the nearest 105.
    ///
    ///
    /// The meaning of the field:
    /// * `None`: A record that haven't been rewritten
    /// * `Some(0)`: A commit record that has been rewritten due to overlapping
    ///   rollback, but it doesn't have an newer version.
    /// * `Some(ts)`: A commit record that has been rewritten due to overlapping
    ///   rollback, and it's next version's `commit_ts` is `ts`
    pub gc_fence: Option<TimeStamp>,

    /// The position of the last actual write (PUT or DELETE), used to skip
    /// consecutive LOCK records when reading.
    pub last_change: LastChange,
    /// The source of this txn.
    pub txn_source: u64,
}


} // verus!

// [port, T-slice] outside `verus!`: a byte-string constant the verifier does not model (read only by external functions)
const PROTECTED_ROLLBACK_SHORT_VALUE: &[u8] = b"p";

impl std::fmt::Debug for Write {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Write")
            .field("write_type", &self.write_type)
            .field("start_ts", &self.start_ts)
            .field(
                "short_value",
                &self
                    .short_value
                    .as_ref()
                    .map(|x| &x[..])
                    .map(crate::ports::tikv::shims::log_wrappers::Value::value)
                    .map(|x| format!("{:?}", x))
                    .unwrap_or_else(|| "None".to_owned()),
            )
            .field("has_overlapped_rollback", &self.has_overlapped_rollback)
            .field("gc_fence", &self.gc_fence)
            .field("last_change", &self.last_change)
            .field("txn_source", &self.txn_source)
            .finish()
    }
}

verus! { // [port, T-slice]

/// [T1c] The short value of a protected rollback record (`PROTECTED_ROLLBACK_SHORT_VALUE`, one byte).
pub open spec fn protected_marker() -> Seq<u8> { seq![112u8] }

#[verifier::external_body] // [port, T1c] the constant's bytes (`b"p"`), read into a vector
pub fn protected_marker_vec() -> (r: Vec<u8>)
    ensures r@ == protected_marker()
{
    PROTECTED_ROLLBACK_SHORT_VALUE.to_vec()
}

/// [T1c] A protected rollback record (`WriteRef::is_protected`): a rollback carrying the marker.
pub open spec fn protected_ref(r: WriteRef<'_>) -> bool {
    r.write_type == WriteType::Rollback && r.short_value is Some && r.short_value.unwrap()@ == protected_marker()
}

/// [T1c] A protected rollback record, of the owned record.
pub open spec fn protected_write(w: Write) -> bool {
    w.write_type == WriteType::Rollback && w.short_value is Some && w.short_value.unwrap()@ == protected_marker()
}

impl Write {
    /// Creates a new `Write` record.
    #[inline]
    pub fn new(write_type: WriteType, start_ts: TimeStamp, short_value: Option<Value>) -> (r: Write)
        ensures r == (Write { write_type, start_ts, short_value, has_overlapped_rollback: false, gc_fence: None, last_change: LastChange::Unknown, txn_source: 0 })
    {
        Write {
            write_type,
            start_ts,
            short_value,
            has_overlapped_rollback: false,
            gc_fence: None,
            last_change: LastChange::default(),
            txn_source: 0,
        }
    }

    #[inline]
    // [port, T1c] verified: the protected marker is read through `protected_marker_vec` (the constant lives outside
    // `verus!`); the record's fields are the specification
    pub fn new_rollback(start_ts: TimeStamp, protected: bool) -> (r: Write)
        ensures
            r.write_type == WriteType::Rollback, r.start_ts == start_ts,
            r.short_value is Some <==> protected,
            protected ==> r.short_value.unwrap()@ == protected_marker(),
            !r.has_overlapped_rollback, r.gc_fence is None, r.last_change == LastChange::Unknown, r.txn_source == 0,
    {
        let short_value = if protected {
            Some(protected_marker_vec())
        } else {
            None
        };

        Write {
            write_type: WriteType::Rollback,
            start_ts,
            short_value,
            has_overlapped_rollback: false,
            gc_fence: None,
            last_change: LastChange::default(),
            txn_source: 0,
        }
    }

    #[inline]
    #[must_use]
    pub fn set_overlapped_rollback(
        mut self,
        has_overlapped_rollback: bool,
        gc_fence: Option<TimeStamp>,
    ) -> (r: Self)
        ensures r == (Write { has_overlapped_rollback, gc_fence, ..self })
    {
        self.has_overlapped_rollback = has_overlapped_rollback;
        self.gc_fence = gc_fence;
        self
    }

    #[must_use]
    pub fn set_last_change(mut self, last_change: LastChange) -> (r: Self)
        ensures r == (Write { last_change, ..self })
    {
        self.last_change = last_change;
        self
    }

    #[inline]
    #[must_use]
    pub fn set_txn_source(mut self, source: u64) -> (r: Self)
        ensures r == (Write { txn_source: source, ..self })
    {
        self.txn_source = source;
        self
    }

    #[inline]
    #[verifier::external] // [port, T-slice] not on the slice's paths
    pub fn parse_type(mut b: &[u8]) -> Result<WriteType> {
        let write_type_bytes = b
            .read_u8()
            .map_err(|_| Error::from(ErrorInner::BadFormatWrite))?;
        WriteType::from_u8(write_type_bytes).ok_or_else(|| Error::from(ErrorInner::BadFormatWrite))
    }

    #[inline]
    #[verifier::external_body] // [port, T-slice] `Option::as_deref` (unspecified by vstd); the borrowed record reads as this one
    pub fn as_ref(&self) -> (r: WriteRef<'_>)
        ensures write_ref_is(r, *self)
    {
        WriteRef {
            write_type: self.write_type,
            start_ts: self.start_ts,
            short_value: self.short_value.as_deref(),
            has_overlapped_rollback: self.has_overlapped_rollback,
            gc_fence: self.gc_fence,
            last_change: self.last_change.clone(),
            txn_source: self.txn_source,
        }
    }
}

#[derive(PartialEq, Clone)]
pub struct WriteRef<'a> {
    pub write_type: WriteType,
    pub start_ts: TimeStamp,
    pub short_value: Option<&'a [u8]>,
    /// The `commit_ts` of transactions can be non-globally-unique. But since we
    /// store Rollback records in the same CF where Commit records is, and
    /// Rollback records are saved with `user_key{start_ts}` as the internal
    /// key, the collision between Commit and Rollback records can't be avoided.
    /// In this case, we keep the Commit record, and set the
    /// `has_overlapped_rollback` flag to indicate that there's also a Rollback
    /// record. Also note that `has_overlapped_rollback` field is only necessary
    /// when the Rollback record should be protected.
    pub has_overlapped_rollback: bool,

    /// Records the next version after this version when overlapping rollback
    /// happens on an already existed commit record.
    ///
    /// See [`Write::gc_fence`] for more detail.
    pub gc_fence: Option<TimeStamp>,

    pub last_change: LastChange,
    /// The source of this txn.
    pub txn_source: u64,
}

/// [port, T-slice] a borrowed write record reads as an owned one: the same fields, the short value by bytes.
pub open spec fn write_ref_is(r: WriteRef<'_>, w: Write) -> bool {
    &&& r.write_type == w.write_type
    &&& r.start_ts == w.start_ts
    &&& (r.short_value is Some <==> w.short_value is Some)
    &&& (r.short_value is Some ==> r.short_value.unwrap()@ == w.short_value.unwrap()@)
    &&& r.has_overlapped_rollback == w.has_overlapped_rollback
    &&& r.gc_fence == w.gc_fence
    &&& r.last_change == w.last_change
    &&& r.txn_source == w.txn_source
}

impl WriteRef<'_> {
    #[verifier::external_body] // [port, T-slice] codec (trusted): the record a byte string encodes, `surface/codec.rs`
    pub fn parse(mut b: &[u8]) -> (r: Result<WriteRef<'_>>)
        ensures
            r is Ok <==> write_of(b@) is Some,
            r is Ok ==> write_ref_is(r.unwrap(), write_of(b@).unwrap()),
    {
        let write_type_bytes = b
            .read_u8()
            .map_err(|_| Error::from(ErrorInner::BadFormatWrite))?;
        let write_type = WriteType::from_u8(write_type_bytes)
            .ok_or_else(|| Error::from(ErrorInner::BadFormatWrite))?;
        let start_ts = b
            .read_var_u64()
            .map_err(|_| Error::from(ErrorInner::BadFormatWrite))?
            .into();

        let mut short_value = None;
        let mut has_overlapped_rollback = false;
        let mut gc_fence = None;
        let mut last_change_ts = TimeStamp::zero();
        let mut estimated_versions_to_last_change = 0;
        let mut txn_source = 0;

        while !b.is_empty() {
            match b
                .read_u8()
                .map_err(|_| Error::from(ErrorInner::BadFormatWrite))?
            {
                SHORT_VALUE_PREFIX => {
                    let len = b
                        .read_u8()
                        .map_err(|_| Error::from(ErrorInner::BadFormatWrite))?;
                    if b.len() < len as usize {
                        panic!(
                            "content len [{}] shorter than short value len [{}]",
                            b.len(),
                            len,
                        );
                    }
                    short_value = Some(&b[..len as usize]);
                    b = &b[len as usize..];
                }
                FLAG_OVERLAPPED_ROLLBACK => {
                    has_overlapped_rollback = true;
                }
                GC_FENCE_PREFIX => gc_fence = Some(number::decode_u64(&mut b)?.into()),
                LAST_CHANGE_PREFIX => {
                    last_change_ts = number::decode_u64(&mut b)?.into();
                    estimated_versions_to_last_change = number::decode_var_u64(&mut b)?;
                }
                TXN_SOURCE_PREFIX => {
                    txn_source = number::decode_var_u64(&mut b)?;
                }
                _ => {
                    // To support forward compatibility, all fields should be serialized in order
                    // and stop parsing if meets an unknown byte.
                    break;
                }
            }
        }

        Ok(WriteRef {
            write_type,
            start_ts,
            short_value,
            has_overlapped_rollback,
            gc_fence,
            last_change: LastChange::from_parts(last_change_ts, estimated_versions_to_last_change),
            txn_source,
        })
    }

    #[verifier::external_body] // [port, T-slice] codec (trusted): the encoding reads back as this record
    pub fn to_bytes(&self) -> (r: Vec<u8>)
        ensures write_of(r@) is Some, write_ref_is(*self, write_of(r@).unwrap()),
            r@.len() == write_bytes_len(write_of(r@).unwrap())
    {
        let mut b = Vec::with_capacity(self.pre_allocate_size());
        b.push(self.write_type.to_u8());
        b.encode_var_u64(self.start_ts.into_inner()).unwrap();
        if let Some(v) = self.short_value {
            b.push(SHORT_VALUE_PREFIX);
            b.push(v.len() as u8);
            b.extend_from_slice(v);
        }
        if self.has_overlapped_rollback {
            b.push(FLAG_OVERLAPPED_ROLLBACK);
        }
        if let Some(ts) = self.gc_fence {
            b.push(GC_FENCE_PREFIX);
            b.encode_u64(ts.into_inner()).unwrap();
        }
        if matches!(
            self.last_change,
            LastChange::NotExist | LastChange::Exist { .. }
        ) {
            let (last_change_ts, versions) = self.last_change.to_parts();
            b.push(LAST_CHANGE_PREFIX);
            b.encode_u64(last_change_ts.into_inner()).unwrap();
            b.encode_var_u64(versions).unwrap();
        }
        if self.txn_source != 0 {
            b.push(TXN_SOURCE_PREFIX);
            b.encode_var_u64(self.txn_source).unwrap();
        }
        b
    }

    #[verifier::external] // [port, T-slice] an allocation hint
    fn pre_allocate_size(&self) -> usize {
        let mut size = 1 + MAX_VAR_U64_LEN + self.has_overlapped_rollback as usize;

        if let Some(v) = &self.short_value {
            size += 2 + v.len();
        }
        if self.gc_fence.is_some() {
            size += 1 + size_of::<u64>();
        }
        if matches!(
            self.last_change,
            LastChange::NotExist | LastChange::Exist { .. }
        ) {
            size += 1 + size_of::<u64>() + MAX_VAR_U64_LEN;
        }
        if self.txn_source != 0 {
            size += 1 + MAX_VAR_U64_LEN;
        }
        size
    }

    /// Prev Conditions:
    ///   * The `Write` record `self` is referring to is the latest version
    ///     found by reading at `read_ts`
    ///   * The `read_ts` is safe, which means, it's not earlier than the
    ///     current GC safepoint.
    ///
    /// Return:
    ///   Whether the `Write` record is valid, ie. there's no GC fence or GC
    /// fence doesn't points to any other version.
    pub fn check_gc_fence_as_latest_version(&self, read_ts: TimeStamp) -> (r: bool)
        ensures r == !(self.gc_fence is Some && self.gc_fence.unwrap().0 != 0 && self.gc_fence.unwrap().0 <= read_ts.0)
    {
        // It's a valid write record if there's no GC fence or GC fence doesn't points
        // to any other version.
        // If there is a GC fence that's points to another version, there are two cases:
        // * If `gc_fence_ts > read_ts`, then since `read_ts` didn't expire the GC
        //   safepoint, so the current version must be a not-expired version or the
        //   latest version before safepoint, so it must be a valid version
        // * If `gc_fence_ts <= read_ts`, since the current version is the latest
        //   version found by reading at `read_ts`, the version at `gc_fence_ts` must be
        //   missing, so the current version must be invalid.
        if let Some(gc_fence_ts) = self.gc_fence {
            if !gc_fence_ts.is_zero() && gc_fence_ts <= read_ts {
                return false;
            }
        }

        true
    }

    #[inline]
    #[verifier::external_body] // [port, T1c] the marker compare (a closure over the constant outside `verus!`): `protected_ref`
    pub fn is_protected(&self) -> (r: bool)
        ensures r == protected_ref(*self)
    {
        self.write_type == WriteType::Rollback
            && self
                .short_value
                .as_ref()
                .map(|v| *v == PROTECTED_ROLLBACK_SHORT_VALUE)
                .unwrap_or_default()
    }

    #[inline]
    #[verifier::external_body] // [port, T-slice] `Option::map(to_owned)` (unspecified by vstd); the owned record is this one
    pub fn to_owned(&self) -> (r: Write)
        ensures write_ref_is(*self, r)
    {
        Write::new(
            self.write_type,
            self.start_ts,
            self.short_value.map(|v| v.to_owned()),
        )
        .set_overlapped_rollback(self.has_overlapped_rollback, self.gc_fence)
        .set_last_change(self.last_change.clone())
        .set_txn_source(self.txn_source)
    }
}


} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_write_type() {
        let mut tests = vec![
            (Some(LockType::Put), WriteType::Put, FLAG_PUT),
            (Some(LockType::Delete), WriteType::Delete, FLAG_DELETE),
            (Some(LockType::Lock), WriteType::Lock, FLAG_LOCK),
            (None, WriteType::Rollback, FLAG_ROLLBACK),
        ];
        for (i, (lock_type, write_type, flag)) in tests.drain(..).enumerate() {
            if let Some(lock_type) = lock_type {
                let wt = WriteType::from_lock_type(lock_type).unwrap();
                assert_eq!(
                    wt, write_type,
                    "#{}, expect from_lock_type({:?}) returns {:?}, but got {:?}",
                    i, lock_type, write_type, wt
                );
            }
            let f = write_type.to_u8();
            assert_eq!(
                f, flag,
                "#{}, expect {:?}.to_u8() returns {:?}, but got {:?}",
                i, write_type, flag, f
            );
            let wt = WriteType::from_u8(flag).unwrap();
            assert_eq!(
                wt, write_type,
                "#{}, expect from_u8({:?}) returns {:?}, but got {:?}",
                i, flag, write_type, wt
            );
        }
    }

    #[test]
    fn test_write() {
        // Test `Write::to_bytes()` and `Write::parse()` works as a pair.
        let mut writes = vec![
            Write::new(WriteType::Put, 0.into(), Some(b"short_value".to_vec())),
            Write::new(WriteType::Delete, (1 << 20).into(), None),
            Write::new_rollback((1 << 40).into(), true),
            Write::new(WriteType::Rollback, (1 << 41).into(), None),
            Write::new(WriteType::Put, 123.into(), None).set_overlapped_rollback(true, None),
            Write::new(WriteType::Put, 123.into(), None)
                .set_overlapped_rollback(true, Some(1234567.into())),
            Write::new(WriteType::Put, 456.into(), Some(b"short_value".to_vec()))
                .set_overlapped_rollback(true, None),
            Write::new(WriteType::Put, 456.into(), Some(b"short_value".to_vec()))
                .set_overlapped_rollback(true, Some(0.into())),
            Write::new(WriteType::Put, 456.into(), Some(b"short_value".to_vec()))
                .set_overlapped_rollback(true, Some(2345678.into())),
            Write::new(WriteType::Put, 456.into(), Some(b"short_value".to_vec()))
                .set_overlapped_rollback(true, Some(421397468076048385.into())),
            Write::new(WriteType::Lock, 456.into(), None)
                .set_last_change(LastChange::make_exist(345.into(), 11)),
            Write::new(WriteType::Lock, 456.into(), None).set_last_change(LastChange::NotExist),
            Write::new(WriteType::Lock, 456.into(), None).set_txn_source(1),
        ];
        for (i, write) in writes.drain(..).enumerate() {
            let v = write.as_ref().to_bytes();
            assert!(v.len() <= write.as_ref().pre_allocate_size());
            let w = WriteRef::parse(&v[..])
                .unwrap_or_else(|e| panic!("#{} parse() err: {:?}", i, e))
                .to_owned();
            assert_eq!(w, write, "#{} expect {:?}, but got {:?}", i, write, w);
            assert_eq!(Write::parse_type(&v).unwrap(), w.write_type);
        }

        // Test `Write::parse()` handles incorrect input.
        assert!(WriteRef::parse(b"").is_err());

        let lock = Write::new(WriteType::Lock, 1.into(), Some(b"short_value".to_vec()));
        let mut v = lock.as_ref().to_bytes();
        assert!(WriteRef::parse(&v[..1]).is_err());
        assert_eq!(Write::parse_type(&v).unwrap(), lock.write_type);
        // Test `Write::parse()` ignores unknown bytes.
        v.extend(b"unknown");
        let w = WriteRef::parse(&v).unwrap().to_owned();
        assert_eq!(w, lock);
    }

    #[test]
    fn test_is_protected() {
        assert!(Write::new_rollback(1.into(), true).as_ref().is_protected());
        assert!(!Write::new_rollback(2.into(), false).as_ref().is_protected());
        assert!(
            !Write::new(
                WriteType::Put,
                3.into(),
                Some(PROTECTED_ROLLBACK_SHORT_VALUE.to_vec()),
            )
            .as_ref()
            .is_protected()
        );
    }

    #[test]
    fn test_check_gc_fence() {
        // (gc_fence, read_ts, expected_result).
        let cases: Vec<(Option<u64>, u64, bool)> = vec![
            (None, 10, true),
            (None, 100, true),
            (None, u64::MAX, true),
            (Some(0), 100, true),
            (Some(0), u64::MAX, true),
            (Some(100), 50, true),
            (Some(100), 100, false),
            (Some(100), 150, false),
            (Some(100), u64::MAX, false),
        ];

        for case in cases {
            let write = Write::new(WriteType::Put, 5.into(), None)
                .set_overlapped_rollback(true, case.0.map(Into::into));

            assert_eq!(
                write
                    .as_ref()
                    .check_gc_fence_as_latest_version(case.1.into()),
                case.2
            );
        }
    }
}

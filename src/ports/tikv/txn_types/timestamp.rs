//! Port of TiKV `components/txn_types/src/timestamp.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

use std::{
    fmt,
    sync::Arc,
    time::{SystemTime, UNIX_EPOCH},
};

use crate::ports::tikv::shims::collections::HashSet;
use crate::ports::tikv::shims::tikv_util::memory::HeapSize;
use vstd::prelude::*;
use vstd::std_specs::cmp::{PartialOrdSpecImpl, OrdSpecImpl};

verus! { // [port, T-slice]

// [port, T-slice, T9-vis] the field is `pub` so that the specifications can read it; [port, T9-derive] `Ord`
// and `PartialOrd` are hand-written below with the specification the verifier needs (the derived ones have
// none); `Structural` makes `==` the specification's equality
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Hash, Structural)]
#[repr(transparent)]
pub struct TimeStamp(pub u64);

pub const TSO_PHYSICAL_SHIFT_BITS: u64 = 18;

impl TimeStamp {
    /// Create a time stamp from physical and logical components.
    #[verifier::external] // [port, T-slice] not on the slice's paths (bit arithmetic)
    pub fn compose(physical: u64, logical: u64) -> TimeStamp {
        TimeStamp((physical << TSO_PHYSICAL_SHIFT_BITS) + logical)
    }

    pub const fn zero() -> (r: TimeStamp)
        ensures r.0 == 0
    {
        TimeStamp(0)
    }

    pub const fn max() -> (r: TimeStamp)
        ensures r.0 == u64::MAX
    {
        TimeStamp(u64::MAX)
    }

    pub const fn new(ts: u64) -> (r: TimeStamp)
        ensures r.0 == ts
    {
        TimeStamp(ts)
    }

    /// Extracts physical part of a timestamp, in milliseconds.
    // [port, T1c] verified: the shift, and its bound (46 bits), by bit-vector reasoning
    pub fn physical(self) -> (r: u64)
        ensures r == self.0 >> TSO_PHYSICAL_SHIFT_BITS, r < 0x4000_0000_0000
    {
        let ghost x: u64 = self.0;
        proof { assert(x >> 18u64 < 0x4000_0000_0000u64) by (bit_vector); }
        self.0 >> TSO_PHYSICAL_SHIFT_BITS
    }

    /// Extracts logical part of a timestamp.
    #[verifier::external] // [port, T-slice] not on the slice's paths (bit arithmetic)
    pub fn logical(self) -> u64 {
        self.0 & ((1 << TSO_PHYSICAL_SHIFT_BITS) - 1)
    }

    #[must_use]
    pub fn next(self) -> (r: TimeStamp)
        requires self.0 < u64::MAX, // [port, T-slice] the original's `assert!`, as a precondition
        ensures r.0 == self.0 + 1
    {
        assert!(self.0 < u64::MAX);
        TimeStamp(self.0 + 1)
    }

    #[must_use]
    pub fn prev(self) -> (r: TimeStamp)
        requires self.0 > 0, // [port, T-slice] the original's `assert!`, as a precondition
        ensures r.0 == self.0 - 1
    {
        assert!(self.0 > 0);
        TimeStamp(self.0 - 1)
    }

    #[verifier::external] // [port, T-slice] not on the slice's paths
    pub fn incr(&mut self) -> &mut TimeStamp {
        assert!(self.0 < u64::MAX);
        self.0 += 1;
        self
    }

    #[verifier::external] // [port, T-slice] not on the slice's paths
    pub fn decr(&mut self) -> &mut TimeStamp {
        assert!(self.0 > 0);
        self.0 -= 1;
        self
    }

    pub fn is_zero(self) -> (r: bool)
        ensures r == (self.0 == 0)
    {
        self.0 == 0
    }

    pub fn is_max(self) -> (r: bool)
        ensures r == (self.0 == u64::MAX)
    {
        self.0 == u64::MAX
    }

    pub fn into_inner(self) -> (r: u64)
        ensures r == self.0
    {
        self.0
    }

    #[must_use]
    #[verifier::external] // [port, T-slice] the wall clock: a host function
    pub fn physical_now() -> u64 {
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_millis() as u64
    }
}

// [port, T-slice] vstd extends `From` with `FromSpecImpl`; the conversions are specified by their own `ensures`
impl vstd::std_specs::convert::FromSpecImpl<u64> for TimeStamp {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(ts: u64) -> TimeStamp { TimeStamp(ts) }
}

impl From<u64> for TimeStamp {
    fn from(ts: u64) -> (r: TimeStamp)
        ensures r.0 == ts
    {
        TimeStamp(ts)
    }
}

impl vstd::std_specs::convert::FromSpecImpl<&u64> for TimeStamp {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(ts: &u64) -> TimeStamp { TimeStamp(*ts) }
}

impl From<&u64> for TimeStamp {
    fn from(ts: &u64) -> (r: TimeStamp)
        ensures r.0 == *ts
    {
        TimeStamp(*ts)
    }
}

// [port, T-slice, T9-derive] the derived `PartialOrd` / `Ord` of the original, hand-written with the
// specification the verifier needs: the order of the inner `u64`
impl PartialOrdSpecImpl for TimeStamp {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &TimeStamp) -> Option<std::cmp::Ordering> {
        if self.0 < other.0 { Some(std::cmp::Ordering::Less) }
        else if self.0 == other.0 { Some(std::cmp::Ordering::Equal) }
        else { Some(std::cmp::Ordering::Greater) }
    }
}

impl OrdSpecImpl for TimeStamp {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &TimeStamp) -> std::cmp::Ordering {
        if self.0 < other.0 { std::cmp::Ordering::Less }
        else if self.0 == other.0 { std::cmp::Ordering::Equal }
        else { std::cmp::Ordering::Greater }
    }
}

impl PartialOrd for TimeStamp {
    fn partial_cmp(&self, other: &TimeStamp) -> (r: Option<std::cmp::Ordering>)
        ensures r == Some(if self.0 < other.0 { std::cmp::Ordering::Less } else if self.0 == other.0 { std::cmp::Ordering::Equal } else { std::cmp::Ordering::Greater })
    {
        Some(self.cmp(other))
    }
}

impl Ord for TimeStamp {
    fn cmp(&self, other: &TimeStamp) -> (r: std::cmp::Ordering)
        ensures r == (if self.0 < other.0 { std::cmp::Ordering::Less } else if self.0 == other.0 { std::cmp::Ordering::Equal } else { std::cmp::Ordering::Greater })
    {
        if self.0 < other.0 { std::cmp::Ordering::Less }
        else if self.0 == other.0 { std::cmp::Ordering::Equal }
        else { std::cmp::Ordering::Greater }
    }
}

} // verus!

impl HeapSize for TimeStamp {
    fn approximate_heap_size(&self) -> usize {
        self.0.approximate_heap_size()
    }
}

impl fmt::Display for TimeStamp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl crate::ports::tikv::shims::slog::Value for TimeStamp {
    fn serialize(
        &self,
        record: &crate::ports::tikv::shims::slog::Record<'_>,
        key: crate::ports::tikv::shims::slog::Key,
        serializer: &mut dyn crate::ports::tikv::shims::slog::Serializer,
    ) -> crate::ports::tikv::shims::slog::Result {
        crate::ports::tikv::shims::slog::Value::serialize(&self.0, record, key, serializer)
    }
}

const TS_SET_USE_VEC_LIMIT: usize = 8;

/// A hybrid immutable set for timestamps.
#[derive(Debug, Clone, PartialEq)]
pub enum TsSet {
    /// When the set is empty, avoid the useless cloning of Arc.
    Empty,
    /// `Vec` is suitable when the set is small or the set is barely used, and
    /// it doesn't worth converting a `Vec` into a `HashSet`.
    Vec(Arc<[TimeStamp]>),
    /// `Set` is suitable when there are many timestamps **and** it will be
    /// queried multiple times.
    Set(Arc<HashSet<TimeStamp>>),
}

verus! { // [port, T-slice]
/// [port, T-slice] `TsSet` is a host-side immutable set (an `Arc` of a slice or a `HashSet`): opaque to the
/// verifier, with `contains` specified by the set it denotes.
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTsSet(TsSet);

pub uninterp spec fn ts_set_has(s: TsSet, ts: TimeStamp) -> bool;

pub assume_specification[ TsSet::contains ](s: &TsSet, ts: TimeStamp) -> (r: bool)
    ensures r == ts_set_has(*s, ts);

/// The empty set denotes nothing (the slice's reads carry no bypass locks: `roadmap.md` §2).
pub assume_specification[ <TsSet as Default>::default ]() -> (r: TsSet)
    ensures forall|ts: TimeStamp| !ts_set_has(r, ts);
} // verus!

impl Default for TsSet {
    #[inline]
    fn default() -> TsSet {
        TsSet::Empty
    }
}

impl TsSet {
    /// Create a `TsSet` from the given vec of timestamps. It will select the
    /// proper internal collection type according to the size.
    #[inline]
    pub fn new(ts: Vec<TimeStamp>) -> Self {
        if ts.is_empty() {
            TsSet::Empty
        } else if ts.len() <= TS_SET_USE_VEC_LIMIT {
            // If there are too few elements in `ts`, use Vec directly instead of making a
            // Set.
            TsSet::Vec(ts.into())
        } else {
            TsSet::Set(Arc::new(ts.into_iter().collect()))
        }
    }

    pub fn from_u64s(ts: Vec<u64>) -> Self {
        // This conversion is safe because TimeStamp is a transparent wrapper over u64.
        Self::new(unsafe { crate::ports::tikv::shims::tikv_util::memory::vec_transmute(ts) })
    }

    pub fn vec_from_u64s(ts: Vec<u64>) -> Self {
        // This conversion is safe because TimeStamp is a transparent wrapper over u64.
        Self::vec(unsafe { crate::ports::tikv::shims::tikv_util::memory::vec_transmute(ts) })
    }

    /// Create a `TsSet` from the given vec of timestamps, but it will be forced
    /// to use `Vec` as the internal collection type. When it's sure that the
    /// set will be queried at most once, use this is better than `TsSet::new`,
    /// since both the querying on `Vec` and the conversion from `Vec` to
    /// `HashSet` is O(N).
    #[inline]
    pub fn vec(ts: Vec<TimeStamp>) -> Self {
        if ts.is_empty() {
            TsSet::Empty
        } else {
            TsSet::Vec(ts.into())
        }
    }

    /// Query whether the given timestamp is contained in the set.
    #[inline]
    pub fn contains(&self, ts: TimeStamp) -> bool {
        match self {
            TsSet::Empty => false,
            TsSet::Vec(vec) => vec.contains(&ts),
            TsSet::Set(set) => set.contains(&ts),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ports::tikv::txn_types::types::Key;

    #[test]
    fn test_ts() {
        let physical = 1568700549751;
        let logical = 108;
        let ts = TimeStamp::compose(physical, logical);
        assert_eq!(ts, 411225436913926252.into());

        let extracted_physical = ts.physical();
        assert_eq!(extracted_physical, physical);

        let extracted_logical = ts.logical();
        assert_eq!(extracted_logical, logical);
    }

    #[test]
    fn test_split_ts() {
        let k = b"k";
        let ts = TimeStamp(123);
        Key::split_on_ts_for(k).unwrap_err();
        let enc = Key::from_encoded_slice(k).append_ts(ts);
        let res = Key::split_on_ts_for(enc.as_encoded()).unwrap();
        assert_eq!(res, (k.as_ref(), ts));
    }

    #[test]
    fn test_ts_set() {
        let s = TsSet::new(vec![]);
        assert_eq!(s, TsSet::Empty);
        assert!(!s.contains(1.into()));

        let s = TsSet::vec(vec![]);
        assert_eq!(s, TsSet::Empty);

        let s = TsSet::from_u64s(vec![1, 2]);
        assert_eq!(s, TsSet::Vec(vec![1.into(), 2.into()].into()));
        assert!(s.contains(1.into()));
        assert!(s.contains(2.into()));
        assert!(!s.contains(3.into()));

        let s2 = TsSet::vec(vec![1.into(), 2.into()]);
        assert_eq!(s2, s);

        let big_ts_list: Vec<TimeStamp> =
            (0..=TS_SET_USE_VEC_LIMIT as u64).map(Into::into).collect();
        let s = TsSet::new(big_ts_list.clone());
        assert_eq!(
            s,
            TsSet::Set(Arc::new(big_ts_list.clone().into_iter().collect()))
        );
        assert!(s.contains(1.into()));
        assert!(s.contains((TS_SET_USE_VEC_LIMIT as u64).into()));
        assert!(!s.contains((TS_SET_USE_VEC_LIMIT as u64 + 1).into()));

        let s = TsSet::vec(big_ts_list.clone());
        assert_eq!(s, TsSet::Vec(big_ts_list.into()));
    }
}

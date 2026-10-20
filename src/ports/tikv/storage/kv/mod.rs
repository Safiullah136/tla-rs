//! TiKV `src/storage/kv` (`components/tikv_kv/src/lib.rs`), the subset the ported code reads through
//! (T9-subset, docs/ghost-log/tikv/port-audit.md): `Modify`, `WriteData`, `Snapshot`, `SnapshotExt`,
//! `Iterator`, `ScanMode`, the error type, `SEEK_BOUND`; the items are the pinned source's, item by item,
//! without the engine trait, the callbacks and the TLS engine (async; the scheduler's side, the host of
//! roadmap §3.6). `cursor.rs` is the pinned `cursor.rs` verbatim (seeded); `stats.rs` is the statistics
//! reduced to their counters. `Snapshot` is the host trait of roadmap §3.6 (b).
pub mod cursor;
pub mod stats;

use std::{error, fmt, num::NonZeroU64, sync::Arc};

use crate::ports::tikv::shims::error_code::{self, ErrorCode, ErrorCodeExt};
use crate::ports::tikv::shims::engine_traits::{CfName, IterOptions, MetricsExt, ReadOptions, CF_DEFAULT, CF_LOCK, CF_WRITE};
use crate::ports::tikv::shims::kvproto::{errorpb, import_sstpb::SstMeta, kvrpcpb::{self, DiskFullOpt, ExtraOp as TxnExtraOp}};
use crate::ports::tikv::shims::tikv_util::deadline::Deadline;
use crate::ports::tikv::shims::raftstore::store::TxnExt;
use crate::ports::tikv::shims::tikv_util::memory::HeapSize;
use crate::ports::tikv::txn_types::{Key, PessimisticLock, TxnExtra, Value};

pub use cursor::{Cursor, CursorBuilder};
pub use stats::{CfStatistics, FlowStatistics, Statistics};

pub type ErrorHeader = errorpb::Error;

pub const SEEK_BOUND: u64 = 8;

pub type Result<T> = std::result::Result<T, Error>;

#[derive(Debug, Clone)]
pub enum Modify {
    Delete(CfName, Key),
    Put(CfName, Key, Value),
    PessimisticLock(Key, PessimisticLock),
    // cf_name, start_key, end_key, notify_only
    DeleteRange(CfName, Key, Key, bool),
    Ingest(Box<SstMeta>),
}

impl HeapSize for Modify {
    fn approximate_heap_size(&self) -> usize {
        match self {
            Modify::Delete(_, k) => k.approximate_heap_size(),
            Modify::Put(_, k, v) => k.approximate_heap_size() + v.approximate_heap_size(),
            Modify::PessimisticLock(k, _) => k.approximate_heap_size(),
            Modify::DeleteRange(_, k1, k2, _) => k1.approximate_heap_size() + k2.approximate_heap_size(),
            Modify::Ingest(_) => 0,
        }
    }
}

impl Modify {
    pub fn size(&self) -> usize {
        let cf = match self {
            Modify::Delete(cf, _) => cf,
            Modify::Put(cf, ..) => cf,
            Modify::PessimisticLock(..) => &CF_LOCK,
            Modify::DeleteRange(..) | Modify::Ingest(_) => unreachable!(),
        };
        let cf_size = if *cf == CF_DEFAULT { 0 } else { cf.len() };
        match self {
            Modify::Delete(_, k) => cf_size + k.as_encoded().len(),
            Modify::Put(_, k, v) => cf_size + k.as_encoded().len() + v.len(),
            Modify::PessimisticLock(k, _) => cf_size + k.as_encoded().len(),
            Modify::DeleteRange(..) | Modify::Ingest(_) => unreachable!(),
        }
    }
    pub fn key(&self) -> &Key {
        match self {
            Modify::Delete(_, ref k) => k,
            Modify::Put(_, ref k, _) => k,
            Modify::PessimisticLock(ref k, _) => k,
            Modify::DeleteRange(_, ref k, ..) => k,
            Modify::Ingest(_) => unreachable!(),
        }
    }
}

#[derive(Default, Debug, Clone)]
pub struct WriteData {
    pub modifies: Vec<Modify>,
    pub extra: TxnExtra,
    pub deadline: Option<Deadline>,
    pub disk_full_opt: DiskFullOpt,
    pub avoid_batch: bool,
}

impl WriteData {
    pub fn new(modifies: Vec<Modify>, extra: TxnExtra) -> Self {
        Self {
            modifies,
            extra,
            deadline: None,
            disk_full_opt: DiskFullOpt::NotAllowedOnFull,
            avoid_batch: false,
        }
    }

    pub fn from_modifies(modifies: Vec<Modify>) -> Self {
        Self::new(modifies, TxnExtra::default())
    }

    pub fn size(&self) -> usize {
        let mut total = 0;
        for m in &self.modifies {
            total += m.size();
        }
        total
    }

    pub fn set_allowed_on_disk_almost_full(&mut self) {
        self.disk_full_opt = DiskFullOpt::AllowedOnAlmostFull
    }

    pub fn set_disk_full_opt(&mut self, level: DiskFullOpt) {
        self.disk_full_opt = level
    }

    /// Underlying engine may batch up several requests to increase throughput.
    ///
    /// If external correctness depends on isolation of requests, you may need
    /// to set this flag to true.
    pub fn set_avoid_batch(&mut self, avoid_batch: bool) {
        self.avoid_batch = avoid_batch
    }
}

/// The read side of the store: what the engine gives a command to read from, taken at one effect
/// boundary (roadmap §3.3). The host trait of §3.6 (b).
pub trait Snapshot: Sync + Send + Clone {
    type Iter: Iterator;
    type Ext<'a>: SnapshotExt where Self: 'a;

    fn get(&self, key: &Key) -> Result<Option<Value>>;
    fn get_cf(&self, cf: CfName, key: &Key) -> Result<Option<Value>>;
    fn get_cf_opt(&self, opts: ReadOptions, cf: CfName, key: &Key) -> Result<Option<Value>>;
    fn iter(&self, cf: CfName, iter_opt: IterOptions) -> Result<Self::Iter>;
    #[inline]
    fn lower_bound(&self) -> Option<&[u8]> { None }
    #[inline]
    fn upper_bound(&self) -> Option<&[u8]> { None }
    fn ext(&self) -> Self::Ext<'_>;
}

pub trait SnapshotExt {
    fn get_data_version(&self) -> Option<u64> { None }
    fn is_max_ts_synced(&self) -> bool { true }
    fn get_term(&self) -> Option<NonZeroU64> { None }
    fn get_region_id(&self) -> Option<u64> { None }
    fn get_txn_extra_op(&self) -> TxnExtraOp { TxnExtraOp::Noop }
    fn get_txn_ext(&self) -> Option<&Arc<TxnExt>> { None }
    fn in_memory_engine_hit(&self) -> bool { false }
}

pub struct DummySnapshotExt;
impl SnapshotExt for DummySnapshotExt {}

pub trait Iterator: Send + MetricsExt {
    fn next(&mut self) -> Result<bool>;
    fn prev(&mut self) -> Result<bool>;
    fn seek(&mut self, key: &Key) -> Result<bool>;
    fn seek_for_prev(&mut self, key: &Key) -> Result<bool>;
    fn seek_to_first(&mut self) -> Result<bool>;
    fn seek_to_last(&mut self) -> Result<bool>;
    fn valid(&self) -> Result<bool>;
    fn validate_key(&self, _: &Key) -> Result<()> { Ok(()) }
    fn key(&self) -> &[u8];
    fn value(&self) -> &[u8];
}

#[derive(Debug, PartialEq, Clone, Copy)]
pub enum ScanMode {
    Forward,
    Backward,
    Mixed,
}

#[derive(Debug)]
pub enum ErrorInner {
    Request(ErrorHeader),
    Timeout(std::time::Duration),
    EmptyRequest,
    KeyIsLocked(kvrpcpb::LockInfo),
    Undetermined(String),
    Other(Box<dyn error::Error + Send + Sync>),
}

impl From<ErrorHeader> for ErrorInner {
    fn from(err: ErrorHeader) -> Self { Self::Request(err) }
}

impl ErrorInner {
    pub fn maybe_clone(&self) -> Option<ErrorInner> {
        match *self {
            ErrorInner::Request(ref e) => Some(ErrorInner::Request(e.clone())),
            ErrorInner::Timeout(d) => Some(ErrorInner::Timeout(d)),
            ErrorInner::EmptyRequest => Some(ErrorInner::EmptyRequest),
            ErrorInner::KeyIsLocked(ref info) => Some(ErrorInner::KeyIsLocked(info.clone())),
            ErrorInner::Undetermined(ref msg) => Some(ErrorInner::Undetermined(msg.clone())),
            ErrorInner::Other(_) => None,
        }
    }
}

impl fmt::Display for ErrorInner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ErrorInner::Request(e) => write!(f, "{:?}", e),
            ErrorInner::Timeout(d) => write!(f, "timeout after {:?}", d),
            ErrorInner::EmptyRequest => write!(f, "an empty request"),
            ErrorInner::KeyIsLocked(info) => write!(f, "key is locked (backoff or cleanup) {:?}", info),
            ErrorInner::Undetermined(s) => write!(f, "undetermined write result {:?}", s),
            ErrorInner::Other(e) => write!(f, "unknown error {:?}", e),
        }
    }
}
impl error::Error for ErrorInner {}

#[derive(Debug)]
pub struct Error(pub Box<ErrorInner>);

impl Error {
    pub fn maybe_clone(&self) -> Option<Error> { self.0.maybe_clone().map(Error::from) }
}

impl From<ErrorInner> for Error {
    #[inline]
    fn from(e: ErrorInner) -> Self { Error(Box::new(e)) }
}

impl<T: Into<ErrorInner>> From<T> for Error {
    #[inline]
    default fn from(err: T) -> Self { let err = err.into(); err.into() }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Display::fmt(&*self.0, f) }
}
impl error::Error for Error {}

impl ErrorCodeExt for Error {
    fn error_code(&self) -> ErrorCode {
        match self.0.as_ref() {
            ErrorInner::Request(e) => e.error_code(),
            ErrorInner::KeyIsLocked(_) => error_code::storage::KEY_IS_LOCKED,
            ErrorInner::Timeout(_) => error_code::storage::TIMEOUT,
            ErrorInner::EmptyRequest => error_code::storage::EMPTY_REQUEST,
            ErrorInner::Undetermined(_) => error_code::storage::UNDETERMINED,
            ErrorInner::Other(_) => error_code::storage::UNKNOWN,
        }
    }
}

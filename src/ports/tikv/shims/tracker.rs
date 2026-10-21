//! Shim for `tracker` (T9-import): the request-type label the commands report (the enum verbatim) and the
//! tracker token; the trackers themselves (per-request timing slabs) are not here.
#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub enum RequestType {
    #[default]
    Unknown,
    KvGet,
    KvBatchGet,
    KvBatchGetCommand,
    KvScan,
    KvScanLock,
    KvPrewrite,
    KvCommit,
    KvPessimisticLock,
    KvCheckTxnStatus,
    KvCheckSecondaryLocks,
    KvCleanup,
    KvResolveLock,
    KvTxnHeartBeat,
    KvRollback,
    KvPessimisticRollback,
    KvFlashbackToVersion,
    CoprocessorDag,
    CoprocessorAnalyze,
    CoprocessorChecksum,
    KvFlush,
    KvBufferBatchGet,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct TrackerToken(pub u64);
pub const INVALID_TRACKER_TOKEN: TrackerToken = TrackerToken(u64::MAX);
impl Default for TrackerToken {
    fn default() -> Self { INVALID_TRACKER_TOKEN }
}

// [T2-3] the trackers the scheduler's sync parts touch: a no-op slab (`with_tracker` runs nothing and returns
// `None`, as upstream does for an invalid token), the TLS token, the token array of the debug lines. [T2-3b] in
// `verus!`: the verified sync parts write the tracker's fields in closures `with_tracker` takes.
use vstd::prelude::*;
verus! {
pub struct TrackerMetrics {
    pub latch_wait_nanos: u64, pub grpc_process_nanos: u64, pub scheduler_process_nanos: u64,
    pub scheduler_throttle_nanos: u64, pub block_read_nanos: u64, pub grpc_req_size: u64,
}
pub struct RequestInfo { pub request_type: RequestType, pub cid: u64 }
pub struct Tracker { pub metrics: TrackerMetrics, pub req_info: RequestInfo }
pub struct Trackers;
impl Trackers {
    #[verifier::external_body]
    pub fn with_tracker<F, T>(&self, _token: TrackerToken, _f: F) -> Option<T> where F: FnOnce(&mut Tracker) -> T { None }
}
pub exec static GLOBAL_TRACKERS: Trackers = Trackers;
#[verifier::external_body]
pub fn set_tls_tracker_token(_token: TrackerToken) {}
#[verifier::external_body]
pub fn get_tls_tracker_token() -> TrackerToken { INVALID_TRACKER_TOKEN }
} // verus!
pub struct TrackerTokenArray<'a>(pub &'a [TrackerToken]);
impl<'a> TrackerTokenArray<'a> { pub fn new(tokens: &'a [TrackerToken]) -> Self { TrackerTokenArray(tokens) } }
impl<'a> std::fmt::Debug for TrackerTokenArray<'a> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "{:?}", self.0) }
}

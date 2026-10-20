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

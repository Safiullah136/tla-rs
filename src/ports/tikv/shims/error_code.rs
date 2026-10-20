//! Shim for `error_code` (T9-import): the error-code record and the codes the ported errors map to. The
//! strings are TiKV's; they are reported, never branched on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErrorCode {
    pub code: &'static str,
    pub description: &'static str,
    pub workaround: &'static str,
}

pub trait ErrorCodeExt {
    fn error_code(&self) -> ErrorCode;
}

macro_rules! codes {
    ($mod:ident, $( $name:ident = $code:expr ),* $(,)?) => {
        pub mod $mod {
            use super::ErrorCode;
            $( pub const $name: ErrorCode = ErrorCode { code: $code, description: "", workaround: "" }; )*
        }
    };
}

codes!(storage,
    UNKNOWN = "KV:Storage:Unknown", IO = "KV:Storage:Io", TIMEOUT = "KV:Storage:Timeout", EMPTY_REQUEST = "KV:Storage:EmptyRequest",
    KEY_IS_LOCKED = "KV:Storage:KeyIsLocked", BAD_FORMAT_LOCK = "KV:Storage:BadFormatLock", BAD_FORMAT_WRITE = "KV:Storage:BadFormatWrite",
    COMMITTED = "KV:Storage:Committed", PESSIMISTIC_LOCK_ROLLED_BACK = "KV:Storage:PessimisticLockRolledBack",
    TXN_LOCK_NOT_FOUND = "KV:Storage:TxnLockNotFound", TXN_NOT_FOUND = "KV:Storage:TxnNotFound",
    LOCK_TYPE_NOT_MATCH = "KV:Storage:LockTypeNotMatch", WRITE_CONFLICT = "KV:Storage:WriteConflict",
    DEADLOCK = "KV:Storage:Deadlock", ALREADY_EXIST = "KV:Storage:AlreadyExist", DEFAULT_NOT_FOUND = "KV:Storage:DefaultNotFound",
    COMMIT_TS_EXPIRED = "KV:Storage:CommitTsExpired", KEY_VERSION = "KV:Storage:KeyVersion",
    PESSIMISTIC_LOCK_NOT_FOUND = "KV:Storage:PessimisticLockNotFound", COMMIT_TS_TOO_LARGE = "KV:Storage:CommitTsTooLarge",
    ASSERTION_FAILED = "KV:Storage:AssertionFailed", LOCK_IF_EXISTS_FAILED = "KV:Storage:LockIfExistsFailed",
    INVALID_MAX_TS_UPDATE = "KV:Storage:InvalidMaxTsUpdate", PRIMARY_MISMATCH = "KV:Storage:PrimaryMismatch",
    GENERATION_OUT_OF_ORDER = "KV:Storage:GenerationOutOfOrder", SCHED_TOO_BUSY = "KV:Storage:SchedTooBusy",
    GC_WORKER_TOO_BUSY = "KV:Storage:GcWorkerTooBusy", KEY_TOO_LARGE = "KV:Storage:KeyTooLarge",
    INVALID_CF = "KV:Storage:InvalidCf", CF_DEPRECATED = "KV:Storage:CfDeprecated", TTL_NOT_ENABLED = "KV:Storage:TtlNotEnabled",
    TTL_LEN_NOT_EQUALS_TO_PAIRS = "KV:Storage:TtlLenNotEqualsToPairs", PROTOBUF = "KV:Storage:Protobuf",
    INVALID_KEY_MODE = "KV:Storage:InvalidKeyMode", API_VERSION_NOT_MATCHED = "KV:Storage:ApiVersionNotMatched",
    UNDETERMINED = "KV:Storage:Undetermined", MVCC = "KV:Storage:Mvcc", TXN = "KV:Storage:Txn", ENGINE = "KV:Storage:Engine",
    CLOSED = "KV:Storage:Closed", DEADLINE_EXCEEDED = "KV:Storage:DeadlineExceeded", INVALID_TXN_TSO = "KV:Storage:InvalidTxnTso",
    INVALID_REQ_RANGE = "KV:Storage:InvalidReqRange", MAX_TIMESTAMP_NOT_SYNCED = "KV:Storage:MaxTimestampNotSynced",
    FLASHBACK_NOT_PREPARED = "KV:Storage:FlashbackNotPrepared", FLASHBACK_IN_PROGRESS = "KV:Storage:FlashbackInProgress",
    SCHEDULER_IS_BUSY = "KV:Storage:SchedulerIsBusy", GC_WORKER_IS_BUSY = "KV:Storage:GcWorkerIsBusy",
);
codes!(raftstore,
    UNKNOWN = "KV:Raftstore:Unknown", NOT_LEADER = "KV:Raftstore:NotLeader", STALE_COMMAND = "KV:Raftstore:StaleCommand",
    EPOCH_NOT_MATCH = "KV:Raftstore:EpochNotMatch", FLASHBACK_IN_PROGRESS = "KV:Raftstore:FlashbackInProgress",
);
codes!(codec,
    IO = "KV:Codec:Io", KEY_LENGTH = "KV:Codec:KeyLength", BAD_PADDING = "KV:Codec:BadPadding", KEY_NOT_FOUND = "KV:Codec:KeyNotFound",
    VALUE_LENGTH = "KV:Codec:ValueLength", VALUE_META = "KV:Codec:ValueMeta",
);

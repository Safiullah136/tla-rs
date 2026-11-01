//! Shim for `protobuf` (T9-import): the error type a txn error wraps (never constructed in the port).
pub mod error {
    #[derive(Debug)]
    pub struct ProtobufError(pub String);
    impl std::fmt::Display for ProtobufError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "protobuf: {}", self.0) }
    }
    impl std::error::Error for ProtobufError {}
}

/// [T3b-3] `protobuf::Message`: the one method the port calls, `compute_size` (the reply's byte count, metered); the
/// shim's messages report 0.
pub trait Message { fn compute_size(&self) -> u32 { 0 } }
impl Message for crate::ports::tikv::shims::kvproto::kvrpcpb::LockInfo {}

//! Shim for `protobuf` (T9-import): the error type a txn error wraps (never constructed in the port).
pub mod error {
    #[derive(Debug)]
    pub struct ProtobufError(pub String);
    impl std::fmt::Display for ProtobufError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "protobuf: {}", self.0) }
    }
    impl std::error::Error for ProtobufError {}
}

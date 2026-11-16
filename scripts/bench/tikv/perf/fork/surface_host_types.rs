//! [TiKV perf fork] The port's `surface/host_types.rs` reduced to what its exec code names: `DynError`, the newtype
//! the error enums' `Other` variants hold. The rest of that file is the verifier's (`external_type_specification`
//! wrappers, spec functions) and is not compiled here.
pub struct DynError(pub Box<dyn std::error::Error + Send + Sync>);
impl From<Box<dyn std::error::Error + Send + Sync>> for DynError {
    fn from(b: Box<dyn std::error::Error + Send + Sync>) -> Self { DynError(b) }
}
impl std::fmt::Debug for DynError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Debug::fmt(&self.0, f) }
}
impl std::fmt::Display for DynError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Display::fmt(&self.0, f) }
}

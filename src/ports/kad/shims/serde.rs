//! `serde`: marker traits (the kad crate derives them only under its optional `serde` feature).
pub trait Serialize {}
pub trait Deserialize<'de> {}

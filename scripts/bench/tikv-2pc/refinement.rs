#![allow(non_snake_case, unused_imports, unused_variables, dead_code)]
extern crate vstd;
#[path = "../../../src/protocol/TiKV/mod.rs"]
pub mod TiKV;
pub mod protocol { pub use crate::TiKV; }
#[path = "../../../src/ports/tikv/mod.rs"]
pub mod tikv;
pub mod ports { pub use crate::tikv; }
#[path = "witnesses.rs"]
mod witnesses;
fn main() {}

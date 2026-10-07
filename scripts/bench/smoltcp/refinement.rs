#![allow(non_snake_case, unused_imports, unused_variables, dead_code)]
extern crate vstd;
#[path = "../../../src/protocol/Smoltcp/mod.rs"]
pub mod Smoltcp;
pub mod protocol { pub use crate::Smoltcp; }
#[path = "../../../src/ports/smoltcp/mod.rs"]
pub mod smoltcp;
pub mod ports { pub use crate::smoltcp; }
#[path = "../../../src/ports/smoltcp/coupling.rs"]
pub mod coupling;
fn main() {}

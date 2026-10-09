// Port-side root: src/ports/smoltcp (the Verus port) + the shared body. Built with
// `verus --compile --no-verify -C opt-level=3`: the ghost code is erased by the toolchain that
// verifies it.
#![allow(unused_imports, dead_code, unused_variables, unused_mut, non_snake_case, unused_macros)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use vstd::prelude::*;
mod ports;
mod protocol;
#[path = "env_port.rs"]
mod env;
#[path = "bench_common.rs"]
mod common;
fn main() { common::main() }

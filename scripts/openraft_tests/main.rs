// [O6] Driver crate for openraft's unit tests against the port: the port is included under the same path
// it has in the main crate (`crate::ports::openraft`), and `--test` builds rustc's test harness over every
// `#[test]` in it (the generated test modules and the inline ones the port kept from the original).
#![allow(unused_imports, unused_attributes, unused_variables, unused_mut, dead_code, non_snake_case, unused_must_use)]
#![feature(allocator_api)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use vstd::prelude::*;

mod ports;
#[allow(non_snake_case)]
mod protocol;
mod common;

fn main() {}

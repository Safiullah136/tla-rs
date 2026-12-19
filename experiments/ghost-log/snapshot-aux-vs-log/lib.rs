//! Lamport and Merz's snapshot example (arXiv 1703.05121, Section 6) proved twice in Verus: with history,
//! prophecy and stuttering variables (`aux`), and with a ghost log (`logged`). See README.md.
#![allow(unused_imports)]
use vstd::prelude::*;

pub mod model;
pub mod logged;
pub mod aux;
pub mod r7;
pub mod snapshot_r7;

verus! {
} // verus!

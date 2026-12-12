#![allow(unused_imports)]
#![allow(unused_attributes)]
// The raft-rs port (src/ports/raftrs/shims.rs) states a vstd-style spec for
// `Vec::capacity`, whose signature names the allocator type parameter.
#![feature(allocator_api)]
#![feature(min_specialization)] // [T1a] TiKV's error conversions (`default fn from`, src/ports/tikv)
// [T-slice] TiKV matches errors with `box` patterns (src/ports/tikv/storage/txn); Verus enables `box_patterns` itself
// Logical/concrete identifiers retain their correspondence with the verified specs.
#![allow(non_snake_case)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
// [A19] raft-rs's step template (`step_contract!`, src/ports/raftrs/raw_node.rs) walks a method's contract one
// token tree per expansion; the longest contract (`RawNode::ready`) needs more than the default 128 levels.
#![recursion_limit = "512"]
#![verus::trusted]
use vstd::prelude::*;

mod common;
mod examples;
mod generated;
mod implementation;
mod ports;
mod protocol;
mod services;
mod verus_extra;
mod native_runtime;

pub use common::native::io_s::WirePacket;
pub use native_runtime::{NativeReplica, RslParameters};

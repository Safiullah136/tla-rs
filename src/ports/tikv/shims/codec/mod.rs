//! Port of TiKV `components/codec/src/lib.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2018 TiKV Project Authors. Licensed under Apache-2.0.

#![cfg_attr(test, feature(test))]
// [port, T9-import] #![allow(internal_features)]
#![feature(core_intrinsics)]
#![feature(min_specialization)]

// [port, T9-import] #[cfg(test)]
// [port, T9-import] extern crate test;  (the port links no crates)
// [port, T9-import] #[allow(unused_extern_crates)]
// [port, T9-import] extern crate tikv_alloc;  (the port links no crates)

pub mod buffer;
// [port, T9-mod] pub mod byte;  (not ported; its items come from the shims)
mod convert;
mod error;
pub mod number;

pub mod prelude {
    pub use super::{
        buffer::{BufferReader, BufferWriter},
        number::{NumberDecoder, NumberEncoder},
    };
}

pub use self::error::{Error, ErrorInner, Result};

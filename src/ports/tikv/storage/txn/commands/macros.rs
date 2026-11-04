//! Port of TiKV `src/storage/txn/commands/macros.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
macro_rules! ctx {
    () => {
        fn get_ctx(&self) -> &crate::ports::tikv::storage::Context {
            &self.ctx
        }
        fn get_ctx_mut(&mut self) -> &mut crate::ports::tikv::storage::Context {
            &mut self.ctx
        }
        fn deadline(&self) -> crate::ports::tikv::shims::tikv_util::deadline::Deadline {
            self.deadline
        }
    };
}

/// Generate the struct definition and Debug, Display methods for a passed-in
/// storage command.
///
/// Parameters:
///
/// * cmd -> Used as the type name for the generated struct. A variant of the
///   enum `storage::txns::commands::Command` must exist whose name matches the
///   value of `cmd` and which accepts one parameter whose type name matches the
///   value of `cmd`.
/// * cmd_ty -> The type of the result of executing this command.
/// * display -> Information needed to implement the `Display` trait for the
///   command.
/// * content -> The fields of the struct definition for the command.
/// * in_heap -> The fields that have heap allocation.
macro_rules! command {
    (
        $(#[$outer_doc: meta])*
        $cmd: ident:
            cmd_ty => $cmd_ty: ty,
            $(display => { $format_str: expr, ($($fields: ident$(.$sub_field:ident)?),*), })?
            content => {
                $($(#[$inner_doc:meta])* $arg: ident : $arg_ty: ty,)*
            }
            $(in_heap => { $($arg_in_heap: ident,)* })?
    ) => {
        // [port, T-slice] the command's struct is declared to the verifier (the rest of the expansion stays outside)
        ::vstd::prelude::verus! {
        $(#[$outer_doc])*
        pub struct $cmd {
            pub ctx: crate::ports::tikv::storage::Context,
            pub deadline: crate::ports::tikv::shims::tikv_util::deadline::Deadline,
            $($(#[$inner_doc])* pub $arg: $arg_ty,)*
        }
        }
        impl $cmd {
            /// Return a `TypedCommand` that encapsulates the result of executing this command.
            pub fn new(
                $($arg: $arg_ty,)*
                ctx: crate::ports::tikv::storage::Context,
            ) -> TypedCommand<$cmd_ty> {
                let execution_duration_limit = if ctx.max_execution_duration_ms == 0 {
                    crate::ports::tikv::storage::txn::scheduler::DEFAULT_EXECUTION_DURATION_LIMIT
                } else {
                    ::std::time::Duration::from_millis(ctx.max_execution_duration_ms)
                };
                let deadline = crate::ports::tikv::shims::tikv_util::deadline::Deadline::from_now(execution_duration_limit);
                Command::$cmd($cmd {
                        ctx,
                        deadline,
                        $($arg,)*
                }).into()
            }
        }

        impl crate::ports::tikv::shims::tikv_util::memory::HeapSize for $cmd {
            fn approximate_heap_size(&self) -> usize {
                0
                $(
                    $( + self.$arg_in_heap.approximate_heap_size() )*
                )?
            }
        }

        $(
        impl std::fmt::Display for $cmd {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                use crate::ports::tikv::shims::tikv_util::memory::HeapSize;
                write!(
                    f,
                    concat!($format_str, " heap_size: {}"),
                    $(
                        self.$fields$(.$sub_field())?,
                    )*
                    self.approximate_heap_size(),
                )
            }
        }
        impl std::fmt::Debug for $cmd {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(f, "{}", self)
            }
        }
        )?
    }
}

macro_rules! ts {
    ($ts:ident) => {
        fn ts(&self) -> crate::ports::tikv::txn_types::TimeStamp {
            self.$ts
        }
    };
}

macro_rules! tag {
    ($tag:ident) => {
        fn tag(&self) -> crate::ports::tikv::storage::metrics::CommandKind {
            crate::ports::tikv::storage::metrics::CommandKind::$tag
        }

        fn incr_cmd_metric(&self) {
            crate::ports::tikv::storage::metrics::KV_COMMAND_COUNTER_VEC_STATIC
                .$tag
                .inc();
        }
    };
}

macro_rules! request_type {
    ($req_type:ident) => {
        fn request_type(&self) -> crate::ports::tikv::shims::tracker::RequestType {
            crate::ports::tikv::shims::tracker::RequestType::$req_type
        }
    };
}

macro_rules! write_bytes {
    ($field:ident) => {
        fn write_bytes(&self) -> usize {
            self.$field.as_encoded().len()
        }
    };
    ($field:ident : multiple) => {
        fn write_bytes(&self) -> usize {
            self.$field.iter().map(|x| x.as_encoded().len()).sum()
        }
    };
}

macro_rules! gen_lock {
    (empty) => {
        fn gen_lock(&self) -> crate::ports::tikv::storage::txn::latch::Lock {
            crate::ports::tikv::storage::txn::latch::Lock::new::<(), _>(vec![])
        }
    };
    ($field:ident) => {
        fn gen_lock(&self) -> crate::ports::tikv::storage::txn::latch::Lock {
            crate::ports::tikv::storage::txn::latch::Lock::new(std::iter::once(&self.$field))
        }
    };
    ($field:ident : multiple) => {
        fn gen_lock(&self) -> crate::ports::tikv::storage::txn::latch::Lock {
            crate::ports::tikv::storage::txn::latch::Lock::new(&self.$field)
        }
    };
    ($field:ident : multiple $transform:tt) => {
        fn gen_lock(&self) -> crate::ports::tikv::storage::txn::latch::Lock {
            #![allow(unused_parens)]
            let keys = self.$field.iter().map($transform);
            crate::ports::tikv::storage::txn::latch::Lock::new(keys)
        }
    };
}

macro_rules! property {
    ($property:ident) => {
        fn $property(&self) -> bool {
            true
        }
    };
}

//! [O1] Dependency shims for the openraft port (roadmap §4 O1; classes T1 /
//! T9). The protocol tier reaches these external crates; the verified crate
//! is std-only, so each is replaced by the smallest surface the ported
//! sources touch, keeping every call site verbatim. Import lines are
//! re-anchored to this module by scripts/port_seed_openraft.py (counted per
//! file in the ledger).
//!
//! - `openraft_rt` (the runtime-trait crate of the pinned checkout, `rt/`):
//!   its trait files are **seeded verbatim** under `openraft_rt/` (origin
//!   `openraft-rt` in scripts/port_openraft_modules.txt); only its crate root
//!   is written here, minus the `single-threaded` feature arm.
//! - `validit` 0.2.6 and `display_more` 0.2.6 (pure, std-only): **seeded
//!   verbatim** under `validit/` and `display_more/` from the crates.io
//!   releases pinned in third_party/openraft.lock.
//! - `tracing` 0.1.40 (T1): `debug!` / `info!` / `warn!` / `error!` /
//!   `trace!` compiled out (no-ops; the arguments are pure `Display`
//!   formatting in the tier and are not evaluated). `#[tracing::instrument]`
//!   attributes are dropped by the seed script (TO2).
//! - `maplit` 1.0.2 (T1): `btreeset!` / `btreemap!`, written without the
//!   original's self-recursion (path-invoked macros cannot recurse by name).
//! - `rand` 0.10 (T1, host randomness): the `Rng` bound the runtime trait
//!   names and the one `random_range` call of the election-timeout jitter.
//! - `futures_util` 0.3 (T1): the `Stream` trait as a bound only.
//! - `anyerror` 0.1.13 (T1): `AnyError` as a message-carrying error; the
//!   original's serde / backtrace / anyhow surface is not reached.
//!
//! None of this is protocol logic.

#![allow(unused_macros)]
#![allow(unused_imports)]

pub mod openraft_rt;
/// openraft names the runtime crate `rt` in its Cargo manifest (`use rt::..` in a few files).
pub use openraft_rt as rt;
pub mod validit;
pub mod host_runtime;
pub mod verus_glue; // [O2] the panic macros of the originals, routed for verus! // [O2, T4] the runtime of the one type configuration
pub mod display_more;

pub mod tracing {
    macro_rules! trace { ($($arg:tt)*) => {} }
    macro_rules! debug { ($($arg:tt)*) => {} }
    macro_rules! info { ($($arg:tt)*) => {} }
    macro_rules! warn_ { ($($arg:tt)*) => {} }   // `warn` would be ambiguous with the builtin attribute
    macro_rules! error { ($($arg:tt)*) => {} }
    pub(crate) use {debug, error, info, trace, warn_};
}

pub mod maplit {
    macro_rules! btreemap {
        ($($key:expr => $value:expr),* $(,)?) => {{
            let mut _map = ::std::collections::BTreeMap::new();
            $( let _ = _map.insert($key, $value); )*
            _map
        }};
    }
    macro_rules! btreeset {
        ($($key:expr),* $(,)?) => {{
            let mut _set = ::std::collections::BTreeSet::new();
            $( _set.insert($key); )*
            _set
        }};
    }
    pub(crate) use {btreemap, btreeset};
}

pub mod rand {
    /// The bound `AsyncRuntime::ThreadLocalRng` names (`rand::Rng`, reduced to
    /// one source of randomness). The host's runtime supplies the generator.
    pub trait Rng {
        fn next_u64(&mut self) -> u64;
    }

    /// `rand::RngExt`, blanket-implemented for every `Rng` as in rand 0.10;
    /// `random_range` is the one method the tier calls (`engine/engine_config.rs`,
    /// a `u64` range for the election-timeout jitter).
    pub trait RngExt: Rng {
        fn random_range(&mut self, range: core::ops::Range<u64>) -> u64 {
            let width = range.end - range.start;
            range.start + self.next_u64() % width
        }
    }

    impl<R: Rng + ?Sized> RngExt for R {}
}

pub mod futures_util {
    /// `futures_util::Stream`, used as a bound in the storage traits and the
    /// runtime helpers; never driven inside the verified region.
    pub trait Stream {
        type Item;
    }

    // As in futures-core: a pinned box of a stream is a stream.
    impl<S: Stream + ?Sized> Stream for std::pin::Pin<Box<S>> {
        type Item = S::Item;
    }

    /// The two constructors the seeded boundary files call in default method
    /// bodies (`stream::iter` in `storage/v2/raft_log_reader.rs`,
    /// `stream::unfold` in `type_config/util.rs`): typed markers that carry
    /// the same `Item`, with no polling behaviour (host plumbing).
    pub mod stream {
        use std::future::Future;
        use std::marker::PhantomData;

        pub struct Iter<I>(pub I);

        pub fn iter<I: IntoIterator>(i: I) -> Iter<I::IntoIter> {
            Iter(i.into_iter())
        }

        impl<I: Iterator> super::Stream for Iter<I> {
            type Item = I::Item;
        }

        pub struct Unfold<T, F, Item>(pub T, pub F, PhantomData<Item>);

        pub fn unfold<T, F, Fut, Item>(init: T, f: F) -> Unfold<T, F, Item>
        where
            F: FnMut(T) -> Fut,
            Fut: Future<Output = Option<(Item, T)>>,
        {
            Unfold(init, f, PhantomData)
        }

        impl<T, F, Item> super::Stream for Unfold<T, F, Item> {
            type Item = Item;
        }
    }
}

pub mod futures_channel {
    /// `futures_channel::oneshot::channel`, called in the default body of
    /// `AsyncRuntime::spawn_blocking` (seeded `openraft_rt/async_runtime.rs`),
    /// host plumbing the port never runs: a one-value channel over
    /// `std::sync::mpsc` whose receiver polls by re-waking itself.
    pub mod oneshot {
        use std::future::Future;
        use std::pin::Pin;
        use std::sync::mpsc;
        use std::task::{Context, Poll};

        pub struct Sender<T>(mpsc::SyncSender<T>);
        pub struct Receiver<T>(mpsc::Receiver<T>);
        pub struct Canceled;

        pub fn channel<T>() -> (Sender<T>, Receiver<T>) {
            let (tx, rx) = mpsc::sync_channel(1);
            (Sender(tx), Receiver(rx))
        }

        impl<T> Sender<T> {
            pub fn send(self, t: T) -> Result<(), T> {
                self.0.send(t).map_err(|e| e.0)
            }
        }

        impl<T> Future for Receiver<T> {
            type Output = Result<T, Canceled>;
            fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
                match self.0.try_recv() {
                    Ok(t) => Poll::Ready(Ok(t)),
                    Err(mpsc::TryRecvError::Disconnected) => Poll::Ready(Err(Canceled)),
                    Err(mpsc::TryRecvError::Empty) => {
                        cx.waker().wake_by_ref();
                        Poll::Pending
                    }
                }
            }
        }
    }
}

pub mod metrics {
    //! Metrics compiled out (T1): the two recorders the lifted `raft_core`
    //! decisions call. `RuntimeStats` keeps the original's method names
    //! (`core/runtime_stats/runtime_stats.rs:162,166,176`), whose bodies are
    //! already empty without the `runtime-stats` feature; `MetricsRecorder`
    //! is the trait of `metrics/metrics_recorder.rs` reduced to the methods
    //! the lifted code calls.
    use std::marker::PhantomData;

    use crate::ports::openraft::RaftTypeConfig;
    use crate::ports::openraft::core::NotificationName;
    use crate::ports::openraft::core::stage::Stage;
    use crate::ports::openraft::type_config::alias::InstantOf;

    pub struct RuntimeStats(PhantomData<()>);

    impl Default for RuntimeStats {
        fn default() -> Self {
            Self(PhantomData)
        }
    }

    impl RuntimeStats {
        pub fn record_notification(&mut self, _name: NotificationName) {}

        pub fn record_log_stage_now(&mut self, _stage: Stage, _index: u64) {}

        pub fn record_log_stage(&mut self, _stage: Stage, _index: u64, _now: InstantOf) {}
    }

    pub trait MetricsRecorder: Send + Sync {
        fn record_write_batch(&self, _entry_count: u64) {}
        fn increment_append(&self) {}
        fn increment_heartbeat(&self) {}
    }

    /// [O2 step 5] The carrier's `Option<Arc<dyn MetricsRecorder>>` behind a host newtype: Verus has no
    /// trait objects, so the carrier holds this type (opaque to Verus) and calls its three methods
    /// through `verus_glue` specifications.
    pub struct HostMetricsRecorder(pub std::sync::Arc<dyn MetricsRecorder>);

    impl HostMetricsRecorder {
        pub fn record_write_batch(&self, entry_count: u64) { self.0.record_write_batch(entry_count) }
        pub fn increment_append(&self) { self.0.increment_append() }
        pub fn increment_heartbeat(&self) { self.0.increment_heartbeat() }
    }

    /// [O4-8] `core/shared_replicate_batch.rs`'s histogram of replication batch sizes, compiled out (T1): the
    /// replication context holds one and the stream records each batch size into it.
    #[derive(Debug, Clone, Default)]
    pub struct SharedReplicateBatch(PhantomData<()>);

    impl SharedReplicateBatch {
        pub fn record(&self, _value: u64) {}
    }
}

pub mod peel_off {
    //! `peel-off` 0.1.0 `src/lib.rs:3-20`, verbatim (the trait and its `Result`
    //! impl; the crate is `no_std` and has no other items).
    pub trait Peel {
        type Peeled;
        type Residual;
        fn peel(self) -> Result<Self::Residual, Self::Peeled>;
    }
    impl<T, E: Peel> Peel for Result<T, E> {
        type Peeled = E::Peeled;
        type Residual = Result<T, E::Residual>;
        fn peel(self) -> Result<Self::Residual, Self::Peeled> {
            match self {
                Ok(v) => Ok(Ok(v)),
                Err(e) => match e.peel() {
                    Ok(residual) => Ok(Err(residual)),
                    Err(peeled) => Err(peeled),
                },
            }
        }
    }
}

pub mod anyerror {
    use std::error::Error;
    use std::fmt;

    /// `anyerror::AnyError` as the tier uses it: built from an error (`new`) or
    /// a message (`error`), displayed, and carried as a `dyn Error`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct AnyError {
        msg: String,
    }

    impl AnyError {
        pub fn new<E: Error + ?Sized>(e: &E) -> Self {
            Self { msg: e.to_string() }
        }

        pub fn error<T: ToString>(msg: T) -> Self {
            Self { msg: msg.to_string() }
        }
    }

    impl fmt::Display for AnyError {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(&self.msg)
        }
    }

    impl Error for AnyError {}

    /// `anyerror::backtrace_str`: backtraces are a feature of the original crate
    /// that is off here.
    pub fn backtrace_str() -> Option<String> {
        None
    }
}

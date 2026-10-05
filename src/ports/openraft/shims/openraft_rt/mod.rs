//! [O1] Crate root of the openraft-rt shim (port's own): mirrors `rt/src/lib.rs`
//! of the pinned checkout. The trait files are seeded verbatim by
//! scripts/port_seed_openraft.py; `task_local`, `deterministic_rng` and
//! `testing` are not reached by the tier. The `threaded` module is the
//! `cfg(not(feature = "single-threaded"))` arm of the original, verbatim.
pub mod async_runtime;
pub mod instant;
pub mod mpsc;
pub mod mutex;
pub mod oneshot;
pub mod watch;

pub use async_runtime::AsyncRuntime;
pub use instant::Instant;
pub use mpsc::Mpsc;
pub use mpsc::MpscReceiver;
pub use mpsc::MpscSender;
pub use mpsc::MpscWeakSender;
pub use mpsc::SendError;
pub use mpsc::TryRecvError;
pub use mutex::Mutex;
pub use mutex::OwnedGuard;
pub use oneshot::Oneshot;
pub use oneshot::OneshotSender;
pub use threaded::BoxAny;
pub use threaded::BoxAsyncOnceMut;
pub use threaded::BoxFuture;
pub use threaded::BoxIterator;
pub use threaded::BoxMaybeAsyncOnceMut;
pub use threaded::BoxOnce;
pub use threaded::BoxStream;
pub use threaded::OptionalSend;
pub use threaded::OptionalSync;
pub use watch::RecvError;
pub use watch::Watch;
pub use watch::WatchReceiver;
pub use watch::WatchSender;

mod threaded {
    use std::any::Any;
    use std::future::Future;
    use std::pin::Pin;

    use crate::ports::openraft::shims::futures_util::Stream;

    pub trait OptionalSend: Send {}
    impl<T: Send + ?Sized> OptionalSend for T {}

    pub trait OptionalSync: Sync {}
    impl<T: Sync + ?Sized> OptionalSync for T {}

    pub type BoxIterator<'a, T> = Box<dyn Iterator<Item = T> + Send + 'a>;
    pub type BoxFuture<'a, T = ()> = Pin<Box<dyn Future<Output = T> + Send + 'a>>;
    pub type BoxStream<'a, T> = Pin<Box<dyn Stream<Item = T> + Send + 'a>>;
    pub type BoxAsyncOnceMut<'a, A, T = ()> = Box<dyn FnOnce(&mut A) -> BoxFuture<T> + Send + 'a>;
    pub type BoxMaybeAsyncOnceMut<'a, A, T = ()> = Box<dyn FnOnce(&mut A) -> Option<BoxFuture<T>> + Send + 'a>;
    pub type BoxOnce<'a, A, T = ()> = Box<dyn FnOnce(&A) -> T + Send + 'a>;
    pub type BoxAny = Box<dyn Any + Send>;
}

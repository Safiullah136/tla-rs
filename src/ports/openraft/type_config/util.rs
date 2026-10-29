//! Port of openraft `openraft/src/type_config/util.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::future::Future;
use std::io;
use std::time::Duration;

use crate::ports::openraft::shims::futures_util::Stream;

use crate::ports::openraft::Instant;
use crate::ports::openraft::OptionalSend;
use crate::ports::openraft::OptionalSync;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::async_runtime::Mpsc;
use crate::ports::openraft::async_runtime::MpscReceiver;
use crate::ports::openraft::async_runtime::Oneshot;
use crate::ports::openraft::async_runtime::mutex::Mutex;
use crate::ports::openraft::async_runtime::watch::Watch;
use crate::ports::openraft::errors::ErrorSource;
use crate::ports::openraft::type_config::AsyncRuntime;
use crate::ports::openraft::type_config::alias::AsyncRuntimeOf;
use crate::ports::openraft::type_config::alias::ErrorSourceOf;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::JoinHandleOf;
use crate::ports::openraft::type_config::alias::MpscOf;
use crate::ports::openraft::type_config::alias::MpscReceiverOf;
use crate::ports::openraft::type_config::alias::MpscSenderOf;
use crate::ports::openraft::type_config::alias::MutexOf;
use crate::ports::openraft::type_config::alias::OneshotOf;
use crate::ports::openraft::type_config::alias::OneshotReceiverOf;
use crate::ports::openraft::type_config::alias::OneshotSenderOf;
use crate::ports::openraft::type_config::alias::SleepOf;
use crate::ports::openraft::type_config::alias::TimeoutOf;
use crate::ports::openraft::type_config::alias::WatchOf;
use crate::ports::openraft::type_config::alias::WatchReceiverOf;
use crate::ports::openraft::type_config::alias::WatchSenderOf;

/// Collection of utility methods to `RaftTypeConfig` function.
pub trait TypeConfigExt: RaftTypeConfig {
    // Time related methods

    /// Returns the current time.
    #[track_caller]
    fn now() -> InstantOf {
        InstantOf::now()
    }

    /// Wait until `duration` has elapsed.
    #[track_caller]
    fn sleep(duration: Duration) -> SleepOf {
        AsyncRuntimeOf::sleep(duration)
    }

    /// Yield control back to the async runtime, allowing other tasks to run.
    ///
    /// This is useful for long-running computations that want to avoid
    /// starving other tasks. The default implementation sleeps for 1 nanosecond
    /// to ensure the runtime actually yields (some runtimes may optimize
    /// zero-duration sleep as a no-op).
    #[track_caller]
    fn yield_now() -> SleepOf {
        AsyncRuntimeOf::sleep(Duration::from_nanos(1))
    }

    /// Wait until `deadline` is reached.
    #[track_caller]
    fn sleep_until(deadline: InstantOf) -> SleepOf {
        AsyncRuntimeOf::sleep_until(deadline)
    }

    /// Require a [`Future`] to complete before the specified duration has elapsed.
    #[track_caller]
    fn timeout<R, F: Future<Output = R> + OptionalSend>(duration: Duration, future: F) -> TimeoutOf<R, F> {
        AsyncRuntimeOf::timeout(duration, future)
    }

    /// Require a [`Future`] to complete before the specified instant in time.
    #[track_caller]
    fn timeout_at<R, F: Future<Output = R> + OptionalSend>(
        deadline: InstantOf,
        future: F,
    ) -> TimeoutOf<R, F> {
        AsyncRuntimeOf::timeout_at(deadline, future)
    }

    // Synchronization methods

    /// Creates a new one-shot channel for sending single values.
    ///
    /// This is just a wrapper of
    /// [`AsyncRuntime::Oneshot::channel()`](`crate::ports::openraft::async_runtime::Oneshot::channel`).
    #[track_caller]
    fn oneshot<T>() -> (OneshotSenderOf<T>, OneshotReceiverOf<T>)
    where T: OptionalSend {
        OneshotOf::channel()
    }

    /// Creates a mpsc channel for communicating between asynchronous
    /// tasks with backpressure.
    ///
    /// This is just a wrapper of
    /// [`AsyncRuntime::Mpsc::channel()`](`crate::ports::openraft::async_runtime::Mpsc::channel`).
    #[track_caller]
    fn mpsc<T>(buffer: usize) -> (MpscSenderOf<T>, MpscReceiverOf<T>)
    where T: OptionalSend {
        MpscOf::channel(buffer)
    }

    /// Converts an mpsc receiver into a [`Stream`].
    ///
    /// This is useful for passing receiver data to streaming APIs
    /// in a runtime-agnostic way.
    fn mpsc_to_stream<T>(rx: MpscReceiverOf<T>) -> impl Stream<Item = T>
    where T: OptionalSend {
        crate::ports::openraft::shims::futures_util::stream::unfold(rx, |mut rx| async move {
            let item = MpscReceiver::recv(&mut rx).await?;
            Some((item, rx))
        })
    }

    /// Creates a watch channel for watching for changes to a value from multiple
    /// points in the code base.
    ///
    /// This is just a wrapper of
    /// [`AsyncRuntime::Watch::channel()`](`crate::ports::openraft::async_runtime::Watch::channel`).
    #[track_caller]
    fn watch_channel<T>(init: T) -> (WatchSenderOf<T>, WatchReceiverOf<T>)
    where T: OptionalSend + OptionalSync {
        WatchOf::channel(init)
    }

    /// Creates a Mutex lock.
    ///
    /// This is just a wrapper of
    /// [`AsyncRuntime::Mutex::new()`](`crate::ports::openraft::async_runtime::Mutex::new`).
    #[track_caller]
    fn mutex<T>(value: T) -> MutexOf<T>
    where T: OptionalSend + 'static {
        MutexOf::<T>::new(value)
    }

    // Task methods

    /// Spawn a new task.
    #[track_caller]
    fn spawn<T>(future: T) -> JoinHandleOf<T::Output>
    where
        T: Future + OptionalSend + 'static,
        T::Output: OptionalSend + 'static,
    {
        AsyncRuntimeOf::spawn(future)
    }

    /// Create a runtime and run the given future to completion.
    ///
    /// This is a convenience method for testing. It creates a runtime with
    /// default configuration and runs the future on it.
    ///
    /// This runs synchronously on the current thread, so `Send` is not required.
    #[track_caller]
    fn run<F, T>(future: F) -> T
    where
        F: Future<Output = T>,
        T: OptionalSend,
    {
        <AsyncRuntimeOf as AsyncRuntime>::run(future)
    }

    /// Run a blocking function on a separate thread.
    ///
    /// This is a convenience wrapper for
    /// [`AsyncRuntime::spawn_blocking()`](`crate::ports::openraft::AsyncRuntime::spawn_blocking`).
    #[track_caller]
    fn spawn_blocking<F, T>(f: F) -> impl Future<Output = Result<T, io::Error>> + Send
    where
        F: FnOnce() -> T + Send + 'static,
        T: Send + 'static,
    {
        AsyncRuntimeOf::spawn_blocking(f)
    }

    // Error methods

    /// Create an error source from a string message.
    ///
    /// This is a convenience wrapper for [`ErrorSource::from_string`].
    fn err_from_string(msg: impl ToString) -> ErrorSourceOf {
        ErrorSourceOf::from_string(msg)
    }

    /// Create an error source from an error reference.
    ///
    /// This is a convenience wrapper for [`ErrorSource::from_error`].
    fn err_from_error<E: std::error::Error + 'static>(e: &E) -> ErrorSourceOf {
        ErrorSourceOf::from_error(e)
    }
}

impl<T> TypeConfigExt for T where T: RaftTypeConfig {}

#[cfg(any())]   // [O6] upstream test not run in the port: needs the tokio runtime (`run`, `spawn`, channels)
mod tests {
    use crate::ports::openraft::type_config_impl::C;

    use crate::ports::openraft::shims::futures_util::StreamExt;
    use crate::ports::openraft::shims::host_runtime::HostRuntime as TokioRuntime;

    use crate::ports::openraft::OptionalSend;
    use crate::ports::openraft::RaftTypeConfig;
    use crate::ports::openraft::async_runtime::MpscSender;
    use crate::ports::openraft::type_config::TypeConfigExt;

    #[derive(Debug, Clone, Copy, Default, Eq, PartialEq, Ord, PartialOrd)]
    pub(crate) struct C {}

    impl RaftTypeConfig for C {
        type D = u64;
        type R = ();
        type NodeId = u64;
        type Node = ();
        type Term = u64;
        type LeaderId = crate::ports::openraft::impls::leader_id_adv::LeaderId<u64, u64>;
        type Vote = crate::ports::openraft::Vote<Self::LeaderId>;
        type Payload = crate::ports::openraft::EntryPayload<Self::D, Self::NodeId, Self::Node>;
        type Entry = crate::ports::openraft::Entry<<Self::LeaderId as crate::ports::openraft::vote::RaftLeaderId>::Committed, Self::Payload>;
        type AsyncRuntime = TokioRuntime;
        type Responder<T>
            = crate::ports::openraft::impls::OneshotResponder<T>
        where T: OptionalSend + 'static;
        type Batch<T>
            = crate::ports::openraft::impls::InlineBatch<T>
        where T: OptionalSend + 'static;
        type ErrorSource = crate::ports::openraft::shims::anyerror::AnyError;
    }

    #[test]
    fn test_mpsc_to_stream() {
        C::run(async {
            let (tx, rx) = C::mpsc::<u64>(16);
            let stream = C::mpsc_to_stream(rx);
            crate::ports::openraft::shims::futures_util::pin_mut!(stream);

            // Send items
            tx.send(1).await.unwrap();
            tx.send(2).await.unwrap();
            tx.send(3).await.unwrap();
            drop(tx); // Close sender

            // Receive from stream
            let mut received = vec![];
            while let Some(item) = stream.next().await {
                received.push(item);
            }

            assert_eq!(received, vec![1, 2, 3]);
        });
    }

    #[test]
    fn test_mpsc_to_stream_empty() {
        C::run(async {
            let (tx, rx) = C::mpsc::<u64>(16);
            let stream = C::mpsc_to_stream(rx);
            crate::ports::openraft::shims::futures_util::pin_mut!(stream);

            // Close sender immediately
            drop(tx);

            // Stream should be empty
            let item = stream.next().await;
            assert!(item.is_none());
        });
    }

    /// Ensure the returned stream is 'static
    fn _assert_static<T: 'static>(_: T) {}

    #[test]
    fn test_mpsc_to_stream_is_static() {
        let (_, rx) = C::mpsc::<u64>(16);
        let stream = C::mpsc_to_stream(rx);
        _assert_static(stream);
    }
}

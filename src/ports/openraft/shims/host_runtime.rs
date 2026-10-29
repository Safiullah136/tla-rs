//! [O2, T4] The host runtime of the one type configuration (`type_config_impl.rs`):
//! std-based stand-ins for the runtime traits of `shims/openraft_rt`. The verified
//! region never drives them (host plumbing: timers, channels, tasks); the futures
//! here complete at once or never. `block_on` polls with a no-op waker.

use std::fmt;
use std::future::Future;
use std::marker::PhantomData;
use std::ops::{Add, AddAssign, Deref, DerefMut, Sub, SubAssign};
use std::pin::Pin;
use std::sync::mpsc as std_mpsc;
use std::sync::{Arc, Mutex as StdMutex, RwLock, RwLockReadGuard};
use std::task::{Context, Poll};
use std::time::Duration;

use crate::ports::openraft::OptionalSend;
use crate::ports::openraft::OptionalSync;
use crate::ports::openraft::shims::openraft_rt::async_runtime::AsyncRuntime;
use crate::ports::openraft::shims::openraft_rt::instant::Instant;
use crate::ports::openraft::shims::openraft_rt::mpsc::{Mpsc, MpscReceiver, MpscSender, MpscWeakSender, SendError, TryRecvError};
use crate::ports::openraft::shims::openraft_rt::mutex::Mutex;
use crate::ports::openraft::shims::openraft_rt::oneshot::{Oneshot, OneshotSender};
use crate::ports::openraft::shims::openraft_rt::watch::{RecvError, SendError as WatchSendError, Watch, WatchReceiver, WatchSender};
use crate::ports::openraft::shims::rand::Rng;

#[derive(Debug, Clone, Copy, Default)]
pub struct HostRuntime;

/// A future that never completes (`Send + Sync + Unpin` whatever `T` is).
pub struct Never<T>(PhantomData<fn() -> T>);

impl<T> Never<T> {
    fn new() -> Self {
        Never(PhantomData)
    }
}

impl<T> Future for Never<T> {
    type Output = T;
    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<T> {
        Poll::Pending
    }
}

#[derive(Debug, Clone, Copy)]
pub struct HostJoinError;
impl fmt::Display for HostJoinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "host join error")
    }
}

#[derive(Debug, Clone, Copy)]
pub struct HostTimeoutError;
impl fmt::Display for HostTimeoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "host timeout")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct HostInstant(std::time::Instant);

impl Add<Duration> for HostInstant {
    type Output = HostInstant;
    fn add(self, d: Duration) -> HostInstant {
        HostInstant(self.0 + d)
    }
}
impl AddAssign<Duration> for HostInstant {
    fn add_assign(&mut self, d: Duration) {
        self.0 += d;
    }
}
impl Sub<Duration> for HostInstant {
    type Output = HostInstant;
    fn sub(self, d: Duration) -> HostInstant {
        HostInstant(self.0 - d)
    }
}
impl Sub<HostInstant> for HostInstant {
    type Output = Duration;
    fn sub(self, other: HostInstant) -> Duration {
        self.0.saturating_duration_since(other.0)
    }
}
impl SubAssign<Duration> for HostInstant {
    fn sub_assign(&mut self, d: Duration) {
        self.0 -= d;
    }
}
impl Instant for HostInstant {
    fn now() -> Self {
        HostInstant(std::time::Instant::now())
    }
}

/// A linear-congruential generator seeded from the clock (host randomness).
pub struct HostRng(u64);
impl Rng for HostRng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
}

// ---- mpsc over std::sync::mpsc ----

pub struct HostMpsc;
pub struct HostMpscSender<T>(std_mpsc::SyncSender<T>);
pub struct HostMpscReceiver<T>(Arc<StdMutex<std_mpsc::Receiver<T>>>);
pub struct HostMpscWeakSender<T>(std_mpsc::SyncSender<T>);

impl<T> Clone for HostMpscSender<T> {
    fn clone(&self) -> Self {
        HostMpscSender(self.0.clone())
    }
}
impl<T> Clone for HostMpscWeakSender<T> {
    fn clone(&self) -> Self {
        HostMpscWeakSender(self.0.clone())
    }
}

impl Mpsc for HostMpsc {
    type Sender<T: OptionalSend> = HostMpscSender<T>;
    type Receiver<T: OptionalSend> = HostMpscReceiver<T>;
    type WeakSender<T: OptionalSend> = HostMpscWeakSender<T>;
    fn channel<T: OptionalSend>(buffer: usize) -> (Self::Sender<T>, Self::Receiver<T>) {
        let (tx, rx) = std_mpsc::sync_channel(if buffer == 0 { 1 } else { buffer });
        (HostMpscSender(tx), HostMpscReceiver(Arc::new(StdMutex::new(rx))))
    }
}

impl<T: OptionalSend> MpscSender<HostMpsc, T> for HostMpscSender<T> {
    fn send(&self, msg: T) -> impl Future<Output = Result<(), SendError<T>>> + OptionalSend {
        let r = self.0.send(msg).map_err(|e| SendError(e.0));
        async move { r }
    }
    fn downgrade(&self) -> HostMpscWeakSender<T> {
        HostMpscWeakSender(self.0.clone())
    }
}

impl<T: OptionalSend> MpscReceiver<T> for HostMpscReceiver<T> {
    fn recv(&mut self) -> impl Future<Output = Option<T>> + OptionalSend {
        let r = match self.0.lock() {
            Ok(g) => g.try_recv().ok(),
            Err(_) => None,
        };
        async move { r }
    }
    fn try_recv(&mut self) -> Result<T, TryRecvError> {
        match self.0.lock() {
            Ok(g) => g.try_recv().map_err(|e| match e {
                std_mpsc::TryRecvError::Empty => TryRecvError::Empty,
                std_mpsc::TryRecvError::Disconnected => TryRecvError::Disconnected,
            }),
            Err(_) => Err(TryRecvError::Disconnected),
        }
    }
}

impl<T: OptionalSend> MpscWeakSender<HostMpsc, T> for HostMpscWeakSender<T> {
    fn upgrade(&self) -> Option<HostMpscSender<T>> {
        Some(HostMpscSender(self.0.clone()))
    }
}

// ---- watch over a shared RwLock ----

pub struct HostWatch;
pub struct HostWatchSender<T>(Arc<RwLock<T>>);
pub struct HostWatchReceiver<T>(Arc<RwLock<T>>);

impl<T> Clone for HostWatchSender<T> {
    fn clone(&self) -> Self {
        HostWatchSender(self.0.clone())
    }
}
impl<T> Clone for HostWatchReceiver<T> {
    fn clone(&self) -> Self {
        HostWatchReceiver(self.0.clone())
    }
}

fn read_guard<T>(l: &RwLock<T>) -> RwLockReadGuard<'_, T> {
    match l.read() {
        Ok(g) => g,
        Err(e) => e.into_inner(),
    }
}

impl Watch for HostWatch {
    type Sender<T: OptionalSend + OptionalSync> = HostWatchSender<T>;
    type Receiver<T: OptionalSend + OptionalSync> = HostWatchReceiver<T>;
    type Ref<'a, T: OptionalSend + 'a> = RwLockReadGuard<'a, T>;
    fn channel<T: OptionalSend + OptionalSync>(init: T) -> (Self::Sender<T>, Self::Receiver<T>) {
        let a = Arc::new(RwLock::new(init));
        (HostWatchSender(a.clone()), HostWatchReceiver(a))
    }
}

impl<T: OptionalSend + OptionalSync> WatchSender<HostWatch, T> for HostWatchSender<T> {
    fn send(&self, value: T) -> Result<(), WatchSendError<T>> {
        match self.0.write() {
            Ok(mut g) => {
                *g = value;
                Ok(())
            }
            Err(_) => Err(WatchSendError(value)),
        }
    }
    fn send_if_modified<F>(&self, modify: F) -> bool
    where F: FnOnce(&mut T) -> bool {
        match self.0.write() {
            Ok(mut g) => modify(&mut g),
            Err(_) => false,
        }
    }
    fn borrow_watched(&self) -> RwLockReadGuard<'_, T> {
        read_guard(&self.0)
    }
    fn subscribe(&self) -> HostWatchReceiver<T> {
        HostWatchReceiver(self.0.clone())
    }
}

impl<T: OptionalSend + OptionalSync> WatchReceiver<HostWatch, T> for HostWatchReceiver<T> {
    async fn changed(&mut self) -> Result<(), RecvError> {
        Ok(())
    }
    fn borrow_watched(&self) -> RwLockReadGuard<'_, T> {
        read_guard(&self.0)
    }
    fn borrow_and_update(&mut self) -> RwLockReadGuard<'_, T> {
        read_guard(&self.0)
    }
}

// ---- oneshot over a one-slot std channel ----

pub struct HostOneshot;
pub struct HostOneshotSender<T>(std_mpsc::SyncSender<T>);
pub struct HostOneshotReceiver<T>(StdMutex<std_mpsc::Receiver<T>>);

#[derive(Debug, Clone, Copy)]
pub struct HostCanceled;
impl fmt::Display for HostCanceled {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "oneshot canceled")
    }
}
impl std::error::Error for HostCanceled {}

impl Oneshot for HostOneshot {
    type Sender<T: OptionalSend> = HostOneshotSender<T>;
    type Receiver<T: OptionalSend> = HostOneshotReceiver<T>;
    type ReceiverError = HostCanceled;
    fn channel<T>() -> (Self::Sender<T>, Self::Receiver<T>)
    where T: OptionalSend {
        let (tx, rx) = std_mpsc::sync_channel(1);
        (HostOneshotSender(tx), HostOneshotReceiver(StdMutex::new(rx)))
    }
}

impl<T: OptionalSend> OneshotSender<T> for HostOneshotSender<T> {
    fn send(self, t: T) -> Result<(), T> {
        self.0.send(t).map_err(|e| e.0)
    }
}

/// [O6] Test support: tokio's `oneshot::Receiver::try_recv`, which openraft's unit tests use to poll a reply.
#[cfg(test)]
impl<T> HostOneshotReceiver<T> {
    pub fn try_recv(&mut self) -> Result<T, std_mpsc::TryRecvError> {
        match self.0.lock() {
            Ok(g) => g.try_recv(),
            Err(_) => Err(std_mpsc::TryRecvError::Disconnected),
        }
    }
}

impl<T> Future for HostOneshotReceiver<T> {
    type Output = Result<T, HostCanceled>;
    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let r = match self.0.lock() {
            Ok(g) => g.try_recv(),
            Err(_) => Err(std_mpsc::TryRecvError::Disconnected),
        };
        match r {
            Ok(t) => Poll::Ready(Ok(t)),
            Err(std_mpsc::TryRecvError::Disconnected) => Poll::Ready(Err(HostCanceled)),
            Err(std_mpsc::TryRecvError::Empty) => {
                cx.waker().wake_by_ref();
                Poll::Pending
            }
        }
    }
}

// ---- mutex: a plain lock whose guard is sendable (the lock is never contended here) ----

pub struct HostMutex<T>(std::cell::UnsafeCell<T>);
// The guard hands out the cell's content; nothing in the port runs two tasks on one
// mutex (the host does not run), so the lock is a formality kept for the trait.
unsafe impl<T: Send> Send for HostMutex<T> {}
unsafe impl<T: Send> Sync for HostMutex<T> {}

pub struct HostGuard<'a, T>(&'a HostMutex<T>);
unsafe impl<'a, T: Send> Send for HostGuard<'a, T> {}
impl<'a, T> Deref for HostGuard<'a, T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &*self.0 .0.get() }
    }
}
impl<'a, T> DerefMut for HostGuard<'a, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.0 .0.get() }
    }
}

impl<T: OptionalSend + 'static> Mutex<T> for HostMutex<T> {
    type Guard<'a>
        = HostGuard<'a, T>
    where Self: 'a;
    fn new(value: T) -> Self {
        HostMutex(std::cell::UnsafeCell::new(value))
    }
    fn lock(&self) -> impl Future<Output = Self::Guard<'_>> + OptionalSend {
        let g = HostGuard(self);
        async move { g }
    }
}

// ---- the runtime ----

impl AsyncRuntime for HostRuntime {
    type JoinError = HostJoinError;
    type JoinHandle<T: OptionalSend + 'static> = Never<Result<T, HostJoinError>>;
    type Sleep = Never<()>;
    type Instant = HostInstant;
    type TimeoutError = HostTimeoutError;
    type Timeout<R, T: Future<Output = R> + OptionalSend> = Never<Result<R, HostTimeoutError>>;
    type ThreadLocalRng = HostRng;

    fn spawn<T>(_future: T) -> Self::JoinHandle<T::Output>
    where
        T: Future + OptionalSend + 'static,
        T::Output: OptionalSend + 'static,
    {
        Never::new()
    }
    fn sleep(_duration: Duration) -> Self::Sleep {
        Never::new()
    }
    fn sleep_until(_deadline: Self::Instant) -> Self::Sleep {
        Never::new()
    }
    fn timeout<R, F: Future<Output = R> + OptionalSend>(_duration: Duration, _future: F) -> Self::Timeout<R, F> {
        Never::new()
    }
    fn timeout_at<R, F: Future<Output = R> + OptionalSend>(_deadline: Self::Instant, _future: F) -> Self::Timeout<R, F> {
        Never::new()
    }
    fn is_panic(_join_error: &Self::JoinError) -> bool {
        false
    }
    fn thread_rng() -> Self::ThreadLocalRng {
        let seed = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos() as u64)
            .unwrap_or(0x9E3779B97F4A7C15);
        HostRng(seed | 1)
    }

    type Mpsc = HostMpsc;
    type Watch = HostWatch;
    type Oneshot = HostOneshot;
    type Mutex<T: OptionalSend + 'static> = HostMutex<T>;

    fn new(_threads: usize) -> Self {
        HostRuntime
    }
    fn block_on<F, T>(&mut self, future: F) -> T
    where
        F: Future<Output = T>,
        T: OptionalSend,
    {
        let mut fut = Box::pin(future);
        let waker = std::task::Waker::noop();
        let mut cx = Context::from_waker(waker);
        loop {
            if let Poll::Ready(v) = fut.as_mut().poll(&mut cx) {
                return v;
            }
            std::thread::yield_now();
        }
    }
}

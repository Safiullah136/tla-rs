//! `futures` 0.3: the traits and the few combinators the kad crate uses. The traits are the crate's
//! shapes; `SelectAll` and `oneshot` are small single-threaded implementations (signature-level for
//! the connection handler, which this crate does not run).
use std::pin::Pin;
pub use std::future::Future;
use std::task::{Context, Poll};

pub trait Stream {
    type Item;
    fn poll_next(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<Self::Item>>;
}
pub trait Sink<Item> {
    type Error;
    fn poll_ready(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>>;
    fn start_send(self: Pin<&mut Self>, item: Item) -> Result<(), Self::Error>;
    fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>>;
    fn poll_close(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>>;
}
pub trait StreamExt: Stream {
    fn poll_next_unpin(&mut self, cx: &mut Context<'_>) -> Poll<Option<Self::Item>> where Self: Unpin {
        Pin::new(self).poll_next(cx)
    }
    fn next(&mut self) -> Next<'_, Self> where Self: Unpin { Next(self) }
}
pub struct Next<'a, S: ?Sized>(&'a mut S);
impl<S: Stream + Unpin + ?Sized> Future for Next<'_, S> {
    type Output = Option<S::Item>;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> { Pin::new(&mut *self.0).poll_next(cx) }
}
impl<T: Stream + ?Sized> StreamExt for T {}
pub trait SinkExt<Item>: Sink<Item> {
    fn poll_ready_unpin(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> where Self: Unpin {
        Pin::new(self).poll_ready(cx)
    }
    fn start_send_unpin(&mut self, item: Item) -> Result<(), Self::Error> where Self: Unpin {
        Pin::new(self).start_send(item)
    }
    fn poll_flush_unpin(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> where Self: Unpin {
        Pin::new(self).poll_flush(cx)
    }
    fn poll_close_unpin(&mut self, cx: &mut Context<'_>) -> Poll<Result<(), Self::Error>> where Self: Unpin {
        Pin::new(self).poll_close(cx)
    }
    fn send(&mut self, item: Item) -> SendFut<'_, Self, Item> where Self: Unpin { SendFut(self, Some(item)) }
    fn close(&mut self) -> CloseFut<'_, Self, Item> where Self: Unpin { CloseFut(self, std::marker::PhantomData) }
}
/// Waits until the sink is ready, sends the item, and flushes (`SinkExt::send`).
pub struct SendFut<'a, S: ?Sized, Item>(&'a mut S, Option<Item>);
impl<S: Sink<Item> + Unpin + ?Sized, Item: Unpin> Future for SendFut<'_, S, Item> {
    type Output = Result<(), S::Error>;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let this = &mut *self;
        if let Some(item) = this.1.take() {
            match Pin::new(&mut *this.0).poll_ready(cx) {
                Poll::Ready(Ok(())) => { if let Err(e) = Pin::new(&mut *this.0).start_send(item) { return Poll::Ready(Err(e)); } }
                Poll::Ready(Err(e)) => return Poll::Ready(Err(e)),
                Poll::Pending => { this.1 = Some(item); return Poll::Pending; }
            }
        }
        Pin::new(&mut *this.0).poll_flush(cx)
    }
}
/// Closes the sink (`SinkExt::close`).
pub struct CloseFut<'a, S: ?Sized, Item>(&'a mut S, std::marker::PhantomData<fn(Item)>);
impl<S: Sink<Item> + Unpin + ?Sized, Item> Future for CloseFut<'_, S, Item> {
    type Output = Result<(), S::Error>;
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> { Pin::new(&mut *self.0).poll_close(cx) }
}
impl<T: Sink<Item> + ?Sized, Item> SinkExt<Item> for T {}
pub trait FutureExt: Future {
    fn poll_unpin(&mut self, cx: &mut Context<'_>) -> Poll<Self::Output> where Self: Unpin {
        Pin::new(self).poll(cx)
    }
    fn boxed<'a>(self) -> future::BoxFuture<'a, Self::Output> where Self: Sized + Send + 'a {
        Box::pin(self)
    }
}
impl<T: Future + ?Sized> FutureExt for T {}
pub trait AsyncRead {}
pub trait AsyncWrite {}

pub mod future {
    use super::*;
    pub use std::future::{ready, Ready};
    pub type BoxFuture<'a, T> = Pin<Box<dyn Future<Output = T> + Send + 'a>>;
    pub fn ok<T, E>(t: T) -> Ready<Result<T, E>> { ready(Ok(t)) }
    pub fn err<T, E>(e: E) -> Ready<Result<T, E>> { ready(Err(e)) }
    #[derive(Debug, Clone, Copy)]
    pub enum Either<A, B> { Left(A), Right(B) }
    pub struct PollFn<F>(F);
    pub fn poll_fn<T, F: FnMut(&mut Context<'_>) -> Poll<T>>(f: F) -> PollFn<F> { PollFn(f) }
    impl<T, F: FnMut(&mut Context<'_>) -> Poll<T> + Unpin> Future for PollFn<F> {
        type Output = T;
        fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<T> { (self.0)(cx) }
    }
}

pub mod stream {
    use super::*;
    /// Polls its streams in turn and yields the first item; a finished stream is dropped.
    pub struct SelectAll<S> { inner: Vec<S> }
    impl<S> SelectAll<S> {
        pub fn new() -> Self { SelectAll { inner: Vec::new() } }
        pub fn push(&mut self, s: S) { self.inner.push(s) }
        pub fn len(&self) -> usize { self.inner.len() }
        pub fn is_empty(&self) -> bool { self.inner.is_empty() }
        pub fn iter(&self) -> std::slice::Iter<'_, S> { self.inner.iter() }
        pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, S> { self.inner.iter_mut() }
    }
    impl<S> Default for SelectAll<S> { fn default() -> Self { SelectAll::new() } }
    impl<S: Stream + Unpin> Stream for SelectAll<S> {
        type Item = S::Item;
        fn poll_next(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Option<S::Item>> {
            let mut i = 0;
            while i < self.inner.len() {
                match Pin::new(&mut self.inner[i]).poll_next(cx) {
                    Poll::Ready(Some(item)) => return Poll::Ready(Some(item)),
                    Poll::Ready(None) => { self.inner.remove(i); }
                    Poll::Pending => i += 1,
                }
            }
            if self.inner.is_empty() { Poll::Ready(None) } else { Poll::Pending }
        }
    }
}

pub mod channel {
    pub mod oneshot {
        use std::cell::RefCell;
        use std::pin::Pin;
        use std::rc::Rc;
        use std::sync::{Arc, Mutex};
        use std::task::{Context, Poll};
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub struct Canceled;
        pub struct Sender<T>(Arc<Mutex<(Option<T>, bool)>>);
        pub struct Receiver<T>(Arc<Mutex<(Option<T>, bool)>>);
        pub fn channel<T>() -> (Sender<T>, Receiver<T>) {
            let cell = Arc::new(Mutex::new((None, false)));
            (Sender(cell.clone()), Receiver(cell))
        }
        impl<T> Sender<T> {
            pub fn send(self, t: T) -> Result<(), T> { self.0.lock().unwrap().0 = Some(t); Ok(()) }
            pub fn is_canceled(&self) -> bool { false }
        }
        impl<T> Drop for Sender<T> { fn drop(&mut self) { if let Ok(mut g) = self.0.lock() { g.1 = true; } } }
        impl<T> std::future::Future for Receiver<T> {
            type Output = Result<T, Canceled>;
            fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<T, Canceled>> {
                let mut g = self.0.lock().unwrap();
                match g.0.take() { Some(t) => Poll::Ready(Ok(t)), None if g.1 => Poll::Ready(Err(Canceled)), None => Poll::Pending }
            }
        }
    }
}

pub mod executor {
    pub fn block_on<F: std::future::Future>(_f: F) -> F::Output { unimplemented!("shim: block_on is not available in the port") }
}

pub mod prelude {
    pub use super::{future, stream, AsyncRead, AsyncWrite, Future, FutureExt, Sink, SinkExt, Stream, StreamExt};
}

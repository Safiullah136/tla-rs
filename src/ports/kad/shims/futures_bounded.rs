//! `futures_bounded::FuturesTupleSet`: a bounded set of futures with a timeout each (signature level).
use super::futures::future::BoxFuture;
use std::task::{Context, Poll};
use std::time::Duration;
#[derive(Debug)]
pub struct Timeout;
impl std::fmt::Display for Timeout {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "future timed out") }
}
impl std::error::Error for Timeout {}
pub struct Delay(Duration);
impl Delay { pub fn futures_timer(d: Duration) -> Delay { Delay(d) } }
pub struct FuturesTupleSet<O, D> { items: Vec<(BoxFuture<'static, O>, D)>, capacity: usize, make_delay: Box<dyn Fn() -> Delay + Send> }
impl<O, D> FuturesTupleSet<O, D> {
    pub fn new(make_delay: impl Fn() -> Delay + Send + 'static, capacity: usize) -> Self {
        FuturesTupleSet { items: Vec::new(), capacity, make_delay: Box::new(make_delay) }
    }
    pub fn try_push<F>(&mut self, future: F, data: D) -> Result<(), (BoxFuture<'static, O>, D)>
    where F: std::future::Future<Output = O> + Send + 'static {
        if self.items.len() >= self.capacity { return Err((Box::pin(future), data)); }
        self.items.push((Box::pin(future), data));
        Ok(())
    }
    pub fn len(&self) -> usize { self.items.len() }
    pub fn is_empty(&self) -> bool { self.items.is_empty() }
    pub fn poll_unpin(&mut self, cx: &mut Context<'_>) -> Poll<(Result<O, Timeout>, D)> {
        let mut i = 0;
        while i < self.items.len() {
            if let Poll::Ready(o) = self.items[i].0.as_mut().poll(cx) {
                let (_, d) = self.items.remove(i);
                return Poll::Ready((Ok(o), d));
            }
            i += 1;
        }
        Poll::Pending
    }
}

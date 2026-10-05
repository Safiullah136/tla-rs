//! `futures_timer::Delay`: a deadline; polling reports whether it has passed (no waker is registered:
//! the timer wheel is a mechanism, KG6).
use std::pin::Pin;
use std::task::{Context, Poll};
use std::time::{Duration, Instant};
#[derive(Debug)]
pub struct Delay { deadline: Instant }
impl Delay {
    pub fn new(d: Duration) -> Delay { Delay { deadline: Instant::now() + d } }
    pub fn reset(&mut self, d: Duration) { self.deadline = Instant::now() + d }
}
impl std::future::Future for Delay {
    type Output = ();
    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
        if Instant::now() >= self.deadline { Poll::Ready(()) } else { Poll::Pending }
    }
}

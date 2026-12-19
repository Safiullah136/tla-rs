//! `asynchronous_codec`: the codec traits and `Framed` (signature level: the byte stream is a
//! mechanism, KG7).
use super::bytes::BytesMut;
use super::futures::{Sink, Stream};
use std::pin::Pin;
use std::task::{Context, Poll};
pub trait Encoder {
    type Item<'a>;
    type Error: From<std::io::Error>;
    fn encode(&mut self, item: Self::Item<'_>, dst: &mut BytesMut) -> Result<(), Self::Error>;
}
pub trait Decoder {
    type Item;
    type Error: From<std::io::Error>;
    fn decode(&mut self, src: &mut BytesMut) -> Result<Option<Self::Item>, Self::Error>;
}
pub struct Framed<T, U> { io: T, codec: U }
impl<T, U> Framed<T, U> {
    pub fn new(io: T, codec: U) -> Self { Framed { io, codec } }
}
impl<T, U> Unpin for Framed<T, U> {}
impl<T, U: Decoder> Stream for Framed<T, U> {
    type Item = Result<U::Item, U::Error>;
    fn poll_next(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Option<Self::Item>> {
        unimplemented!("shim: Framed is not driven in the port")
    }
}
impl<'a, T, U: Encoder> Sink<U::Item<'a>> for Framed<T, U> {
    type Error = U::Error;
    fn poll_ready(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<(), U::Error>> { unimplemented!("shim") }
    fn start_send(self: Pin<&mut Self>, _item: U::Item<'a>) -> Result<(), U::Error> { unimplemented!("shim") }
    fn poll_flush(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<(), U::Error>> { unimplemented!("shim") }
    fn poll_close(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<(), U::Error>> { unimplemented!("shim") }
}

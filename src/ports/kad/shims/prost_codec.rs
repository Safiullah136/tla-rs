//! `prost_codec::Codec`: length-prefixed protobuf framing (signature level, KG7).
use super::bytes::BytesMut;
use std::marker::PhantomData;
pub struct Codec<M> { max_message_len: usize, _m: PhantomData<M> }
impl<M> Codec<M> {
    pub fn new(max_message_len: usize) -> Self { Codec { max_message_len, _m: PhantomData } }
    pub fn encode(&mut self, _item: M, _dst: &mut BytesMut) -> Result<(), std::io::Error> {
        unimplemented!("shim: the protobuf codec is not run in the port")
    }
    pub fn decode(&mut self, _src: &mut BytesMut) -> Result<Option<M>, std::io::Error> {
        unimplemented!("shim: the protobuf codec is not run in the port")
    }
}

//! Port of timely-dataflow `timely/src/dataflow/channels/mod.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! Structured communication between timely dataflow operators.

use crate::ports::timely::shims::serde::{Deserialize, Serialize};
use crate::ports::timely::shims::communication::Push;
use vstd::prelude::*;

/// A collection of types that may be pushed at.
pub mod pushers;
/// A collection of types that may be pulled from.
pub mod pullers;
/// Parallelization contracts, describing how data must be exchanged between operators.
pub mod pact;

pub use crate::ports::timely::progress::Stamp;

// [port, D6, T32] The struct declared inside `verus!`, for the verified counters.
verus! {
/// A serializable representation of timestamped data.
#[derive(Clone)]
pub struct Message<T, C> {
    /// The multiset of timestamps affixed to the message.
    ///
    /// The message may only result in downstream work at times greater or equal
    /// to some element of the stamp. An empty stamp makes no progress claims.
    pub stamp: Stamp<T>,
    /// The data in the message.
    pub data: C,
    /// The source worker.
    pub from: usize,
    /// A sequence number for this worker-to-worker stream.
    pub seq: usize,
}
} // verus!

impl<T, C> Message<T, C> {
    /// Default buffer size.
    #[deprecated = "Use timely::buffer::default_capacity instead"]
    pub fn default_length() -> usize {
        crate::ports::timely::container::buffer::default_capacity::<C>()
    }
}

impl<T, C> Message<T, C> {
    /// Creates a new message instance from arguments.
    ///
    /// Zero values are installed for `from` and `seq`, and are meant to be populated by `LogPusher`.
    pub fn new(stamp: Stamp<T>, data: C) -> Self {
        Message { stamp, data, from: 0, seq: 0 }
    }

    /// Forms a message from borrowed parts, and replaces `buffer` with what is left by the `push` call.
    /// If the pusher returns nothing, then `buffer` is set to the default for the container.
    #[inline]
    pub fn push_at<P: Push<Message<T, C>>>(buffer: &mut C, stamp: Stamp<T>, pusher: &mut P) where C: Default {

        let data = ::std::mem::take(buffer);
        let message = Message::new(stamp, data);
        let mut bundle = Some(message);

        pusher.push(&mut bundle);

        if let Some(message) = bundle {
            *buffer = message.data;
        }
    }
}

// Instructions for serialization of `Message`.
//
// Serialization of each field is meant to be `u64` aligned, so that each has the ability
// to be decoded using safe transmutation, e.g. `bytemuck`.
impl<T, C> crate::ports::timely::shims::communication::Bytesable for Message<T, C>
where
    T: Serialize + for<'a> Deserialize<'a>,
    C: ContainerBytes,
{
    fn from_bytes(mut bytes: crate::ports::timely::bytes::arc::Bytes) -> Self {
        use crate::ports::timely::shims::byteorder::ReadBytesExt;
        let mut slice = &bytes[..];
        let from: usize = slice.read_u64::<crate::ports::timely::shims::byteorder::LittleEndian>().unwrap().try_into().unwrap();
        let seq: usize = slice.read_u64::<crate::ports::timely::shims::byteorder::LittleEndian>().unwrap().try_into().unwrap();
        let stamp: Stamp<T> = crate::ports::timely::shims::bincode::deserialize_from(&mut slice).expect("bincode::deserialize() failed");
        let time_size = crate::ports::timely::shims::bincode::serialized_size(&stamp).expect("bincode::serialized_size() failed") as usize;
        // We expect to find the `data` payload at `8 + 8 + round_up(time_size)`;
        let bytes_read = 8 + 8 + ((time_size + 7) & !7);
        bytes.extract_to(bytes_read);
        let data: C = ContainerBytes::from_bytes(bytes);
        Self { stamp, data, from, seq }
    }

    fn length_in_bytes(&self) -> usize {
        let time_size = crate::ports::timely::shims::bincode::serialized_size(&self.stamp).expect("bincode::serialized_size() failed") as usize;
        // 16 comes from the two `u64` fields: `from` and `seq`.
        16 + ((time_size + 7) & !7) + self.data.length_in_bytes()
    }

    fn into_bytes<W: ::std::io::Write>(&self, writer: &mut W) {
        use crate::ports::timely::shims::byteorder::WriteBytesExt;
        writer.write_u64::<crate::ports::timely::shims::byteorder::LittleEndian>(self.from.try_into().unwrap()).unwrap();
        writer.write_u64::<crate::ports::timely::shims::byteorder::LittleEndian>(self.seq.try_into().unwrap()).unwrap();
        crate::ports::timely::shims::bincode::serialize_into(&mut *writer, &self.stamp).expect("bincode::serialize_into() failed");
        let time_size = crate::ports::timely::shims::bincode::serialized_size(&self.stamp).expect("bincode::serialized_size() failed") as usize;
        let time_slop = ((time_size + 7) & !7) - time_size;
        writer.write_all(&[0u8; 8][..time_slop]).unwrap();
        self.data.into_bytes(&mut *writer);
    }
}


/// A container-oriented version of `Bytesable` that can be implemented here for `Vec<T>` and other containers.
pub trait ContainerBytes {
    /// Wrap bytes as `Self`.
    fn from_bytes(bytes: crate::ports::timely::bytes::arc::Bytes) -> Self;

    /// The number of bytes required to serialize the data.
    fn length_in_bytes(&self) -> usize;

    /// Writes the binary representation into `writer`.
    fn into_bytes<W: ::std::io::Write>(&self, writer: &mut W);
}

mod implementations {

    use std::io::Write;

    use crate::ports::timely::shims::serde::{Serialize, Deserialize};
    use crate::ports::timely::dataflow::channels::ContainerBytes;

    impl<T: Serialize + for<'a> Deserialize<'a>> ContainerBytes for Vec<T> {
        fn from_bytes(bytes: crate::ports::timely::bytes::arc::Bytes) -> Self {
            crate::ports::timely::shims::bincode::deserialize(&bytes[..]).expect("bincode::deserialize() failed")
        }

        fn length_in_bytes(&self) -> usize {
            let length = crate::ports::timely::shims::bincode::serialized_size(&self).expect("bincode::serialized_size() failed") as usize;
            (length + 7) & !7
        }

        fn into_bytes<W: Write>(&self, writer: &mut W) {
            let mut counter = WriteCounter::new(writer);
            crate::ports::timely::shims::bincode::serialize_into(&mut counter, &self).expect("bincode::serialize_into() failed");
            let written = counter.count;
            let written_slop = ((written + 7) & !7) - written;
            counter.write_all(&[0u8; 8][..written_slop]).unwrap();
        }
    }

    use write_counter::WriteCounter;
    /// A `Write` wrapper that counts the bytes written.
    mod write_counter {

        use ::std::io::{Write, IoSlice, Result};
        use std::fmt::Arguments;

        /// A write wrapper that tracks the bytes written.
        pub struct WriteCounter<W> {
            inner: W,
            pub count: usize,
        }

        impl<W> WriteCounter<W> {
            /// Creates a new counter wrapper from a writer.
            pub fn new(inner: W) -> Self {
                Self { inner, count: 0 }
            }
        }

        impl<W: Write> Write for WriteCounter<W> {
            fn write(&mut self, buf: &[u8]) -> Result<usize> {
                let written = self.inner.write(buf)?;
                self.count += written;
                Ok(written)
            }
            fn flush(&mut self) -> Result<()> {
                self.inner.flush()
            }
            fn write_vectored(&mut self, bufs: &[IoSlice<'_>]) -> Result<usize> {
                let written = self.inner.write_vectored(bufs)?;
                self.count += written;
                Ok(written)
            }
            fn write_all(&mut self, buf: &[u8]) -> Result<()> {
                self.count += buf.len();
                self.inner.write_all(buf)
            }
            fn write_fmt(&mut self, _fmt: Arguments<'_>) -> Result<()> {
                unimplemented!()
            }
        }
    }
}

//! Shim for `byteorder` (T9-import): the byte-order trait with the three orders, and the read / write
//! extension traits over `std::io`, as the codec and the lock / write parsers use them.
use std::io;

pub trait ByteOrder {
    fn read_u16(buf: &[u8]) -> u16;
    fn read_u32(buf: &[u8]) -> u32;
    fn read_u64(buf: &[u8]) -> u64;
    fn write_u16(buf: &mut [u8], n: u16);
    fn write_u32(buf: &mut [u8], n: u32);
    fn write_u64(buf: &mut [u8], n: u64);
    fn read_i16(buf: &[u8]) -> i16 { Self::read_u16(buf) as i16 }
    fn write_i16(buf: &mut [u8], n: i16) { Self::write_u16(buf, n as u16) }
    fn read_i32(buf: &[u8]) -> i32 { Self::read_u32(buf) as i32 }
    fn write_i32(buf: &mut [u8], n: i32) { Self::write_u32(buf, n as u32) }
    fn read_f32(buf: &[u8]) -> f32 { f32::from_bits(Self::read_u32(buf)) }
    fn write_f32(buf: &mut [u8], n: f32) { Self::write_u32(buf, n.to_bits()) }
    fn read_i64(buf: &[u8]) -> i64 { Self::read_u64(buf) as i64 }
    fn write_i64(buf: &mut [u8], n: i64) { Self::write_u64(buf, n as u64) }
    fn read_f64(buf: &[u8]) -> f64 { f64::from_bits(Self::read_u64(buf)) }
    fn write_f64(buf: &mut [u8], n: f64) { Self::write_u64(buf, n.to_bits()) }
}

macro_rules! order {
    ($name:ident, $from:ident, $to:ident) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub enum $name {}
        impl ByteOrder for $name {
            fn read_u16(buf: &[u8]) -> u16 { u16::$from(buf[..2].try_into().unwrap()) }
            fn read_u32(buf: &[u8]) -> u32 { u32::$from(buf[..4].try_into().unwrap()) }
            fn read_u64(buf: &[u8]) -> u64 { u64::$from(buf[..8].try_into().unwrap()) }
            fn write_u16(buf: &mut [u8], n: u16) { buf[..2].copy_from_slice(&n.$to()); }
            fn write_u32(buf: &mut [u8], n: u32) { buf[..4].copy_from_slice(&n.$to()); }
            fn write_u64(buf: &mut [u8], n: u64) { buf[..8].copy_from_slice(&n.$to()); }
        }
    };
}
order!(BigEndian, from_be_bytes, to_be_bytes);
order!(LittleEndian, from_le_bytes, to_le_bytes);
order!(NativeEndian, from_ne_bytes, to_ne_bytes);
pub type NetworkEndian = BigEndian;

pub trait ReadBytesExt: io::Read {
    fn read_u8(&mut self) -> io::Result<u8> { let mut b = [0u8; 1]; self.read_exact(&mut b)?; Ok(b[0]) }
    fn read_i8(&mut self) -> io::Result<i8> { Ok(self.read_u8()? as i8) }
    fn read_u16<B: ByteOrder>(&mut self) -> io::Result<u16> { let mut b = [0u8; 2]; self.read_exact(&mut b)?; Ok(B::read_u16(&b)) }
    fn read_u32<B: ByteOrder>(&mut self) -> io::Result<u32> { let mut b = [0u8; 4]; self.read_exact(&mut b)?; Ok(B::read_u32(&b)) }
    fn read_u64<B: ByteOrder>(&mut self) -> io::Result<u64> { let mut b = [0u8; 8]; self.read_exact(&mut b)?; Ok(B::read_u64(&b)) }
    fn read_i16<B: ByteOrder>(&mut self) -> io::Result<i16> { Ok(self.read_u16::<B>()? as i16) }
    fn read_i32<B: ByteOrder>(&mut self) -> io::Result<i32> { Ok(self.read_u32::<B>()? as i32) }
    fn read_f32<B: ByteOrder>(&mut self) -> io::Result<f32> { Ok(f32::from_bits(self.read_u32::<B>()?)) }
    fn read_i64<B: ByteOrder>(&mut self) -> io::Result<i64> { Ok(self.read_u64::<B>()? as i64) }
    fn read_f64<B: ByteOrder>(&mut self) -> io::Result<f64> { Ok(f64::from_bits(self.read_u64::<B>()?)) }
}
impl<R: io::Read + ?Sized> ReadBytesExt for R {}

pub trait WriteBytesExt: io::Write {
    fn write_u8(&mut self, n: u8) -> io::Result<()> { self.write_all(&[n]) }
    fn write_i8(&mut self, n: i8) -> io::Result<()> { self.write_all(&[n as u8]) }
    fn write_u16<B: ByteOrder>(&mut self, n: u16) -> io::Result<()> { let mut b = [0u8; 2]; B::write_u16(&mut b, n); self.write_all(&b) }
    fn write_u32<B: ByteOrder>(&mut self, n: u32) -> io::Result<()> { let mut b = [0u8; 4]; B::write_u32(&mut b, n); self.write_all(&b) }
    fn write_u64<B: ByteOrder>(&mut self, n: u64) -> io::Result<()> { let mut b = [0u8; 8]; B::write_u64(&mut b, n); self.write_all(&b) }
    fn write_i16<B: ByteOrder>(&mut self, n: i16) -> io::Result<()> { self.write_u16::<B>(n as u16) }
    fn write_i32<B: ByteOrder>(&mut self, n: i32) -> io::Result<()> { self.write_u32::<B>(n as u32) }
    fn write_f32<B: ByteOrder>(&mut self, n: f32) -> io::Result<()> { self.write_u32::<B>(n.to_bits()) }
    fn write_i64<B: ByteOrder>(&mut self, n: i64) -> io::Result<()> { self.write_u64::<B>(n as u64) }
    fn write_f64<B: ByteOrder>(&mut self, n: f64) -> io::Result<()> { self.write_u64::<B>(n.to_bits()) }
}
impl<W: io::Write + ?Sized> WriteBytesExt for W {}

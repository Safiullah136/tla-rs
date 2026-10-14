//! `rand` 0.9: a thread-local generator and the `random` / `random_range` methods the kad crate calls.
//! The generator is xorshift64* seeded from the clock and a counter (not cryptographic; the kad crate
//! uses randomness only for refresh targets and test data).
use std::cell::Cell;
use std::ops::Range;

pub trait Rng { fn next_u64(&mut self) -> u64; }

pub trait Sample: Sized { fn sample<R: Rng + ?Sized>(rng: &mut R) -> Self; }
impl Sample for u8 { fn sample<R: Rng + ?Sized>(r: &mut R) -> u8 { r.next_u64() as u8 } }
impl Sample for u32 { fn sample<R: Rng + ?Sized>(r: &mut R) -> u32 { r.next_u64() as u32 } }
impl Sample for u64 { fn sample<R: Rng + ?Sized>(r: &mut R) -> u64 { r.next_u64() } }
impl Sample for usize { fn sample<R: Rng + ?Sized>(r: &mut R) -> usize { r.next_u64() as usize } }
impl Sample for bool { fn sample<R: Rng + ?Sized>(r: &mut R) -> bool { r.next_u64() & 1 == 1 } }
impl<const N: usize> Sample for [u8; N] {
    fn sample<R: Rng + ?Sized>(r: &mut R) -> [u8; N] {
        let mut out = [0u8; N];
        for b in out.iter_mut() { *b = r.next_u64() as u8; }
        out
    }
}
pub trait SampleRange: Sized { fn sample_range<R: Rng + ?Sized>(r: &mut R, range: Range<Self>) -> Self; }
macro_rules! sample_range { ($($t:ty),*) => { $(impl SampleRange for $t {
    fn sample_range<R: Rng + ?Sized>(r: &mut R, range: Range<$t>) -> $t {
        assert!(range.start < range.end, "cannot sample empty range");
        range.start + (r.next_u64() % ((range.end - range.start) as u64)) as $t
    }
})* } }
sample_range!(u8, u32, u64, usize);

pub trait RngExt: Rng {
    fn random<T: Sample>(&mut self) -> T { T::sample(self) }
    fn random_range<T: SampleRange>(&mut self, range: Range<T>) -> T { T::sample_range(self, range) }
}
impl<R: Rng + ?Sized> RngExt for R {}

pub struct ThreadRng;
thread_local! { static STATE: Cell<u64> = Cell::new(0); }
impl Rng for ThreadRng {
    fn next_u64(&mut self) -> u64 {
        STATE.with(|s| {
            let mut x = s.get();
            if x == 0 {
                x = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_nanos() as u64).unwrap_or(0x9e3779b97f4a7c15) | 1;
            }
            x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
            s.set(x);
            x.wrapping_mul(0x2545f4914f6cdd1d)
        })
    }
}
pub fn rng() -> ThreadRng { ThreadRng }
pub fn random<T: Sample>() -> T { T::sample(&mut ThreadRng) }
pub fn random_range<T: SampleRange>(range: Range<T>) -> T { T::sample_range(&mut ThreadRng, range) }

pub trait SeedableRng: Sized { fn seed_from_u64(seed: u64) -> Self; }
pub mod rngs {
    pub struct StdRng(u64);
    impl super::SeedableRng for StdRng { fn seed_from_u64(seed: u64) -> StdRng { StdRng(seed | 1) } }
    impl super::Rng for StdRng {
        fn next_u64(&mut self) -> u64 {
            let mut x = self.0; x ^= x >> 12; x ^= x << 25; x ^= x >> 27; self.0 = x;
            x.wrapping_mul(0x2545f4914f6cdd1d)
        }
    }
}

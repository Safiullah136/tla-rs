//! `either::Either`, the enum and the trait impls the kad crate relies on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Either<L, R> { Left(L), Right(R) }

impl<L: Iterator, R: Iterator<Item = L::Item>> Iterator for Either<L, R> {
    type Item = L::Item;
    fn next(&mut self) -> Option<Self::Item> {
        match self { Either::Left(l) => l.next(), Either::Right(r) => r.next() }
    }
}

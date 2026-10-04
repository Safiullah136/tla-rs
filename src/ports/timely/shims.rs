//! [D1] Dependency shims for the Timely port (roadmap §4 D1, classes T1 /
//! T9 / T10 / T11 / T13 / T14).
//!
//! `timely/src/progress` reaches the external crates `columnar`,
//! `columnation`, `smallvec`, `serde`, `itertools`, `timely_container`,
//! `timely_logging`, and the timely modules `logging`, `communication`,
//! `scheduling` and `worker`. The verified crate is std-only and carries
//! only the progress module, so each is replaced here by the smallest
//! surface the ported sources actually touch, keeping every call site
//! verbatim. Import lines are re-anchored to this module by
//! scripts/port_seed_timely.py (counted per file in the ledger).
//!
//! - `columnar` (T11): `Vecs`, `Slice`, `Index`, `Len`, `IterOwn`
//!   reimplemented with columnar's own layout (a `values` container and a
//!   `bounds` vector of end offsets), so the tracker's four tables keep
//!   their shape and the indexing code its cost; `Columnar` is a marker
//!   (the derive is dropped by the seed script).
//! - `smallvec` (T10): `SmallVec<[T; N]>` over a `Vec<T>`; the inline
//!   storage for small lengths is the one thing lost (measured in D5).
//! - `serde`: marker traits; the derives are dropped by the seed script.
//! - `itertools` (T14): `peeking_take_while` on `Peekable`.
//! - `logging` / `logging_core` / `timely_logging` / `timely_container`
//!   (T1): the event types as in timely, loggers whose `log` does nothing.
//! - `communication` (T13): the `Push` / `Pull` traits as in timely.
//! - `scheduling` (G8): `Schedule`, and an `Activations` that records
//!   activated paths and reports their extensions.
//! - `worker`: the handful of `Worker` methods the progress module calls,
//!   with `broadcast` a single-process loopback channel; `ProgressMode`.
//!
//! None of this is protocol logic: it is the mechanism boundary of
//! docs/ghost-log/timely/roadmap.md §3.2 (G2, G5, G7, G8). The fidelity
//! tests of D5 run the port inside real timely, where the originals of
//! all of these exist.

use std::rc::Rc;
use std::cell::RefCell;
use std::collections::VecDeque;

// ---------------------------------------------------------------------
// crate-level items of timely/src/lib.rs
// ---------------------------------------------------------------------

/// timely's `ExchangeData` (data that can cross workers); the progress
/// module uses it only as a bound on timestamps.
pub trait ExchangeData: 'static + Send {}
impl<T: 'static + Send> ExchangeData for T {}

/// timely's `Bincode<T>`: a payload serialized with bincode for the wire;
/// the progress messages travel in it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bincode<T> {
    /// Bincode contents.
    pub payload: T,
}

impl<T> From<T> for Bincode<T> {
    fn from(payload: T) -> Self {
        Bincode { payload }
    }
}

impl<T> std::ops::Deref for Bincode<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.payload
    }
}

impl<T> std::ops::DerefMut for Bincode<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.payload
    }
}

// ---------------------------------------------------------------------
// serde
// ---------------------------------------------------------------------

pub mod serde {
    /// Marker standing in for `serde::Serialize`; the derive is dropped.
    pub trait Serialize {}
    /// Marker standing in for `serde::Deserialize`; the derive is dropped.
    pub trait Deserialize<'de> {}
}

// ---------------------------------------------------------------------
// columnar (T11): the columnar layout, reimplemented
// ---------------------------------------------------------------------

pub mod columnar {
    /// Marker standing in for `columnar::Columnar`; the derive is dropped.
    pub trait Columnar {}

    /// The number of contained elements (columnar's `Len`).
    pub trait Len {
        fn len(&self) -> usize;
        fn is_empty(&self) -> bool {
            self.len() == 0
        }
    }

    /// Indexing (columnar's `Index`): `get(i)` yields the `i`-th element's
    /// reference type; `into_index_iter` iterates them.
    pub trait Index {
        type Ref;
        fn get(&self, index: usize) -> Self::Ref;
        fn into_index_iter(self) -> IterOwn<Self>
        where
            Self: Sized,
        {
            IterOwn { index: 0, slice: self }
        }
    }

    /// A list of lists: `values` holds every inner list's elements back to
    /// back, `bounds[i]` is the end offset of list `i` (columnar's `Vecs`).
    #[derive(Debug, Default, Clone, PartialEq)]
    pub struct Vecs<TC, BC = Vec<u64>> {
        pub bounds: BC,
        pub values: TC,
    }

    impl<T> Vecs<Vec<T>> {
        /// Appends one inner list from an iterator (columnar's `push_iter`).
        pub fn push_iter<I>(&mut self, iter: I)
        where
            I: IntoIterator<Item = T>,
        {
            self.values.extend(iter);
            self.bounds.push(self.values.len() as u64);
        }
    }

    impl<TC: Len> Vecs<TC> {
        /// Appends one inner list whose elements are already in `values`.
        pub fn push_iter_nested<I>(&mut self, iter: I)
        where
            TC: Extend<I::Item>,
            I: IntoIterator,
        {
            self.values.extend(iter);
            self.bounds.push(self.values.len() as u64);
        }
    }

    impl<TC, BC: Len> Len for Vecs<TC, BC> {
        #[inline(always)]
        fn len(&self) -> usize {
            self.bounds.len()
        }
    }

    impl<T> Len for Vec<T> {
        #[inline(always)]
        fn len(&self) -> usize {
            Vec::len(self)
        }
    }

    impl<'a, T> Len for &'a Vec<T> {
        #[inline(always)]
        fn len(&self) -> usize {
            Vec::len(self)
        }
    }

    impl<'a, T> Index for &'a Vec<T> {
        type Ref = &'a T;
        #[inline(always)]
        fn get(&self, index: usize) -> Self::Ref {
            &self[index]
        }
    }

    impl<'a, TC, BC> Index for &'a Vecs<TC, BC>
    where
        BC: Len + std::ops::Index<usize, Output = u64>,
    {
        type Ref = Slice<&'a TC>;
        #[inline(always)]
        fn get(&self, index: usize) -> Self::Ref {
            let lower = if index == 0 { 0 } else { self.bounds[index - 1] as usize };
            let upper = self.bounds[index] as usize;
            Slice::new(lower, upper, &self.values)
        }
    }

    impl<'a, TC, BC: Len> Len for &'a Vecs<TC, BC> {
        #[inline(always)]
        fn len(&self) -> usize {
            self.bounds.len()
        }
    }

    /// A contiguous range `[lower, upper)` of an indexable container.
    #[derive(Debug, Clone, Copy)]
    pub struct Slice<S> {
        pub lower: usize,
        pub upper: usize,
        pub slice: S,
    }

    impl<S> Slice<S> {
        pub fn new(lower: usize, upper: usize, slice: S) -> Self {
            Slice { lower, upper, slice }
        }
        pub fn len(&self) -> usize {
            self.upper - self.lower
        }
    }

    impl<S> Len for Slice<S> {
        #[inline(always)]
        fn len(&self) -> usize {
            self.upper - self.lower
        }
    }

    impl<S: Index> Index for Slice<S> {
        type Ref = S::Ref;
        #[inline(always)]
        fn get(&self, index: usize) -> Self::Ref {
            assert!(index < self.upper - self.lower);
            self.slice.get(self.lower + index)
        }
    }

    /// Iteration over an indexable container by position (columnar's `IterOwn`).
    pub struct IterOwn<S> {
        index: usize,
        slice: S,
    }

    impl<S: Index + Len> Iterator for IterOwn<S> {
        type Item = S::Ref;
        #[inline(always)]
        fn next(&mut self) -> Option<Self::Item> {
            if self.index < self.slice.len() {
                let result = self.slice.get(self.index);
                self.index += 1;
                Some(result)
            } else {
                None
            }
        }
    }
}

// ---------------------------------------------------------------------
// columnation (order.rs's Product region, unused by progress tracking)
// ---------------------------------------------------------------------

pub mod columnation {
    /// `columnation::Columnation`: a type with a region allocator.
    pub trait Columnation: Sized {
        type InnerRegion: Region<Item = Self>;
    }

    /// `columnation::Region`: the methods order.rs's `ProductRegion` implements.
    pub trait Region: Default {
        type Item;
        unsafe fn copy(&mut self, item: &Self::Item) -> Self::Item;
        fn clear(&mut self);
        fn reserve_items<'a, I>(&mut self, items: I)
        where
            Self: 'a,
            I: Iterator<Item = &'a Self::Item> + Clone;
        fn reserve_regions<'a, I>(&mut self, regions: I)
        where
            Self: 'a,
            I: Iterator<Item = &'a Self> + Clone;
        fn heap_size(&self, callback: impl FnMut(usize, usize));
    }
}

// ---------------------------------------------------------------------
// smallvec (T10): a Vec behind SmallVec's name and methods
// ---------------------------------------------------------------------

pub mod smallvec {
    use std::ops::{Deref, DerefMut, RangeBounds};

    /// The array type parameter of `SmallVec<[T; N]>`.
    pub trait Array {
        type Item;
        fn into_vec(self) -> Vec<Self::Item>;
    }

    impl<T, const N: usize> Array for [T; N] {
        type Item = T;
        fn into_vec(self) -> Vec<T> {
            Vec::from(self)
        }
    }

    /// `smallvec::SmallVec<A>`, as a `Vec<A::Item>` (the inline storage is
    /// the one thing lost: T10).
    pub struct SmallVec<A: Array> {
        v: Vec<A::Item>,
    }

    impl<A: Array> SmallVec<A> {
        pub fn new() -> Self {
            SmallVec { v: Vec::new() }
        }
        pub fn with_capacity(capacity: usize) -> Self {
            SmallVec { v: Vec::with_capacity(capacity) }
        }
        pub fn from_buf(buf: A) -> Self {
            SmallVec { v: buf.into_vec() }
        }
        pub fn into_vec(self) -> Vec<A::Item> {
            self.v
        }
        pub fn drain<R: RangeBounds<usize>>(&mut self, range: R) -> Drain<'_, A> {
            Drain { inner: self.v.drain(range) }
        }
    }

    impl<A: Array> Deref for SmallVec<A> {
        type Target = Vec<A::Item>;
        fn deref(&self) -> &Vec<A::Item> {
            &self.v
        }
    }

    impl<A: Array> DerefMut for SmallVec<A> {
        fn deref_mut(&mut self) -> &mut Vec<A::Item> {
            &mut self.v
        }
    }

    impl<A: Array> Default for SmallVec<A> {
        fn default() -> Self {
            Self::new()
        }
    }

    impl<A: Array> Clone for SmallVec<A>
    where
        A::Item: Clone,
    {
        fn clone(&self) -> Self {
            SmallVec { v: self.v.clone() }
        }
        fn clone_from(&mut self, source: &Self) {
            self.v.clone_from(&source.v)
        }
    }

    impl<A: Array> std::fmt::Debug for SmallVec<A>
    where
        A::Item: std::fmt::Debug,
    {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            self.v.fmt(f)
        }
    }

    impl<A: Array> PartialEq for SmallVec<A>
    where
        A::Item: PartialEq,
    {
        fn eq(&self, other: &Self) -> bool {
            self.v == other.v
        }
    }

    impl<A: Array> Eq for SmallVec<A> where A::Item: Eq {}

    impl<A: Array> PartialOrd for SmallVec<A>
    where
        A::Item: PartialOrd,
    {
        fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
            self.v.partial_cmp(&other.v)
        }
    }

    impl<A: Array> Ord for SmallVec<A>
    where
        A::Item: Ord,
    {
        fn cmp(&self, other: &Self) -> std::cmp::Ordering {
            self.v.cmp(&other.v)
        }
    }

    impl<A: Array> std::hash::Hash for SmallVec<A>
    where
        A::Item: std::hash::Hash,
    {
        fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
            self.v.hash(state)
        }
    }

    impl<A: Array> Extend<A::Item> for SmallVec<A> {
        fn extend<I: IntoIterator<Item = A::Item>>(&mut self, iter: I) {
            self.v.extend(iter)
        }
    }

    impl<A: Array> std::iter::FromIterator<A::Item> for SmallVec<A> {
        fn from_iter<I: IntoIterator<Item = A::Item>>(iter: I) -> Self {
            SmallVec { v: Vec::from_iter(iter) }
        }
    }

    impl<'a, A: Array> From<&'a [A::Item]> for SmallVec<A>
    where
        A::Item: Clone,
    {
        fn from(s: &'a [A::Item]) -> Self {
            SmallVec { v: s.to_vec() }
        }
    }

    impl<A: Array> IntoIterator for SmallVec<A> {
        type Item = A::Item;
        type IntoIter = IntoIter<A>;
        fn into_iter(self) -> IntoIter<A> {
            IntoIter { inner: self.v.into_iter() }
        }
    }

    impl<'a, A: Array> IntoIterator for &'a SmallVec<A> {
        type Item = &'a A::Item;
        type IntoIter = std::slice::Iter<'a, A::Item>;
        fn into_iter(self) -> Self::IntoIter {
            self.v.iter()
        }
    }

    /// `smallvec::Drain`.
    pub struct Drain<'a, A: Array> {
        inner: std::vec::Drain<'a, A::Item>,
    }

    impl<'a, A: Array> Iterator for Drain<'a, A> {
        type Item = A::Item;
        fn next(&mut self) -> Option<A::Item> {
            self.inner.next()
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            self.inner.size_hint()
        }
    }

    /// `smallvec::IntoIter`.
    pub struct IntoIter<A: Array> {
        inner: std::vec::IntoIter<A::Item>,
    }

    impl<A: Array> Iterator for IntoIter<A> {
        type Item = A::Item;
        fn next(&mut self) -> Option<A::Item> {
            self.inner.next()
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            self.inner.size_hint()
        }
    }
}

// ---------------------------------------------------------------------
// itertools (T14): peeking_take_while on Peekable
// ---------------------------------------------------------------------

pub mod itertools {
    use std::iter::Peekable;

    /// The one `Itertools` method the progress module uses.
    pub trait Itertools: Iterator {
        fn peeking_take_while<F>(&mut self, accept: F) -> PeekingTakeWhile<'_, Self, F>
        where
            Self: Sized,
            F: FnMut(&Self::Item) -> bool;
    }

    impl<I: Iterator> Itertools for Peekable<I> {
        fn peeking_take_while<F>(&mut self, accept: F) -> PeekingTakeWhile<'_, Self, F>
        where
            F: FnMut(&Self::Item) -> bool,
        {
            PeekingTakeWhile { iter: self, accept }
        }
    }

    /// Yields elements while `accept` holds, without consuming the first rejected one.
    pub struct PeekingTakeWhile<'a, I: 'a, F> {
        iter: &'a mut I,
        accept: F,
    }

    impl<'a, I: Iterator, F> Iterator for PeekingTakeWhile<'a, Peekable<I>, F>
    where
        F: FnMut(&I::Item) -> bool,
    {
        type Item = I::Item;
        fn next(&mut self) -> Option<I::Item> {
            let accept = &mut self.accept;
            if self.iter.peek().map(|x| accept(x)).unwrap_or(false) {
                self.iter.next()
            } else {
                None
            }
        }
    }
}

// ---------------------------------------------------------------------
// logging (T1): the event types; loggers that log nothing
// ---------------------------------------------------------------------

pub mod timely_container {
    /// `timely_container::CapacityContainerBuilder`, a type-level tag here.
    #[derive(Debug, Default, Clone, Copy)]
    pub struct CapacityContainerBuilder<C>(pub std::marker::PhantomData<C>);
}

pub mod logging_core {
    /// `timely_logging::Logger<CB>`: `log` does nothing in the port.
    pub struct Logger<CB> {
        _marker: std::marker::PhantomData<CB>,
    }

    impl<CB> Clone for Logger<CB> {
        fn clone(&self) -> Self {
            Logger { _marker: std::marker::PhantomData }
        }
    }

    impl<CB> Logger<CB> {
        pub fn new() -> Self {
            Logger { _marker: std::marker::PhantomData }
        }
        pub fn log<T>(&self, _event: T) {}
        pub fn log_many<I: IntoIterator>(&self, _events: I) {}
        pub fn flush(&self) {}
    }

    /// `timely_logging::TypedLogger<CB, T>`: a `Logger` whose events convert into `T`.
    pub struct TypedLogger<CB, T> {
        inner: Logger<CB>,
        _marker: std::marker::PhantomData<T>,
    }

    impl<CB, T> Clone for TypedLogger<CB, T> {
        fn clone(&self) -> Self {
            TypedLogger { inner: self.inner.clone(), _marker: std::marker::PhantomData }
        }
    }

    impl<CB, T> TypedLogger<CB, T> {
        pub fn log<S: Into<T>>(&self, _event: S) {}
        pub fn log_many<S: Into<T>, I: IntoIterator<Item = S>>(&self, _events: I) {}
        pub fn flush(&self) {}
    }

    impl<CB, T> From<Logger<CB>> for TypedLogger<CB, T> {
        fn from(inner: Logger<CB>) -> Self {
            TypedLogger { inner, _marker: std::marker::PhantomData }
        }
    }
}

pub mod timely_logging {
    pub use super::logging_core::{Logger, TypedLogger};
}

pub mod logging {
    //! Mirrors the parts of timely/src/logging.rs the progress module touches.
    use std::time::Duration;
    use super::timely_container::CapacityContainerBuilder;

    pub type WorkerIdentifier = usize;
    pub type TimelyEventBuilder = CapacityContainerBuilder<Vec<(Duration, TimelyEvent)>>;
    pub type TimelyLogger = super::logging_core::TypedLogger<TimelyEventBuilder, TimelyEvent>;
    pub type TimelyProgressEventBuilder<T> = CapacityContainerBuilder<Vec<(Duration, TimelyProgressEvent<T>)>>;
    pub type TimelyProgressLogger<T> = super::logging_core::Logger<TimelyProgressEventBuilder<T>>;
    pub type TimelySummaryEventBuilder<TS> = CapacityContainerBuilder<Vec<(Duration, OperatesSummaryEvent<TS>)>>;
    pub type TimelySummaryLogger<TS> = super::logging_core::Logger<TimelySummaryEventBuilder<TS>>;

    /// The creation of an `Operate` implementor.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct OperatesEvent {
        pub id: usize,
        pub addr: Vec<usize>,
        pub name: String,
    }

    /// The summary of an operator's internal connectivity.
    #[derive(Debug, Clone, Eq, PartialEq)]
    pub struct OperatesSummaryEvent<TS> {
        pub id: usize,
        pub summary: Vec<crate::ports::timely::progress::operate::PortConnectivity<TS>>,
    }

    /// Send or receive of progress information.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct TimelyProgressEvent<T> {
        pub is_send: bool,
        pub source: usize,
        pub channel: usize,
        pub seq_no: usize,
        pub identifier: usize,
        pub messages: Vec<(usize, usize, T, i64)>,
        pub internal: Vec<(usize, usize, T, i64)>,
    }

    /// Progress pushed to an operator.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct PushProgressEvent {
        pub op_id: usize,
    }

    #[derive(Debug, Clone, Copy, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub enum StartStop {
        Start,
        Stop,
    }

    /// An operator was scheduled or finished.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct ScheduleEvent {
        pub id: usize,
        pub start_stop: StartStop,
    }

    impl ScheduleEvent {
        pub fn start(id: usize) -> Self {
            ScheduleEvent { id, start_stop: StartStop::Start }
        }
        pub fn stop(id: usize) -> Self {
            ScheduleEvent { id, start_stop: StartStop::Stop }
        }
    }

    /// An operator shut down.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct ShutdownEvent {
        pub id: usize,
    }

    #[derive(Debug, Clone, Copy, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub enum CommChannelKind {
        Progress,
        Data,
    }

    /// A communication channel was created.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct CommChannelsEvent {
        pub identifier: usize,
        pub kind: CommChannelKind,
    }

    /// The events timely's logger accepts (the variants the progress module produces).
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub enum TimelyEvent {
        Operates(OperatesEvent),
        PushProgress(PushProgressEvent),
        Schedule(ScheduleEvent),
        Shutdown(ShutdownEvent),
        CommChannels(CommChannelsEvent),
    }

    impl From<OperatesEvent> for TimelyEvent {
        fn from(v: OperatesEvent) -> TimelyEvent { TimelyEvent::Operates(v) }
    }
    impl From<PushProgressEvent> for TimelyEvent {
        fn from(v: PushProgressEvent) -> TimelyEvent { TimelyEvent::PushProgress(v) }
    }
    impl From<ScheduleEvent> for TimelyEvent {
        fn from(v: ScheduleEvent) -> TimelyEvent { TimelyEvent::Schedule(v) }
    }
    impl From<ShutdownEvent> for TimelyEvent {
        fn from(v: ShutdownEvent) -> TimelyEvent { TimelyEvent::Shutdown(v) }
    }
    impl From<CommChannelsEvent> for TimelyEvent {
        fn from(v: CommChannelsEvent) -> TimelyEvent { TimelyEvent::CommChannels(v) }
    }
}

// ---------------------------------------------------------------------
// communication (T13 / G2): the Push and Pull traits
// ---------------------------------------------------------------------

pub mod communication {
    /// timely_communication's `Push`.
    pub trait Push<T> {
        /// Pushes `element` with the opportunity to take ownership.
        fn push(&mut self, element: &mut Option<T>);
        /// Pushes `element` and drops any resulting resources.
        #[inline]
        fn send(&mut self, element: T) {
            self.push(&mut Some(element));
        }
        /// Pushes `None`, conventionally signalling a flush.
        #[inline]
        fn done(&mut self) {
            self.push(&mut None);
        }
    }

    /// timely_communication's `Pull`.
    pub trait Pull<T> {
        /// Pulls an element and provides the opportunity to take ownership.
        fn pull(&mut self) -> &mut Option<T>;
        /// Takes an `Option<T>` and leaves `None` behind.
        #[inline]
        fn recv(&mut self) -> Option<T> {
            self.pull().take()
        }
    }
}

// ---------------------------------------------------------------------
// scheduling (G8): Schedule, and an activation tracker
// ---------------------------------------------------------------------

pub mod scheduling {
    /// timely's `Schedule`: a schedulable unit (an operator or a scope).
    pub trait Schedule {
        /// A descriptive name for the operator.
        fn name(&self) -> &str;
        /// An address identifying the operator.
        fn path(&self) -> &[usize];
        /// Schedules the operator, receives `true` if it is incomplete.
        fn schedule(&mut self) -> bool;
    }

    pub use self::activate::Activations;

    pub mod activate {
        /// timely's `Activations` (scheduling/activate.rs) with the same
        /// `activate` / `advance` / `for_extensions` logic, copied verbatim;
        /// only the inter-thread channel and the timer queue (which the
        /// progress module never touches) are left out. The subgraph's
        /// child-scheduling order depends on this logic, so the shim keeps
        /// it rather than approximating it.
        #[derive(Debug, Default)]
        pub struct Activations {
            clean: usize,
            /// `(offset, length)`
            bounds: Vec<(usize, usize)>,
            slices: Vec<usize>,
            buffer: Vec<usize>,
        }

        impl Activations {
            /// Creates a new activation tracker.
            pub fn new() -> Self {
                Self {
                    clean: 0,
                    bounds: Vec::new(),
                    slices: Vec::new(),
                    buffer: Vec::new(),
                }
            }

            /// Activates the task addressed by `path`.
            pub fn activate(&mut self, path: &[usize]) {
                self.bounds.push((self.slices.len(), path.len()));
                self.slices.extend(path);
            }

            /// Discards the current active set and presents the next active set.
            pub fn advance(&mut self) {

                self.bounds.drain(.. self.clean);

                {   // Scoped, to allow borrow to drop.
                    let slices = &self.slices[..];
                    self.bounds.sort_unstable_by_key(|x| &slices[x.0 .. (x.0 + x.1)]);
                    self.bounds.dedup_by_key(|x| &slices[x.0 .. (x.0 + x.1)]);
                }

                // Compact the slices.
                self.buffer.clear();
                for (offset, length) in self.bounds.iter_mut() {
                    self.buffer.extend(&self.slices[*offset .. (*offset + *length)]);
                    *offset = self.buffer.len() - *length;
                }
                ::std::mem::swap(&mut self.buffer, &mut self.slices);

                self.clean = self.bounds.len();
            }

            /// Maps a function across activated paths.
            pub fn map_active(&self, logic: impl Fn(&[usize])) {
                for (offset, length) in self.bounds.iter() {
                    logic(&self.slices[*offset .. (*offset + *length)]);
                }
            }

            /// Sets as active any symbols that follow `path`.
            pub fn for_extensions(&self, path: &[usize], mut action: impl FnMut(usize)) {

                let position =
                self.bounds[..self.clean]
                    .binary_search_by_key(&path, |x| &self.slices[x.0 .. (x.0 + x.1)]);
                let position = match position {
                    Ok(x) => x,
                    Err(x) => x,
                };

                let mut previous = None;
                self.bounds
                    .iter()
                    .cloned()
                    .skip(position)
                    .map(|(offset, length)| &self.slices[offset .. (offset + length)])
                    .take_while(|x| x.starts_with(path))
                    .for_each(|x| {
                        // push non-empty, non-duplicate extensions.
                        if let Some(extension) = x.get(path.len()) {
                            if previous != Some(*extension) {
                                action(*extension);
                                previous = Some(*extension);
                            }
                        }
                    });
            }
        }
    }
}

// ---------------------------------------------------------------------
// worker: the methods the progress module calls on `Worker`
// ---------------------------------------------------------------------

pub mod worker {
    use std::rc::Rc;
    use std::cell::RefCell;
    use std::collections::VecDeque;
    use super::communication::{Push, Pull};
    use super::scheduling::Activations;

    /// timely's `ProgressMode`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum ProgressMode {
        /// Eagerly transmit all progress updates produced by a worker.
        Eager,
        /// Delay transmission of progress updates until any could cause a change.
        Demand,
    }

    /// The configuration the progress module reads.
    #[derive(Debug, Clone)]
    pub struct Config {
        pub progress_mode: ProgressMode,
    }

    /// The slice of timely's `Worker` the progress module touches.
    pub struct Worker {
        index: usize,
        peers: usize,
        config: Config,
        identifiers: Rc<RefCell<usize>>,
        activations: Rc<RefCell<Activations>>,
    }

    impl Worker {
        /// A single worker (index 0 of 1) in the given progress mode.
        pub fn single(progress_mode: ProgressMode) -> Self {
            Worker {
                index: 0,
                peers: 1,
                config: Config { progress_mode },
                identifiers: Rc::new(RefCell::new(0)),
                activations: Rc::new(RefCell::new(Activations::new())),
            }
        }

        pub fn index(&self) -> usize {
            self.index
        }

        pub fn peers(&self) -> usize {
            self.peers
        }

        pub fn config(&self) -> &Config {
            &self.config
        }

        pub fn new_identifier(&self) -> usize {
            *self.identifiers.borrow_mut() += 1;
            *self.identifiers.borrow() - 1
        }

        pub fn activations(&self) -> Rc<RefCell<Activations>> {
            Rc::clone(&self.activations)
        }

        /// Logging is off in the port.
        pub fn logging(&self) -> Option<super::logging::TimelyLogger> {
            None
        }

        /// Logging is off in the port.
        pub fn logger_for<CB>(&self, _name: &str) -> Option<super::logging_core::Logger<CB>> {
            None
        }

        /// A broadcast channel; with one worker, a loopback queue.
        pub fn broadcast<T: 'static>(&self, _identifier: usize, _address: Rc<[usize]>) -> (Box<dyn Push<T>>, Box<dyn Pull<T>>) {
            let queue: Rc<RefCell<VecDeque<T>>> = Rc::new(RefCell::new(VecDeque::new()));
            (
                Box::new(LoopbackPusher { queue: Rc::clone(&queue) }),
                Box::new(LoopbackPuller { queue, current: None }),
            )
        }
    }

    struct LoopbackPusher<T> {
        queue: Rc<RefCell<VecDeque<T>>>,
    }

    impl<T> Push<T> for LoopbackPusher<T> {
        fn push(&mut self, element: &mut Option<T>) {
            if let Some(e) = element.take() {
                self.queue.borrow_mut().push_back(e);
            }
        }
    }

    struct LoopbackPuller<T> {
        queue: Rc<RefCell<VecDeque<T>>>,
        current: Option<T>,
    }

    impl<T> Pull<T> for LoopbackPuller<T> {
        fn pull(&mut self) -> &mut Option<T> {
            self.current = self.queue.borrow_mut().pop_front();
            &mut self.current
        }
    }
}

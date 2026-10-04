//! Port of timely-dataflow `timely/src/progress/broadcast.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! Broadcasts progress information among workers.

use std::rc::Rc;
use crate::ports::timely::progress::{ChangeBatch, Timestamp};
use crate::ports::timely::progress::{Location, Port};
use crate::ports::timely::shims::communication::{Push, Pull};
use crate::ports::timely::shims::logging::TimelyLogger as Logger;
use crate::ports::timely::shims::logging::TimelyProgressLogger as ProgressLogger;
use crate::ports::timely::shims::Bincode;

use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;
use crate::ports::timely::progress::reachability::Tracker;

// [port, D2] Inside `verus!` (ledger: docs/ghost-log/timely/port-audit.md §4.3). `send` and
// `recv` are the SendUpd / RecvUpd actions of the spec; the transport (`Box<dyn Push>` /
// `Box<dyn Pull>`, G2) and the logging (G7) are opaque, trusted objects (T13).
verus! {

/// A progress update message consisting of source worker id, sequence number and lists of
/// message and internal updates
pub type ProgressMsg<T> = Bincode<(usize, usize, ChangeBatch<(Location, T)>)>;

/// [port, D2, T13] The two endpoints of the progress channel, opaque to the verifier (G2:
/// the transport is a mechanism). `shape()` is the dataflow shape the channel carries: every
/// message delivered names locations of that dataflow (the peers run the same dataflow;
/// trusted).
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ProgressChannel<T: Timestamp> {
    pusher: Box<dyn Push<ProgressMsg<T>>>,
    puller: Box<dyn Pull<ProgressMsg<T>>>,
}

impl<T: Timestamp> ProgressChannel<T> {
    pub uninterp spec fn shape(&self) -> Seq<(int, int)>;

    /// `self.pusher.push(&mut to_push); self.pusher.done();`: what the pusher left in the slot.
    #[verifier::external_body]
    pub fn push(&mut self, to_push: Option<ProgressMsg<T>>) -> (r: Option<ProgressMsg<T>>)
        ensures
            self.shape() == old(self).shape(),
            r is Some ==> r == to_push,
    {
        let mut to_push = to_push;
        self.pusher.push(&mut to_push);
        self.pusher.done();
        to_push
    }

    /// `self.puller.pull()`, the message taken out of the puller's slot (the original drains it
    /// in place; the slot's content is dead either way). A delivered message's batch is
    /// well-formed and names locations of this dataflow (G2, trusted).
    #[verifier::external_body]
    pub fn pull(&mut self) -> (r: Option<ProgressMsg<T>>)
        ensures
            self.shape() == old(self).shape(),
            r is Some ==> r.unwrap().payload.2.wf() && r.unwrap().payload.2.wf_ord(),
            r is Some ==> forall|i: int| 0 <= i < r.unwrap().payload.2@.len()
                ==> Tracker::<T>::loc_ok(self.shape(), (#[trigger] r.unwrap().payload.2@[i]).0.0),
    {
        self.puller.pull().take()
    }
}

/// [port, D2, G7] The optional progress logger, opaque to the verifier; `log_send` /
/// `log_recv` are the original's logging closures, verbatim.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct ProgressLogging<T: Timestamp> {
    inner: Option<ProgressLogger<T>>,
}

impl<T: Timestamp> ProgressLogging<T> {
    /// The send-side log: `changes` is compact already, so the `iter()` inside changes nothing.
    #[verifier::external_body]
    fn log_send(&self, changes: &mut ChangeBatch<(Location, T)>, source: usize, channel: usize, seq_no: usize, identifier: usize)
        ensures *changes == *old(changes),
    {
        self.inner.as_ref().map(|l| {

            // Pre-allocate enough space; we transfer ownership, so there is not
            // an opportunity to re-use allocations (w/o changing the logging
            // interface to accept references).
            let mut messages = Vec::with_capacity(changes.len());
            let mut internal = Vec::with_capacity(changes.len());

            for ((location, time), diff) in changes.iter() {
                match location.port {
                    Port::Target(port) => {
                        messages.push((location.node, port, time.clone(), *diff))
                    },
                    Port::Source(port) => {
                        internal.push((location.node, port, time.clone(), *diff))
                    }
                }
            }

            l.log(crate::ports::timely::shims::logging::TimelyProgressEvent {
                is_send: true,
                source,
                channel,
                seq_no,
                identifier,
                messages,
                internal,
            });
        });
    }

    /// The receive-side log: the `iter()` inside compacts the received batch (its keys stay).
    #[verifier::external_body]
    fn log_recv(&self, recv_changes: &mut ChangeBatch<(Location, T)>, source: usize, counter: usize, channel: usize, identifier: usize)
        requires old(recv_changes).wf() && old(recv_changes).wf_ord(),
        ensures recv_changes.wf() && recv_changes.wf_ord(),
            ChangeBatch::<(Location, T)>::keys_subset(recv_changes@, old(recv_changes)@),
    {
        // See comments above about the relatively high cost of this logging, and our
        // options for improving it if performance limits users who want other logging.
        self.inner.as_ref().map(|l| {

            let mut messages = Vec::with_capacity(recv_changes.len());
            let mut internal = Vec::with_capacity(recv_changes.len());

            for ((location, time), diff) in recv_changes.iter() {

                match location.port {
                    Port::Target(port) => {
                        messages.push((location.node, port, time.clone(), *diff))
                    },
                    Port::Source(port) => {
                        internal.push((location.node, port, time.clone(), *diff))
                    }
                }
            }

            l.log(crate::ports::timely::shims::logging::TimelyProgressEvent {
                is_send: false,
                source,
                seq_no: counter,
                channel,
                identifier,
                messages,
                internal,
            });
        });
    }
}

/// Manages broadcasting of progress updates to and receiving updates from workers.
// [port, D2] `T` sits under the opaque channel and logger, non-positive positions for Verus.
#[verifier::reject_recursive_types(T)]
pub struct Progcaster<T:Timestamp> {
    /// [port, D2, T13] Pusher into which we send progress updates, and puller from which we
    /// recv them, as one opaque channel.
    channel: ProgressChannel<T>,
    /// Source worker index
    source: usize,
    /// Sequence number counter
    counter: usize,
    /// Global identifier of the scope that owns this `Progcaster`.
    identifier: usize,
    /// Communication channel identifier
    channel_identifier: usize,
    /// An optional logger to record progress messages.
    progress_logging: ProgressLogging<T>,
}

impl<T:Timestamp+Send> Progcaster<T> {
    /// [D2] The dataflow shape the channel carries (the subgraph's well-formedness ties it to
    /// its tracker's).
    pub closed spec fn shape(&self) -> Seq<(int, int)> {
        self.channel.shape()
    }

    /// Sends pointstamp changes to all workers.
    pub fn send(&mut self, changes: &mut ChangeBatch<(Location, T)>)
        requires old(changes).wf() && old(changes).wf_ord(),
        ensures changes.wf() && changes.wf_ord(), changes@.len() == 0, self.shape() == old(self).shape(),
    {

        changes.compact();
        if !changes.is_empty() {

            self.progress_logging.log_send(changes, self.source, self.channel_identifier, self.counter, self.identifier);

            // [port, D2, T3] `std::mem::take(changes)` (no vstd spec) as the swap it performs.
            let mut taken: ChangeBatch<(Location, T)> = ChangeBatch::new();
            core::mem::swap(changes, &mut taken);
            let payload = (self.source, self.counter, taken);
            let to_push = Some(Bincode { payload });
            let to_push = self.channel.push(to_push);

            if let Some(pushed) = to_push {
                *changes = pushed.payload.2;
                changes.clear();
            }

            // [port, D2, T8] the sequence number wraps as the original's does in release.
            self.counter = self.counter.wrapping_add(1);
        }
    }

    /// Receives pointstamp changes from all workers.
    // [port, D2] No measure: the channel decides how many messages are pending.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn recv(&mut self, changes: &mut ChangeBatch<(Location, T)>)
        requires old(changes).wf() && old(changes).wf_ord(),
        ensures changes.wf() && changes.wf_ord(), self.shape() == old(self).shape(),
            // every key is an old key or a location of this dataflow
            forall|i: int| 0 <= i < changes@.len() ==>
                ChangeBatch::<(Location, T)>::key_in(old(changes)@, (#[trigger] changes@[i]).0)
                || Tracker::<T>::loc_ok(self.shape(), changes@[i].0.0),
    {

        while let Some(message) = self.channel.pull()
            invariant
                changes.wf() && changes.wf_ord(), self.shape() == old(self).shape(),
                forall|i: int| 0 <= i < changes@.len() ==>
                    ChangeBatch::<(Location, T)>::key_in(old(changes)@, (#[trigger] changes@[i]).0)
                    || Tracker::<T>::loc_ok(self.shape(), changes@[i].0.0),
        {
            // [port, D2, T13] the message is owned (taken out of the puller's slot): `.payload`
            // instead of the `Deref` the original goes through.
            let mut message = message;
            let source = message.payload.0;
            let counter = message.payload.1;
            let recv_changes = &mut message.payload.2;

            let channel = self.channel_identifier;

            let ghost shape = self.shape();
            let ghost delivered = recv_changes@;
            self.progress_logging.log_recv(recv_changes, source, counter, channel, self.identifier);
            let ghost logged = recv_changes@;
            let ghost prev = changes@;

            // The puller yields an owned, already deserialized message, which we
            // may drain. A zero-copy receive path would hand us a borrowed view
            // instead, and this would return to cloning.
            let drained = recv_changes.drain();
            let ghost rem = drained.remaining();
            proof {
                assert(drained.obeys_prophetic_iter_laws());
                // the drained keys are keys of the logged batch, which are keys of the delivered one
                ChangeBatch::<(Location, T)>::lemma_keys_subset_trans(rem, logged, delivered);
            }
            changes.extend(drained);

            proof {
                assert forall|i: int| 0 <= i < changes@.len() implies
                    ChangeBatch::<(Location, T)>::key_in(old(changes)@, (#[trigger] changes@[i]).0)
                    || Tracker::<T>::loc_ok(shape, changes@[i].0.0) by {
                    let k = changes@[i].0;
                    assert(ChangeBatch::<(Location, T)>::key_in(prev + rem, k));
                    let j = choose|j: int| 0 <= j < (prev + rem).len() && (#[trigger] (prev + rem)[j]).0 == k;
                    if j < prev.len() {
                        assert(prev[j].0 == k);
                    } else {
                        assert(rem[j - prev.len()].0 == k);
                        assert(ChangeBatch::<(Location, T)>::key_in(delivered, k));
                        let m = choose|m: int| 0 <= m < delivered.len() && (#[trigger] delivered[m]).0 == k;
                        assert(Tracker::<T>::loc_ok(shape, delivered[m].0.0));
                    }
                }
            }
        }

    }
}

} // verus!

// (plain Rust: the constructors take the `Worker` and the trait objects Verus does not know)
impl<T: Timestamp> ProgressChannel<T> {
    pub fn new(pusher: Box<dyn Push<ProgressMsg<T>>>, puller: Box<dyn Pull<ProgressMsg<T>>>) -> Self {
        ProgressChannel { pusher, puller }
    }
}

impl<T: Timestamp> ProgressLogging<T> {
    pub fn new(inner: Option<ProgressLogger<T>>) -> Self {
        ProgressLogging { inner }
    }
}

impl<T:Timestamp+Send> Progcaster<T> {
    /// Creates a new `Progcaster` using a channel from the supplied worker.
    pub fn new(worker: &crate::ports::timely::shims::worker::Worker, addr: Rc<[usize]>, identifier: usize, mut logging: Option<Logger>, progress_logging: Option<ProgressLogger<T>>) -> Progcaster<T> {

        let channel_identifier = worker.new_identifier();
        let (pusher, puller) = worker.broadcast(channel_identifier, addr);
        logging.as_mut().map(|l| l.log(crate::ports::timely::shims::logging::CommChannelsEvent {
            identifier: channel_identifier,
            kind: crate::ports::timely::shims::logging::CommChannelKind::Progress,
        }));
        let worker_index = worker.index();
        Progcaster {
            channel: ProgressChannel::new(pusher, puller),
            source: worker_index,
            counter: 0,
            identifier,
            channel_identifier,
            progress_logging: ProgressLogging::new(progress_logging),
        }
    }
}

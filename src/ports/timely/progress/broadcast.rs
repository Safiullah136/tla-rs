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
// [D3] the abstraction's multiset view and the received-message records
use crate::ports::timely::alpha::{zmset_of, key_laws, lemma_zmset_of_add, lemma_zmset_of_wf};
use crate::ports::timely::refine::{RecvRec, recs_sum, batch_msg};
use crate::protocol::Timely::zmset::ZMset;
use crate::protocol::Timely::zmset::{lemma_add_assoc, lemma_add_empty};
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
    // [A24, TMIO] The transport keeps no record any more: what was handed to the pusher and what the puller delivered
    // cross the caster's own records (`Progcaster::gsent`, `grecvd`, the library's `IoRec`) in `Progcaster::send` and
    // `recv`, the only callers of `push` and `pull` (`scripts/io_boundary_lint.py`).

    /// `self.pusher.push(&mut to_push); self.pusher.done();`: what the pusher left in the slot.
    /// [SB-3] IOMatch at the send: the caller names the message its log records (`auth`, ghost); while the batch's
    /// reading is known (`known`: an exact buffer of a lawful key type), the batch handed to the transport must
    /// read as that message. So an execution that pushed and did not return sent only what its log records.
    #[verifier::external_body]
    pub fn push(&mut self, to_push: Option<ProgressMsg<T>>, Ghost(auth): Ghost<ZMset<(int, T)>>, Ghost(known): Ghost<bool>) -> (r: Option<ProgressMsg<T>>)
        requires
            known && to_push is Some ==> batch_msg(old(self).shape(), to_push.unwrap().payload.2@) == auth,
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
            // [D3, G12] a delivered batch is exact (its sender's was; the wire carries the entries)
            r is Some ==> r.unwrap().payload.2.exact(),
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
            // [D3, G7] the compaction inside keeps the multiset (what `ChangeBatch::compact` ensures)
            recv_changes.exact() == old(recv_changes).exact(),
            recv_changes.exact() && key_laws::<(Location, T)>() ==> zmset_of(recv_changes@) == zmset_of(old(recv_changes)@),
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
    /// [A24, TMIO] The send record: the batches handed to the transport's pusher, in order, as the spec's multisets
    /// over `(location, time)`; crossed in `send` only, before the hand-over.
    gsent: Tracked<crate::protocol::ghost_log_io::IoRec<ZMset<(int, T)>>>,
    /// [A24, TMIO] The receive record: the messages the transport's puller delivered, in order, each as its sender,
    /// its sequence number and the spec's multiset of its batch; crossed in `recv` only, as each is taken.
    grecvd: Tracked<crate::protocol::ghost_log_io::IoRec<(int, int, ZMset<(int, T)>)>>,
}

impl<T:Timestamp+Send> Progcaster<T> {
    /// [D2] The dataflow shape the channel carries (the subgraph's well-formedness ties it to
    /// its tracker's).
    /// [R2] The worker's rank (the `source` field): where its broadcasts are recorded as sent from.
    pub closed spec fn spec_source(&self) -> int { self.source as int }

    pub closed spec fn shape(&self) -> Seq<(int, int)> {
        self.channel.shape()
    }

    /// [R8] What this caster has handed the transport (the channel's record).
    pub closed spec fn sent(&self) -> Seq<ZMset<(int, T)>> { self.gsent@@ }
    /// [IOMatch-in] What the transport has delivered to this worker (the channel's record).
    pub closed spec fn received(&self) -> Seq<(int, int, ZMset<(int, T)>)> { self.grecvd@@ }

    /// Sends pointstamp changes to all workers.
    // [R8] Returns (ghost) whether a batch went out: the transport receives the compacted buffer
    // only when it is non-empty, and the ghost log records a `SendUpd` exactly then (a `SendUpd`
    // recorded without a transmission would put a message in the model's FIFO queue that no receiver
    // ever consumes, and the composition's premise on later receives could not hold).
    // [SB-3] `auth` (ghost) is the message the caller's log records for this send: the buffer's reading.
    pub fn send(&mut self, changes: &mut ChangeBatch<(Location, T)>, Ghost(auth): Ghost<ZMset<(int, T)>>) -> (pushed: Ghost<bool>)
        requires old(changes).wf() && old(changes).wf_ord(),
            old(changes).exact() && key_laws::<(Location, T)>() ==> batch_msg(old(self).shape(), old(changes)@) == auth,
        ensures changes.wf() && changes.wf_ord(), changes@.len() == 0, self.shape() == old(self).shape(),
            !pushed@ ==> self.sent() == old(self).sent(),
            // [§8.6] half 1, whatever the batch's reading: a batch handed over is one message the send record gained
            pushed@ ==> exists|m: ZMset<(int, T)>| #[trigger] crate::protocol::ghost_log_io::sent_gains(old(self).sent(), self.sent(), seq![m]),
            self.received() == old(self).received(), // [crate::protocol::ghost_log_io::Match-in]
            old(changes).exact() && key_laws::<(Location, T)>() ==> {
                &&& pushed@ ==> self.sent() == old(self).sent().push(batch_msg(self.shape(), old(changes)@))
                &&& !pushed@ ==> zmset_of(old(changes)@) == ZMset::<(Location, T)>::empty()
            },
    {
        let ghost mut pushed = false;
        let ghost mut gm: ZMset<(int, T)> = ZMset::empty(); // [§8.6] the batch that crossed, if one did
        let ghost known = old(changes).exact() && key_laws::<(Location, T)>(); // [SB-3] the batch's reading is known
        changes.compact();
        if !changes.is_empty() {

            self.progress_logging.log_send(changes, self.source, self.channel_identifier, self.counter, self.identifier);

            // [port, D2, T3] `std::mem::take(changes)` (no vstd spec) as the swap it performs.
            let ghost compacted = changes@;
            let mut taken: ChangeBatch<(Location, T)> = ChangeBatch::new();
            core::mem::swap(changes, &mut taken);
            let payload = (self.source, self.counter, taken);
            let to_push = Some(Bincode { payload });
            proof {
                // [SB-3] the compaction kept the multiset (while exact), so the batch pushed reads as the recorded message
                if old(changes).exact() && key_laws::<(Location, T)>() {
                    assert(zmset_of(compacted) == zmset_of(old(changes)@));
                    assert(batch_msg(self.shape(), compacted) == batch_msg(self.shape(), old(changes)@));
                }
            }
            // [A24, TMIO] the batch crosses the send record, then is handed to the transport (record before hand-out)
            proof {
                let ghost s0 = self.gsent@@;
                let ghost m = batch_msg(self.shape(), compacted);
                self.gsent.borrow_mut().cross(seq![m]);
                assert(crate::protocol::ghost_log_io::sent_gains(s0, self.gsent@@, seq![m])); // [§8.6]
                gm = m;
                crate::protocol::ghost_log_io::lemma_crossed_one(s0, self.gsent@@, m);
            }
            let to_push = self.channel.push(to_push, Ghost(auth), Ghost(known));
            proof {
                pushed = true;
                // the compaction kept the multiset (while exact), so the batch pushed reads as the buffer's
                if old(changes).exact() && key_laws::<(Location, T)>() {
                    assert(zmset_of(compacted) == zmset_of(old(changes)@));
                    assert(batch_msg(self.shape(), compacted) == batch_msg(self.shape(), old(changes)@));
                }
            }

            if let Some(pushed) = to_push {
                *changes = pushed.payload.2;
                changes.clear();
            }

            // [port, D2, T8] the sequence number wraps as the original's does in release.
            self.counter = self.counter.wrapping_add(1);
        }
        proof { if pushed { assert(crate::protocol::ghost_log_io::sent_gains(old(self).sent(), self.sent(), seq![gm])); } } // [§8.6]
        Ghost(pushed)
    }

    /// Receives pointstamp changes from all workers.
    // [port, D2] No measure: the channel decides how many messages are pending.
    #[verifier::exec_allows_no_decreases_clause]
    // [D3] Returns (ghost) the messages received: sender, sequence number and batch, for the
    // ghost log's RecvUpd entries; `changes` gains exactly their multisets (while exact).
    pub fn recv(&mut self, changes: &mut ChangeBatch<(Location, T)>) -> (recs: Ghost<Seq<RecvRec<T>>>)
        requires old(changes).wf() && old(changes).wf_ord(),
        ensures changes.wf() && changes.wf_ord(), self.shape() == old(self).shape(),
            self.sent() == old(self).sent(), // [R8]
            // [IOMatch-in] the records returned are the messages the transport delivered, in order
            self.received() == old(self).received() + crate::ports::timely::glog::recs_msgs(self.shape(), recs@),
            // every key is an old key or a location of this dataflow
            forall|i: int| 0 <= i < changes@.len() ==>
                ChangeBatch::<(Location, T)>::key_in(old(changes)@, (#[trigger] changes@[i]).0)
                || Tracker::<T>::loc_ok(self.shape(), changes@[i].0.0),
            changes.exact() ==> old(changes).exact(),
            changes.exact() && key_laws::<(Location, T)>() ==> zmset_of(changes@) == zmset_of(old(changes)@).add(recs_sum(recs@)),
            forall|k: int, i: int| 0 <= k < recs@.len() && 0 <= i < recs@[k].msg.len()
                ==> Tracker::<T>::loc_ok(self.shape(), (#[trigger] recs@[k].msg[i]).0.0),
    {
        let ghost mut recs: Seq<RecvRec<T>> = Seq::empty();
        proof {
            // [IOMatch-in] nothing taken yet
            assert(old(self).received() + crate::ports::timely::glog::recs_msgs(self.shape(), recs) =~= old(self).received());
            lemma_zmset_of_wf(old(changes)@);
            lemma_add_empty(zmset_of(old(changes)@));
        }
        while let Some(message) = self.channel.pull()
            invariant
                changes.wf() && changes.wf_ord(), self.shape() == old(self).shape(), self.sent() == old(self).sent(),
                self.received() == old(self).received() + crate::ports::timely::glog::recs_msgs(self.shape(), recs), // [IOMatch-in]
                forall|i: int| 0 <= i < changes@.len() ==>
                    ChangeBatch::<(Location, T)>::key_in(old(changes)@, (#[trigger] changes@[i]).0)
                    || Tracker::<T>::loc_ok(self.shape(), changes@[i].0.0),
                changes.exact() ==> old(changes).exact(),
                changes.exact() && key_laws::<(Location, T)>() ==> zmset_of(changes@) == zmset_of(old(changes)@).add(recs_sum(recs)),
                forall|k: int, i: int| 0 <= k < recs.len() && 0 <= i < recs[k].msg.len()
                    ==> Tracker::<T>::loc_ok(self.shape(), (#[trigger] recs[k].msg[i]).0.0),
        {
            // [port, D2, T13] the message is owned (taken out of the puller's slot): `.payload`
            // instead of the `Deref` the original goes through.
            let mut message = message;
            // [A24, TMIO] the delivered message crosses the receive record as it is taken
            proof {
                let ghost r0 = self.grecvd@@;
                let ghost m = (message.payload.0 as int, message.payload.1 as int, batch_msg(self.shape(), message.payload.2@));
                self.grecvd.borrow_mut().cross(seq![m]);
                crate::protocol::ghost_log_io::lemma_crossed_one(r0, self.grecvd@@, m);
            }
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
                // [D3] the batch gains the delivered message's multiset (while exact)
                let rec = RecvRec { from: source as int, seq: counter as int, msg: delivered };
                if changes.exact() && key_laws::<(Location, T)>() {
                    assert(zmset_of(changes@) == zmset_of(prev + rem));
                    lemma_zmset_of_add(prev, rem);
                    assert(zmset_of(rem) == zmset_of(delivered));
                    assert(recs_sum(recs.push(rec)) == recs_sum(recs).add(zmset_of(delivered))) by {
                        assert(recs.push(rec).drop_last() =~= recs);
                    }
                    lemma_add_assoc(zmset_of(old(changes)@), recs_sum(recs), zmset_of(delivered));
                }
                let recs0 = recs;
                recs = recs.push(rec);
                // [IOMatch-in] the transport's record gained this message
                assert(crate::ports::timely::glog::recs_msgs(shape, recs) =~= crate::ports::timely::glog::recs_msgs(shape, recs0).push((rec.from, rec.seq, batch_msg(shape, rec.msg))));
                assert(self.received() =~= old(self).received() + crate::ports::timely::glog::recs_msgs(shape, recs));
                assert forall|k: int, i: int| 0 <= k < recs.len() && 0 <= i < recs[k].msg.len()
                    implies Tracker::<T>::loc_ok(self.shape(), (#[trigger] recs[k].msg[i]).0.0) by {
                    if k < recs0.len() {
                        assert(recs[k] == recs0[k]);
                        assert(recs[k].msg[i] == recs0[k].msg[i]);
                        assert(Tracker::<T>::loc_ok(self.shape(), recs0[k].msg[i].0.0));
                    } else {
                        assert(recs[k] == rec);
                        assert(recs[k].msg[i] == delivered[i]);
                        assert(Tracker::<T>::loc_ok(shape, delivered[i].0.0));
                    }
                }
            }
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
        Ghost(recs)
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
            gsent: Tracked::assume_new(), grecvd: Tracked::assume_new(), // [A24, TMIO] the records (plain Rust: ghost, erased)
        }
    }
}

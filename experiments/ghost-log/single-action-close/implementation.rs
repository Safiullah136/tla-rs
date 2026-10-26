//! Executable data/queue operations with ghost tickets carried between calls.
use vstd::prelude::*;
use crate::*;
use crate::tickets::{self, Book, Ticket};
use crate::routing::{self, QueryInfo, append_job, query_job, routing as routed};

verus! {

pub struct Server {
    pub entries: Vec<u64>,
    pub output: Vec<Msg>,
    pub h: Ghost<Seq<Record>>,
    pub book: Ghost<Book>,
    /// The entry index used by ack(k) routes to an opaque, log-local ticket.
    pub pending_appends: Ghost<Map<usize, Ticket>>,
    /// Query parameters survive until their ticket can legally close.
    pub pending_queries: Ghost<Map<Ticket, QueryInfo>>,
}

impl Server {
    pub open spec fn inv(&self) -> bool {
        &&& couple(self.entries@, self.h@)
        &&& io_match(self.output@, self.h@)
        &&& log_refines(self.h@)
        &&& self.book@.wf(self.h@)
        &&& routed(self.entries@, self.h@, self.book@,
            self.pending_appends@, self.pending_queries@)
    }

    pub fn new() -> (s: Self)
        ensures s.inv(), s.h@ == Seq::<Record>::empty(),
            s.entries@ == Seq::<u64>::empty(), s.output@ == Seq::<Msg>::empty(),
            s.book@ == tickets::empty(),
            s.pending_appends@ == Map::<usize, Ticket>::empty(),
            s.pending_queries@ == Map::<Ticket, QueryInfo>::empty(),
    {
        proof { tickets::lemma_empty(); }
        Server {
            entries: Vec::new(), output: Vec::new(), h: Ghost(Seq::empty()),
            book: Ghost(tickets::empty()), pending_appends: Ghost(Map::empty()),
            pending_queries: Ghost(Map::empty()),
        }
    }

    /// Model one persistent append; no acknowledgement is sent or anticipated.
    #[verifier::rlimit(20)]
    pub fn append_entry(&mut self, value: u64) -> (k: usize)
        requires old(self).inv(), old(self).entries.len() < usize::MAX,
        ensures final(self).inv(), k == old(self).entries.len() + 1,
            final(self).entries@ == old(self).entries@.push(value),
            final(self).output@ == old(self).output@,
            final(self).h@ == old(self).h@.push(Record::Effect(Event::Set(final(self).entries@))),
            final(self).book@ == old(self).book@.begin().record(old(self).book@.next, old(self).h@.len() as int),
            final(self).pending_appends@ == old(self).pending_appends@.insert(k, old(self).book@.next),
            final(self).pending_queries@ == old(self).pending_queries@,
    {
        let ghost pre = *self;
        self.entries.push(value);
        let k = self.entries.len();
        proof {
            let t = pre.book@.next;
            let e = Event::Set(self.entries@);
            tickets::lemma_begin(pre.h@, pre.book@);
            let (next_h, next_book) = tickets::append(pre.h@, pre.book@.begin(), t, e);
            self.book@ = next_book;
            self.h@ = next_h;
            self.pending_appends@ = pre.pending_appends@.insert(k, t);
            assert(self.entries@.take(pre.entries@.len() as int) =~= pre.entries@);
            assert(self.entries@.take(k as int) =~= self.entries@);
            assert(self.h@.take(pre.h@.len() as int) =~= pre.h@);
            assert(self.entries@.take(pre.entries@.len() as int) =~= pre.entries@);
            assert(self.book@.ids(t) =~= seq![pre.h@.len() as int]);
            assert(append_job(self.entries@, self.h@, self.book@, k, t));
            assert forall|j: usize| self.pending_appends@.dom().contains(j)
                implies append_job(self.entries@, self.h@, self.book@, j, self.pending_appends@[j]) by {
                if j != k {
                    let u = pre.pending_appends@[j];
                    assert(append_job(pre.entries@, pre.h@, pre.book@, j, u));
                    routing::lemma_frame_append(pre.entries@, self.entries@, pre.h@, self.h@,
                        pre.book@, self.book@, j, u);
                }
            }
            assert forall|u: Ticket| self.pending_queries@.dom().contains(u)
                implies query_job(self.h@, self.book@, u, self.pending_queries@[u]) by {
                routing::lemma_frame_query(pre.h@, self.h@, pre.book@, self.book@,
                    u, pre.pending_queries@[u]);
            }
            assert forall|u: Ticket| self.book@.open(u) implies
                self.pending_queries@.dom().contains(u)
                || exists|j: usize| self.pending_appends@.dom().contains(j) && self.pending_appends@[j] == u by {
                if u == t {
                    assert(self.pending_appends@[k] == u);
                } else if !pre.pending_queries@.dom().contains(u) {
                    assert(pre.book@.open(u));
                    let j = choose|j: usize| pre.pending_appends@.dom().contains(j) && pre.pending_appends@[j] == u;
                    assert(append_job(pre.entries@, pre.h@, pre.book@, j, u));
                    assert(j != k);
                    assert(self.pending_appends@[j] == u);
                }
            }
            assert(routed(self.entries@, self.h@, self.book@, self.pending_appends@, self.pending_queries@));
        }
        k
    }

    pub fn flush_two(&mut self, x: u64, y: u64)
        requires old(self).inv(), old(self).entries.len() <= usize::MAX - 2,
        ensures final(self).inv(),
            final(self).entries@ == old(self).entries@.push(x).push(y),
            final(self).output@ == old(self).output@,
            final(self).h@ == old(self).h@
                .push(Record::Effect(Event::Set(old(self).entries@.push(x))))
                .push(Record::Effect(Event::Set(old(self).entries@.push(x).push(y)))),
            final(self).book@ == old(self).book@.begin()
                .record(old(self).book@.next, old(self).h@.len() as int)
                .begin().record(old(self).book@.next + 1, old(self).h@.len() as int + 1),
            final(self).pending_appends@ == old(self).pending_appends@
                .insert((old(self).entries.len() + 1) as usize, old(self).book@.next)
                .insert((old(self).entries.len() + 2) as usize, old(self).book@.next + 1),
            final(self).pending_queries@ == old(self).pending_queries@,
    {
        self.append_entry(x);
        self.append_entry(y);
    }

    #[verifier::rlimit(20)]
    pub fn ack(&mut self, k: usize)
        requires old(self).inv(), old(self).pending_appends@.dom().contains(k),
            old(self).book@.ids(old(self).pending_appends@[k]).len() == 1,
        ensures final(self).inv(), final(self).entries@ == old(self).entries@,
            final(self).h@ == old(self).h@.push(Record::Effect(Event::Send(Msg::Ack(k)))),
            final(self).output@ == old(self).output@.push(Msg::Ack(k)),
            final(self).book@ == old(self).book@.record(old(self).pending_appends@[k], old(self).h@.len() as int),
            final(self).pending_appends@ == old(self).pending_appends@,
            final(self).pending_queries@ == old(self).pending_queries@,
    {
        let ghost pre = *self;
        // The routing key is the existing executable argument, not a log search.
        let ghost t = self.pending_appends@[k];
        self.output.push(Msg::Ack(k));
        proof {
            let (next_h, next_book) = tickets::append(pre.h@, pre.book@, t, Event::Send(Msg::Ack(k)));
            self.book@ = next_book;
            self.h@ = next_h;
            assert(self.h@.take(pre.h@.len() as int) =~= pre.h@);
            assert(self.entries@.take(pre.entries@.len() as int) =~= pre.entries@);
            assert(append_job(pre.entries@, pre.h@, pre.book@, k, t));
            assert(pre.book@.ids(t) =~= seq![pre.book@.ids(t)[0]]);
            assert(self.book@.ids(t) =~= seq![pre.book@.ids(t)[0], pre.h@.len() as int]);
            assert(append_job(self.entries@, self.h@, self.book@, k, t));
            assert forall|j: usize| self.pending_appends@.dom().contains(j)
                implies append_job(self.entries@, self.h@, self.book@, j, self.pending_appends@[j]) by {
                if j != k {
                    let u = pre.pending_appends@[j];
                    assert(u != t);
                    routing::lemma_frame_append(pre.entries@, self.entries@, pre.h@, self.h@,
                        pre.book@, self.book@, j, u);
                }
            }
            assert forall|u: Ticket| self.pending_queries@.dom().contains(u)
                implies query_job(self.h@, self.book@, u, self.pending_queries@[u]) by {
                assert(u != t);
                routing::lemma_frame_query(pre.h@, self.h@, pre.book@, self.book@,
                    u, pre.pending_queries@[u]);
            }
            assert forall|u: Ticket| self.book@.open(u) implies
                self.pending_queries@.dom().contains(u)
                || exists|j: usize| self.pending_appends@.dom().contains(j) && self.pending_appends@[j] == u by {
                assert(pre.book@.open(u));
                if !pre.pending_queries@.dom().contains(u) {
                    let j = choose|j: usize| pre.pending_appends@.dom().contains(j) && pre.pending_appends@[j] == u;
                    assert(self.pending_appends@.dom().contains(j));
                    assert(self.pending_appends@[j] == u);
                }
            }
            assert(routed(self.entries@, self.h@, self.book@, self.pending_appends@, self.pending_queries@));
        }
    }

    #[verifier::rlimit(20)]
    pub fn query(&mut self, r: usize) -> (out: (bool, Ghost<Ticket>))
        requires old(self).inv(),
        ensures final(self).inv(), final(self).entries@ == old(self).entries@,
            out.0 == (r >= old(self).entries.len()), out.1@ == old(self).book@.next,
            final(self).h@ == old(self).h@.push(Record::Effect(Event::Send(Msg::Reply(out.0)))),
            final(self).output@ == old(self).output@.push(Msg::Reply(out.0)),
            final(self).book@ == old(self).book@.begin().record(out.1@, old(self).h@.len() as int),
            final(self).pending_appends@ == old(self).pending_appends@,
            final(self).pending_queries@ == old(self).pending_queries@.insert(out.1@,
                QueryInfo { request: r, at_len: old(self).entries@.len() }),
    {
        let ghost pre = *self;
        let ghost t = self.book@.next;
        let ok = r >= self.entries.len();
        self.output.push(Msg::Reply(ok));
        proof {
            let e = Event::Send(Msg::Reply(ok));
            tickets::lemma_begin(pre.h@, pre.book@);
            let (next_h, next_book) = tickets::append(pre.h@, pre.book@.begin(), t, e);
            self.book@ = next_book;
            self.h@ = next_h;
            self.pending_queries@ = pre.pending_queries@.insert(t,
                QueryInfo { request: r, at_len: pre.entries@.len() });
            assert(self.h@.take(pre.h@.len() as int) =~= pre.h@);
            assert(self.entries@.take(pre.entries@.len() as int) =~= pre.entries@);
            assert(self.book@.ids(t) =~= seq![pre.h@.len() as int]);
            assert(query_job(self.h@, self.book@, t, self.pending_queries@[t]));
            assert forall|j: usize| self.pending_appends@.dom().contains(j)
                implies append_job(self.entries@, self.h@, self.book@, j, self.pending_appends@[j]) by {
                routing::lemma_frame_append(pre.entries@, self.entries@, pre.h@, self.h@,
                    pre.book@, self.book@, j, pre.pending_appends@[j]);
            }
            assert forall|u: Ticket| self.pending_queries@.dom().contains(u)
                implies query_job(self.h@, self.book@, u, self.pending_queries@[u]) by {
                if u != t {
                    routing::lemma_frame_query(pre.h@, self.h@, pre.book@, self.book@,
                        u, pre.pending_queries@[u]);
                }
            }
            assert forall|u: Ticket| self.book@.open(u) implies
                self.pending_queries@.dom().contains(u)
                || exists|j: usize| self.pending_appends@.dom().contains(j) && self.pending_appends@[j] == u by {
                if u != t && !pre.pending_queries@.dom().contains(u) {
                    assert(pre.book@.open(u));
                    let j = choose|j: usize| pre.pending_appends@.dom().contains(j) && pre.pending_appends@[j] == u;
                    assert(append_job(pre.entries@, pre.h@, pre.book@, j, u));
                    assert(self.pending_appends@[j] == u);
                }
            }
            assert(routed(self.entries@, self.h@, self.book@, self.pending_appends@, self.pending_queries@));
        }
        (ok, Ghost(t))
    }

    pub open spec fn can_close_append(&self, k: usize) -> bool {
        self.pending_appends@.dom().contains(k) && close_ok(self.h@,
            Action::Append(self.entries@[k as int - 1]), self.book@.ids(self.pending_appends@[k]))
    }

    #[verifier::rlimit(20)]
    pub fn close_append(&mut self, k: usize)
        requires old(self).inv(), old(self).can_close_append(k),
        ensures final(self).inv(),
            final(self).h@ == old(self).h@.push(Record::Close {
                action: Action::Append(old(self).entries@[k as int - 1]),
                selected: old(self).book@.ids(old(self).pending_appends@[k]) }),
            final(self).book@ == old(self).book@.retire(old(self).pending_appends@[k]),
            final(self).entries@ == old(self).entries@, final(self).output@ == old(self).output@,
            final(self).pending_appends@ == old(self).pending_appends@.remove(k),
            final(self).pending_queries@ == old(self).pending_queries@,
    {
        let ghost pre = *self;
        proof {
            let t = pre.pending_appends@[k];
            let a = Action::Append(pre.entries@[k as int - 1]);
            let (next_h, next_book) = tickets::close(pre.h@, pre.book@, t, a);
            self.h@ = next_h;
            self.book@ = next_book;
            self.pending_appends@ = pre.pending_appends@.remove(k);
            assert(self.h@.take(pre.h@.len() as int) =~= pre.h@);
            assert(self.entries@.take(pre.entries@.len() as int) =~= pre.entries@);
            assert forall|j: usize| self.pending_appends@.dom().contains(j)
                implies append_job(self.entries@, self.h@, self.book@, j, self.pending_appends@[j]) by {
                let u = pre.pending_appends@[j];
                assert(u != t);
                routing::lemma_frame_append(pre.entries@, self.entries@, pre.h@, self.h@,
                    pre.book@, self.book@, j, u);
            }
            assert forall|u: Ticket| self.pending_queries@.dom().contains(u)
                implies query_job(self.h@, self.book@, u, self.pending_queries@[u]) by {
                assert(u != t);
                routing::lemma_frame_query(pre.h@, self.h@, pre.book@, self.book@,
                    u, pre.pending_queries@[u]);
            }
            assert forall|u: Ticket| self.book@.open(u) implies
                self.pending_queries@.dom().contains(u)
                || exists|j: usize| self.pending_appends@.dom().contains(j) && self.pending_appends@[j] == u by {
                if !pre.pending_queries@.dom().contains(u) {
                    assert(pre.book@.open(u));
                    let j = choose|j: usize| pre.pending_appends@.dom().contains(j) && pre.pending_appends@[j] == u;
                    assert(append_job(pre.entries@, pre.h@, pre.book@, j, u));
                    assert(j != k);
                    assert(self.pending_appends@[j] == u);
                }
            }
            assert(routed(self.entries@, self.h@, self.book@, self.pending_appends@, self.pending_queries@));
        }
    }

    pub open spec fn can_close_query(&self, t: Ticket) -> bool {
        self.pending_queries@.dom().contains(t)
            && close_ok(self.h@, Action::Query(self.pending_queries@[t].request), self.book@.ids(t))
    }

    #[verifier::rlimit(20)]
    pub fn close_query(&mut self, Ghost(t): Ghost<Ticket>)
        requires old(self).inv(), old(self).can_close_query(t),
        ensures final(self).inv(),
            final(self).h@ == old(self).h@.push(Record::Close {
                action: Action::Query(old(self).pending_queries@[t].request), selected: old(self).book@.ids(t) }),
            final(self).book@ == old(self).book@.retire(t),
            final(self).entries@ == old(self).entries@, final(self).output@ == old(self).output@,
            final(self).pending_appends@ == old(self).pending_appends@,
            final(self).pending_queries@ == old(self).pending_queries@.remove(t),
    {
        let ghost pre = *self;
        proof {
            let a = Action::Query(pre.pending_queries@[t].request);
            let (next_h, next_book) = tickets::close(pre.h@, pre.book@, t, a);
            self.h@ = next_h;
            self.book@ = next_book;
            self.pending_queries@ = pre.pending_queries@.remove(t);
            assert(self.h@.take(pre.h@.len() as int) =~= pre.h@);
            assert(self.entries@.take(pre.entries@.len() as int) =~= pre.entries@);
            assert forall|j: usize| self.pending_appends@.dom().contains(j)
                implies append_job(self.entries@, self.h@, self.book@, j, self.pending_appends@[j]) by {
                let u = pre.pending_appends@[j];
                assert(u != t);
                routing::lemma_frame_append(pre.entries@, self.entries@, pre.h@, self.h@,
                    pre.book@, self.book@, j, u);
            }
            assert forall|u: Ticket| self.pending_queries@.dom().contains(u)
                implies query_job(self.h@, self.book@, u, self.pending_queries@[u]) by {
                routing::lemma_frame_query(pre.h@, self.h@, pre.book@, self.book@,
                    u, pre.pending_queries@[u]);
            }
            assert forall|u: Ticket| self.book@.open(u) implies
                self.pending_queries@.dom().contains(u)
                || exists|j: usize| self.pending_appends@.dom().contains(j) && self.pending_appends@[j] == u by {
                assert(pre.book@.open(u));
                assert(u != t);
                if !pre.pending_queries@.dom().contains(u) {
                    let j = choose|j: usize| pre.pending_appends@.dom().contains(j) && pre.pending_appends@[j] == u;
                    assert(self.pending_appends@[j] == u);
                }
            }
            assert(routed(self.entries@, self.h@, self.book@, self.pending_appends@, self.pending_queries@));
        }
    }
}

} // verus!

//! Multiple appenders and queries share one Server and one append-only history.
//! Every operation uses acquire -> Inv + exact delta -> release.
use vstd::prelude::*;
use vstd::resource::{Loc, iset::GhostISubset};
use crate::framework as f;
use crate::model::{self as m, Event, Msg, Service};
use crate::implementation::{messages, Mode};
use crate::batch::persist_events;
use crate::concurrent_framework as cf;
use crate::concurrent_rules as cr;
use crate::multiwriter_rules as mr;
use crate::multiwriter_lock::{Shared,LockInv};
use crate::history_resource::Prefix;
use crate::entry_credits::Credits;
use crate::concurrent::Observation;

verus! {

pub open spec fn any_event() -> spec_fn(Event) -> bool {
    |_: Event| true
}

pub open spec fn ack_delta(i: usize, sent: bool) -> Seq<Event> {
    if sent {
        seq![Event::SendAck(i)]
    } else {
        Seq::empty()
    }
}

pub struct Client {
    shared: Shared,
    last: Tracked<Prefix<Event>>,
}

impl Client {
    #[verifier::type_invariant]
    spec fn same_service(self) -> bool {
        self.last@.id() == self.shared.pred().id
    }

    pub closed spec fn history(self) -> Seq<Event> {
        self.last@@
    }

    pub closed spec fn service(self) -> LockInv {
        self.shared.pred()
    }

    pub fn new(shared: Shared) -> (out: Self)
        ensures
            out.service() == shared.pred(),
    {
        reveal(Client::service);
        let (p, g) = shared.acquire();
        proof {
            assert(cf::extends(p.server.log@, p.server.log@)) by {
                assert(p.server.log@.take(p.server.log@.len() as int) =~= p.server.log@);
            }
        }
        let last = g.release(&shared, p);
        Self { shared, last }
    }

    pub fn fork(&self) -> (out: Self)
        ensures
            out.service() == self.service(),
            out.history() == self.history(),
    {
        reveal(Client::service);
        reveal(Client::history);
        proof {
            use_type_invariant(self);
        }
        let tracked last = self.last.borrow().duplicate();
        Self { shared: self.shared.clone(), last: Tracked(last) }
    }

    pub fn snapshot(&self) -> (out: Tracked<Prefix<Event>>)
        ensures
            out@.id() == self.service().id,
            out@@ == self.history(),
    {
        reveal(Client::service);
        reveal(Client::history);
        proof {
            use_type_invariant(self);
        }
        let tracked receipt = self.last.borrow().duplicate();
        Tracked(receipt)
    }

    pub fn share(&self) -> (out: Shared)
        ensures
            out.pred() == self.service(),
    {
        reveal(Client::service);
        self.shared.clone()
    }

    #[verifier::rlimit(30)]
    pub fn persist(&mut self, data: &Vec<u64>, Tracked(credits): Tracked<Credits>) -> (out: Batch)
        requires
            credits.id() == old(self).service().credits,
            credits@ == data@.len(),
        ensures
            final(self).service() == old(self).service(),
            out.wf(),
            out.service() == final(self).service().id,
            out.range_id() == final(self).service().ranges,
            out.data() == data@,
            out.history() == final(self).history(),
            cf::operation(
                old(self).history(),
                final(self).history(),
                persist_events(data@),
                any_event(),
            ),
    {
        hide(f::log_inv);
        hide(f::valid);
        hide(f::replay);
        reveal(Client::service);
        reveal(Client::history);
        proof {
            use_type_invariant(&*self);
        }
        let ghost before = self.history();
        let (mut p, g) = self.shared.acquire();
        let ghost h = p.server.log@;
        proof {
            p.history.borrow().resume(self.last.borrow());
            p.used.borrow_mut().bounded(&credits);
        }
        let start = p.server.ram.base + p.server.ram.tail.len();
        p.server.persist_batch(data);
        let end = start + data.len();
        let tracked range;
        proof {
            p.used.borrow_mut().combine(credits);
            assert(p.ranges@@.disjoint(mr::indices(start as nat, end as nat)));
            assert(p.ranges@@.union(mr::indices(start as nat, end as nat)) =~= mr::indices(
                0,
                end as nat,
            ));
            range = p.ranges.borrow_mut().insert_set(mr::indices(start as nat, end as nat));
            assert(cf::extends(h, p.server.log@)) by {
                assert(p.server.log@.take(h.len() as int) =~= h);
            }
            assert(cf::interference(before, h, any_event()));
            assert(cf::operation(before, p.server.log@, persist_events(data@), any_event()));
            assert(p.server.logical().entries.subrange(start as int, end as int) =~= data@);
        }
        let last = g.release(&self.shared, p);
        let tracked receipt = last.borrow().duplicate();
        self.last = last;
        Batch { start, end, data: Ghost(data@), persisted: Tracked(receipt), range: Tracked(range) }
    }

    /// Stable existence comes from the earlier receipt; absence is checked now.
    /// Returning false means another invocation already sent this exact Ack.
    #[verifier::rlimit(30)]
    pub fn ack_if_needed(&mut self, Tracked(past): Tracked<&Prefix<Event>>, index: usize) -> (sent:
        bool)
        requires
            past.id() == old(self).service().id,
            0 < index <= mr::state(past@).entries.len(),
        ensures
            final(self).service() == old(self).service(),
            cf::operation(
                old(self).history(),
                final(self).history(),
                ack_delta(index, sent),
                any_event(),
            ),
            cf::extends(past@, final(self).history()),
            mr::state(final(self).history()).sent.contains(Msg::Ack(index)),
            mr::state(past@).sent.contains(Msg::Ack(index)) ==> !sent,
    {
        hide(f::log_inv);
        hide(f::valid);
        hide(f::replay);
        reveal(Client::service);
        reveal(Client::history);
        proof {
            use_type_invariant(&*self);
        }
        let ghost before = self.history();
        let (mut p, g) = self.shared.acquire();
        let ghost h = p.server.log@;
        proof {
            p.history.borrow().resume(self.last.borrow());
            p.history.borrow().resume(past);
            mr::stable(past@, h);
        }
        let mut found = false;
        let mut j = 0usize;
        while j < p.server.sent.len()
            invariant
                j <= p.server.sent.len(),
                found == p.server.sent@.take(j as int).contains(Msg::Ack(index)),
            decreases p.server.sent.len() - j,
        {
            if let Msg::Ack(k) = p.server.sent[j] {
                if k == index {
                    found = true;
                }
            }
            proof {
                assert(p.server.sent@.take(j as int).push(p.server.sent@[j as int])
                    =~= p.server.sent@.take(j + 1));
                vstd::seq_lib::lemma_seq_contains_after_push(
                    p.server.sent@.take(j as int),
                    p.server.sent@[j as int],
                    Msg::Ack(index),
                );
            }
            j += 1;
        }
        proof {
            assert(p.server.sent@.take(p.server.sent@.len() as int) =~= p.server.sent@);
        }
        if !found {
            proof {
                cf::resume::<mr::AckRule>(index, past@, p.server, p.server.log@);
            }
            p.server.ack(index);
        }
        proof {
            assert(p.server.log@ =~= h + ack_delta(index, !found));
            assert(cf::extends(h, p.server.log@)) by {
                assert(p.server.log@.take(h.len() as int) =~= h);
            }
            cf::extends_transitive(past@, h, p.server.log@);
            assert(cf::interference(before, h, any_event()));
            assert(cf::operation(before, p.server.log@, ack_delta(index, !found), any_event()));
        }
        self.last = g.release(&self.shared, p);
        !found
    }

    #[verifier::rlimit(30)]
    pub fn append(&mut self, data: &Vec<u64>, credits: Tracked<Credits>) -> (out: Completed)
        requires
            credits@.id() == old(self).service().credits,
            credits@@ == data@.len(),
        ensures
            final(self).service() == old(self).service(),
            out.wf(),
            out.batch.service() == final(self).service().id,
            out.batch.range_id() == final(self).service().ranges,
            out.batch.data() == data@,
            out.history() == final(self).history(),
            exists|steps: Seq<Seq<Event>>|
                #![auto]
                steps.len() == data@.len() + 1 && steps[0] == persist_events(data@)
                    && cf::operations(
                    old(self).history(),
                    final(self).history(),
                    steps,
                    any_event(),
                ),
    {
        reveal(Client::service);
        reveal(Client::history);
        let ghost before = self.history();
        let batch = self.persist(data, credits);
        let ghost steps = seq![persist_events(data@)];
        proof {
            cf::operations_one(before, self.history(), persist_events(data@), any_event());
        }
        let mut i = batch.start;
        while i < batch.end
            invariant
                batch.wf(),
                batch.service() == self.service().id,
                batch.range_id() == self.service().ranges,
                batch.data() == data@,
                self.service() == old(self).service(),
                batch.start <= i <= batch.end,
                mr::at(self.history(), batch.start as nat, data@),
                mr::done(self.history(), batch.start as nat, i as nat),
                steps.len() == i - batch.start + 1,
                steps[0] == persist_events(data@),
                cf::operations(before, self.history(), steps, any_event()),
            decreases batch.end - i,
        {
            let ghost prev = self.history();
            let sent = self.ack_if_needed(Tracked(batch.persisted.borrow()), i + 1);
            proof {
                cf::operation_extends(
                    prev,
                    self.history(),
                    ack_delta((i + 1) as usize, sent),
                    any_event(),
                );
                mr::stable_batch(prev, self.history(), batch.start as nat, data@, i as nat);
                cf::operations_push(
                    before,
                    prev,
                    self.history(),
                    steps,
                    ack_delta((i + 1) as usize, sent),
                    any_event(),
                );
                steps = steps.push(ack_delta((i + 1) as usize, sent));
                assert(mr::done(self.history(), batch.start as nat, (i + 1) as nat));
            }
            i += 1;
        }
        proof {
            use_type_invariant(&*self);
            assert(mr::done(self.history(), batch.start as nat, batch.end as nat));
            assert(mr::at(self.history(), batch.start as nat, batch.data()));
        }
        let tracked finished = self.last.borrow().duplicate();
        proof {
            assert(exists|ss: Seq<Seq<Event>>|
                #![auto]
                ss.len() == data@.len() + 1 && ss[0] == persist_events(data@) && cf::operations(
                    before,
                    self.history(),
                    ss,
                    any_event(),
                )) by {
                assert(steps.len() == data@.len() + 1);
            }
        }
        Completed { batch, finished: Tracked(finished) }
    }
}

pub struct Batch {
    pub start: usize,
    pub end: usize,
    pub data: Ghost<Seq<u64>>,
    pub persisted: Tracked<Prefix<Event>>,
    pub range: Tracked<GhostISubset<int>>,
}

impl Batch {
    pub open spec fn data(self) -> Seq<u64> {
        self.data@
    }

    pub open spec fn service(self) -> Loc {
        self.persisted@.id()
    }

    pub open spec fn range_id(self) -> Loc {
        self.range@.id()
    }

    pub open spec fn history(self) -> Seq<Event> {
        self.persisted@@
    }

    pub open spec fn wf(self) -> bool {
        self.start <= self.end && self.end - self.start == self.data().len() && self.range@@
            == mr::indices(self.start as nat, self.end as nat) && mr::at(
            self.history(),
            self.start as nat,
            self.data(),
        )
    }
}

pub struct Completed {
    pub batch: Batch,
    pub finished: Tracked<Prefix<Event>>,
}

impl Completed {
    pub open spec fn history(self) -> Seq<Event> {
        self.finished@@
    }

    pub open spec fn wf(self) -> bool {
        self.batch.wf() && self.finished@.id() == self.batch.service() && mr::at(
            self.history(),
            self.batch.start as nat,
            self.batch.data(),
        ) && mr::done(self.history(), self.batch.start as nat, self.batch.end as nat)
    }
}

pub fn query(shared: &Shared, limit: usize) {
    let (mut p, g) = shared.acquire();
    let ghost h = p.server.log@;
    p.server.reply(limit);
    proof {
        assert(p.server.log@.take(h.len() as int) =~= h);
    }
    let _receipt = g.release(shared, p);
}

pub fn reader(shared: &Shared, rounds: usize) {
    let mut i = 0usize;
    while i < rounds
        invariant
            i <= rounds,
        decreases rounds - i,
    {
        query(shared, i % 3);
        i += 1;
    }
}

/// Consume the two disjoint completed batches and the unused capacity rights.
/// No global completion fact is assumed: it is obtained from their union.
#[verifier::rlimit(40)]
pub fn finish(
    shared: &Shared,
    mut a: Completed,
    b: Completed,
    Tracked(unused): Tracked<Credits>,
) -> (out: Observation)
    requires
        a.wf(),
        b.wf(),
        a.batch.service() == shared.pred().id,
        b.batch.service() == shared.pred().id,
        a.batch.range_id() == shared.pred().ranges,
        b.batch.range_id() == shared.pred().ranges,
        unused.id() == shared.pred().credits,
        unused@ + a.batch.data().len() + b.batch.data().len() == usize::MAX,
    ensures
        out.correct(a.batch.data() + b.batch.data()) || out.correct(
            b.batch.data() + a.batch.data(),
        ),
{
    hide(f::log_inv);
    hide(f::valid);
    hide(f::replay);
    let (mut p, g) = shared.acquire();
    let ghost acquired = p.server.log@;
    let ghost data = p.server.logical().entries;
    proof {
        p.history.borrow().resume(a.finished.borrow());
        p.history.borrow().resume(b.finished.borrow());
        mr::stable_batch(
            a.history(),
            acquired,
            a.batch.start as nat,
            a.batch.data(),
            a.batch.end as nat,
        );
        mr::stable_batch(
            b.history(),
            acquired,
            b.batch.start as nat,
            b.batch.data(),
            b.batch.end as nat,
        );
        a.batch.range.borrow_mut().disjoint(b.batch.range.borrow());
        p.used.borrow_mut().bounded(&unused);
        mr::joined_complete(
            acquired,
            a.batch.start as nat,
            a.batch.data(),
            b.batch.start as nat,
            b.batch.data(),
        );
        // The ordinary Server proof is shared with the existing Close theory.
    }
    let out = publish(&mut p.server);
    let _receipt = g.release(shared, p);
    out
}

/// A sequential Inv-preserving final observation, called while holding the lock.
#[verifier::rlimit(30)]
pub fn publish(server: &mut crate::implementation::Server) -> (out: Observation)
    requires
        old(server).inv(),
        old(server).mode == Mode::Ready,
        cr::complete(old(server).logical()),
    ensures
        final(server).inv(),
        final(server).mode == Mode::Ready,
        final(server).logical().entries == old(server).logical().entries,
        cf::extends(old(server).log@, final(server).log@),
        out.correct(old(server).logical().entries),
{
    hide(f::log_inv);
    hide(f::valid);
    hide(f::replay);
    let ghost acquired = server.log@;
    let ghost data = server.logical().entries;
    proof {
        f::boundary_range::<Service>(m::init(), acquired);
        if !server.closed() {
            cr::close_complete(acquired);
            server.couple_close(acquired);
            server.log@ = acquired.push(Event::Close);
        }
        assert(server.log@.take(acquired.len() as int) =~= acquired);
    }
    let ghost sent = server.sent@;
    let ghost initial_received = server.received@;
    let mut received = Vec::new();
    let mut j = 0usize;
    while j < server.received.len()
        invariant
            j <= server.received.len(),
            received@ == server.received@.take(j as int),
        decreases server.received.len() - j,
    {
        received.push(server.received[j]);
        proof {
            assert(server.received@.take(j as int).push(server.received@[j as int])
                =~= server.received@.take(j + 1));
        }
        j += 1;
    }
    proof {
        assert(received@ =~= server.received@);
    }
    let mut i = 0usize;
    while i < server.sent.len()
        invariant
            server.inv(),
            server.mode == Mode::Ready,
            server.closed(),
            server.logical().entries == data,
            server.sent@ == sent,
            i <= sent.len(),
            server.received@ == initial_received + sent.take(i as int),
            received@ == server.received@,
            cf::extends(acquired, server.log@),
            cr::complete(server.logical()),
        decreases sent.len() - i,
    {
        let ghost h = server.log@;
        let msg = server.deliver(i);
        received.push(msg);
        proof {
            assert((initial_received + sent.take(i as int)).push(msg) =~= initial_received
                + sent.take(i + 1));
            assert(server.log@.take(h.len() as int) =~= h);
            cf::extends_transitive(acquired, h, server.log@);
        }
        i += 1;
    }
    let image = server.ram.copy();
    let ghost path = server.certificate();
    let out = Observation { image, received, log: Ghost(server.log@), path: Ghost(path) };
    proof {
        assert(sent.take(sent.len() as int) =~= sent);
        assert forall|k: usize| 0 < k <= data.len() implies #[trigger] out.received@.contains(
            Msg::Ack(k),
        ) by {
            assert(cr::acks(data.len()).contains(Msg::Ack(k)));
            assert(server.logical().sent.contains(Msg::Ack(k)));
            assert(messages(sent).contains(Msg::Ack(k)));
            let pos = choose|pos: int| 0 <= pos < sent.len() && sent[pos] == Msg::Ack(k);
            assert(out.received@[initial_received.len() + pos] == Msg::Ack(k));
        }
        assert(out.correct(data));
    }
    out
}

/// Both batches are arbitrary-sized (including empty); only total capacity is bounded.
/// Queries and individual Acks may interleave with either whole-batch persistence.
#[verifier::rlimit(30)]
pub fn run(left: Vec<u64>, right: Vec<u64>, rounds: usize) -> (out: Result<Observation, ()>)
    requires
        left@.len() + right@.len() <= usize::MAX,
    ensures
        match out {
            Ok(o) => o.correct(left@ + right@) || o.correct(right@ + left@),
            Err(_) => true,
        },
{
    let ghost x = left@;
    let ghost y = right@;
    let (shared, Tracked(mut budget)) = Shared::new();
    let tracked left_credit = budget.split(x.len());
    let tracked right_credit = budget.split(y.len());
    let a = Client::new(shared.clone());
    let b = a.fork();
    let ghost pred = shared.pred();
    let q = shared.clone();
    let wa = vstd::thread::spawn(
        move || -> (out: Completed)
            ensures
                out.wf(),
                out.batch.service() == pred.id,
                out.batch.range_id() == pred.ranges,
                out.batch.data() == x,
            {
                let mut a = a;
                a.append(&left, Tracked(left_credit))
            },
    );
    let wb = vstd::thread::spawn(
        move || -> (out: Completed)
            ensures
                out.wf(),
                out.batch.service() == pred.id,
                out.batch.range_id() == pred.ranges,
                out.batch.data() == y,
            {
                let mut b = b;
                b.append(&right, Tracked(right_credit))
            },
    );
    let qr = vstd::thread::spawn(
        move ||
            {
                reader(&q, rounds);
            },
    );
    let a = match wa.join() {
        Ok(a) => a,
        Err(_) => return Err(()),
    };
    let b = match wb.join() {
        Ok(b) => b,
        Err(_) => return Err(()),
    };
    match qr.join() {
        Ok(_) => {},
        Err(_) => return Err(()),
    }
    Ok(finish(&shared, a, b, Tracked(budget)))
}

/// A separate harness allows two threads to acknowledge the very same entry.
/// The batch's exclusive range receipt stays with its producer; the helper needs
/// only a duplicated historical receipt, not exclusive permission to Ack.
#[verifier::rlimit(30)]
pub fn contended_ack() -> (out: Result<(Observation, bool, bool), ()>)
    ensures
        match out {
            Ok((o, _, _)) => o.correct(seq![10u64]),
            Err(_) => true,
        },
{
    let (shared, Tracked(mut budget)) = Shared::new();
    let tracked credit = budget.split(1);
    let tracked empty_credit = budget.split(0);
    let mut a = Client::new(shared.clone());
    let mut values = Vec::new();
    values.push(10u64);
    let batch = a.persist(&values, Tracked(credit));
    let helper = a.fork();
    let tracked past = batch.persisted.borrow().duplicate();
    let index = batch.end;
    let ghost pred = shared.pred();
    let wa = vstd::thread::spawn(
        move || -> (out: (Completed, bool))
            ensures
                out.0.wf(),
                out.0.batch.service() == pred.id,
                out.0.batch.range_id() == pred.ranges,
                out.0.batch.data() == seq![10u64],
            {
                let mut a = a;
                let sent = a.ack_if_needed(Tracked(batch.persisted.borrow()), index);
                proof {
                    mr::stable_batch(
                        batch.history(),
                        a.history(),
                        batch.start as nat,
                        batch.data(),
                        batch.start as nat,
                    );
                    assert(mr::done(a.history(), batch.start as nat, batch.end as nat));
                    use_type_invariant(&a);
                    reveal(Client::history);
                    reveal(Client::service);
                }
                let tracked finished = a.last.borrow().duplicate();
                (Completed { batch, finished: Tracked(finished) }, sent)
            },
    );
    let wb = vstd::thread::spawn(
        move || -> (sent: bool)
            {
                let mut helper = helper;
                helper.ack_if_needed(Tracked(&past), index)
            },
    );
    let (completed, sent_a) = match wa.join() {
        Ok(r) => r,
        Err(_) => return Err(()),
    };
    let sent_b = match wb.join() {
        Ok(r) => r,
        Err(_) => return Err(()),
    };
    let mut client = Client::new(shared.clone());
    let empty = client.append(&Vec::new(), Tracked(empty_credit));
    let out = finish(&shared, completed, empty, Tracked(budget));
    proof {
        assert(seq![10u64] + Seq::empty() =~= seq![10u64]);
        assert(Seq::empty() + seq![10u64] =~= seq![10u64]);
    }
    Ok((out, sent_a, sent_b))
}

} // verus!

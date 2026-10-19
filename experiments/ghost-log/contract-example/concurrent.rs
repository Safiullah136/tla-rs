//! Contracts describe history: operation for one critical section, operations
//! for their composition. Data/message consequences live in concurrent_rules.
//! acquire/release supply and restore Inv; callers do not own the shared state.
use vstd::prelude::*;
use vstd::resource::ghost_var::GhostVar;
use crate::concurrent_lock::Shared;
use crate::model::{self as m, Action, Event, Msg, Service};
use crate::image::Image;
use crate::framework as f;
use crate::concurrent_framework as contracts;
use crate::concurrent_rules as history_rules;
use crate::batch::persist_events;

verus! {

/// The standard vstd receipt contains only the full log at the last writer
/// release. It has no independent data, counter, or phase state.
pub struct Session {
    shared: Shared,
    last: Tracked<GhostVar<Seq<Event>>>,
}

impl Session {
    /// Representation well-formedness only: the receipt belongs to this lock.
    /// This is automatic, not a caller-visible protocol invariant.
    #[verifier::type_invariant]
    spec fn same_service(self) -> bool {
        self.last@.id() == self.shared.pred().id
    }

    pub closed spec fn history(&self) -> Seq<Event> {
        self.last@@
    }

    pub closed spec fn service(&self) -> crate::concurrent_lock::LockInv {
        self.shared.pred()
    }

    pub open spec fn logical(&self) -> m::State {
        f::replay::<Service>(m::init(), self.history())
    }

    pub fn new() -> (out: Self)
        ensures
            out.history() == Seq::<Event>::empty(),
            out.logical() == m::init(),
    {
        reveal(Session::history);
        let (shared, last) = Shared::new();
        Self { shared, last }
    }

    pub fn share(&self) -> (out: Shared)
        ensures
            out.pred() == self.service(),
    {
        reveal(Session::service);
        self.shared.clone()
    }

    /// Template: operation preconditions -> same service + history effect
    /// + any returned value. Inv is supplied/restored by acquire/release.
    #[verifier::rlimit(20)]
    pub fn persist(&mut self, batch: &Vec<u64>) -> (range: (usize, usize))
        requires
            old(self).logical().entries.len() + batch@.len() <= usize::MAX,
        ensures
            final(self).service() == old(self).service(),
            contracts::operation(
                old(self).history(),
                final(self).history(),
                persist_events(batch@),
                history_rules::queries(),
            ),
            range.0 == old(self).logical().entries.len(),
            range.1 == range.0 + batch@.len(),
    {
        hide(f::log_inv);
        hide(f::valid);
        hide(f::replay);
        reveal(Session::history);
        reveal(Session::service);
        proof {
            use_type_invariant(&*self);
        }
        let ghost before = self.history();
        let (mut value, guard) = self.shared.acquire_writer(Tracked(self.last.borrow()));
        let ghost h = value.server.log@;
        proof {
            history_rules::query_interference(before, h);
        }
        let start = value.server.ram.base + value.server.ram.tail.len();
        value.server.persist_batch(batch);
        let end = start + batch.len();
        proof {
            assert(value.server.log@.take(h.len() as int) =~= h);
            assert(contracts::operation(
                before,
                value.server.log@,
                persist_events(batch@),
                history_rules::queries(),
            ));
        }
        proof {
            value.last.borrow_mut().update(self.last.borrow_mut(), value.server.log@);
            contracts::interference_refl(value.server.log@, history_rules::queries());
        }
        guard.release(&self.shared, value);
        (start, end)
    }

    /// Same template as persist; only the preconditions and events differ.
    /// Any unsent existing entry may be acknowledged.
    #[verifier::rlimit(20)]
    pub fn ack(&mut self, index: usize)
        requires
            0 < index <= old(self).logical().entries.len(),
            !old(self).logical().sent.contains(Msg::Ack(index)),
        ensures
            final(self).service() == old(self).service(),
            contracts::operation(
                old(self).history(),
                final(self).history(),
                seq![Event::SendAck(index)],
                history_rules::queries(),
            ),
    {
        hide(f::log_inv);
        hide(f::valid);
        hide(f::replay);
        reveal(Session::history);
        reveal(Session::service);
        proof {
            use_type_invariant(&*self);
        }
        let ghost before = self.history();
        let (mut value, guard) = self.shared.acquire_writer(Tracked(self.last.borrow()));
        let ghost h = value.server.log@;
        proof {
            history_rules::query_interference(before, h);
        }
        value.server.ack(index);
        proof {
            assert(value.server.log@.take(h.len() as int) =~= h);
            assert(value.server.log@ =~= h + seq![Event::SendAck(index)]);
            assert(contracts::operation(
                before,
                value.server.log@,
                seq![Event::SendAck(index)],
                history_rules::queries(),
            ));
        }
        proof {
            value.last.borrow_mut().update(self.last.borrow_mut(), value.server.log@);
            contracts::interference_refl(value.server.log@, history_rules::queries());
        }
        guard.release(&self.shared, value);
    }

    /// Compose the same history contract over multiple critical sections.
    /// Queries may occur before persist and before every individual Ack.
    #[verifier::rlimit(20)]
    pub fn append(&mut self, batch: &Vec<u64>)
        requires
            history_rules::bounded(old(self).logical()),
            history_rules::complete(old(self).logical()),
            old(self).logical().entries.len() + batch@.len() <= usize::MAX,
        ensures
            final(self).service() == old(self).service(),
            contracts::operations(
                old(self).history(),
                final(self).history(),
                history_rules::append_steps(
                    batch@,
                    old(self).logical().entries.len(),
                    batch@.len(),
                ),
                history_rules::queries(),
            ),
    {
        reveal(Session::history);
        reveal(Session::service);
        let ghost before = self.history();
        let (start, end) = self.persist(batch);
        proof {
            history_rules::persist_effect(before, self.history(), batch@);
            contracts::operations_one(
                before,
                self.history(),
                persist_events(batch@),
                history_rules::queries(),
            );
            assert forall|j: usize| #[trigger]
                self.logical().sent.contains(Msg::Ack(j)) == (0 < j <= start) by {
                if 0 < j <= start {
                    assert(history_rules::acks(start as nat).contains(Msg::Ack(j)));
                }
            }
        }
        let mut i = start;
        while i < end
            invariant
                start <= i <= end,
                self.shared.pred() == old(self).shared.pred(),
                self.logical().entries == old(self).logical().entries + batch@,
                self.logical().received == old(self).logical().received,
                end == self.logical().entries.len(),
                forall|j: usize| #[trigger]
                    self.logical().sent.contains(Msg::Ack(j)) == (0 < j <= i),
                contracts::operations(
                    before,
                    self.history(),
                    history_rules::append_steps(batch@, start as nat, (i - start) as nat),
                    history_rules::queries(),
                ),
            decreases end - i,
        {
            let ghost h = self.history();
            self.ack(i + 1);
            proof {
                history_rules::ack_effect(h, self.history(), (i + 1) as usize);
                contracts::operations_push(
                    before,
                    h,
                    self.history(),
                    history_rules::append_steps(batch@, start as nat, (i - start) as nat),
                    seq![Event::SendAck((i + 1) as usize)],
                    history_rules::queries(),
                );
            }
            i += 1;
        }
    }

    /// Close only at the final observation, then reuse original deliver and
    /// certificate. An entirely acknowledged log may remain open until here.
    #[verifier::rlimit(20)]
    pub fn finish(self) -> (out: Observation)
        requires
            history_rules::complete(self.logical()),
            self.logical().received.len() == 0,
        ensures
            out.correct(self.logical().entries),
    {
        hide(f::log_inv);
        hide(f::valid);
        hide(f::replay);
        reveal(Session::history);
        reveal(Session::service);
        proof {
            use_type_invariant(&self);
        }
        let mut session = self;
        let ghost before = session.history();
        let ghost data = session.logical().entries;
        let (mut value, guard) = session.shared.acquire_writer(Tracked(session.last.borrow()));
        let ghost acquired = value.server.log@;
        proof {
            history_rules::query_interference(before, acquired);
            f::boundary_range::<Service>(m::init(), acquired);
            if !value.server.closed() {
                history_rules::close_complete(acquired);
                value.server.couple_close(acquired);
                value.server.log@ = acquired.push(Event::Close);
            }
            assert(value.server.log@.take(acquired.len() as int) =~= acquired);
        }
        let ghost sent = value.server.sent@;
        let mut received = Vec::new();
        let mut i = 0usize;
        while i < value.server.sent.len()
            invariant
                value.ready(),
                value.server.closed(),
                value.last@.id() == session.shared.pred().id,
                value.server.logical().entries == data,
                value.server.sent@ == sent,
                i <= sent.len(),
                value.server.received@ == sent.take(i as int),
                received@ == value.server.received@,
                contracts::extends(acquired, value.server.log@),
            decreases sent.len() - i,
        {
            let ghost h = value.server.log@;
            let msg = value.server.deliver(i);
            received.push(msg);
            proof {
                assert(sent.take(i as int).push(msg) =~= sent.take(i + 1));
                assert(value.server.log@.take(h.len() as int) =~= h);
                contracts::extends_transitive(acquired, h, value.server.log@);
            }
            i += 1;
        }
        let image = value.server.ram.copy();
        let ghost path = value.server.certificate();
        let out = Observation { image, received, log: Ghost(value.server.log@), path: Ghost(path) };
        proof {
            assert(sent.take(sent.len() as int) =~= sent);
            assert forall|j: usize| 0 < j <= data.len() implies #[trigger] out.received@.contains(
                Msg::Ack(j),
            ) by {
                assert(history_rules::acks(data.len()).contains(Msg::Ack(j)));
                assert(value.server.logical().sent.contains(Msg::Ack(j)));
                assert(crate::implementation::messages(sent).contains(Msg::Ack(j)));
            }
            assert(out.correct(data));
        }
        proof {
            value.last.borrow_mut().update(session.last.borrow_mut(), value.server.log@);
            contracts::interference_refl(value.server.log@, history_rules::queries());
        }
        guard.release(&session.shared, value);
        out
    }
}

/// This worker owns no history snapshot. Its local Server::reply contract and
/// the common release contract establish its effect and preserve LockInv.
pub fn query(shared: &Shared, limit: usize) {
    hide(f::log_inv);
    hide(f::valid);
    hide(f::replay);
    let (mut value, guard) = shared.acquire_query();
    let ghost h = value.server.log@;
    let ok = value.server.reply(limit);
    proof {
        assert(value.server.log@.take(h.len() as int) =~= h);
        assert(contracts::interference(h, value.server.log@, history_rules::queries()));
    }
    proof {
        contracts::interference_transitive(
            value.last@@,
            h,
            value.server.log@,
            history_rules::queries(),
        );
    }
    guard.release(shared, value);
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

pub struct Observation {
    pub image: Image,
    pub received: Vec<Msg>,
    pub log: Ghost<Seq<Event>>,
    pub path: Ghost<Seq<Action>>,
}

impl Observation {
    pub open spec fn correct(&self, data: Seq<u64>) -> bool {
        let x = f::replay::<Service>(m::init(), self.log@);
        &&& self.image.rep(data) && x.entries == data
        &&& f::valid::<Service>(m::init(), self.log@) && f::log_inv::<Service>(m::init(), self.log@)
        &&& f::next_seq::<Service>(m::init(), self.path@, x)
        &&& self.received@ == x.received
        &&& forall|i: usize| 0 < i <= data.len() ==> #[trigger] self.received@.contains(Msg::Ack(i))
    }
}

pub fn open_handoff_witness(batch: &Vec<u64>) -> (out: Observation)
    ensures
        out.correct(batch@),
{
    let _length = batch.len();
    let mut session = Session::new();
    let shared = session.share();
    let ghost before = session.history();
    let (start, end) = session.persist(batch);
    proof {
        history_rules::persist_effect(before, session.history(), batch@);
    }
    query(&shared, 0);
    let mut i = start;
    while i < end
        invariant
            start == 0,
            i <= end,
            session.logical().entries == batch@,
            session.logical().received.len() == 0,
            end == batch@.len(),
            forall|j: usize| #[trigger]
                session.logical().sent.contains(Msg::Ack(j)) == (0 < j <= i),
        decreases end - i,
    {
        let ghost before = session.history();
        session.ack(i + 1);
        proof {
            history_rules::ack_effect(before, session.history(), (i + 1) as usize);
        }
        query(&shared, i);
        i += 1;
    }
    proof {
        history_rules::complete_from_acks(session.logical());
    }
    session.finish()
}

/// Regression: the minimal API accepts Ack(2) before Ack(1), and defers Close.
pub fn out_of_order_ack_witness() -> (out: Observation)
    ensures
        out.correct(seq![10u64, 20u64]),
{
    let mut batch = Vec::new();
    batch.push(10u64);
    batch.push(20u64);
    proof {
        assert(batch@ =~= seq![10u64, 20u64]);
    }
    let mut session = Session::new();
    let shared = session.share();
    let ghost before = session.history();
    session.persist(&batch);
    proof {
        history_rules::persist_effect(before, session.history(), batch@);
    }
    let ghost before = session.history();
    session.ack(2);
    proof {
        history_rules::ack_effect(before, session.history(), 2);
    }
    query(&shared, 1);
    let ghost before = session.history();
    session.ack(1);
    proof {
        history_rules::ack_effect(before, session.history(), 1);
    }
    proof {
        assert forall|j: usize| #[trigger]
            session.logical().sent.contains(Msg::Ack(j)) == (0 < j <= 2) by {}
        history_rules::complete_from_acks(session.logical());
        assert(session.logical().entries =~= seq![10u64, 20u64]);
    }
    session.finish()
}

pub open spec fn flatten(batches: Seq<Vec<u64>>) -> Seq<u64>
    decreases batches.len(),
{
    if batches.len() == 0 {
        Seq::empty()
    } else {
        flatten(batches.drop_last()) + batches.last()@
    }
}

pub proof fn flatten_concat(a: Seq<Vec<u64>>, b: Seq<Vec<u64>>)
    ensures
        flatten(a + b) == flatten(a) + flatten(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(flatten(a) + flatten(b) =~= flatten(a));
    } else {
        flatten_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((flatten(a) + flatten(b.drop_last())) + b.last()@ =~= flatten(a) + (flatten(
            b.drop_last(),
        ) + b.last()@));
    }
}

pub fn batch_sequence(batches: &Vec<Vec<u64>>) -> (out: Observation)
    requires
        flatten(batches@).len() <= usize::MAX,
    ensures
        out.correct(flatten(batches@)),
{
    let mut session = Session::new();
    let shared = session.share();
    let mut i = 0usize;
    while i < batches.len()
        invariant
            i <= batches.len(),
            history_rules::bounded(session.logical()),
            history_rules::complete(session.logical()),
            session.logical().entries == flatten(batches@.take(i as int)),
            session.logical().received.len() == 0,
            flatten(batches@).len() <= usize::MAX,
        decreases batches.len() - i,
    {
        proof {
            let p = batches@.take(i + 1);
            assert(p.drop_last() =~= batches@.take(i as int));
            assert(p.last()@ == batches@[i as int]@);
            assert(p + batches@.skip(i + 1) =~= batches@);
            flatten_concat(p, batches@.skip(i + 1));
        }
        let ghost before = session.history();
        session.append(&batches[i]);
        proof {
            history_rules::append_effect(before, session.history(), batches@[i as int]@);
        }
        query(&shared, i);
        i += 1;
    }
    proof {
        assert(batches@.take(batches@.len() as int) =~= batches@);
    }
    session.finish()
}

pub fn run(batch: Vec<u64>, rounds: usize) -> (out: Result<Observation, ()>)
    ensures
        match out {
            Ok(x) => x.correct(batch@),
            Err(_) => true,
        },
{
    let ghost data = batch@;
    let session = Session::new();
    let r1_shared = session.share();
    let r2_shared = session.share();
    let writer = vstd::thread::spawn(
        move || -> (out: Session)
            ensures
                out.logical().entries == data,
                out.logical().received.len() == 0,
                history_rules::complete(out.logical()),
            {
                let mut session = session;
                let _length = batch.len();
                let ghost before = session.history();
                session.append(&batch);
                proof {
                    history_rules::append_effect(before, session.history(), batch@);
                }
                session
            },
    );
    let r1 = vstd::thread::spawn(
        move ||
            {
                reader(&r1_shared, rounds);
            },
    );
    let r2 = vstd::thread::spawn(
        move ||
            {
                reader(&r2_shared, rounds);
            },
    );
    let session = match writer.join() {
        Ok(s) => s,
        Err(_) => return Err(()),
    };
    match r1.join() {
        Ok(_) => {},
        Err(_) => return Err(()),
    }
    match r2.join() {
        Ok(_) => {},
        Err(_) => return Err(()),
    }
    Ok(session.finish())
}

} // verus!

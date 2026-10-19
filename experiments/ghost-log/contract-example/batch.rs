//! A whole arbitrary-size batch is one concrete persistence operation.
//! The completed operation expands into per-entry effects only in the ghost log.
use vstd::prelude::*;
use crate::framework as f;
use crate::image::Image;
use crate::implementation::{Mode, Server};
use crate::model::{self as m, Event, Service, State};

verus! {

pub open spec fn persist_events(batch: Seq<u64>) -> Seq<Event>
    decreases batch.len(),
{
    if batch.len() == 0 { Seq::empty() }
    else { persist_events(batch.drop_last()).push(Event::Persist(batch.last())) }
}

pub proof fn batch_effect(s: State, batch: Seq<u64>)
    requires s.entries.len() + batch.len() <= usize::MAX,
    ensures
        persist_events(batch).len() == batch.len(),
        forall|i: int| 0 <= i < persist_events(batch).len()
            ==> #[trigger] persist_events(batch)[i] != Event::Close,
        f::valid::<Service>(s,persist_events(batch)),
        f::replay::<Service>(s,persist_events(batch)) == (State {
            entries: s.entries + batch, ..s
        }),
    decreases batch.len(),
{
    if batch.len() == 0 {
        assert(s.entries + batch =~= s.entries);
    } else {
        let p = batch.drop_last();
        batch_effect(s,p);
        f::append::<Service>(s,persist_events(p),Event::Persist(batch.last()));
        assert(s.entries + batch =~= (s.entries + p).push(batch.last()));
        assert forall|i: int| 0 <= i < persist_events(batch).len()
            implies #[trigger] persist_events(batch)[i] != Event::Close by {
            if i < persist_events(p).len() {
                assert(persist_events(batch)[i] == persist_events(p)[i]);
            }
        }
    }
}

impl Image {
    pub fn extend_batch(&mut self, batch: &Vec<u64>, Ghost(data): Ghost<Seq<u64>>)
        requires old(self).rep(data), data.len() + batch@.len() <= usize::MAX,
        ensures final(self).rep(data + batch@),
    {
        let mut i = 0usize;
        while i < batch.len()
            invariant i <= batch.len(), self.rep(data + batch@.take(i as int)),
                data.len() + batch@.len() <= usize::MAX,
            decreases batch.len()-i,
        {
            self.push(batch[i],Ghost(data + batch@.take(i as int)));
            proof {
                assert((data + batch@.take(i as int)).push(batch@[i as int])
                    =~= data + batch@.take(i+1));
            }
            i += 1;
        }
        proof { assert(batch@.take(batch@.len() as int) =~= batch@); }
    }
}

impl Server {
    /// No query or Ack observes a partially written batch: the caller holds the
    /// mutable borrow across the whole operation (inside one write guard when
    /// shared). Storage remains the original
    /// successful, synchronous in-memory model.
    #[verifier::rlimit(20)]
    pub fn persist_batch(&mut self, batch: &Vec<u64>)
        requires old(self).inv(), old(self).mode == Mode::Ready,
            old(self).logical().entries.len() + batch@.len() <= usize::MAX,
        ensures final(self).inv(), final(self).mode == Mode::Ready,
            final(self).log@ == old(self).log@ + persist_events(batch@),
            final(self).log@.len() == old(self).log@.len() + batch@.len(),
            f::boundaries::<Service>(final(self).log@) == f::boundaries::<Service>(old(self).log@),
            final(self).logical() == (State {
                entries: old(self).logical().entries + batch@, ..old(self).logical()
            }),
            final(self).sent@ == old(self).sent@,
            final(self).received@ == old(self).received@,
    {
        hide(f::log_inv); hide(f::valid); hide(f::replay);
        let ghost h = self.log@;
        let ghost initial = self.logical();
        self.disk.extend_batch(batch,Ghost(initial.entries));
        self.ram.extend_batch(batch,Ghost(initial.entries));
        proof {
            let events = persist_events(batch@);
            batch_effect(initial,batch@);
            f::concat::<Service>(m::init(),h,events);
            f::log_inv_append::<Service>(m::init(),h,events);
            self.log@ = h + events;
        }
    }
}

}

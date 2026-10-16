//! Executable implementation. Disk and network are explicit in-memory models:
//! crash erases RAM, loading state and private work, but preserves these components.
use vstd::prelude::*;
use crate::framework::*;
use crate::model::{Service, State, Event, Msg, init};
use crate::image::{Image, total};
use crate::rules::*;

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Mode { Ready, Down, Loading }

pub struct Server {
    pub ram: Image,
    pub disk: Image,
    pub loaded: Image,
    pub mode: Mode,
    pub private: Option<u64>,
    pub sent: Vec<Msg>,
    pub received: Vec<Msg>,
    pub log: Ghost<Seq<Event>>,
}

pub open spec fn messages(xs: Seq<Msg>) -> ISet<Msg> {
    ISet::new(|m: Msg| xs.contains(m))
}

pub proof fn messages_push(xs: Seq<Msg>, m: Msg)
    ensures messages(xs.push(m)) == messages(xs).insert(m),
{
    assert(messages(xs.push(m)) =~= messages(xs).insert(m));
}

impl Server {
    pub open spec fn logical(&self) -> State { replay::<Service>(init(), self.log@) }

    /// One relation serves every operation and all three recovery modes.
    pub open spec fn couple(&self, h: Seq<Event>) -> bool {
        let x = replay::<Service>(init(), h);
        &&& self.disk.rep(x.entries)
        &&& match self.mode {
            Mode::Ready => self.ram.rep(x.entries),
            Mode::Down => self.private.is_none(),
            Mode::Loading => self.loaded.rep(x.entries) && self.loaded.same(&self.disk)
                && self.private.is_none(),
        }
        &&& messages(self.sent@) == x.sent
        &&& self.received@ == x.received
    }

    /// A Close certifies the preceding effects; it is not another concrete effect.
    /// This instance's Couple depends on H only through replay. I(H) is true.
    pub proof fn couple_close(&self, h: Seq<Event>)
        requires self.couple(h), valid::<Service>(init(), h),
        ensures self.couple(h.push(Event::Close)),
    {
        marker_append::<Service>(init(), h);
    }

    pub open spec fn inv(&self) -> bool {
        self.couple(self.log@)
            && valid::<Service>(init(), self.log@)
            && log_inv::<Service>(init(), self.log@)
        // I(H) = true for this model: there are no extra request/version identities.
    }

    pub open spec fn closed(&self) -> bool {
        last_boundary::<Service>(self.log@) == self.log@.len()
    }

    pub fn new() -> (s: Self)
        ensures s.inv(), s.closed(), s.mode == Mode::Ready,
            s.log@ == Seq::<Event>::empty(), s.logical() == init(),
            s.sent@.len() == 0, s.received@.len() == 0,
    {
        let s = Self {
            ram: Image::empty(), disk: Image::empty(), loaded: Image::empty(),
            mode: Mode::Ready, private: None, sent: Vec::new(), received: Vec::new(),
            log: Ghost(Seq::empty()),
        };
        proof {
            assert(messages(s.sent@) =~= ISet::empty());
            log_inv_init::<Service>(init());
        }
        s
    }

    /// A completed modeled persistence operation; callers may defer its Ack.
    pub fn persist(&mut self, value: u64)
        requires old(self).inv(), old(self).mode == Mode::Ready,
            old(self).logical().entries.len() < usize::MAX,
        ensures final(self).inv(), final(self).mode == Mode::Ready,
            final(self).log@ == old(self).log@.push(Event::Persist(value)),
            boundaries::<Service>(final(self).log@) == boundaries::<Service>(old(self).log@),
            final(self).sent@ == old(self).sent@, final(self).received@ == old(self).received@,
            final(self).logical() == crate::model::effect(old(self).logical(), Event::Persist(value)),
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        let ghost data = self.logical().entries;
        self.disk.push(value, Ghost(data));
        self.ram.push(value, Ghost(data));
        proof {
            append::<Service>(init(), h, Event::Persist(value));
            log_inv_append::<Service>(init(), h, seq![Event::Persist(value)]);
            assert(h + seq![Event::Persist(value)] =~= h.push(Event::Persist(value)));
            self.log@ = h.push(Event::Persist(value));
        }
    }

    pub fn reply(&mut self, limit: usize) -> (ok: bool)
        requires old(self).inv(), old(self).mode == Mode::Ready,
        ensures final(self).inv(), final(self).mode == Mode::Ready,
            final(self).log@ == old(self).log@.push(Event::SendReply { limit, ok }),
            boundaries::<Service>(final(self).log@) == boundaries::<Service>(old(self).log@),
            final(self).logical() == crate::model::effect(old(self).logical(), Event::SendReply {limit,ok}),
            ok == (limit >= old(self).logical().entries.len()),
            final(self).sent@ == old(self).sent@.push(Msg::Reply {limit,ok}),
            final(self).received@ == old(self).received@,
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        let ghost old_sent = self.sent@;
        let length = self.ram.base + self.ram.tail.len();
        let ok = limit >= length;
        let m = Msg::Reply { limit, ok };
        self.sent.push(m);
        proof {
            messages_push(old_sent, m);
            let e = Event::SendReply { limit, ok };
            append::<Service>(init(), h, e);
            log_inv_append::<Service>(init(), h, seq![e]);
            assert(h + seq![e] =~= h.push(e));
            self.log@ = h.push(e);
        }
        ok
    }

    pub fn ack(&mut self, index: usize)
        requires old(self).inv(), old(self).mode == Mode::Ready,
            0 < index <= old(self).logical().entries.len(),
            !old(self).logical().sent.contains(Msg::Ack(index)),
        ensures final(self).inv(), final(self).mode == Mode::Ready,
            final(self).log@ == old(self).log@.push(Event::SendAck(index)),
            boundaries::<Service>(final(self).log@) == boundaries::<Service>(old(self).log@),
            final(self).logical() == crate::model::effect(old(self).logical(), Event::SendAck(index)),
            final(self).sent@ == old(self).sent@.push(Msg::Ack(index)),
            final(self).received@ == old(self).received@,
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        let ghost old_sent = self.sent@;
        self.sent.push(Msg::Ack(index));
        proof {
            messages_push(old_sent, Msg::Ack(index));
            let e = Event::SendAck(index);
            append::<Service>(init(), h, e);
            log_inv_append::<Service>(init(), h, seq![e]);
            assert(h + seq![e] =~= h.push(e));
            self.log@ = h.push(e);
        }
    }

    /// Two writes, then a query, then their Acks: no action-aligned call boundary.
    /// Values, query limit, prior closed history and compressed layout are arbitrary.
    #[verifier::rlimit(20)]
    pub fn batch_two(&mut self, first: u64, second: u64, limit: usize)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
            old(self).logical().entries.len() + 2 <= usize::MAX,
            !old(self).logical().sent.contains(Msg::Ack((old(self).logical().entries.len()+1) as usize)),
            !old(self).logical().sent.contains(Msg::Ack((old(self).logical().entries.len()+2) as usize)),
        ensures final(self).inv(), final(self).closed(), final(self).mode == Mode::Ready,
            final(self).logical().entries == old(self).logical().entries.push(first).push(second),
            final(self).log@ == (old(self).log@ + batch_events(old(self).logical(),first,second,limit)).push(Event::Close),
            final(self).sent@ == old(self).sent@ + seq![
                Msg::Reply {limit,ok:limit >= old(self).logical().entries.len()+2},
                Msg::Ack((old(self).logical().entries.len()+1) as usize),
                Msg::Ack((old(self).logical().entries.len()+2) as usize)],
            final(self).received@ == old(self).received@,
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        let ghost initial = self.logical();
        let base = self.ram.base + self.ram.tail.len();
        self.persist(first);
        self.persist(second);
        self.reply(limit);
        self.ack(base + 1);
        self.ack(base + 2);
        proof {
            assert(self.log@ =~= h + batch_events(initial,first,second,limit));
            assert(self.log@.take(h.len() as int) =~= h);
            assert(self.log@.skip(h.len() as int) =~= batch_events(initial,first,second,limit));
            close_batch_two(self.log@,first,second,limit);
            self.couple_close(self.log@);
            self.log@ = self.log@.push(Event::Close);
        }
    }

    #[verifier::rlimit(20)]
    pub fn compact(&mut self)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
            total(old(self).logical().entries) <= u64::MAX,
        ensures final(self).inv(), final(self).closed(), final(self).mode == Mode::Ready,
            final(self).logical() == old(self).logical(),
            final(self).sent@ == old(self).sent@, final(self).received@ == old(self).received@,
            final(self).ram.base == old(self).logical().entries.len(),
            final(self).ram.sum == total(old(self).logical().entries),
            final(self).ram.tail@.len() == 0,
            final(self).log@ == old(self).log@.push(Event::Compact).push(Event::Close),
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        self.ram.compact(Ghost(self.logical().entries));
        proof {
            append::<Service>(init(), h, Event::Compact);
            log_inv_append::<Service>(init(), h, seq![Event::Compact]);
            assert(h + seq![Event::Compact] =~= h.push(Event::Compact));
            self.log@ = h.push(Event::Compact);
            assert(self.log@.take(h.len() as int) =~= h);
            assert(self.log@.skip(h.len() as int) =~= seq![self.log@.last()]);
            close_single(self.log@, CompactLabel);
            self.couple_close(self.log@);
            self.log@ = self.log@.push(Event::Close);
        }
    }

    /// Atomic replacement of a single modeled persistent image.
    pub fn install(&mut self)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
        ensures final(self).inv(), final(self).closed(), final(self).mode == Mode::Ready,
            final(self).logical() == old(self).logical(),
            final(self).sent@ == old(self).sent@, final(self).received@ == old(self).received@, final(self).disk.same(&old(self).ram),
            final(self).log@ == old(self).log@.push(Event::Install).push(Event::Close),
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        self.disk = self.ram.copy();
        proof {
            append::<Service>(init(), h, Event::Install);
            log_inv_append::<Service>(init(), h, seq![Event::Install]);
            assert(h + seq![Event::Install] =~= h.push(Event::Install));
            self.log@ = h.push(Event::Install);
            assert(self.log@.take(h.len() as int) =~= h);
            assert(self.log@.skip(h.len() as int) =~= seq![self.log@.last()]);
            close_single(self.log@, InstallLabel);
            self.couple_close(self.log@);
            self.log@ = self.log@.push(Event::Close);
        }
    }

    /// Private work is never included in the committed data or sent messages.
    pub fn stage(&mut self, value: u64)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
        ensures final(self).inv(), final(self).closed(), final(self).mode == Mode::Ready,
            final(self).logical() == old(self).logical(),
            final(self).sent@ == old(self).sent@, final(self).received@ == old(self).received@, final(self).private == Some(value),
            final(self).log@ == old(self).log@.push(Event::Stage(value)).push(Event::Close),
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        self.private = Some(value);
        proof {
            let e = Event::Stage(value);
            append::<Service>(init(), h, e);
            log_inv_append::<Service>(init(), h, seq![e]);
            assert(h + seq![e] =~= h.push(e));
            self.log@ = h.push(e);
            assert(self.log@.take(h.len() as int) =~= h);
            assert(self.log@.skip(h.len() as int) =~= seq![self.log@.last()]);
            close_single(self.log@, StageLabel { value });
            self.couple_close(self.log@);
            self.log@ = self.log@.push(Event::Close);
        }
    }

    /// Crash may also interrupt a load. The network is outside failed RAM.
    pub fn crash(&mut self)
        requires old(self).inv(), old(self).closed(),
        ensures final(self).inv(), final(self).closed(), final(self).mode == Mode::Down,
            final(self).logical() == old(self).logical(),
            final(self).sent@ == old(self).sent@, final(self).received@ == old(self).received@, final(self).private.is_none(),
            final(self).log@ == old(self).log@.push(Event::Crash).push(Event::Close),
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        self.ram = Image::empty();
        self.loaded = Image::empty();
        self.private = None;
        self.mode = Mode::Down;
        proof {
            append::<Service>(init(), h, Event::Crash);
            log_inv_append::<Service>(init(), h, seq![Event::Crash]);
            assert(h + seq![Event::Crash] =~= h.push(Event::Crash));
            self.log@ = h.push(Event::Crash);
            assert(self.log@.take(h.len() as int) =~= h);
            assert(self.log@.skip(h.len() as int) =~= seq![self.log@.last()]);
            close_single(self.log@, CrashLabel);
            self.couple_close(self.log@);
            self.log@ = self.log@.push(Event::Close);
        }
    }

    pub fn load(&mut self)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Down,
        ensures final(self).inv(), final(self).closed(), final(self).mode == Mode::Loading,
            final(self).logical() == old(self).logical(),
            final(self).sent@ == old(self).sent@, final(self).received@ == old(self).received@,
            final(self).log@ == old(self).log@.push(Event::Load).push(Event::Close),
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        self.loaded = self.disk.copy();
        self.mode = Mode::Loading;
        proof {
            append::<Service>(init(), h, Event::Load);
            log_inv_append::<Service>(init(), h, seq![Event::Load]);
            assert(h + seq![Event::Load] =~= h.push(Event::Load));
            self.log@ = h.push(Event::Load);
            assert(self.log@.take(h.len() as int) =~= h);
            assert(self.log@.skip(h.len() as int) =~= seq![self.log@.last()]);
            close_single(self.log@, LoadLabel);
            self.couple_close(self.log@);
            self.log@ = self.log@.push(Event::Close);
        }
    }

    pub fn restore(&mut self)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Loading,
        ensures final(self).inv(), final(self).closed(), final(self).mode == Mode::Ready,
            final(self).logical() == old(self).logical(),
            final(self).sent@ == old(self).sent@, final(self).received@ == old(self).received@, final(self).private.is_none(),
            final(self).log@ == old(self).log@.push(Event::Restore).push(Event::Close),
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        self.ram = self.loaded.copy();
        self.mode = Mode::Ready;
        proof {
            append::<Service>(init(), h, Event::Restore);
            log_inv_append::<Service>(init(), h, seq![Event::Restore]);
            assert(h + seq![Event::Restore] =~= h.push(Event::Restore));
            self.log@ = h.push(Event::Restore);
            assert(self.log@.take(h.len() as int) =~= h);
            assert(self.log@.skip(h.len() as int) =~= seq![self.log@.last()]);
            close_single(self.log@, RestoreLabel);
            self.couple_close(self.log@);
            self.log@ = self.log@.push(Event::Close);
        }
    }

    /// The example's observation boundary permits delivery only after closing.
    pub fn deliver(&mut self, slot: usize) -> (m: Msg)
        requires old(self).inv(), old(self).closed(), slot < old(self).sent@.len(),
        ensures final(self).inv(), final(self).closed(),
            final(self).received@ == old(self).received@.push(m),
            final(self).sent@ == old(self).sent@, final(self).mode == old(self).mode,
            final(self).logical().entries == old(self).logical().entries,
            m == old(self).sent@[slot as int],
            final(self).log@ == old(self).log@.push(Event::Receive(m)).push(Event::Close),
    {
        hide(log_inv); hide(valid); hide(replay);
        let ghost h = self.log@;
        let m = self.sent[slot];
        self.received.push(m);
        proof {
            assert(old(self).sent@.contains(m));
            let e = Event::Receive(m);
            append::<Service>(init(), h, e);
            log_inv_append::<Service>(init(), h, seq![e]);
            assert(h + seq![e] =~= h.push(e));
            self.log@ = h.push(e);
            assert(self.log@.take(h.len() as int) =~= h);
            assert(self.log@.skip(h.len() as int) =~= seq![self.log@.last()]);
            close_single(self.log@, DeliverLabel { msg: m });
            self.couple_close(self.log@);
            self.log@ = self.log@.push(Event::Close);
        }
        m
    }

    pub proof fn certificate(&self) -> (acts: Seq<crate::model::Action>)
        requires self.inv(), self.closed(),
        ensures next_seq::<Service>(init(), acts, self.logical()),
            spec_run::<Service>(init(), acts).received == self.received@,
    {
        let acts = closed_prefix_refines::<Service>(init(), self.log@);
        assert(self.log@.take(self.log@.len() as int) =~= self.log@);
        acts
    }
}

}

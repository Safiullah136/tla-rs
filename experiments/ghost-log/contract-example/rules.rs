//! Protocol rules; none refer to the executable image or its recovery modes.
use vstd::prelude::*;
use crate::framework::{self as f, TypedEvent, ExchangeWith, SegmentLabel, Label};
use crate::model::{self as m, State, Msg, Action, Event, Service};

verus! {

pub struct PersistEvent(pub u64);
pub struct SendAckEvent(pub usize);
pub struct SendReplyEvent { pub limit: usize, pub ok: bool }

impl TypedEvent<Service> for PersistEvent {
    open spec fn encode(self) -> Event { Event::Persist(self.0) }
}
impl TypedEvent<Service> for SendAckEvent {
    open spec fn encode(self) -> Event { Event::SendAck(self.0) }
}
impl TypedEvent<Service> for SendReplyEvent {
    open spec fn encode(self) -> Event { Event::SendReply { limit: self.limit, ok: self.ok } }
}

impl ExchangeWith<Service, SendAckEvent> for PersistEvent {
    open spec fn can_swap(s: State, e1: Self, e2: SendAckEvent) -> bool {
        m::enabled(s, e2.encode())
    }
    proof fn prove_exchange(s: State, e1: Self, e2: SendAckEvent) {
        reveal_with_fuel(f::valid, 3);
        reveal_with_fuel(f::replay, 3);
    }
}

impl ExchangeWith<Service, SendAckEvent> for SendReplyEvent {
    open spec fn can_swap(s: State, e1: Self, e2: SendAckEvent) -> bool {
        m::enabled(s, e2.encode())
    }
    proof fn prove_exchange(s: State, e1: Self, e2: SendAckEvent) {
        reveal_with_fuel(f::valid, 3);
        reveal_with_fuel(f::replay, 3);
        assert(s.sent.insert(Msg::Reply { limit: e1.limit, ok: e1.ok })
            .insert(Msg::Ack(e2.0)) =~= s.sent.insert(Msg::Ack(e2.0))
            .insert(Msg::Reply { limit: e1.limit, ok: e1.ok }));
    }
}

pub struct AppendLabel { pub value: u64, pub index: usize }
impl SegmentLabel<Service> for AppendLabel {
    open spec fn pre(s: State, g: Seq<Event>, label: Self) -> bool {
        label.index == s.entries.len() + 1
            && g == seq![Event::Persist(label.value), Event::SendAck(label.index)]
    }
    open spec fn to_label(self) -> Label<Action> { Label::Act(Action::Append(self.value)) }
    proof fn prove(s: State, g: Seq<Event>, label: Self) {
        reveal_with_fuel(f::valid, 3);
        reveal_with_fuel(f::replay, 3);
    }
}

pub struct QueryLabel { pub limit: usize }
impl SegmentLabel<Service> for QueryLabel {
    open spec fn pre(s: State, g: Seq<Event>, label: Self) -> bool {
        g == seq![Event::SendReply { limit: label.limit, ok: label.limit >= s.entries.len() }]
    }
    open spec fn to_label(self) -> Label<Action> { Label::Act(Action::Query(self.limit)) }
    proof fn prove(s: State, g: Seq<Event>, label: Self) {
        reveal_with_fuel(f::valid, 2);
        reveal_with_fuel(f::replay, 2);
    }
}

pub struct DeliverLabel { pub msg: Msg }
impl SegmentLabel<Service> for DeliverLabel {
    open spec fn pre(s: State, g: Seq<Event>, label: Self) -> bool {
        g == seq![Event::Receive(label.msg)]
    }
    open spec fn to_label(self) -> Label<Action> { Label::Act(Action::Deliver(self.msg)) }
    proof fn prove(s: State, g: Seq<Event>, label: Self) {
        reveal_with_fuel(f::valid, 2);
        reveal_with_fuel(f::replay, 2);
    }
}

pub struct StageLabel { pub value: u64 }
impl SegmentLabel<Service> for StageLabel {
    open spec fn pre(s: State, g: Seq<Event>, label: Self) -> bool {
        g == seq![Event::Stage(label.value)]
    }
    open spec fn to_label(self) -> Label<Action> { Label::Tau }
    proof fn prove(s: State, g: Seq<Event>, label: Self) {
        reveal_with_fuel(f::replay, 2);
    }
}

pub open spec fn acks(n: nat) -> ISet<Msg> {
    ISet::new(
        |msg: Msg|
            match msg {
                Msg::Ack(i) => 0 < i <= n,
                _ => false,
            },
    )
}

pub open spec fn bounded(s: State) -> bool {
    forall|i: usize| #[trigger] s.sent.contains(Msg::Ack(i)) ==> 0 < i <= s.entries.len()
}

pub open spec fn complete(s: State) -> bool {
    acks(s.entries.len()).subset_of(s.sent)
}

/// A client loop has acknowledged every entry; no shared ordering invariant.
pub proof fn complete_from_acks(s: State)
    requires
        forall|i: usize| #[trigger] s.sent.contains(Msg::Ack(i)) == (0 < i <= s.entries.len()),
    ensures
        bounded(s),
        complete(s),
{
    assert forall|msg: Msg| #[trigger] acks(s.entries.len()).contains(msg) implies s.sent.contains(
        msg,
    ) by {
        match msg {
            Msg::Ack(i) => {
                assert(s.sent.contains(Msg::Ack(i)));
            },
            _ => {},
        }
    }
}

pub open spec fn actions(h: Seq<Event>) -> Seq<Action>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        let p = actions(h.drop_last());
        match h.last() {
            Event::Persist(v) => p.push(Action::Append(v)),
            Event::SendReply { limit, .. } => p.push(Action::Query(limit)),
            Event::Receive(msg) => p.push(Action::Deliver(msg)),
            _ => p,
        }
    }
}

pub open spec fn witness(s: State, h: Seq<Event>) -> State {
    f::spec_run::<Service>(s, actions(h))
}

/// Missing physical Acks occur only in the abstract witness. Actual deliveries
/// must still have a real send, as required by valid().
#[verifier::rlimit(20)]
pub proof fn normalize(s: State, h: Seq<Event>)
    requires
        bounded(s),
        complete(s),
        f::valid::<Service>(s, h),
    ensures
        bounded(f::replay::<Service>(s, h)),
        f::spec_valid::<Service>(s, actions(h)),
        witness(s, h).entries == f::replay::<Service>(s, h).entries,
        witness(s, h).received == f::replay::<Service>(s, h).received,
        witness(s, h).sent == f::replay::<Service>(s, h).sent.union(
            acks(f::replay::<Service>(s, h).entries.len()),
        ),
        complete(f::replay::<Service>(s, h)) ==> witness(s, h) == f::replay::<Service>(s, h),
    decreases h.len(),
{
    if h.len() == 0 {
        assert(s.sent.union(acks(s.entries.len())) =~= s.sent);
    } else {
        let p = h.drop_last();
        normalize(s, p);
        let x = f::replay::<Service>(s, p);
        let y = witness(s, p);
        let e = h.last();
        match e {
            Event::Persist(v) => {
                assert(actions(h).drop_last() =~= actions(p));
                assert(actions(h).last() == Action::Append(v));
                assert(!y.sent.contains(Msg::Ack((x.entries.len() + 1) as usize)));
                assert(acks(x.entries.len() + 1) =~= acks(x.entries.len()).insert(
                    Msg::Ack((x.entries.len() + 1) as usize),
                ));
                assert(witness(s, h).sent =~= f::replay::<Service>(s, h).sent.union(
                    acks(f::replay::<Service>(s, h).entries.len()),
                ));
            },
            Event::SendReply { limit, ok } => {
                assert(actions(h).drop_last() =~= actions(p));
                assert(actions(h).last() == Action::Query(limit));
                assert(witness(s, h).sent =~= f::replay::<Service>(s, h).sent.union(
                    acks(f::replay::<Service>(s, h).entries.len()),
                ));
            },
            Event::SendAck(i) => {
                assert(acks(x.entries.len()).contains(Msg::Ack(i)));
                assert(witness(s, h).sent =~= f::replay::<Service>(s, h).sent.union(
                    acks(f::replay::<Service>(s, h).entries.len()),
                ));
            },
            Event::Receive(msg) => {
                assert(actions(h).drop_last() =~= actions(p));
                assert(actions(h).last() == Action::Deliver(msg));
                assert(y.sent.contains(msg));
            },
            _ => {},
        }
        assert(bounded(f::replay::<Service>(s, h)));
    }
    if complete(f::replay::<Service>(s, h)) {
        assert(witness(s, h).sent =~= f::replay::<Service>(s, h).sent);
    }
}

pub proof fn actions_preserve_complete(s: State, path: Seq<Action>)
    requires
        bounded(s),
        complete(s),
        f::spec_valid::<Service>(s, path),
    ensures
        bounded(f::spec_run::<Service>(s, path)),
        complete(f::spec_run::<Service>(s, path)),
    decreases path.len(),
{
    if path.len() > 0 {
        actions_preserve_complete(s, path.drop_last());
        let x = f::spec_run::<Service>(s, path.drop_last());
        match path.last() {
            Action::Append(_) => {
                assert(acks(x.entries.len() + 1) =~= acks(x.entries.len()).insert(
                    Msg::Ack((x.entries.len() + 1) as usize),
                ));
            },
            _ => {},
        }
    }
}

/// Close any fully acknowledged open interval, regardless of batch size,
/// query count, or whether its effects came from one thread or several.
#[verifier::rlimit(20)]
pub proof fn close_complete(h: Seq<Event>)
    requires
        f::log_inv::<Service>(m::init(), h),
        f::valid::<Service>(m::init(), h),
        f::last_boundary::<Service>(h) < h.len(),
        complete(f::replay::<Service>(m::init(), h)),
    ensures
        f::log_inv::<Service>(m::init(), h.push(Event::Close)),
        f::valid::<Service>(m::init(), h.push(Event::Close)),
        f::replay::<Service>(m::init(), h.push(Event::Close)) == f::replay::<Service>(m::init(), h),
        f::last_boundary::<Service>(h.push(Event::Close)) == h.len() + 1,
{
    hide(f::log_inv);
    hide(f::valid);
    hide(f::replay);
    let prefix_path = f::closed_prefix_refines::<Service>(m::init(), h);
    let b = f::last_boundary::<Service>(h);
    let prefix = h.take(b);
    let tail = h.skip(b);
    let s = f::replay::<Service>(m::init(), prefix);
    actions_preserve_complete(m::init(), prefix_path);
    f::boundary_range::<Service>(m::init(), h);
    assert(prefix + tail =~= h);
    f::concat::<Service>(m::init(), prefix, tail);
    normalize(s, tail);
    f::close_with_path::<Service>(m::init(), h, actions(tail));
}

/// Any one-event label uses the same closing wrapper, including Deliver and Tau.
pub proof fn close_single<L: SegmentLabel<Service>>(
    h: Seq<Event>, label: L,
)
    requires
        f::log_inv::<Service>(m::init(),h),
        f::valid::<Service>(m::init(),h),
        f::last_boundary::<Service>(h) + 1 == h.len(),
        L::pre(f::replay::<Service>(m::init(),h.take(f::last_boundary::<Service>(h))),
            h.skip(f::last_boundary::<Service>(h)),label),
    ensures
        f::log_inv::<Service>(m::init(),h.push(Event::Close)),
        f::valid::<Service>(m::init(),h.push(Event::Close)),
        f::replay::<Service>(m::init(),h.push(Event::Close)) == f::replay::<Service>(m::init(),h),
        f::last_boundary::<Service>(h.push(Event::Close)) == h.len() + 1,
        f::boundaries::<Service>(h.push(Event::Close))
            == f::boundaries::<Service>(h).push((h.len() + 1) as int),
{
    f::close_one::<Service,L>(m::init(),h,label);
}

} // verus!

// Distinct label types select their own instances; the shared template is unchanged.
macro_rules! tau_label {
    ($name:ident, $event:expr) => {
        verus! {
            pub struct $name;
            impl SegmentLabel<Service> for $name {
                open spec fn pre(s: State, g: Seq<Event>, label: Self) -> bool { g == seq![$event] }
                open spec fn to_label(self) -> Label<Action> { Label::Tau }
                proof fn prove(s: State, g: Seq<Event>, label: Self) {
                    reveal_with_fuel(f::replay,2);
                }
            }
        }
    }
}
tau_label!(CompactLabel, Event::Compact);
tau_label!(InstallLabel, Event::Install);
tau_label!(CrashLabel, Event::Crash);
tau_label!(LoadLabel, Event::Load);
tau_label!(RestoreLabel, Event::Restore);

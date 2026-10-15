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

pub open spec fn batch_events(s: State, v: u64, w: u64, limit: usize) -> Seq<Event> {
    seq![Event::Persist(v), Event::Persist(w),
        Event::SendReply { limit, ok: limit >= s.entries.len() + 2 },
        Event::SendAck((s.entries.len() + 1) as usize),
        Event::SendAck((s.entries.len() + 2) as usize)]
}

/// Three typed exchanges normalize a batch at any existing protocol state.
#[verifier::rlimit(20)]
pub proof fn batch_plan(s: State, v: u64, w: u64, limit: usize)
    requires f::valid::<Service>(s,batch_events(s,v,w,limit)),
    ensures f::plan_valid::<Service>(s,batch_events(s,v,w,limit),seq![2int,1int,3int]),
{
    let h = batch_events(s,v,w,limit);
    let i = (s.entries.len() + 1) as usize;
    let j = (s.entries.len() + 2) as usize;
    let q = SendReplyEvent { limit, ok: limit >= s.entries.len() + 2 };
    reveal_with_fuel(f::replay,6);
    reveal_with_fuel(f::valid,6);
    f::typed_swap::<Service,SendReplyEvent,SendAckEvent>(s,h,2,q,SendAckEvent(i));
    f::extend_plan::<Service>(s,h,Seq::empty(),2);
    let p1 = seq![2int];
    let h1 = f::swap(h,2);
    assert(f::reorder(h,p1) == h1);
    f::typed_swap::<Service,PersistEvent,SendAckEvent>(s,h1,1,PersistEvent(w),SendAckEvent(i));
    f::extend_plan::<Service>(s,h,p1,1);
    let p2 = seq![2int,1int];
    assert(p1.push(1) =~= p2);
    let h2 = f::swap(h1,1);
    assert(f::reorder(h,p2) == h2);
    f::typed_swap::<Service,SendReplyEvent,SendAckEvent>(s,h2,3,q,SendAckEvent(j));
    f::extend_plan::<Service>(s,h,p2,3);
    assert(p2.push(3) =~= seq![2int,1int,3int]);
}

/// Certify the batch's reordered segments independently of its older history.
#[verifier::rlimit(20)]
pub proof fn batch_segments(s: State, v: u64, w: u64, limit: usize)
    -> (groups: Seq<f::CertifiedSegment<Service>>)
    requires f::valid::<Service>(s,batch_events(s,v,w,limit)),
    ensures
        f::plan_valid::<Service>(s,batch_events(s,v,w,limit),seq![2int,1int,3int]),
        f::flatten::<Service>(groups)
            == f::reorder(batch_events(s,v,w,limit),seq![2int,1int,3int]),
        f::groups_ok::<Service>(s,groups),
{
    let r = batch_events(s,v,w,limit);
    assert(s.entries.len() + 2 <= usize::MAX) by {
        reveal_with_fuel(f::valid,6);
        reveal_with_fuel(f::replay,6);
    }
    batch_plan(s,v,w,limit);
    let plan = seq![2int,1int,3int];
    f::reorder_correct::<Service>(s,r,plan);
    let k = f::reorder(r,plan);
    let i = (s.entries.len() + 1) as usize;
    let j = (s.entries.len() + 2) as usize;
    let e1 = seq![Event::Persist(v),Event::SendAck(i)];
    let e2 = seq![Event::Persist(w),Event::SendAck(j)];
    let e3 = seq![Event::SendReply { limit, ok: limit >= s.entries.len() + 2 }];
    reveal_with_fuel(f::reorder,4);
    assert(k =~= e1 + e2 + e3);
    f::valid_prefix::<Service>(s,k,2);
    f::valid_prefix::<Service>(s,k,4);
    assert(k.take(2) =~= e1);
    assert(k.take(4) =~= e1 + e2);
    assert(Seq::<Event>::empty() + e1 =~= e1);
    let g1 = f::segment::<Service,AppendLabel>(s,Seq::empty(),e1,AppendLabel { value:v,index:i });
    reveal_with_fuel(f::replay,3);
    let g2 = f::segment::<Service,AppendLabel>(s,e1,e2,AppendLabel { value:w,index:j });
    f::concat::<Service>(s,e1,e2);
    let g3 = f::segment::<Service,QueryLabel>(s,e1+e2,e3,QueryLabel { limit });
    let groups = seq![g1,g2,g3];
    reveal_with_fuel(f::flatten,4);
    reveal_with_fuel(f::groups_ok,4);
    assert(f::flatten::<Service>(groups) =~= k);
    groups
}

/// An implementation supplies its actual batch; Close itself stays generic.
#[verifier::rlimit(20)]
pub proof fn close_batch_two(
    h: Seq<Event>, v: u64, w: u64, limit: usize,
)
    requires
        f::log_inv::<Service>(m::init(),h),
        f::valid::<Service>(m::init(),h),
        h.skip(f::last_boundary::<Service>(h)) == batch_events(
            f::replay::<Service>(m::init(),h.take(f::last_boundary::<Service>(h))),v,w,limit),
    ensures
        f::log_inv::<Service>(m::init(),h.push(Event::Close)),
        f::valid::<Service>(m::init(),h.push(Event::Close)),
        f::replay::<Service>(m::init(),h.push(Event::Close)) == f::replay::<Service>(m::init(),h),
        f::last_boundary::<Service>(h.push(Event::Close)) == h.len() + 1,
        f::boundaries::<Service>(h.push(Event::Close))
            == f::boundaries::<Service>(h).push((h.len() + 1) as int),
{
    hide(f::log_inv);
    hide(f::boundaries);
    hide(f::valid);
    hide(f::replay);
    f::boundary_range::<Service>(m::init(),h);
    let b = f::last_boundary::<Service>(h);
    let prefix = h.take(b);
    let s = f::replay::<Service>(m::init(),prefix);
    let r = h.skip(b);
    assert(prefix + r =~= h);
    f::concat::<Service>(m::init(),prefix,r);
    let groups = batch_segments(s,v,w,limit);
    f::close::<Service>(m::init(),h,seq![2int,1int,3int],groups);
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

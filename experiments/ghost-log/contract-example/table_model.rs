//! A fixed-membership table with atomic per-key exchanges and observable results.
use vstd::prelude::*;
use crate::framework::{self as f, Model};
use crate::concurrent_framework::extends;

verus! {

pub struct Response { pub key: int, pub old: u64, pub new: u64 }
pub struct State { pub rows: Map<int, u64>, pub replies: Seq<Response> }
pub enum Event { Exchange(Response), Close }
pub struct TableModel;

pub open spec fn initial_rows(values: Seq<u64>) -> Map<int, u64> {
    Map::new(Set::range(0int, values.len() as int), |k: int| values[k])
}

pub open spec fn init(rows: Map<int, u64>) -> State {
    State { rows, replies: Seq::empty() }
}

impl Model for TableModel {
    type S = State;
    type E = Event;
    type A = Response;
    type O = Seq<Response>;

    open spec fn enabled(s: State, e: Event) -> bool {
        match e {
            Event::Exchange(r) => s.rows.contains_key(r.key) && s.rows[r.key] == r.old,
            Event::Close => true,
        }
    }
    open spec fn effect(s: State, e: Event) -> State {
        match e {
            Event::Exchange(r) => State {
                rows: s.rows.insert(r.key, r.new), replies: s.replies.push(r),
            },
            Event::Close => s,
        }
    }
    open spec fn action_enabled(s: State, r: Response) -> bool {
        s.rows.contains_key(r.key) && s.rows[r.key] == r.old
    }
    open spec fn action(s: State, r: Response) -> State {
        State { rows: s.rows.insert(r.key, r.new), replies: s.replies.push(r) }
    }
    open spec fn observe(s: State) -> Seq<Response> { s.replies }
    open spec fn close_event() -> Event { Event::Close }
    proof fn close_laws(s: State) {}
}

pub open spec fn state(initial: Map<int, u64>, h: Seq<Event>) -> State {
    f::replay::<TableModel>(init(initial), h)
}

pub open spec fn inv(initial: Map<int, u64>, h: Seq<Event>) -> bool {
    f::valid::<TableModel>(init(initial), h)
        && f::log_inv::<TableModel>(init(initial), h)
        && f::last_boundary::<TableModel>(h) == h.len()
}

pub open spec fn reported(initial: Map<int, u64>, h: Seq<Event>, r: Response) -> bool {
    state(initial, h).replies.len() > 0 && state(initial, h).replies.last() == r
}

pub open spec fn delta(r: Response) -> Seq<Event> {
    seq![Event::Exchange(r), Event::Close]
}

pub open spec fn any_event() -> spec_fn(Event) -> bool { |e: Event| true }

/// An exact append at one atomic commit point; other rows may commit before it.
pub proof fn commit(initial: Map<int, u64>, h: Seq<Event>, r: Response)
    requires inv(initial, h), TableModel::action_enabled(state(initial, h), r),
    ensures inv(initial, h + delta(r)), extends(h, h + delta(r)),
        state(initial, h + delta(r)) == TableModel::action(state(initial, h), r),
{
    let s0 = init(initial);
    let e = Event::Exchange(r);
    let open = h.push(e);
    f::append::<TableModel>(s0, h, e);
    assert(h + seq![e] =~= open);
    f::log_inv_append::<TableModel>(s0, h, seq![e]);
    assert(open.take(h.len() as int) =~= h);
    assert(seq![r].drop_last() =~= Seq::<Response>::empty());
    reveal_with_fuel(f::spec_valid, 2);
    reveal_with_fuel(f::spec_run, 2);
    assert(f::next_seq::<TableModel>(state(initial, h), seq![r], state(initial, open)));
    f::close_with_path::<TableModel>(s0, open, seq![r]);
    assert(h + delta(r) =~= open.push(Event::Close));
    assert((h + delta(r)).take(h.len() as int) =~= h);
}

pub proof fn certificate(initial: Map<int, u64>, h: Seq<Event>) -> (a: Seq<Response>)
    requires inv(initial, h),
    ensures f::next_seq::<TableModel>(init(initial), a, state(initial, h)),
{
    assert(h.take(h.len() as int) =~= h);
    f::closed_prefix_refines::<TableModel>(init(initial), h)
}

} // verus!

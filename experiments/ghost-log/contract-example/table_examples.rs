//! Verification drivers, separate from the table API.
use std::sync::Arc;
use vstd::prelude::*;
use crate::concurrent_framework::extends;
use crate::framework as f;
use crate::history_resource::Prefix;
use crate::table::Table;
use crate::table_model::{self as m, Event, Response, TableModel};

verus! {

pub struct Observation {
    pub first: u64,
    pub second: u64,
    pub history: Ghost<Seq<Event>>,
    pub first_history: Ghost<Seq<Event>>,
    pub second_history: Ghost<Seq<Event>>,
    pub actions: Ghost<Seq<Response>>,
}

impl Observation {
    pub open spec fn correct(self, initial: Map<int, u64>, a: int, x: u64, b: int, y: u64)
        -> bool
    {
        &&& m::inv(initial, self.history@)
        &&& extends(self.first_history@, self.history@)
        &&& extends(self.second_history@, self.history@)
        &&& m::reported(initial, self.first_history@,
            Response { key: a, old: self.first, new: x })
        &&& m::reported(initial, self.second_history@,
            Response { key: b, old: self.second, new: y })
        &&& f::next_seq::<TableModel>(m::init(initial), self.actions@,
            m::state(initial, self.history@))
    }
}

fn collect(table: &Table, a: usize, x: u64, b: usize, y: u64,
    first: (u64, Tracked<Prefix<Event>>), second: (u64, Tracked<Prefix<Event>>))
    -> (out: Observation)
    requires table.wf(), a < table.len(), b < table.len(),
        first.1@.id() == table.id().history, second.1@.id() == table.id().history,
        m::reported(table.id().initial, first.1@@,
            Response { key: a as int, old: first.0, new: x }),
        m::reported(table.id().initial, second.1@@,
            Response { key: b as int, old: second.0, new: y }),
    ensures out.correct(table.id().initial, a as int, x, b as int, y),
{
    let ghost first_history = first.1@@;
    let ghost second_history = second.1@@;
    let tracked mut receipts = Map::tracked_empty();
    proof {
        receipts.tracked_insert(0int, first.1.get());
        receipts.tracked_insert(1int, second.1.get());
    }
    let Tracked(current) = table.checkpoint(a, Tracked(&receipts));
    assert(extends(receipts[0]@, current@));
    assert(extends(receipts[1]@, current@));
    let ghost actions;
    proof { actions = m::certificate(table.id().initial, current@); }
    Observation { first: first.0, second: second.0,
        history: Ghost(current@), first_history: Ghost(first_history),
        second_history: Ghost(second_history), actions: Ghost(actions) }
}

/// Both rows remain locked simultaneously. Row b commits while row a is held.
/// The inputs and distinct keys are arbitrary, not fixed to a two-row table.
pub fn overlapping(table: &Table, a: usize, x: u64, b: usize, y: u64) -> (out: Observation)
    requires table.wf(), a < table.len(), b < table.len(), a != b,
    ensures out.correct(table.id().initial, a as int, x, b as int, y),
{
    let Tracked(mut ga) = table.acquire(a);
    let Tracked(mut gb) = table.acquire(b);
    let old_a = table.read(a, Tracked(&ga));
    let old_b = table.read(b, Tracked(&gb));
    table.write(a, Tracked(&mut ga), x);
    table.write(b, Tracked(&mut gb), y);
    let hb = table.release(b, Tracked(gb));
    let ha = table.release(a, Tracked(ga));
    collect(table, a, x, b, y, (old_a, ha), (old_b, hb))
}

/// Two real threads may use equal or distinct keys. Both actual return values
/// belong to one certified global history, obtained after joining the threads.
pub fn run(values: &Vec<u64>, a: usize, x: u64, b: usize, y: u64)
    -> (out: Result<Observation, ()>)
    requires a < values.len(), b < values.len(),
    ensures match out {
        Ok(o) => o.correct(m::initial_rows(values@), a as int, x, b as int, y),
        Err(_) => true,
    },
{
    let table = Arc::new(Table::new(values));
    let left = table.clone();
    let right = table.clone();
    let ghost id = table.id();
    let wa = vstd::thread::spawn(move || -> (out: (u64, Tracked<Prefix<Event>>))
        ensures out.1@.id() == id.history,
            m::reported(id.initial, out.1@@,
                Response { key: a as int, old: out.0, new: x }),
    { left.exchange(a, x) });
    let wb = vstd::thread::spawn(move || -> (out: (u64, Tracked<Prefix<Event>>))
        ensures out.1@.id() == id.history,
            m::reported(id.initial, out.1@@,
                Response { key: b as int, old: out.0, new: y }),
    { right.exchange(b, y) });
    let first = match wa.join() { Ok(v) => v, Err(_) => return Err(()) };
    let second = match wb.join() { Ok(v) => v, Err(_) => return Err(()) };
    Ok(collect(&table, a, x, b, y, first, second))
}

} // verus!

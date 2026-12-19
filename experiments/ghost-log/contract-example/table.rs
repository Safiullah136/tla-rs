//! Per-row runtime locks, one shared ghost history. No runtime table lock.
//! The row's unlock store is also its ghost-log commit point.
use vstd::prelude::*;
use vstd::open_atomic_invariant;
use vstd::atomic_ghost::*;
use vstd::cell::{CellId, pcell};
use vstd::invariant::{AtomicInvariant, InvariantPredicate};
use vstd::modes::tracked_swap;
use vstd::resource::Loc;
use vstd::resource::map::{GhostMapAuth, GhostPointsTo};
use crate::history_resource::{HistoryAuth, Prefix};
use crate::concurrent_framework::{extends, operation};
use crate::table_model::{self as m, Event, Response};

verus! {

pub struct Identity {
    pub initial: Map<int, u64>,
    pub history: Loc,
    pub rows: Loc,
}

tracked struct Ledger {
    history: HistoryAuth<Event>,
    rows: GhostMapAuth<int, u64>,
}

struct LedgerInv;
impl InvariantPredicate<Identity, Ledger> for LedgerInv {
    closed spec fn inv(id: Identity, ledger: Ledger) -> bool {
        ledger.history.id() == id.history && ledger.rows.id() == id.rows
            && ledger.rows@ == m::state(id.initial, ledger.history@).rows
            && m::inv(id.initial, ledger.history@)
    }
}

struct RowIdentity { cell: CellId, key: int, rows: Loc }
tracked struct RowResource {
    cell: pcell::PointsTo<u64>,
    entry: GhostPointsTo<int, u64>,
}
struct RowInv;
impl AtomicInvariantPredicate<RowIdentity, bool, Option<RowResource>> for RowInv {
    closed spec fn atomic_inv(id: RowIdentity, locked: bool, r: Option<RowResource>) -> bool {
        match r {
            None => locked,
            Some(r) => !locked && r.cell.id() == id.cell
                && r.entry.id() == id.rows && r.entry.key() == id.key
                && r.entry.value() == *r.cell.value(),
        }
    }
}

struct Row {
    cell: pcell::PCell<u64>,
    locked: AtomicBool<RowIdentity, Option<RowResource>, RowInv>,
}

impl Row {
    spec fn wf(self, key: int, rows: Loc) -> bool {
        self.locked.well_formed() && self.locked.atomic_inv@.namespace() == 0
            && self.locked.constant() == RowIdentity {
            cell: self.cell.id(), key, rows,
        }
    }

    fn new(key: Ghost<int>, value: u64, Tracked(entry): Tracked<GhostPointsTo<int, u64>>)
        -> (out: Self)
        requires entry.key() == key@, entry.value() == value,
        ensures out.wf(key@, entry.id()),
    {
        let (cell, Tracked(perm)) = pcell::PCell::new(value);
        let ghost id = RowIdentity { cell: cell.id(), key: key@, rows: entry.id() };
        // The standard constructor does not expose its namespace in its contract.
        // Construct the same atomic wrapper with a known namespace for nesting.
        let (patomic, Tracked(bit)) = vstd::atomic::PAtomicBool::new(false);
        let tracked atomic_inv = AtomicInvariant::new((id, patomic.id()),
            (bit, Some(RowResource { cell: perm, entry })), 0);
        let locked = AtomicBool { patomic, atomic_inv: Tracked(atomic_inv) };
        Self { cell, locked }
    }
}

pub struct Table {
    rows: Vec<Row>,
    ledger: Tracked<AtomicInvariant<Identity, Ledger, LedgerInv>>,
}

/// Exclusive access to one physical row and its logical key, plus an old prefix.
/// The committed value is entry.value(); cell.value() may be a pending update.
pub tracked struct Guard {
    row: RowResource,
    acquired: Prefix<Event>,
}

impl Table {
    pub closed spec fn id(&self) -> Identity { self.ledger@.constant() }
    pub closed spec fn len(&self) -> nat { self.rows@.len() }
    pub closed spec fn wf(&self) -> bool {
        self.ledger@.namespace() == 1
            && forall|k: int| 0 <= k < self.rows.len() ==>
                #[trigger] self.rows@[k].wf(k, self.id().rows)
    }

    pub closed spec fn holds(&self, key: int, g: Guard) -> bool {
        0 <= key < self.len()
            && g.row.cell.id() == self.rows@[key].cell.id()
            && g.row.entry.id() == self.id().rows && g.row.entry.key() == key
            && g.acquired.id() == self.id().history
    }

    pub fn new(values: &Vec<u64>) -> (out: Self)
        ensures out.wf(), out.len() == values.len(), out.id().initial == m::initial_rows(values@),
    {
        broadcast use vstd::set_lib::range_set_properties;
        let ghost initial = m::initial_rows(values@);
        let tracked (auth, mut entries) = GhostMapAuth::new(initial);
        let tracked history = HistoryAuth::new(Seq::<Event>::empty());
        let ghost id = Identity { initial, history: history.id(), rows: auth.id() };
        let mut rows: Vec<Row> = Vec::new();
        let mut k = 0usize;
        while k < values.len()
            invariant k <= values.len(), rows.len() == k,
                initial == m::initial_rows(values@), auth.id() == id.rows,
                entries.id() == id.rows,
                entries@ <= initial,
                entries@.dom() == Set::range(k as int, values.len() as int),
                forall|j: int| 0 <= j < rows.len() ==>
                    #[trigger] rows@[j].wf(j, id.rows),
            decreases values.len() - k,
        {
            assert(entries@.contains_key(k as int));
            assert(entries@[k as int] == initial[k as int]);
            assert(initial[k as int] == values@[k as int]);
            assert(entries@[k as int] == values@[k as int]);
            let tracked entry = entries.split_points_to(k as int);
            let row = Row::new(Ghost(k as int), values[k], Tracked(entry));
            rows.push(row);
            k += 1;
            assert(entries@.dom() =~= Set::range(k as int, values.len() as int));
        }
        let tracked ledger = AtomicInvariant::new(id, Ledger { history, rows: auth }, 1);
        Self { rows, ledger: Tracked(ledger) }
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn acquire(&self, key: usize) -> (out: Tracked<Guard>)
        requires self.wf(), key < self.len(),
        ensures self.holds(key as int, out@),
            out@.value() == out@.committed(),
            m::inv(self.id().initial, out@.history()),
    {
        let row = &self.rows[key];
        assert(row.wf(key as int, self.id().rows));
        loop
            invariant self.wf(), key < self.len(), row == self.rows@[key as int],
                row.wf(key as int, self.id().rows),
        {
            let tracked mut taken = None;
            let tracked mut prefix = None;
            let result;
            open_atomic_invariant!(self.ledger.borrow() => ledger => {
                result = atomic_with_ghost!(&row.locked => compare_exchange(false, true);
                    returning result;
                    ghost held => {
                        if result.is_ok() {
                            tracked_swap(&mut taken, &mut held);
                            prefix = Some(ledger.history.snapshot());
                        }
                    }
                );
            });
            if result.is_ok() {
                return Tracked(Guard {
                    row: taken.tracked_unwrap(), acquired: prefix.tracked_unwrap(),
                });
            }
        }
    }

    pub fn read(&self, key: usize, Tracked(g): Tracked<&Guard>) -> (v: u64)
        requires self.wf(), self.holds(key as int, *g),
        ensures v == g.value(),
    {
        *self.rows[key].cell.borrow(Tracked(&g.row.cell))
    }

    pub fn write(&self, key: usize, Tracked(g): Tracked<&mut Guard>, value: u64)
        requires self.wf(), self.holds(key as int, *old(g)),
        ensures self.holds(key as int, *final(g)), final(g).value() == value,
            final(g).committed() == old(g).committed(),
            final(g).history() == old(g).history(),
    {
        self.rows[key].cell.write(Tracked(&mut g.row.cell), value);
    }

    pub fn release(&self, key: usize, Tracked(g): Tracked<Guard>)
        -> (out: Tracked<Prefix<Event>>)
        requires self.wf(), self.holds(key as int, g),
        ensures out@.id() == self.id().history, m::inv(self.id().initial, out@@),
            operation(g.history(), out@@,
                m::delta(Response { key: key as int, old: g.committed(), new: g.value() }),
                m::any_event()),
            m::reported(self.id().initial, out@@,
                Response { key: key as int, old: g.committed(), new: g.value() }),
    {
        // Use the model lemmas' contracts here. Expanding recursive histories
        // obscures simple ownership/recording failures and burdens the solver.
        hide(m::inv);
        hide(crate::framework::replay);
        let row = &self.rows[key];
        assert(row.wf(key as int, self.id().rows));
        let tracked Guard { row: mut resource, acquired } = g;
        let tracked mut prefix = None;
        open_atomic_invariant!(self.ledger.borrow() => ledger => {
            atomic_with_ghost!(&row.locked => store(false);
                ghost held => {
                    resource.entry.agree(&ledger.rows);
                    ledger.history.resume(&acquired);
                    let ghost before = ledger.history@;
                    let ghost response = Response {
                        key: key as int, old: resource.entry.value(),
                        new: *resource.cell.value(),
                    };
                    m::commit(self.id().initial, before, response);
                    resource.entry.update(&mut ledger.rows, response.new);
                    ledger.history.advance(before + m::delta(response));
                    assert(ledger.rows@ == m::state(self.id().initial, ledger.history@).rows);
                    assert(LedgerInv::inv(self.id(), ledger));
                    prefix = Some(ledger.history.snapshot());
                    assert(operation(g.history(), ledger.history@, m::delta(response),
                        m::any_event()));
                    held = Some(resource);
                }
            );
        });
        Tracked(prefix.tracked_unwrap())
    }

    pub fn exchange(&self, key: usize, value: u64) -> (out: (u64, Tracked<Prefix<Event>>))
        requires self.wf(), key < self.len(),
        ensures out.1@.id() == self.id().history, m::inv(self.id().initial, out.1@@),
            m::reported(self.id().initial, out.1@@,
                Response { key: key as int, old: out.0, new: value }),
    {
        let Tracked(mut guard) = self.acquire(key);
        let old = self.read(key, Tracked(&guard));
        self.write(key, Tracked(&mut guard), value);
        let receipt = self.release(key, Tracked(guard));
        (old, receipt)
    }

    /// Obtain a common certified history containing any finite set of receipts.
    /// A load of one row's lock bit supplies the atomic point; it takes no lock.
    pub fn checkpoint(&self, key: usize, Tracked(past): Tracked<&Map<int, Prefix<Event>>>)
        -> (out: Tracked<Prefix<Event>>)
        requires self.wf(), key < self.len(),
            forall|i: int| past.contains_key(i) ==>
                #[trigger] past[i].id() == self.id().history,
        ensures out@.id() == self.id().history, m::inv(self.id().initial, out@@),
            forall|i: int| past.contains_key(i) ==>
                #[trigger] extends(past[i]@, out@@),
    {
        let row = &self.rows[key];
        assert(row.wf(key as int, self.id().rows));
        let tracked mut prefix = None;
        open_atomic_invariant!(self.ledger.borrow() => ledger => {
            let _bit = atomic_with_ghost!(&row.locked => load(); ghost held => {
                ledger.history.resume_all(past);
                prefix = Some(ledger.history.snapshot());
            });
        });
        Tracked(prefix.tracked_unwrap())
    }
}

impl Guard {
    pub closed spec fn value(self) -> u64 { *self.row.cell.value() }
    pub closed spec fn committed(self) -> u64 { self.row.entry.value() }
    pub closed spec fn history(self) -> Seq<Event> { self.acquired@ }
}

} // verus!

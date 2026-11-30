//! [DL2 step 3c] The Delta spec as a `LogProtocol` of the shared ghost-log core (`ghost_log_core.rs`), and the
//! table's ghost log (docs/ghost-log/delta-rs/coupling.md §4).
//!
//! Delta has one shared history, the store's log of versions, so the node of the composition is the table: its ghost
//! log has one closed segment per spec action, each the action's field writes followed by its `Close`. A landed
//! history (`compose.rs`) gives the table's ghost log `glog`: per version, its transaction's `Prepare` segment and
//! its `Commit` segment. `lemma_glog` proves it is certified and fully closed with the core's push lemmas, and that
//! it replays to the run's state; `theorem_log_refines` of the core then makes its trace a behaviour of the spec.
use vstd::prelude::*;

use super::model::*;
use super::compose::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay, log_inv, fully_closed, last_boundary, sends_between,
    lemma_empty_log_refines, lemma_log_inv_push_non_close, lemma_log_inv_push_close, lemma_replay_push_set,
    lemma_last_boundary_push_non_close, theorem_log_refines, is_behavior, trace_of};

verus! {

/// One field of the spec state: the log as a whole (a commit appends one version), or one transaction's entry.
pub enum Field {
    Log,
    Txn(int),
    Phase(int),
    Told(int),
}

pub enum Value {
    VLog(Seq<Commit>),
    VTxn(Txn),
    VPhase(Phase),
    VTold(Outcome),
}

/// The spec's actions (`model.rs`).
pub enum Label {
    Prepare(int, Txn),
    Commit(int),
    Fail(int),
    Respond(int, Outcome),
}

pub struct DeltaP;

impl LogProtocol for DeltaP {
    type State = State;
    type Field = Field;
    type Value = Value;
    type Label = Label;
    type Msg = ();
    type Consts = ();
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }

    open spec fn init() -> State {
        init_state()
    }

    open spec fn apply(s: State, f: Field, v: Value) -> State {
        match (f, v) {
            (Field::Log, Value::VLog(l)) => State { log: l, ..s },
            (Field::Txn(id), Value::VTxn(t)) => State { txns: s.txns.insert(id, t), ..s },
            (Field::Phase(id), Value::VPhase(p)) => State { phase: s.phase.insert(id, p), ..s },
            (Field::Told(id), Value::VTold(o)) => State { told: s.told.insert(id, o), ..s },
            _ => s,
        }
    }

    open spec fn enabled(s: State, e: Entry<DeltaP>) -> bool {
        true
    }

    /// The writers' actions send nothing: a commit is the store's put, not a message.
    open spec fn action_holds(label: Label, s: State, s_: State, c: (), sent: Seq<()>) -> bool {
        &&& sent.len() == 0
        &&& match label {
            Label::Prepare(id, t) => prepare(s, s_, id, t),
            Label::Commit(id) => commit(s, s_, id),
            Label::Fail(id) => fail(s, s_, id),
            Label::Respond(id, o) => respond(s, s_, id, o),
        }
    }

    open spec fn init_ok(s: State, c: ()) -> bool {
        init(s)
    }

    open spec fn next(s: State, s_: State, c: ()) -> bool {
        next(s, s_)
    }

    proof fn lemma_init_ok(c: ()) {
    }

    proof fn lemma_action_next(label: Label, s: State, s_: State, c: (), sent: Seq<()>) {
        match label {
            Label::Prepare(id, t) => { assert(prepare(s, s_, id, t)); },
            Label::Commit(id) => { assert(commit(s, s_, id)); },
            Label::Fail(id) => { assert(fail(s, s_, id)); },
            Label::Respond(id, o) => { assert(respond(s, s_, id, o)); },
        }
    }
}

/// A stretch without `Send` entries sends nothing.
pub proof fn lemma_no_sends(log: Seq<Entry<DeltaP>>, lo: int, hi: int)
    requires
        0 <= lo <= hi <= log.len(),
        forall|k: int| lo <= k < hi ==> !(#[trigger] log[k] is Send),
    ensures
        sends_between::<DeltaP>(log, lo, hi) =~= Seq::<()>::empty(),
    decreases hi - lo,
{
    if hi > lo {
        lemma_no_sends(log, lo, hi - 1);
    }
}

/// Version k's two segments: its transaction prepared, then committed.
pub open spec fn version_segs(log: Seq<Commit>, ts: Seq<Txn>, k: int) -> Seq<Entry<DeltaP>> {
    let id = log[k].txn;
    seq![
        Entry::Set(Field::Txn(id), Value::VTxn(ts[k])),
        Entry::Set(Field::Phase(id), Value::VPhase(Phase::Prepared)),
        Entry::Close(Label::Prepare(id, ts[k])),
        Entry::Set(Field::Log, Value::VLog(log.take(k + 1))),
        Entry::Set(Field::Phase(id), Value::VPhase(Phase::Committed(k))),
        Entry::Close(Label::Commit(id)),
    ]
}

/// The table's ghost log after versions 0..k-1.
pub open spec fn glog(log: Seq<Commit>, ts: Seq<Txn>, k: int) -> Seq<Entry<DeltaP>>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else {
        glog(log, ts, k - 1) + version_segs(log, ts, k - 1)
    }
}

/// The table's ghost log is certified and fully closed, and replays to the run's state.
pub proof fn lemma_glog(log: Seq<Commit>, ts: Seq<Txn>, k: int)
    requires
        0 <= k <= log.len(),
        ts.len() == log.len(),
        owners_distinct(log),
        adds_fresh(log),
        forall|j: int| 0 <= j < log.len() ==> #[trigger] landed(log, j, ts[j]),
    ensures
        log_inv::<DeltaP>(glog(log, ts, k), ()),
        fully_closed::<DeltaP>(glog(log, ts, k)),
        replay::<DeltaP>(glog(log, ts, k)) == run_state(log, ts, k),
    decreases k,
{
    if k == 0 {
        lemma_empty_log_refines::<DeltaP>(());
        assert(glog(log, ts, 0) =~= Seq::<Entry<DeltaP>>::empty());
        assert(last_boundary::<DeltaP>(Seq::<Entry<DeltaP>>::empty()) == 0);
    } else {
        let u = k - 1;
        lemma_glog(log, ts, u);
        lemma_run_step(log, ts, u);
        lemma_run_state(log, ts, u);
        lemma_run_state(log, ts, k);
        let g0 = glog(log, ts, u);
        let s0 = run_state(log, ts, u);
        let m = mid_state(log, ts, u);
        let s1 = run_state(log, ts, k);
        let id = log[u].txn;
        let t = ts[u];
        assert(landed(log, u, t));
        let e0 = Entry::<DeltaP>::Set(Field::Txn(id), Value::VTxn(t));
        let e1 = Entry::<DeltaP>::Set(Field::Phase(id), Value::VPhase(Phase::Prepared));
        let c0 = Label::Prepare(id, t);
        let e3 = Entry::<DeltaP>::Set(Field::Log, Value::VLog(log.take(k)));
        let e4 = Entry::<DeltaP>::Set(Field::Phase(id), Value::VPhase(Phase::Committed(u)));
        let c1 = Label::Commit(id);
        // the prepare segment
        let g1 = g0.push(e0);
        lemma_log_inv_push_non_close::<DeltaP>(g0, e0, ());
        lemma_replay_push_set::<DeltaP>(g0, Field::Txn(id), Value::VTxn(t));
        let g2 = g1.push(e1);
        lemma_log_inv_push_non_close::<DeltaP>(g1, e1, ());
        lemma_replay_push_set::<DeltaP>(g1, Field::Phase(id), Value::VPhase(Phase::Prepared));
        assert(last_boundary::<DeltaP>(g2) == g0.len());
        assert(g2.take(g0.len() as int) =~= g0);
        assert(replay::<DeltaP>(g2) == m) by {
            assert(replay::<DeltaP>(g2).txns =~= m.txns);
            assert(replay::<DeltaP>(g2).phase =~= m.phase);
        }
        lemma_no_sends(g2, g0.len() as int, g2.len() as int);
        assert(prepare(s0, m, id, t));
        lemma_log_inv_push_close::<DeltaP>(g2, c0, ());
        let g3 = g2.push(Entry::Close(c0));
        assert(replay::<DeltaP>(g3) == m) by {
            assert(g3.drop_last() =~= g2);
        }
        // the commit segment
        let g4 = g3.push(e3);
        lemma_log_inv_push_non_close::<DeltaP>(g3, e3, ());
        lemma_replay_push_set::<DeltaP>(g3, Field::Log, Value::VLog(log.take(k)));
        let g5 = g4.push(e4);
        lemma_log_inv_push_non_close::<DeltaP>(g4, e4, ());
        lemma_replay_push_set::<DeltaP>(g4, Field::Phase(id), Value::VPhase(Phase::Committed(u)));
        assert(last_boundary::<DeltaP>(g5) == g3.len());
        assert(g5.take(g3.len() as int) =~= g3);
        assert(replay::<DeltaP>(g5) == s1) by {
            assert(s1.log =~= log.take(k));
            assert(replay::<DeltaP>(g5).log == log.take(k));
            assert(replay::<DeltaP>(g5).phase =~= s1.phase);
            assert(replay::<DeltaP>(g5).txns =~= s1.txns);
        }
        lemma_no_sends(g5, g3.len() as int, g5.len() as int);
        assert(commit(m, s1, id));
        lemma_log_inv_push_close::<DeltaP>(g5, c1, ());
        let g6 = g5.push(Entry::Close(c1));
        assert(g6 =~= glog(log, ts, k));
        assert(replay::<DeltaP>(g6) == s1) by {
            assert(g6.drop_last() =~= g5);
        }
    }
}

/// LogRefines for the table: the ghost log of a landed history is certified and fully closed, its trace is a
/// behaviour of the spec, and it replays to a state whose log is the history.
pub proof fn theorem_glog(log: Seq<Commit>, ts: Seq<Txn>)
    requires
        ts.len() == log.len(),
        owners_distinct(log),
        adds_fresh(log),
        forall|j: int| 0 <= j < log.len() ==> #[trigger] landed(log, j, ts[j]),
    ensures
        log_inv::<DeltaP>(glog(log, ts, log.len() as int), ()),
        fully_closed::<DeltaP>(glog(log, ts, log.len() as int)),
        is_behavior::<DeltaP>(trace_of::<DeltaP>(glog(log, ts, log.len() as int)), ()),
        replay::<DeltaP>(glog(log, ts, log.len() as int)).log == log,
{
    let n = log.len() as int;
    lemma_glog(log, ts, n);
    theorem_log_refines::<DeltaP>(glog(log, ts, n), ());
    lemma_run_state(log, ts, n);
    assert(log.take(n) =~= log);
}

} // verus!

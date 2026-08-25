//! The ghost-log layer, miniature edition: entries, replay, segmentation,
//! the log invariant, the push lemmas the instrumented implementation
//! calls, and the entry theorem.
//!
//! This is `protocol/Raft/ghost_log.rs` shrunk to one action and one
//! field. Two simplifications keep it small (both noted in `mod.rs`):
//! the network lives inside the replayed state instead of a separate
//! `sends_between` output, and `log_inv` quantifies over segments of the
//! whole log directly instead of via the closed prefix (equivalent, since
//! every closed segment lies inside the closed prefix).

use crate::examples::deposit::spec::*;
use vstd::prelude::*;

verus! {

/// What the instrumentation records. `SetBalance` carries the field's
/// complete new value; `Close(v)` claims the segment since the previous
/// boundary as one `LDeposit(v)` step.
pub enum Entry {
    SetBalance(int),
    Send(BMsg),
    Close(int),
}

// ---------------------------------------------------------------
// Replay
// ---------------------------------------------------------------

pub open spec fn apply_entry(s: BankState, e: Entry) -> BankState {
    match e {
        Entry::SetBalance(b) => BankState { balance: b, ..s },
        Entry::Send(m) => BankState { sent: s.sent.push(m), ..s },
        Entry::Close(_) => s,
    }
}

/// Fold the log into the abstract state it describes.
pub open spec fn replay(log: Seq<Entry>) -> BankState
    decreases log.len(),
{
    if log.len() == 0 {
        init_state()
    } else {
        apply_entry(replay(log.drop_last()), log.last())
    }
}

pub proof fn lemma_replay_push(log: Seq<Entry>, e: Entry)
    ensures
        replay(log.push(e)) == apply_entry(replay(log), e),
{
    assert(log.push(e).drop_last() =~= log);
}

// ---------------------------------------------------------------
// Segmentation
// ---------------------------------------------------------------

pub open spec fn is_close(e: Entry) -> bool {
    e is Close
}

pub open spec fn close_amount(e: Entry) -> int {
    match e {
        Entry::Close(v) => v,
        _ => arbitrary(),
    }
}

/// `b` is a segment boundary: the log start, or just after a `Close`.
pub open spec fn is_boundary(log: Seq<Entry>, b: int) -> bool {
    ||| b == 0
    ||| (0 < b <= log.len() && is_close(log[b - 1]))
}

/// `(i, j)` delimit one closed segment: `i` is a boundary, `log[j-1]` is
/// the segment's `Close`, and no `Close` sits strictly between them.
pub open spec fn adjacent_boundaries(log: Seq<Entry>, i: int, j: int) -> bool {
    &&& is_boundary(log, i)
    &&& i < j <= log.len()
    &&& is_close(log[j - 1])
    &&& forall|k: int| i <= k < j - 1 ==> !is_close(#[trigger] log[k])
}

/// Position just after the last `Close` (0 if none). Entries at or after
/// it form the OPEN segment -- the action still in flight.
pub open spec fn last_boundary(log: Seq<Entry>) -> int
    decreases log.len(),
{
    if log.len() == 0 {
        0int
    } else if is_close(log.last()) {
        log.len() as int
    } else {
        last_boundary(log.drop_last())
    }
}

// ---------------------------------------------------------------
// Refinement
// ---------------------------------------------------------------

/// The closed segment `(i, j)` is one atomic `LDeposit` step.
pub open spec fn segment_refines(log: Seq<Entry>, i: int, j: int) -> bool {
    LDeposit(replay(log.take(i)), replay(log.take(j)), close_amount(log[j - 1]))
}

/// Every closed segment is one atomic step. The open segment (if any) is
/// deliberately unconstrained: that is where in-flight actions live.
pub open spec fn refines(log: Seq<Entry>) -> bool {
    forall|i: int, j: int| #![auto] adjacent_boundaries(log, i, j) ==> segment_refines(log, i, j)
}

/// The log-side half of the implementation invariant.
pub open spec fn log_inv(log: Seq<Entry>) -> bool {
    refines(log)
}

/// No open segment: every action that started has been closed. Handlers
/// that finish their action ensure this; between `deposit` and `flush`
/// it deliberately does NOT hold.
pub open spec fn fully_closed(log: Seq<Entry>) -> bool {
    last_boundary(log) == log.len()
}

// ---------------------------------------------------------------
// Basic lemmas
// ---------------------------------------------------------------

pub proof fn lemma_last_boundary_is_boundary(log: Seq<Entry>)
    ensures
        is_boundary(log, last_boundary(log)),
        0 <= last_boundary(log) <= log.len(),
    decreases log.len(),
{
    if log.len() > 0 && !is_close(log.last()) {
        lemma_last_boundary_is_boundary(log.drop_last());
        let b = last_boundary(log.drop_last());
        if b > 0 {
            assert(log.drop_last()[b - 1] == log[b - 1]);
        }
    }
}

/// No `Close` sits at or after the last boundary: the open segment really
/// is open.
pub proof fn lemma_no_close_after_last_boundary(log: Seq<Entry>)
    ensures
        forall|k: int| last_boundary(log) <= k < log.len() ==> !is_close(#[trigger] log[k]),
    decreases log.len(),
{
    if log.len() > 0 && !is_close(log.last()) {
        lemma_no_close_after_last_boundary(log.drop_last());
        lemma_last_boundary_is_boundary(log.drop_last());
        assert forall|k: int|
            last_boundary(log) <= k < log.len() implies !is_close(#[trigger] log[k]) by {
            if k < log.len() - 1 {
                assert(log.drop_last()[k] == log[k]);
            }
        }
    }
}

pub proof fn lemma_empty_log_inv()
    ensures
        log_inv(Seq::<Entry>::empty()),
        fully_closed(Seq::<Entry>::empty()),
{
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(Seq::<Entry>::empty(), i, j)
            implies segment_refines(Seq::<Entry>::empty(), i, j) by {
    }
}

// ---------------------------------------------------------------
// The push lemmas: what the instrumented implementation calls
// ---------------------------------------------------------------

/// Appending a non-`Close` entry (a write or a send) grows the open
/// segment and leaves every closed segment -- hence `log_inv` -- intact.
/// Mid-action states keep the invariant for free.
pub proof fn lemma_log_inv_push_non_close(log: Seq<Entry>, e: Entry)
    requires
        log_inv(log),
        !is_close(e),
    ensures
        log_inv(log.push(e)),
        last_boundary(log.push(e)) == last_boundary(log),
        log.push(e).take(last_boundary(log)) == log.take(last_boundary(log)),
        replay(log.push(e)) == apply_entry(replay(log), e),
    decreases log.len(),
{
    let pushed = log.push(e);
    let n = log.len() as int;
    assert(pushed.drop_last() =~= log);
    assert(pushed.last() == e);
    lemma_last_boundary_is_boundary(log);
    assert(pushed.take(last_boundary(log)) =~= log.take(last_boundary(log)));
    lemma_replay_push(log, e);
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(pushed, i, j) implies segment_refines(pushed, i, j) by {
        // The new entry is not a Close, so every closed segment already
        // existed in `log`.
        assert(j <= n) by {
            if j == n + 1 {
                assert(pushed[n] == e);
            }
        }
        assert(adjacent_boundaries(log, i, j)) by {
            if i > 0 {
                assert(pushed[i - 1] == log[i - 1]);
            }
            assert(pushed[j - 1] == log[j - 1]);
            assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log[k]) by {
                assert(pushed[k] == log[k]);
            }
        }
        assert(segment_refines(log, i, j));
        assert(pushed.take(i) =~= log.take(i));
        assert(pushed.take(j) =~= log.take(j));
        assert(close_amount(pushed[j - 1]) == close_amount(log[j - 1]));
    }
}

/// Closing a segment. The caller owes exactly one thing: the open segment,
/// read off the log as (state at last boundary, state now), is one
/// `LDeposit(v)` step. Nothing about older segments is re-proved.
pub proof fn lemma_log_inv_push_close(log: Seq<Entry>, v: int)
    requires
        log_inv(log),
        LDeposit(replay(log.take(last_boundary(log))), replay(log), v),
    ensures
        log_inv(log.push(Entry::Close(v))),
        fully_closed(log.push(Entry::Close(v))),
        replay(log.push(Entry::Close(v))) == replay(log),
{
    let b = last_boundary(log);
    let e = Entry::Close(v);
    let pushed = log.push(e);
    let n = log.len() as int;

    assert(pushed.drop_last() =~= log);
    assert(pushed.last() == e);
    assert(last_boundary(pushed) == n + 1);
    lemma_replay_push(log, e);
    lemma_no_close_after_last_boundary(log);
    lemma_last_boundary_is_boundary(log);

    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(pushed, i, j) implies segment_refines(pushed, i, j) by {
        if j == n + 1 {
            // The new segment. Its start can only be the old last
            // boundary: anything earlier has the Close at b-1 strictly
            // inside; anything later is no boundary (no Close in [b, n)).
            if i < b {
                assert(b > 0);
                assert(is_close(log[b - 1]));
                assert(pushed[b - 1] == log[b - 1]);
                assert(i <= b - 1 < j - 1);
                assert(false);
            }
            if i > b {
                assert(is_close(pushed[i - 1]));
                assert(pushed[i - 1] == log[i - 1]);
                assert(false);
            }
            assert(i == b);
            assert(pushed.take(b) =~= log.take(b));
            assert(pushed.take(n + 1) =~= pushed);
            assert(close_amount(pushed[n]) == v);
            assert(segment_refines(pushed, b, n + 1));
        } else {
            // An old segment, untouched by the push.
            assert(adjacent_boundaries(log, i, j)) by {
                if i > 0 {
                    assert(pushed[i - 1] == log[i - 1]);
                }
                assert(pushed[j - 1] == log[j - 1]);
                assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log[k]) by {
                    assert(pushed[k] == log[k]);
                }
            }
            assert(segment_refines(log, i, j));
            assert(pushed.take(i) =~= log.take(i));
            assert(pushed.take(j) =~= log.take(j));
            assert(close_amount(pushed[j - 1]) == close_amount(log[j - 1]));
        }
    }
}

// ---------------------------------------------------------------
// The refinement target: what the entry theorem concludes
// ---------------------------------------------------------------

/// `s` is reachable from `init_state()` in exactly `n` `LDeposit` steps.
pub open spec fn reachable_n(s: BankState, n: nat) -> bool
    decreases n,
{
    if n == 0 {
        s == init_state()
    } else {
        exists|prev: BankState, v: int| #![auto]
            reachable_n(prev, (n - 1) as nat) && LDeposit(prev, s, v)
    }
}

/// `s` lies on some behavior of the spec.
pub open spec fn reachable(s: BankState) -> bool {
    exists|n: nat| #![auto] reachable_n(s, n)
}

pub proof fn lemma_reachable_init()
    ensures
        reachable(init_state()),
{
    assert(reachable_n(init_state(), 0));
}

pub proof fn lemma_reachable_step(prev: BankState, s: BankState, v: int)
    requires
        reachable(prev),
        LDeposit(prev, s, v),
    ensures
        reachable(s),
{
    let n = choose|n: nat| reachable_n(prev, n);
    let m: nat = n + 1;
    assert(reachable_n(prev, (m - 1) as nat) && LDeposit(prev, s, v));
    assert(reachable_n(s, m));
}

// ---------------------------------------------------------------
// The entry theorem
// ---------------------------------------------------------------

/// Every boundary state of a log satisfying `log_inv` is spec-reachable.
/// Induction peels one closed segment per step.
pub proof fn theorem_boundary_reachable(log: Seq<Entry>, b: int)
    requires
        log_inv(log),
        is_boundary(log, b),
    ensures
        reachable(replay(log.take(b))),
    decreases b,
{
    if b == 0 {
        assert(log.take(0) =~= Seq::<Entry>::empty());
        lemma_reachable_init();
    } else {
        // log[b-1] is the segment's Close; find the boundary before it.
        let p = log.take(b - 1);
        let i = last_boundary(p);
        lemma_last_boundary_is_boundary(p);
        lemma_no_close_after_last_boundary(p);
        assert(is_boundary(log, i)) by {
            if i > 0 {
                assert(p[i - 1] == log[i - 1]);
            }
        }
        assert(adjacent_boundaries(log, i, b)) by {
            assert forall|k: int| i <= k < b - 1 implies !is_close(#[trigger] log[k]) by {
                assert(p[k] == log[k]);
            }
        }
        assert(segment_refines(log, i, b));
        theorem_boundary_reachable(log, i);
        lemma_reachable_step(replay(log.take(i)), replay(log.take(b)), close_amount(log[b - 1]));
    }
}

/// THE ENTRY THEOREM, miniature edition -- stated about logs only, blind
/// to any implementation: a fully closed log satisfying the log invariant
/// replays to a state on a genuine behavior of the spec. The instrumented
/// implementation delivers the premises (its `inv` carries them); this
/// theorem converts them into the spec-level conclusion.
pub proof fn theorem_log_refines(log: Seq<Entry>)
    requires
        log_inv(log),
        fully_closed(log),
    ensures
        reachable(replay(log)),
{
    let n = log.len() as int;
    if n == 0 {
        assert(log =~= Seq::<Entry>::empty());
        lemma_reachable_init();
    } else {
        // A fully closed non-empty log ends in a Close.
        assert(is_close(log.last())) by {
            if !is_close(log.last()) {
                lemma_last_boundary_is_boundary(log.drop_last());
            }
        }
        theorem_boundary_reachable(log, n);
        assert(log.take(n) =~= log);
    }
}

} // verus!

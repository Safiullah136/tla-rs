//! Generic accounting for non-contiguous, single-action certificates.
use vstd::prelude::*;
use crate::*;

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

pub proof fn lemma_run_concat(s: State, xs: Seq<Event>, ys: Seq<Event>)
    ensures run(s, xs + ys) == run(run(s, xs), ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        lemma_run_concat(s, xs, ys.drop_last());
        assert((xs + ys).drop_last() =~= xs + ys.drop_last());
        assert((xs + ys).last() == ys.last());
    }
}

pub proof fn lemma_remove_members(xs: Seq<int>, selected: Seq<int>)
    ensures forall|i: int| #![auto] remove(xs, selected).contains(i)
        <==> xs.contains(i) && !selected.contains(i),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let p = xs.drop_last();
        lemma_remove_members(p, selected);
        assert(xs =~= p.push(xs.last()));
    }
}

pub proof fn lemma_pending_range(h: Seq<Record>)
    ensures forall|i: int| #[trigger] pending(h).contains(i) ==> 0 <= i < h.len()
        && h[i] is Effect,
    decreases h.len(),
{
    reveal_with_fuel(pending, 2);
    if h.len() > 0 {
        let p = h.drop_last();
        lemma_pending_range(p);
        assert(h =~= p.push(h.last()));
        match h.last() {
            Record::Effect(_) => {},
            Record::Close { selected, .. } => {
                lemma_remove_members(pending(p), selected);
            },
        }
        assert forall|i: int| #[trigger] pending(h).contains(i) implies 0 <= i < h.len()
            && h[i] is Effect by {
            match h.last() {
                Record::Effect(_) => {
                    assert(pending(h) == pending(p).push(p.len() as int));
                    if pending(p).contains(i) {
                        assert(0 <= i < p.len());
                        assert(h[i] == p[i]);
                    } else {
                        assert(i == p.len());
                        assert(h[i] == h.last());
                    }
                },
                Record::Close { selected, .. } => {
                    assert(remove(pending(p), selected).contains(i));
                    assert(pending(p).contains(i));
                    assert(0 <= i < p.len());
                    assert(h[i] == p[i]);
                },
            }
        }
    }
}

pub proof fn lemma_push_unique(xs: Seq<int>, x: int)
    requires xs.no_duplicates(), !xs.contains(x),
    ensures xs.push(x).no_duplicates(),
{
    assert forall|i: int, j: int| 0 <= i < xs.push(x).len()
        && 0 <= j < xs.push(x).len() && i != j
        implies xs.push(x)[i] != xs.push(x)[j] by {
        if i < xs.len() { assert(xs.contains(xs[i])); }
        if j < xs.len() { assert(xs.contains(xs[j])); }
    }
}

pub proof fn lemma_remove_unique(xs: Seq<int>, selected: Seq<int>)
    requires xs.no_duplicates(),
    ensures remove(xs, selected).no_duplicates(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let p = xs.drop_last();
        assert(p.no_duplicates());
        lemma_remove_unique(p, selected);
        lemma_remove_members(p, selected);
        if p.contains(xs.last()) {
            let i = choose|i: int| 0 <= i < p.len() && p[i] == xs.last();
            assert(xs[i] == xs[xs.len() - 1]);
            assert(false);
        }
        if !selected.contains(xs.last()) {
            lemma_push_unique(remove(p, selected), xs.last());
        }
    }
}

/// Every raw effect enters pending once; filtering at Close never duplicates it.
pub proof fn lemma_pending_unique(h: Seq<Record>)
    ensures pending(h).no_duplicates(),
    decreases h.len(),
{
    if h.len() > 0 {
        let p = h.drop_last();
        lemma_pending_unique(p);
        lemma_pending_range(p);
        match h.last() {
            Record::Effect(_) => {
                assert(!pending(p).contains(p.len() as int));
                lemma_push_unique(pending(p), p.len() as int);
            },
            Record::Close { selected, .. } => lemma_remove_unique(pending(p), selected),
        }
    }
}

/// Later appends cannot restore an old effect that a Close has consumed.
pub proof fn lemma_no_resurrection(before: Seq<Record>, after: Seq<Record>, i: int)
    requires before.len() <= after.len(), after.take(before.len() as int) == before,
        0 <= i < before.len(), !pending(before).contains(i),
    ensures !pending(after).contains(i),
    decreases after.len(),
{
    if after.len() == before.len() {
        assert(after.take(before.len() as int) =~= after);
    } else {
        let p = after.drop_last();
        assert(p.take(before.len() as int) =~= before);
        lemma_no_resurrection(before, p, i);
        match after.last() {
            Record::Effect(_) => {
                assert(i < p.len());
            },
            Record::Close { selected, .. } => lemma_remove_members(pending(p), selected),
        }
    }
}

/// A consumed occurrence cannot be selected by any subsequent valid Close.
pub proof fn lemma_close_consumes(h: Seq<Record>, a: Action, ids: Seq<int>, i: int)
    requires valid_selection(h, ids), ids.contains(i),
    ensures 0 <= i < h.len(),
        !pending(h.push(Record::Close { action: a, selected: ids })).contains(i),
{
    lemma_pending_range(h);
    let k = choose|k: int| 0 <= k < ids.len() && ids[k] == i;
    assert(pending(h).contains(ids[k]));
    lemma_remove_members(pending(h), ids);
    reveal_with_fuel(pending, 2);
    assert(h.push(Record::Close { action: a, selected: ids }).drop_last() =~= h);
}

pub proof fn lemma_select_extension(h: Seq<Record>, r: Record, ids: Seq<int>)
    requires forall|i: int| ids.contains(i) ==> 0 <= i < h.len(),
    ensures select(h.push(r), ids) == select(h, ids),
    decreases ids.len(),
{
    reveal_with_fuel(select, 2);
    if ids.len() > 0 {
        assert(ids =~= ids.drop_last().push(ids.last()));
        assert forall|i: int| ids.drop_last().contains(i) implies 0 <= i < h.len() by {
            assert(ids.contains(i));
        }
        assert(ids.contains(ids.last()));
        lemma_select_extension(h, r, ids.drop_last());
        assert(h.push(r)[ids.last()] == h[ids.last()]);
    }
}

pub proof fn lemma_msg_set_push(ms: Seq<Msg>, m: Msg)
    ensures msg_set(ms.push(m)) == msg_set(ms).insert(m),
{
    assert(msg_set(ms.push(m)) =~= msg_set(ms).insert(m));
}

pub proof fn lemma_raw_push_effect(h: Seq<Record>, e: Event)
    ensures raw_state(h.push(Record::Effect(e))) == effect(raw_state(h), e),
{
    reveal_with_fuel(replay, 2);
    reveal_with_fuel(sends, 2);
    let h1 = h.push(Record::Effect(e));
    assert(h1.drop_last() =~= h);
    assert(h1.last() == Record::Effect(e));
    match e {
        Event::Send(m) => {
            lemma_msg_set_push(sends(h), m);
            assert(sends(h1) == sends(h).push(m));
            assert(replay(h1) == replay(h));
            assert(raw_state(h1).sent == effect(raw_state(h), e).sent);
        },
        Event::Set(xs) => {
            assert(replay(h1) == xs);
            assert(sends(h1) == sends(h));
        },
    }
    assert(raw_state(h1).entries == effect(raw_state(h), e).entries);
    assert(raw_state(h1).sent == effect(raw_state(h), e).sent);
}

pub proof fn lemma_select_push(h: Seq<Record>, ids: Seq<int>, i: int)
    ensures select(h, ids.push(i)) == select(h, ids).push(at(h, i)),
{
    reveal_with_fuel(select, 2);
    assert(ids.push(i).drop_last() =~= ids);
}

pub proof fn lemma_run_push(s: State, es: Seq<Event>, e: Event)
    ensures run(s, es.push(e)) == effect(run(s, es), e),
{
    reveal_with_fuel(run, 2);
    assert(es.push(e).drop_last() =~= es);
}

/// All raw effects remain represented: completed actions followed by the
/// outstanding effects reconstruct the same full state, including sent messages.
/// This does not claim that the certified prefix alone covers pending outputs.
pub proof fn lemma_accounting(h: Seq<Record>)
    requires log_refines(h),
    ensures raw_state(h) == run(certified(h), select(h, pending(h))),
    decreases h.len(),
{
    reveal_with_fuel(log_refines, 2);
    reveal_with_fuel(pending, 2);
    reveal_with_fuel(certified, 2);
    reveal_with_fuel(select, 2);
    reveal_with_fuel(run, 2);
    reveal_with_fuel(sends, 2);
    reveal_with_fuel(replay, 2);
    if h.len() == 0 {
        assert(msg_set(sends(h)) =~= ISet::<Msg>::empty());
    } else {
        let p = h.drop_last();
        let r = h.last();
        assert(h =~= p.push(r));
        lemma_accounting(p);
        lemma_pending_range(p);
        match r {
            Record::Effect(e) => {
                lemma_raw_push_effect(p, e);
                lemma_select_extension(p, r, pending(p));
                assert(pending(h) == pending(p).push(p.len() as int));
                assert(h[p.len() as int] == r);
                assert(at(h, p.len() as int) == e);
                lemma_select_push(h, pending(p), p.len() as int);
                assert(select(h, pending(h)) =~= select(p, pending(p)).push(e));
                assert(certified(h) == certified(p));
                lemma_run_push(certified(p), select(p, pending(p)), e);
                assert(run(certified(h), select(h, pending(h))) == effect(raw_state(p), e));
            },
            Record::Close { action: a, selected } => {
                let rest_ids = remove(pending(p), selected);
                lemma_remove_members(pending(p), selected);
                assert forall|i: int| rest_ids.contains(i) implies 0 <= i < p.len() by {
                    assert(pending(p).contains(i));
                }
                lemma_select_extension(p, r, rest_ids);
                let group = select(p, selected);
                let rest = select(p, rest_ids);
                lemma_run_concat(certified(p), group, rest);
                assert(raw_state(h) == raw_state(p));
                assert(close_ok(p, a, selected));
                assert(certified(h) == action(certified(p), a));
                assert(run(certified(p), group) == certified(h));
                assert(run(certified(p), group + rest) == raw_state(p));
                assert(select(h, pending(h)) == rest);
            },
        }
    }
}

/// At a fully certified history, the raw state is the state of the certified
/// action sequence; no outstanding effect or output is hidden in a residual.
pub proof fn lemma_complete_accounting(h: Seq<Record>)
    requires log_refines(h), pending(h).len() == 0,
    ensures raw_state(h) == certified(h),
{
    lemma_accounting(h);
}

/// Exactly one abstract action for each Close, in Close order.
pub open spec fn action_path(h: Seq<Record>) -> Seq<Action>
    decreases h.len(),
{
    if h.len() == 0 { Seq::empty() } else {
        let path = action_path(h.drop_last());
        match h.last() {
            Record::Close { action: a, .. } => path.push(a),
            _ => path,
        }
    }
}

pub open spec fn run_actions(s: State, path: Seq<Action>) -> State
    decreases path.len(),
{
    if path.len() == 0 { s }
    else { action(run_actions(s, path.drop_last()), path.last()) }
}

pub open spec fn legal_actions(s: State, path: Seq<Action>) -> bool
    decreases path.len(),
{
    path.len() == 0 || (legal_actions(s, path.drop_last())
        && action_enabled(run_actions(s, path.drop_last()), path.last()))
}

pub proof fn lemma_certified_path(h: Seq<Record>)
    requires log_refines(h),
    ensures certified(h) == run_actions(init(), action_path(h)),
        legal_actions(init(), action_path(h)),
    decreases h.len(),
{
    reveal_with_fuel(log_refines, 2);
    reveal_with_fuel(certified, 2);
    reveal_with_fuel(action_path, 2);
    reveal_with_fuel(run_actions, 2);
    reveal_with_fuel(legal_actions, 2);
    if h.len() > 0 {
        let p = h.drop_last();
        lemma_certified_path(p);
        match h.last() {
            Record::Close { action: a, selected } => {
                assert(close_ok(p, a, selected));
                assert(action_path(h) == action_path(p).push(a));
                assert(action_path(h).drop_last() =~= action_path(p));
            },
            _ => {},
        }
    }
}

/// A fully consumed raw history has a legal specification execution, one
/// action per Close. The specification observes its send set, not send order.
pub proof fn lemma_complete_refines(h: Seq<Record>)
    requires log_refines(h), pending(h).len() == 0,
    ensures raw_state(h) == run_actions(init(), action_path(h)),
        legal_actions(init(), action_path(h)),
{
    lemma_complete_accounting(h);
    lemma_certified_path(h);
}

} // verus!

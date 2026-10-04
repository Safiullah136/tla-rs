//! Erased write log: the executable mutations do not need to be atomic. A
//! segment closes only after its replay is proved to implement one model action.
use vstd::prelude::*;
use super::model::*;

verus! {

pub enum Write {
    Peer { index: int, value: PeerState },
    Waiting { count: nat },
    Finished,
}

pub struct Segment {
    pub writes: Seq<Write>,
    pub action: Action,
}

pub open spec fn apply_write(s: State, write: Write) -> State {
    match write {
        Write::Peer { index, value } => State { peers: s.peers.update(index, value), ..s },
        Write::Waiting { count } => State { num_waiting: count, ..s },
        Write::Finished => State { finished: true, ..s },
    }
}

pub open spec fn apply_writes(s: State, writes: Seq<Write>) -> State
    decreases writes.len(),
{
    if writes.len() == 0 { s }
    else { apply_write(apply_writes(s, writes.drop_last()), writes.last()) }
}

pub open spec fn replay(initial: State, log: Seq<Segment>) -> State
    decreases log.len(),
{
    if log.len() == 0 { initial }
    else { apply_writes(replay(initial, log.drop_last()), log.last().writes) }
}

pub open spec fn log_wf(initial: State, log: Seq<Segment>) -> bool
    decreases log.len(),
{
    if log.len() == 0 { wf(initial) }
    else {
        let pre = replay(initial, log.drop_last());
        log_wf(initial, log.drop_last())
            && step(pre, apply_writes(pre, log.last().writes), log.last().action)
    }
}

pub proof fn lemma_push_write(s: State, writes: Seq<Write>, write: Write)
    ensures apply_writes(s, writes.push(write)) == apply_write(apply_writes(s, writes), write),
{
    assert(writes.push(write).drop_last() =~= writes);
}

pub proof fn lemma_single_write(s: State, write: Write)
    ensures apply_writes(s, seq![write]) == apply_write(s, write),
{
    assert(seq![write] =~= Seq::<Write>::empty().push(write));
    lemma_push_write(s, Seq::empty(), write);
}

pub proof fn close(initial: State, log: Seq<Segment>, writes: Seq<Write>, action: Action)
    requires
        log_wf(initial, log),
        step(replay(initial, log), apply_writes(replay(initial, log), writes), action),
    ensures
        log_wf(initial, log.push(Segment { writes, action })),
        replay(initial, log.push(Segment { writes, action }))
            == apply_writes(replay(initial, log), writes),
{
    assert(log.push(Segment { writes, action }).drop_last() =~= log);
}

/// A model behavior contains every closed segment, not merely the final state.
pub open spec fn behavior(initial: State, log: Seq<Segment>) -> Seq<State> {
    Seq::new(log.len() + 1, |i: int| replay(initial, log.take(i)))
}

pub open spec fn is_behavior(initial: State, log: Seq<Segment>) -> bool {
    let states = behavior(initial, log);
    &&& states[0] == initial
    &&& forall|i: int| 0 <= i < log.len() ==>
        step(#[trigger] states[i], states[i + 1], log[i].action)
    &&& forall|i: int| 0 <= i <= log.len() ==> wf(#[trigger] states[i])
}

pub proof fn lemma_replay_wf(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log),
    ensures wf(replay(initial, log)),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_replay_wf(initial, log.drop_last());
        lemma_step_preserves_wf(replay(initial, log.drop_last()), replay(initial, log), log.last().action);
    }
}

pub proof fn lemma_prefix_wf(initial: State, log: Seq<Segment>, end: int)
    requires log_wf(initial, log), 0 <= end <= log.len(),
    ensures log_wf(initial, log.take(end)),
    decreases log.len(),
{
    if end == log.len() { assert(log.take(end) =~= log); }
    else {
        assert(log.drop_last().take(end) =~= log.take(end));
        lemma_prefix_wf(initial, log.drop_last(), end);
    }
}

pub proof fn theorem_log_refines(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log),
    ensures is_behavior(initial, log), wf(replay(initial, log)),
{
    lemma_replay_wf(initial, log);
    assert(log.take(0) =~= Seq::<Segment>::empty());
    assert forall|i: int| 0 <= i < log.len() implies
        step(#[trigger] behavior(initial, log)[i], behavior(initial, log)[i + 1], log[i].action) by {
        lemma_prefix_wf(initial, log, i + 1);
        assert(log.take(i + 1).drop_last() =~= log.take(i));
        assert(log.take(i + 1).last() == log[i]);
    }
    assert forall|i: int| 0 <= i <= log.len() implies wf(#[trigger] behavior(initial, log)[i]) by {
        lemma_prefix_wf(initial, log, i);
        lemma_replay_wf(initial, log.take(i));
    }
}

} // verus!

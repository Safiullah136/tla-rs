//! Erased write log: the executable mutations do not need to be atomic. A
//! segment closes only after its replay is proved to implement one model action.
use vstd::prelude::*;
use super::model::*;

verus! {

pub enum Write {
    Peer { index: int, value: PeerState },
    InsertKey { index: int, key: Distance },
    InsertPeer { index: int, value: PeerState },
    NoProgress { count: nat },
    Stalled { stalled: bool },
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
        Write::InsertKey { index, key } => State { keys: insert_at(s.keys, index, key), ..s },
        Write::InsertPeer { index, value } => State { peers: insert_at(s.peers, index, value), ..s },
        Write::NoProgress { count } => State { no_progress: count, ..s },
        Write::Stalled { stalled } => State { stalled, ..s },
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

/// Once contacted, an identity stays known and never returns to NotContacted,
/// across arbitrarily many insertions that change its vector rank.
pub proof fn theorem_log_identity(initial: State, log: Seq<Segment>, start: int, index: int)
    requires log_wf(initial, log), 0 <= start <= log.len(),
        0 <= index < replay(initial, log.take(start)).keys.len(),
        replay(initial, log.take(start)).peers[index] != PeerState::NotContacted,
    ensures exists|j: int| 0 <= j < replay(initial, log).keys.len()
        && replay(initial, log).keys[j] == replay(initial, log.take(start)).keys[index]
        && replay(initial, log).peers[j] != PeerState::NotContacted,
    decreases log.len(),
{
    if start == log.len() {
        assert(log.take(start) =~= log);
        assert(replay(initial, log).keys[index] == replay(initial, log.take(start)).keys[index]);
    } else {
        assert(log.drop_last().take(start) =~= log.take(start));
        theorem_log_identity(initial, log.drop_last(), start, index);
        let pre = replay(initial, log.drop_last());
        let j = choose|j: int| 0 <= j < pre.keys.len()
            && pre.keys[j] == replay(initial, log.take(start)).keys[index]
            && pre.peers[j] != PeerState::NotContacted;
        lemma_replay_wf(initial, log.drop_last());
        lemma_no_recontact(pre, replay(initial, log), log.last().action, j);
    }
}

/// Obtain only one indexed transition, rather than instantiating the universal
/// behavior theorem in clients that need two particular contact actions.
pub proof fn lemma_contact_at(initial: State, log: Seq<Segment>, at: int,
    index: int, now: u64, timeout: u64)
    requires log_wf(initial, log), 0 <= at < log.len(),
        log[at].action == (Action::Contact { index, now, timeout }),
    ensures
        wf(replay(initial, log.take(at))),
        0 <= index < replay(initial, log.take(at)).keys.len(),
        replay(initial, log.take(at)).peers[index] == PeerState::NotContacted,
        replay(initial, log.take(at + 1)).keys == replay(initial, log.take(at)).keys,
        replay(initial, log.take(at + 1)).peers[index] != PeerState::NotContacted,
{
    lemma_prefix_wf(initial, log, at + 1);
    assert(log.take(at + 1).drop_last() =~= log.take(at));
    assert(log.take(at + 1).last() == log[at]);
    lemma_replay_wf(initial, log.take(at));
    assert(step(replay(initial, log.take(at)), replay(initial, log.take(at + 1)),
        Action::Contact { index, now, timeout }));
}

pub proof fn lemma_distinct_status_keys(s: State, a: int, b: int)
    requires wf(s), 0 <= a < s.keys.len(), 0 <= b < s.keys.len(),
        s.peers[a] != PeerState::NotContacted, s.peers[b] == PeerState::NotContacted,
    ensures s.keys[a] != s.keys[b],
{
    if s.keys[a] == s.keys[b] {
        lemma_distance_order(s.keys[a], s.keys[b], s.keys[a]);
        if a < b { assert(distance_lt(s.keys[a], s.keys[b])); }
        if b < a { assert(distance_lt(s.keys[b], s.keys[a])); }
        assert(a == b);
    }
}

/// Two Contact actions in the same non-resetting history name distinct stable
/// distance identities, even if their returned rank numbers happen to agree.
pub proof fn theorem_contacts_distinct(initial: State, log: Seq<Segment>,
    a: int, b: int, ia: int, ib: int, ta: u64, tb: u64, da: u64, db: u64)
    requires log_wf(initial, log), 0 <= a < b < log.len(),
        log[a].action == (Action::Contact { index: ia, now: ta, timeout: da }),
        log[b].action == (Action::Contact { index: ib, now: tb, timeout: db }),
    ensures behavior(initial, log)[a].keys[ia] != behavior(initial, log)[b].keys[ib],
{
    lemma_contact_at(initial, log, a, ia, ta, da);
    lemma_contact_at(initial, log, b, ib, tb, db);
    lemma_prefix_wf(initial, log, b);
    assert(log.take(b).take(a + 1) =~= log.take(a + 1));
    theorem_log_identity(initial, log.take(b), a + 1, ia);
    let before = behavior(initial, log)[a];
    let later = behavior(initial, log)[b];
    let j = choose|j: int| 0 <= j < later.keys.len()
        && later.keys[j] == before.keys[ia] && later.peers[j] != PeerState::NotContacted;
    lemma_distinct_status_keys(later, j, ib);
}

} // verus!

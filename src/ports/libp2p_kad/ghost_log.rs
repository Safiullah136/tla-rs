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

/// [A14 T1] The lookup as an instance of the core's segment-list logs
/// (`protocol::ghost_log_segs`): its writes, its step relation and its state invariant.
/// The names below are the port's since K2; each forwards to the core.
pub struct KadLookup;

impl crate::protocol::ghost_log_segs::SegProtocol for KadLookup {
    type State = State;
    type Write = Write;
    type Action = Action;
    open spec fn apply(s: State, w: Write) -> State { apply_write(s, w) }
    open spec fn step(pre: State, post: State, action: Action) -> bool { step(pre, post, action) }
    open spec fn wf(s: State) -> bool { wf(s) }
    /// [A15] No per-write condition: a lookup's writes are constrained only by the step the
    /// segment claims, so `Valid` is empty here as it is for Raft.
    open spec fn enabled(s: State, w: Write) -> bool { true }
    proof fn lemma_step_preserves_wf(pre: State, post: State, action: Action) { lemma_step_preserves_wf(pre, post, action); }
}

use crate::protocol::ghost_log_segs as core;

pub type Segment = core::Segment<KadLookup>;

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

pub open spec fn apply_writes(s: State, writes: Seq<Write>) -> State { core::apply_writes::<KadLookup>(s, writes) }
pub open spec fn replay(initial: State, log: Seq<Segment>) -> State { core::replay::<KadLookup>(initial, log) }
pub open spec fn log_wf(initial: State, log: Seq<Segment>) -> bool { core::log_wf::<KadLookup>(initial, log) }

pub proof fn lemma_push_write(s: State, writes: Seq<Write>, write: Write)
    ensures apply_writes(s, writes.push(write)) == apply_write(apply_writes(s, writes), write),
{ core::lemma_push_write::<KadLookup>(s, writes, write); }

pub proof fn lemma_single_write(s: State, write: Write)
    ensures apply_writes(s, seq![write]) == apply_write(s, write),
{ core::lemma_single_write::<KadLookup>(s, write); }

pub proof fn close(initial: State, log: Seq<Segment>, writes: Seq<Write>, action: Action)
    requires
        log_wf(initial, log),
        step(replay(initial, log), apply_writes(replay(initial, log), writes), action),
    ensures
        log_wf(initial, log.push(Segment { writes, action })),
        replay(initial, log.push(Segment { writes, action })) == apply_writes(replay(initial, log), writes),
{ core::close::<KadLookup>(initial, log, writes, action); }

/// A model behavior contains every closed segment, not merely the final state.
pub open spec fn behavior(initial: State, log: Seq<Segment>) -> Seq<State> { core::behavior::<KadLookup>(initial, log) }
pub open spec fn is_behavior(initial: State, log: Seq<Segment>) -> bool { core::is_behavior::<KadLookup>(initial, log) }

pub proof fn lemma_replay_wf(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log),
    ensures wf(replay(initial, log)),
{ core::lemma_replay_wf::<KadLookup>(initial, log); }

pub proof fn lemma_prefix_wf(initial: State, log: Seq<Segment>, end: int)
    requires log_wf(initial, log), 0 <= end <= log.len(),
    ensures log_wf(initial, log.take(end)),
{ core::lemma_prefix_wf::<KadLookup>(initial, log, end); }

pub proof fn theorem_log_refines(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log),
    ensures is_behavior(initial, log), wf(replay(initial, log)),
{ core::theorem_log_refines::<KadLookup>(initial, log); }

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
    core::lemma_segment_at::<KadLookup>(initial, log, at);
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

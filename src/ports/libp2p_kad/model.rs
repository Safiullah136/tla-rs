//! Atomic lookup-scan model. Indices are stable increasing-distance ranks in a
//! snapshot of the upstream BTreeMap; this module does not model peer discovery.
use vstd::prelude::*;

verus! {

#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub enum PeerState {
    NotContacted,
    Waiting(u64),
    Unresponsive,
    Succeeded,
    Failed,
}

pub struct State {
    pub peers: Seq<PeerState>,
    pub num_waiting: nat,
    pub finished: bool,
}

pub enum Action {
    Timeout { index: int, now: u64 },
    Contact { index: int, now: u64, timeout: u64, capacity: nat },
    Complete { k: nat },
    Cancel,
}

pub open spec fn waiting(p: PeerState) -> bool {
    matches!(p, PeerState::Waiting(_))
}

pub open spec fn resolved(p: PeerState) -> bool {
    matches!(p, PeerState::Succeeded | PeerState::Failed | PeerState::Unresponsive)
}

pub open spec fn count_waiting(peers: Seq<PeerState>) -> nat
    decreases peers.len(),
{
    if peers.len() == 0 { 0 }
    else { count_waiting(peers.drop_last()) + if waiting(peers.last()) { 1nat } else { 0nat } }
}

pub open spec fn count_success(peers: Seq<PeerState>) -> nat
    decreases peers.len(),
{
    if peers.len() == 0 { 0 }
    else { count_success(peers.drop_last()) + if peers.last() == PeerState::Succeeded { 1nat } else { 0nat } }
}

pub open spec fn wf(s: State) -> bool {
    s.num_waiting == count_waiting(s.peers)
}

/// Normal completion is not cancellation. There is no unresolved candidate
/// before a prefix containing k successes, or every known candidate is resolved.
pub open spec fn completion_ready(peers: Seq<PeerState>, k: nat) -> bool {
    (forall|j: int| 0 <= j < peers.len() ==> resolved(#[trigger] peers[j]))
    || exists|end: int| 0 <= end <= peers.len()
        && count_success(peers.take(end)) >= k
        && (forall|j: int| 0 <= j < end ==> resolved(#[trigger] peers[j]))
}

pub open spec fn step(pre: State, post: State, action: Action) -> bool {
    match action {
        Action::Timeout { index, now } => {
            &&& !pre.finished
            &&& 0 <= index < pre.peers.len()
            &&& match pre.peers[index] { PeerState::Waiting(deadline) => now >= deadline, _ => false }
            &&& post.peers == pre.peers.update(index, PeerState::Unresponsive)
            &&& pre.num_waiting > 0
            &&& post.num_waiting + 1 == pre.num_waiting
            &&& post.finished == pre.finished
        },
        Action::Contact { index, now, timeout, capacity } => {
            &&& !pre.finished
            &&& 0 <= index < pre.peers.len()
            &&& pre.peers[index] == PeerState::NotContacted
            &&& pre.num_waiting < capacity
            &&& now as int + timeout as int <= u64::MAX
            &&& post.peers == pre.peers.update(index, PeerState::Waiting((now + timeout) as u64))
            &&& post.num_waiting == pre.num_waiting + 1
            &&& post.finished == pre.finished
        },
        Action::Complete { k } => {
            &&& !pre.finished
            &&& k > 0
            &&& completion_ready(pre.peers, k)
            &&& post.peers == pre.peers
            &&& post.num_waiting == pre.num_waiting
            &&& post.finished
        },
        Action::Cancel => {
            &&& post.peers == pre.peers
            &&& post.num_waiting == pre.num_waiting
            &&& post.finished
        },
    }
}

pub proof fn lemma_count_bounds(peers: Seq<PeerState>)
    ensures count_waiting(peers) <= peers.len(), count_success(peers) <= peers.len(),
    decreases peers.len(),
{
    if peers.len() > 0 { lemma_count_bounds(peers.drop_last()); }
}

pub proof fn lemma_count_update(peers: Seq<PeerState>, index: int, value: PeerState)
    requires 0 <= index < peers.len(),
    ensures
        count_waiting(peers.update(index, value)) as int
            == count_waiting(peers) as int
                - (if waiting(peers[index]) { 1int } else { 0int })
                + (if waiting(value) { 1int } else { 0int }),
    decreases peers.len(),
{
    let changed = peers.update(index, value);
    if index == peers.len() - 1 {
        assert(changed.drop_last() =~= peers.drop_last());
    } else {
        assert(changed.drop_last() =~= peers.drop_last().update(index, value));
        lemma_count_update(peers.drop_last(), index, value);
    }
}

pub proof fn lemma_waiting_positive(peers: Seq<PeerState>, index: int)
    requires 0 <= index < peers.len(), waiting(peers[index]),
    ensures count_waiting(peers) > 0,
{
    lemma_count_update(peers, index, PeerState::Failed);
}

pub proof fn lemma_prefix_extend(peers: Seq<PeerState>, end: int)
    requires 0 <= end < peers.len(),
    ensures
        count_success(peers.take(end + 1)) == count_success(peers.take(end))
            + if peers[end] == PeerState::Succeeded { 1nat } else { 0nat },
{
    assert(peers.take(end + 1).drop_last() =~= peers.take(end));
    assert(peers.take(end + 1).last() == peers[end]);
}

pub proof fn lemma_step_preserves_wf(pre: State, post: State, action: Action)
    requires wf(pre), step(pre, post, action),
    ensures wf(post),
{
    match action {
        Action::Timeout { index, .. } => lemma_count_update(pre.peers, index, PeerState::Unresponsive),
        Action::Contact { index, now, timeout, .. } =>
            lemma_count_update(pre.peers, index, PeerState::Waiting((now + timeout) as u64)),
        _ => {},
    }
}

/// Every normal-completion action excludes unfinished nearer candidates.
pub proof fn theorem_completion(pre: State, post: State, k: nat)
    requires step(pre, post, Action::Complete { k }),
    ensures completion_ready(post.peers, k),
{}

/// A contacted rank cannot be contacted again by any scan transition. Callbacks
/// and insertion are deliberately not covered by this scan-only theorem.
pub proof fn lemma_no_recontact(pre: State, post: State, action: Action, index: int)
    requires
        step(pre, post, action),
        0 <= index < pre.peers.len(),
        pre.peers[index] != PeerState::NotContacted,
    ensures post.peers[index] != PeerState::NotContacted,
{}

} // verus!

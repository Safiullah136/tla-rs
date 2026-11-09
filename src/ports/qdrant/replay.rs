//! [QD4-2] P1, replay safety, at the code (roadmap.md QD4, spec.md §3). Qdrant's own property test
//! `replay_after_crash_converges` (`consensus_state_machine/tests/replay.rs`), verified for every input of the first
//! slice: plan an operation, execute its actions up to a crash, plan it again on the state the crash left, and execute
//! the replay. The replay reaches the state the uncrashed plan reaches, or it is rejected and the crash had reached
//! that state already. States are compared through the view (`couple.rs`). Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::actions as qa;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::csm::NodeContext;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;

verus! {

// ---------------------------------------------------------------------------------------------
// The actions that change the model's state
// ---------------------------------------------------------------------------------------------

/// The actions that change the model's state, in order (the `Local` ones dropped).
pub open spec fn strip(acts: Seq<qa::Act>) -> Seq<qa::Act>
    decreases acts.len(),
{
    if acts.len() == 0 {
        Seq::empty()
    } else if acts.last() is Local {
        strip(acts.drop_last())
    } else {
        strip(acts.drop_last()).push(acts.last())
    }
}

/// Dropping the `Local` actions changes nothing the model sees.
pub proof fn lemma_strip_apply(s: m::CState, acts: Seq<qa::Act>)
    ensures qa::apply_all(s, acts) == qa::apply_all(s, strip(acts)),
    decreases acts.len(),
{
    if acts.len() > 0 {
        lemma_strip_apply(s, acts.drop_last());
        if !(acts.last() is Local) {
            lemma_apply_all_push(s, strip(acts.drop_last()), acts.last());
        }
    }
}

/// One more action.
pub proof fn lemma_strip_push(acts: Seq<qa::Act>, a: qa::Act)
    ensures strip(acts.push(a)) == if a is Local { strip(acts) } else { strip(acts).push(a) },
{
    assert(acts.push(a).drop_last() =~= acts);
}

/// The state-changing actions of a prefix are a prefix of the state-changing actions.
pub proof fn lemma_strip_prefix(acts: Seq<qa::Act>, k: int)
    requires 0 <= k <= acts.len(),
    ensures
        strip(acts.take(k)).len() <= strip(acts).len(),
        strip(acts.take(k)) == strip(acts).take(strip(acts.take(k)).len() as int),
    decreases acts.len(),
{
    if k == acts.len() {
        assert(acts.take(k) =~= acts);
        assert(strip(acts).take(strip(acts).len() as int) =~= strip(acts));
    } else {
        assert(acts.take(k) =~= acts.drop_last().take(k));
        lemma_strip_prefix(acts.drop_last(), k);
        let a = strip(acts.drop_last());
        let p = strip(acts.take(k));
        if !(acts.last() is Local) {
            assert(a.push(acts.last()).take(p.len() as int) =~= a.take(p.len() as int));
        }
    }
}

/// The view of a prefix is the prefix of the view.
pub proof fn lemma_acts_view_take(acts: Seq<Action>, k: int)
    requires 0 <= k <= acts.len(),
    ensures acts_view(acts.take(k)) == acts_view(acts).take(k),
{
    assert(acts_view(acts.take(k)) =~= acts_view(acts).take(k));
}

/// A pushed action, seen through `strip`.
pub proof fn lemma_pushed_strip(before: Seq<Action>, after: Seq<Action>, a: Action)
    requires after == before.push(a), act_view(a) is Some,
    ensures
        strip(acts_view(after))
            == if act_view(a).unwrap() is Local { strip(acts_view(before)) } else { strip(acts_view(before)).push(act_view(a).unwrap()) },
{
    assert(acts_view(after) =~= acts_view(before).push(act_view(a).unwrap()));
    lemma_strip_push(acts_view(before), act_view(a).unwrap());
}

/// No action of the sequence touches the aliases or the peers.
pub open spec fn keeps_aliases_and_peers(acts: Seq<Action>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> !(#[trigger] acts[i] is UpdateAliases || acts[i] is AddPeer
        || acts[i] is RemovePeer || acts[i] is SetPeerMetadata)
}

/// One more action that touches neither the aliases nor the peers.
pub proof fn lemma_keeps_push(before: Seq<Action>, after: Seq<Action>, a: Action)
    requires
        after == before.push(a), keeps_aliases_and_peers(before),
        !(a is UpdateAliases || a is AddPeer || a is RemovePeer || a is SetPeerMetadata),
    ensures keeps_aliases_and_peers(after),
{
    assert forall|i: int| 0 <= i < after.len() implies !(#[trigger] after[i] is UpdateAliases || after[i] is AddPeer
        || after[i] is RemovePeer || after[i] is SetPeerMetadata) by {
        if i < before.len() { assert(after[i] == before[i]); }
    }
}

// ---------------------------------------------------------------------------------------------
// A transfer start, on the view
// ---------------------------------------------------------------------------------------------

/// A replica state Qdrant counts as part of a transfer (`ReplicaState::is_partial_or_recovery`).
pub open spec fn partial_like(r: m::RState) -> bool {
    !(r is Active || r is Dead || r is Initializing || r is Listener)
}

/// The destination is not in a transfer state: absent, or `Active`, `Dead`, `Initializing` or `Listener`.
pub open spec fn dest_free(coll: m::Coll, t: m::Transfer) -> bool {
    !(coll.shards[t.shard].contains_key(t.to) && partial_like(coll.shards[t.shard][t.to]))
}

/// When Qdrant accepts the start of an ordinary transfer (`resolve_collection`, `validate_transfer`), on the view.
pub open spec fn start_accepts(s: m::CState, c: m::CId, t: m::Transfer) -> bool {
    let coll = s.collections[c];
    &&& s.collections.contains_key(c)
    &&& coll.shards.contains_key(t.shard)
    &&& s.peers.contains(t.from) && s.peers.contains(t.to)
    &&& coll.shards[t.shard].contains_key(t.from) && coll.shards[t.shard][t.from].active()
    &&& m::has_key(coll, t.key()) ==> dest_free(coll, t)
    &&& forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.key() != t.key() && u.shard == t.shard
        ==> !(u.from == t.from || u.to == t.from || u.from == t.to || u.to == t.to)
}

/// A start's state-changing actions: the transfer registered, then its destination in the running state.
pub open spec fn start_acts(c: m::CId, t: m::Transfer) -> Seq<qa::Act> {
    seq![
        qa::Act::RegisterTransfer { c, t },
        qa::Act::SetReplicaState { c, shard: t.shard, peer: t.to, st: t.running_state() },
    ]
}

/// Premise L9 (findings.md): the destination is not in a transfer state when the start is planned.
pub open spec fn l9_free(s: m::CState, c: m::CId, t: m::Transfer) -> bool {
    dest_free(s.collections[c], t)
}

/// P1 for a start, on the view: after the first `j` state-changing actions, the replay is accepted and reaches the
/// goal, or it is rejected and the goal was reached.
pub proof fn lemma_start_replay(s: m::CState, c: m::CId, t: m::Transfer, j: int)
    requires start_accepts(s, c, t), l9_free(s, c, t), 0 <= j <= 2,
    ensures ({
        let mid = qa::apply_all(s, start_acts(c, t).take(j));
        let goal = qa::apply_all(s, start_acts(c, t));
        if start_accepts(mid, c, t) { qa::apply_all(mid, start_acts(c, t)) == goal } else { mid == goal }
    }),
{
    let acts = start_acts(c, t);
    let r = acts[0];
    let st = acts[1];
    let coll = s.collections[c];
    let s1 = qa::apply(s, r);
    let coll1 = m::Coll { transfers: coll.transfers.insert(t), ..coll };
    assert(s1 == qa::on_coll(s, c, coll1));
    let s2 = qa::apply(s1, st);
    lemma_acts_two(s, acts);
    lemma_acts_two(s1, acts);
    if j == 0 {
        assert(acts.take(0) =~= Seq::<qa::Act>::empty());
    } else if j == 1 {
        assert(acts.take(1) =~= Seq::<qa::Act>::empty().push(r));
        lemma_apply_all_push(s, Seq::<qa::Act>::empty(), r);
        // the replay is accepted: the name is registered, and the destination is still free
        assert(s1.collections[c] == coll1);
        assert forall|u: m::Transfer| #[trigger] coll1.transfers.contains(u) && u.key() != t.key() && u.shard == t.shard
            implies !(u.from == t.from || u.to == t.from || u.from == t.to || u.to == t.to) by {
            assert(coll.transfers.contains(u));
        }
        assert(start_accepts(s1, c, t));
        // registering it again changes nothing
        assert(coll1.transfers.insert(t) =~= coll1.transfers);
        lemma_on_coll_same(s1, c);
        assert(qa::apply(s1, r) == s1);
    } else {
        assert(acts.take(2) =~= acts);
        // at the goal the destination is in its running state, so the replay is rejected
        let coll2 = s2.collections[c];
        assert(coll2.transfers.contains(t));
        assert(coll2.shards[t.shard][t.to] == t.running_state());
        assert(!start_accepts(s2, c, t));
    }
}

/// A two-action sequence, applied.
pub proof fn lemma_acts_two(s: m::CState, acts: Seq<qa::Act>)
    requires acts.len() == 2,
    ensures qa::apply_all(s, acts) == qa::apply(qa::apply(s, acts[0]), acts[1]),
{
    assert(acts.drop_last() =~= Seq::<qa::Act>::empty().push(acts[0]));
    lemma_apply_all_push(s, Seq::<qa::Act>::empty(), acts[0]);
}

/// The transfer a `Start` carries.
pub open spec fn start_of(op: ShardTransferOperations) -> Option<ShardTransfer> {
    match op {
        ShardTransferOperations::Start(t) => Some(t),
        _ => None,
    }
}

/// `ReplicaState::is_partial_or_recovery`.
pub open spec fn partial_or_recovery(r: ReplicaState) -> bool {
    !(r is Active || r is Dead || r is Initializing || r is Listener)
}

/// When `validate_transfer` accepts an ordinary transfer, on the collection's state.
pub open spec fn validate_ok(t: ShardTransfer, peers: Map<PeerId, Uri>, st: State) -> bool {
    &&& st.shards@.contains_key(t.shard_id)
    &&& peers.contains_key(t.from) && peers.contains_key(t.to)
    &&& st.shards@[t.shard_id].replicas@.contains_key(t.from)
    &&& (st.shards@[t.shard_id].replicas@[t.from] is Active || st.shards@[t.shard_id].replicas@[t.from] is ReshardingScaleDown)
    &&& ((exists|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == spec_key(t))
            && st.shards@[t.shard_id].replicas@.contains_key(t.to)
        ==> !partial_or_recovery(st.shards@[t.shard_id].replicas@[t.to]))
    &&& forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e) ==> !crate::ports::qdrant::support_specs::conflicts(e, t)
}

/// `validate_transfer`'s acceptance is `start_accepts` on the view.
pub proof fn lemma_validate_view(st: State, peers: Map<PeerId, Uri>, t: ShardTransfer, s: m::CState, c: m::CId)
    requires
        coll_gate(st), ordinary(t),
        s.collections.contains_key(c), s.collections[c] == coll_view(st), s.peers == peers.dom(),
    ensures validate_ok(t, peers, st) <==> start_accepts(s, c, transfer_view(t)),
{
    let coll = coll_view(st);
    let tv = transfer_view(t);
    let registered = exists|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == spec_key(t);
    if registered {
        let e = choose|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == spec_key(t);
        lemma_transfer_in_view(st, e);
        assert(coll.transfers.contains(transfer_view(e)) && transfer_view(e).key() == tv.key());
    }
    if m::has_key(coll, tv.key()) {
        let x = choose|x: m::Transfer| #[trigger] coll.transfers.contains(x) && x.key() == tv.key();
        let e = choose|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && transfer_view(e) == x;
        assert(ordinary(e));
        assert(spec_key(e) == spec_key(t));
    }
    assert(registered == m::has_key(coll, tv.key()));
    let conflict_free = forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e)
        ==> !crate::ports::qdrant::support_specs::conflicts(e, t);
    let view_free = forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.key() != tv.key() && u.shard == tv.shard
        ==> !(u.from == tv.from || u.to == tv.from || u.from == tv.to || u.to == tv.to);
    if conflict_free {
        assert forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.key() != tv.key() && u.shard == tv.shard
            implies !(u.from == tv.from || u.to == tv.from || u.from == tv.to || u.to == tv.to) by {
            let e = choose|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && transfer_view(e) == u;
            assert(!crate::ports::qdrant::support_specs::conflicts(e, t));
        }
    }
    if view_free {
        assert forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e)
            implies !crate::ports::qdrant::support_specs::conflicts(e, t) by {
            lemma_transfer_in_view(st, e);
            assert(ordinary(e));
            if spec_key(e) != spec_key(t) && e.shard_id == t.shard_id {
                assert(transfer_view(e).key() != tv.key());
            }
        }
    }
    assert(conflict_free == view_free);
}

// ---------------------------------------------------------------------------------------------
// The test, verified: a transfer start
// ---------------------------------------------------------------------------------------------

/// Apply the first `n` actions (`ClusterState::apply_action`, as storage executes them).
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn apply_prefix(state: &mut ClusterState, actions: &Vec<Action>, n: usize)
    requires n <= actions.len(),
    ensures
        gate(*old(state)) && in_slice(actions@) ==> gate(*final(state))
            && view(*final(state)) == qa::apply_all(view(*old(state)), acts_view(actions@.take(n as int))),
        keeps_aliases_and_peers(actions@) ==> final(state).aliases == old(state).aliases
            && final(state).peer_address_by_id == old(state).peer_address_by_id
            && final(state).peer_metadata_by_id == old(state).peer_metadata_by_id,
{
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= actions.len(),
            gate(*old(state)) && in_slice(actions@) ==> gate(*state)
                && view(*state) == qa::apply_all(view(*old(state)), acts_view(actions@.take(i as int))),
            keeps_aliases_and_peers(actions@) ==> state.aliases == old(state).aliases
                && state.peer_address_by_id == old(state).peer_address_by_id
                && state.peer_metadata_by_id == old(state).peer_metadata_by_id,
        decreases n - i,
    {
        proof {
            if gate(*old(state)) && in_slice(actions@) {
                assert(act_view(actions@[i as int]) is Some);
                lemma_acts_take(view(*old(state)), actions@, i as int);
            }
        }
        state.apply_action(&actions[i]);
        i += 1;
    }
}

/// `replay_after_crash_converges` for a transfer start: every crash point, every input of the first slice, under
/// premise L9. The states are compared through the view.
pub fn replay_start(state: &ClusterState, context: &NodeContext, name: &str, transfer: &ShardTransfer, crash_after: usize)
    requires
        gate(*state), ordinary(*transfer), context.is_distributed,
        l9_free(view(*state), resolve(*state, name@)@, transfer_view(*transfer)),
{
    let ghost c = resolve(*state, name@)@;
    let ghost tv = transfer_view(*transfer);
    let operation = ShardTransferOperations::Start(transfer.clone());
    let Ok(actions) = state.plan_transfer(context, name, &operation) else {
        return;
    };
    let mut goal = state.clone();
    apply_prefix(&mut goal, &actions, actions.len());
    if crash_after > actions.len() {
        return;
    }
    let mut crashed = state.clone();
    apply_prefix(&mut crashed, &actions, crash_after);
    let ghost at_crash = view(crashed);
    proof {
        let a = acts_view(actions@);
        assert(actions@.take(actions@.len() as int) =~= actions@);
        lemma_acts_view_take(actions@, crash_after as int);
        lemma_strip_prefix(a, crash_after as int);
        lemma_strip_apply(view(*state), a.take(crash_after as int));
        lemma_strip_apply(view(*state), a);
        let j = strip(a.take(crash_after as int)).len() as int;
        lemma_start_replay(view(*state), c, tv, j);
        assert(resolve(crashed, name@) == resolve(*state, name@));
    }
    match crashed.plan_transfer(context, name, &operation) {
        Ok(again) => {
            apply_prefix(&mut crashed, &again, again.len());
            proof {
                assert(again@.take(again@.len() as int) =~= again@);
                lemma_strip_apply(at_crash, acts_view(again@));
            }
            assert(view(crashed) == view(goal));
        },
        Err(_) => {
            assert(at_crash == view(goal));
        },
    }
}

} // verus!

//! Conditional global correctness composed with the actual lookup write log.
//! The k-navigability cut condition is a topology/referral assumption, not a
//! consequence of bucket capacity, graph connectivity, or random-looking hashes.
//! A stable world excludes the querying node, uses target-relative distances,
//! and has truthful complete referrals plus responses before local timeouts.
use vstd::prelude::*;
use super::model::*;
use super::ghost_log::*;
use super::closest::ordered_impl::lemma_results_saturated;

verus! {
pub open spec fn subset(a: Seq<Distance>, b: Seq<Distance>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> b.contains(#[trigger] a[i])
}
pub open spec fn healthy(s: State) -> bool {
    forall|i: int| 0 <= i < s.peers.len() ==>
        #[trigger] s.peers[i] != PeerState::Failed && s.peers[i] != PeerState::Unresponsive
}
pub open spec fn closed_responses(s: State, referrals: Map<Distance, Seq<Distance>>) -> bool {
    forall|i: int| 0 <= i < s.keys.len() && s.peers[i] == PeerState::Succeeded ==>
        referrals.dom().contains(#[trigger] s.keys[i]) && subset(referrals[s.keys[i]], s.keys)
}
pub open spec fn complete_response(action: Action, referrals: Map<Distance, Seq<Distance>>) -> bool {
    match action {
        Action::Success { peer, closer } => referrals.dom().contains(peer) && closer == referrals[peer],
        _ => true,
    }
}
pub open spec fn prefix_length(world: Seq<Distance>, k: nat) -> int {
    if world.len() < k { world.len() as int } else { k as int }
}

/// Every seed-containing proper explored set that misses a globally nearest
/// peer has an outgoing referral from its locally nearest k peers. This rules
/// out a referral cut precisely where this implementation is allowed to stop.
pub open spec fn navigable_cut(world: Seq<Distance>, seeds: Seq<Distance>,
    referrals: Map<Distance, Seq<Distance>>, k: nat, known: Seq<Distance>) -> bool
{
    (ordered(known) && known.len() > 0 && subset(known, world) && subset(seeds, known)
        && !subset(world.take(prefix_length(world, k)), known)) ==>
    exists|i: int| #![auto] 0 <= i < known.len() && i < k && referrals.dom().contains(known[i])
        && !subset(referrals[known[i]], known)
}
pub open spec fn k_navigable(world: Seq<Distance>, seeds: Seq<Distance>,
    referrals: Map<Distance, Seq<Distance>>, k: nat) -> bool
{
    forall|known: Seq<Distance>| #[trigger] navigable_cut(world, seeds, referrals, k, known)
}

pub proof fn lemma_completed_prefix(s: State)
    requires wf(s), healthy(s), completion_ready(s.peers, s.k),
    ensures forall|i: int| 0 <= i < s.keys.len() && i < s.k ==> #[trigger] s.peers[i] == PeerState::Succeeded,
{
    if !(forall|i: int| 0 <= i < s.peers.len() ==> resolved(#[trigger] s.peers[i])) {
        let end = choose|end: int| #![auto] 0 <= end <= s.peers.len()
            && count_success(s.peers.take(end)) >= s.k
            && (forall|i: int| 0 <= i < end ==> resolved(#[trigger] s.peers[i]));
        lemma_count_bounds(s.peers.take(end));
        assert(end >= s.k);
    }
    assert forall|i: int| 0 <= i < s.keys.len() && i < s.k implies
        #[trigger] s.peers[i] == PeerState::Succeeded by {
        assert(resolved(s.peers[i]));
    };
}

proof fn lemma_distinct(keys: Seq<Distance>, a: int, b: int)
    requires ordered(keys), 0 <= a < b < keys.len(),
    ensures keys[a] != keys[b],
{
    lemma_distance_order(keys[a], keys[b], keys[a]);
}

/// Ordered-set inclusion of the world prefix forces exact position agreement.
pub proof fn lemma_prefix_agreement(world: Seq<Distance>, known: Seq<Distance>, n: int)
    requires ordered(world), ordered(known), 0 <= n <= world.len(), subset(known, world),
        subset(world.take(n), known),
    ensures known.len() >= n, known.take(n) == world.take(n),
    decreases n,
{
    if n == 0 {
        assert(known.take(0) =~= world.take(0));
    } else {
        assert(subset(world.take(n - 1), known));
        lemma_prefix_agreement(world, known, n - 1);
        let i = n - 1;
        assert forall|j: int| 0 <= j < i implies known[j] == world[j] by {
            assert(known.take(i)[j] == known[j]);
            assert(world.take(i)[j] == world[j]);
        };
        assert(world.take(n)[i] == world[i]);
        assert(known.contains(world.take(n)[i]));
        assert(known.contains(world[i]));
        let at = choose|at: int| 0 <= at < known.len() && known[at] == world[i];
        if at < i {
            assert(known[at] == world[at]);
            lemma_distinct(world, at, i);
            assert(false);
        }
        assert(i < known.len());
        assert(world.contains(known[i]));
        let there = choose|there: int| 0 <= there < world.len() && world[there] == known[i];
        if there < i {
            assert(world[there] == known[there]);
            lemma_distinct(known, there, i);
            assert(false);
        }
        if known[i] != world[i] {
            assert(at > i && there > i);
            assert(distance_lt(known[i], world[i]));
            assert(distance_lt(world[i], known[i]));
            lemma_distance_order(known[i], world[i], known[i]);
            assert(false);
        }
        assert(known.take(n) =~= world.take(n));
    }
}

proof fn lemma_all_succeeded(keys: Seq<Distance>, peers: Seq<PeerState>)
    requires keys.len() == peers.len(),
        forall|i: int| 0 <= i < peers.len() ==> #[trigger] peers[i] == PeerState::Succeeded,
    ensures successful(keys, peers) == keys,
    decreases peers.len(),
{
    if peers.len() > 0 {
        lemma_all_succeeded(keys.drop_last(), peers.drop_last());
        assert(keys.drop_last().push(keys.last()) =~= keys);
    } else { assert(successful(keys, peers) =~= keys); }
}

/// Exact globally nearest min(k,world.len()) results, not merely known-peer
/// safety. Failed/timed-out/cancelled searches deliberately do not satisfy this
/// theorem's completion/timeliness hypotheses.
pub proof fn theorem_global_closest(s: State, world: Seq<Distance>, seeds: Seq<Distance>,
    referrals: Map<Distance, Seq<Distance>>)
    requires wf(s), healthy(s), completion_ready(s.peers, s.k), ordered(world),
        s.keys.len() > 0, subset(s.keys, world), subset(seeds, s.keys),
        closed_responses(s, referrals), k_navigable(world, seeds, referrals, s.k),
    ensures result_keys(s.keys, s.peers, s.k) == world.take(prefix_length(world, s.k)),
{
    lemma_completed_prefix(s);
    assert(navigable_cut(world, seeds, referrals, s.k, s.keys));
    if !subset(world.take(prefix_length(world, s.k)), s.keys) {
        let i = choose|i: int| #![auto] 0 <= i < s.keys.len() && i < s.k && referrals.dom().contains(s.keys[i])
            && !subset(referrals[s.keys[i]], s.keys);
        assert(s.peers[i] == PeerState::Succeeded);
        assert(subset(referrals[s.keys[i]], s.keys));
        assert(false);
    }
    let n = prefix_length(world, s.k);
    lemma_prefix_agreement(world, s.keys, n);
    assert forall|i: int| 0 <= i < s.peers.take(n).len() implies
        #[trigger] s.peers.take(n)[i] == PeerState::Succeeded by {};
    lemma_all_succeeded(s.keys.take(n), s.peers.take(n));
    assert(result_keys(s.keys.take(n), s.peers.take(n), s.k) == s.keys.take(n));
    if n == s.k {
        lemma_results_saturated(s.keys, s.peers, n, s.k);
    } else {
        if s.keys.len() > n {
            assert(world.contains(s.keys[n]));
            let at = choose|at: int| 0 <= at < world.len() && world[at] == s.keys[n];
            assert(s.keys[at] == world[at]);
            lemma_distinct(s.keys, at, n);
            assert(false);
        }
        assert(s.keys.take(n) =~= s.keys);
        assert(s.peers.take(n) =~= s.peers);
    }
}

/// Discovery introduces only NotContacted states. Every other status and its
/// stable identity originate in the pre-discovery state, despite rank movement.
pub proof fn lemma_discovery_origin(s: State, closer: Seq<Distance>, j: int)
    requires wf(s), 0 <= j < discovered(s, closer).keys.len(),
        discovered(s, closer).peers[j] != PeerState::NotContacted,
    ensures exists|i: int| 0 <= i < s.keys.len()
        && s.keys[i] == discovered(s, closer).keys[j]
        && s.peers[i] == discovered(s, closer).peers[j],
    decreases closer.len(),
{
    if closer.len() == 0 {
        assert(0 <= j < s.keys.len() && s.keys[j] == discovered(s, closer).keys[j]
            && s.peers[j] == discovered(s, closer).peers[j]);
    } else {
        let p = discovered(s, closer.drop_last());
        let key = closer.last();
        lemma_discovered(s, closer.drop_last());
        lemma_slot_exists(p.keys, key);
        let t = if p.keys.contains(key) || j < slot(p.keys, key) { j } else { j - 1 };
        if !p.keys.contains(key) { assert(j != slot(p.keys, key)); }
        assert(0 <= t < p.keys.len());
        assert(p.keys[t] == discovered(s, closer).keys[j]);
        assert(p.peers[t] == discovered(s, closer).peers[j]);
        lemma_discovery_origin(s, closer.drop_last(), t);
    }
}

proof fn lemma_closed_step(pre: State, post: State, action: Action,
    referrals: Map<Distance, Seq<Distance>>)
    requires wf(pre), step(pre, post, action), closed_responses(pre, referrals),
        complete_response(action, referrals),
    ensures closed_responses(post, referrals),
{
    match action {
        Action::Success { peer, closer } => {
            let base = marked(pre, peer, PeerState::Succeeded);
            lemma_marked(pre, peer, PeerState::Succeeded);
            lemma_discovered(base, closer);
            assert forall|j: int| 0 <= j < post.keys.len() && post.peers[j] == PeerState::Succeeded implies
                referrals.dom().contains(#[trigger] post.keys[j]) && subset(referrals[post.keys[j]], post.keys) by {
                lemma_discovery_origin(base, closer, j);
                let i = choose|i: int| 0 <= i < base.keys.len() && base.keys[i] == post.keys[j]
                    && base.peers[i] == post.peers[j];
                if post.keys[j] == peer {
                    assert forall|t: int| 0 <= t < closer.len() implies post.keys.contains(#[trigger] closer[t]) by {
                        assert(closer.contains(closer[t]));
                    };
                } else {
                    assert(i != callback_index(pre, peer));
                    assert(pre.peers[i] == PeerState::Succeeded);
                    assert(subset(referrals[pre.keys[i]], pre.keys));
                    assert forall|t: int| 0 <= t < referrals[post.keys[j]].len() implies
                        post.keys.contains(#[trigger] referrals[post.keys[j]][t]) by {
                        assert(pre.keys.contains(referrals[post.keys[j]][t]));
                    };
                }
            };
        },
        _ => {
            assert forall|j: int| 0 <= j < post.keys.len() && post.peers[j] == PeerState::Succeeded implies
                referrals.dom().contains(#[trigger] post.keys[j]) && subset(referrals[post.keys[j]], post.keys) by {
                assert(post.keys == pre.keys);
                assert(pre.peers[j] == PeerState::Succeeded);
            };
        },
    }
}

/// The closure used by the global theorem is derived from the concrete log,
/// not an assumption that the final answer already contains all referrals.
pub proof fn theorem_log_referral_closure(initial: State, log: Seq<Segment>,
    referrals: Map<Distance, Seq<Distance>>)
    requires log_wf(initial, log), closed_responses(initial, referrals),
        forall|i: int| 0 <= i < log.len() ==> complete_response(#[trigger] log[i].action, referrals),
    ensures closed_responses(replay(initial, log), referrals),
    decreases log.len(),
{
    if log.len() > 0 {
        theorem_log_referral_closure(initial, log.drop_last(), referrals);
        lemma_replay_wf(initial, log.drop_last());
        lemma_closed_step(replay(initial, log.drop_last()), replay(initial, log), log.last().action, referrals);
    }
}

pub open spec fn live_referrals(world: Seq<Distance>, referrals: Map<Distance, Seq<Distance>>) -> bool {
    forall|i: int| 0 <= i < world.len() ==> referrals.dom().contains(#[trigger] world[i])
        && subset(referrals[world[i]], world)
}
pub open spec fn timely_action(action: Action) -> bool {
    !matches!(action, Action::Timeout { .. } | Action::Failure { .. } | Action::Cancel)
}

proof fn lemma_subset_transitive(a: Seq<Distance>, b: Seq<Distance>, c: Seq<Distance>)
    requires subset(a, b), subset(b, c),
    ensures subset(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies c.contains(#[trigger] a[i]) by {
        let j = choose|j: int| 0 <= j < b.len() && b[j] == a[i];
        assert(c.contains(b[j]));
    };
}

proof fn lemma_environment_step(pre: State, post: State, action: Action,
    world: Seq<Distance>, referrals: Map<Distance, Seq<Distance>>)
    requires wf(pre), step(pre, post, action), healthy(pre), subset(pre.keys, world),
        timely_action(action), complete_response(action, referrals), live_referrals(world, referrals),
    ensures healthy(post), subset(post.keys, world), subset(pre.keys, post.keys),
{
    match action {
        Action::Success { peer, closer } => {
            let base = marked(pre, peer, PeerState::Succeeded);
            lemma_marked(pre, peer, PeerState::Succeeded);
            lemma_discovered(base, closer);
            assert(healthy(base));
            assert(pre.keys.contains(peer));
            let i = callback_index(pre, peer);
            assert(world.contains(pre.keys[i]));
            let w = choose|w: int| 0 <= w < world.len() && world[w] == peer;
            assert(subset(closer, world));
            assert forall|j: int| 0 <= j < post.peers.len() implies
                #[trigger] post.peers[j] != PeerState::Failed && post.peers[j] != PeerState::Unresponsive by {
                if post.peers[j] != PeerState::NotContacted {
                    lemma_discovery_origin(base, closer, j);
                    let at = choose|at: int| 0 <= at < base.keys.len()
                        && base.keys[at] == post.keys[j] && base.peers[at] == post.peers[j];
                    assert(base.peers[at] != PeerState::Failed && base.peers[at] != PeerState::Unresponsive);
                }
            };
            assert forall|j: int| 0 <= j < post.keys.len() implies world.contains(#[trigger] post.keys[j]) by {
                assert(post.keys.contains(post.keys[j]));
                if pre.keys.contains(post.keys[j]) {
                    let at = choose|at: int| 0 <= at < pre.keys.len() && pre.keys[at] == post.keys[j];
                    assert(world.contains(pre.keys[at]));
                } else {
                    assert(closer.contains(post.keys[j]));
                    let at = choose|at: int| 0 <= at < closer.len() && closer[at] == post.keys[j];
                    assert(world.contains(closer[at]));
                }
            };
            assert forall|j: int| 0 <= j < pre.keys.len() implies post.keys.contains(#[trigger] pre.keys[j]) by {
                assert(pre.keys.contains(pre.keys[j]));
            };
        },
        _ => {
            assert(post.keys == pre.keys);
            assert forall|j: int| 0 <= j < post.peers.len() implies
                #[trigger] post.peers[j] != PeerState::Failed && post.peers[j] != PeerState::Unresponsive by {};
            assert(subset(pre.keys, post.keys));
        },
    }
}

/// A finite stable live universe and timely matching responses preserve healthy
/// states and live knowledge. These are derived facts, not final-answer premises.
pub proof fn theorem_log_environment(initial: State, log: Seq<Segment>,
    world: Seq<Distance>, referrals: Map<Distance, Seq<Distance>>)
    requires log_wf(initial, log), healthy(initial), subset(initial.keys, world),
        live_referrals(world, referrals),
        forall|i: int| 0 <= i < log.len() ==> timely_action(#[trigger] log[i].action)
            && complete_response(log[i].action, referrals),
    ensures healthy(replay(initial, log)), subset(replay(initial, log).keys, world),
        subset(initial.keys, replay(initial, log).keys), replay(initial, log).k == initial.k,
    decreases log.len(),
{
    if log.len() > 0 {
        theorem_log_environment(initial, log.drop_last(), world, referrals);
        let pre = replay(initial, log.drop_last());
        lemma_replay_wf(initial, log.drop_last());
        lemma_environment_step(pre, replay(initial, log), log.last().action, world, referrals);
        lemma_subset_transitive(initial.keys, pre.keys, replay(initial, log).keys);
    } else {
        assert(subset(initial.keys, initial.keys));
    }
}

/// Direct composition entry: normal Complete segment + truthful referral log +
/// stable live-set/timeliness facts + k-navigable topology gives exact results.
pub proof fn theorem_logged_global_closest(initial: State, log: Seq<Segment>,
    world: Seq<Distance>, referrals: Map<Distance, Seq<Distance>>)
    requires log_wf(initial, log), log.len() > 0, log.last().action == Action::Complete,
        closed_responses(initial, referrals), healthy(initial), initial.keys.len() > 0,
        ordered(world), subset(initial.keys, world), live_referrals(world, referrals),
        forall|i: int| 0 <= i < log.len() ==> timely_action(#[trigger] log[i].action)
            && complete_response(log[i].action, referrals),
        k_navigable(world, initial.keys, referrals, initial.k),
    ensures result_keys(replay(initial, log).keys, replay(initial, log).peers, initial.k)
        == world.take(prefix_length(world, initial.k)),
{
    theorem_log_referral_closure(initial, log, referrals);
    theorem_log_environment(initial, log, world, referrals);
    lemma_replay_wf(initial, log);
    lemma_replay_wf(initial, log.drop_last());
    assert(replay(initial, log).keys.contains(initial.keys[0]));
    theorem_global_closest(replay(initial, log), world, initial.keys, referrals);
}
}

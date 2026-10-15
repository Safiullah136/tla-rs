//! Conditional liveness of the actual, erased lookup write log.
//! Library guarantees bound semantic transitions, not elapsed host time. The
//! host premise below bounds runs of no-write polls (Waiting/AtCapacity), RPC
//! delay and ignored callbacks. It excludes cancellation, failed/late replies,
//! resource exhaustion and a scheduler that stops polling. It does not assume
//! completion or an answer. Global exactness additionally needs k_navigability;
//! weak graph connectivity alone is not sufficient.
use vstd::prelude::*;
use super::model::*;
use super::ghost_log::*;
use super::composition_lookup::*;

verus! {
pub open spec fn fresh(initial: State) -> bool {
    !initial.finished && forall|i: int| 0 <= i < initial.peers.len()
        ==> #[trigger] initial.peers[i] == PeerState::NotContacted
}
pub open spec fn contacts(log: Seq<Segment>) -> nat
    decreases log.len(),
{
    if log.len() == 0 { 0 } else {
        contacts(log.drop_last()) + if matches!(log.last().action, Action::Contact { .. }) { 1nat } else { 0nat }
    }
}
pub open spec fn successes(log: Seq<Segment>) -> nat
    decreases log.len(),
{
    if log.len() == 0 { 0 } else {
        successes(log.drop_last()) + if matches!(log.last().action, Action::Success { .. }) { 1nat } else { 0nat }
    }
}
pub open spec fn contacted(s: State) -> int {
    s.keys.len() as int - count_uncontacted(s.peers) as int
}

proof fn lemma_fresh_counts(peers: Seq<PeerState>)
    requires forall|i: int| 0 <= i < peers.len() ==> #[trigger] peers[i] == PeerState::NotContacted,
    ensures count_uncontacted(peers) == peers.len(), count_waiting(peers) == 0,
    decreases peers.len(),
{
    if peers.len() > 0 { lemma_fresh_counts(peers.drop_last()); }
}

/// Inserting newly discovered NotContacted identities does not spend contacts.
proof fn lemma_discovery_contacted(s: State, closer: Seq<Distance>)
    requires wf(s),
    ensures contacted(discovered(s, closer)) == contacted(s),
    decreases closer.len(),
{
    if closer.len() > 0 {
        lemma_discovery_contacted(s, closer.drop_last());
        lemma_discovered(s, closer.drop_last());
        let pre = discovered(s, closer.drop_last());
        lemma_slot_exists(pre.keys, closer.last());
        if !pre.keys.contains(closer.last()) {
            lemma_count_insert(pre.peers, slot(pre.keys, closer.last()));
        }
    }
}

/// Cardinality, proved using order rather than assuming a bound on knowledge.
pub proof fn lemma_live_length(known: Seq<Distance>, world: Seq<Distance>)
    requires ordered(known), ordered(world), subset(known, world),
    ensures known.len() <= world.len(),
    decreases known.len(),
{
    if known.len() > 0 {
        assert(world.contains(known.last()));
        let at = choose|at: int| 0 <= at < world.len() && world[at] == known.last();
        assert forall|i: int| 0 <= i < known.drop_last().len() implies
            world.take(at).contains(#[trigger] known.drop_last()[i]) by {
            assert(world.contains(known[i]));
            let j = choose|j: int| 0 <= j < world.len() && world[j] == known[i];
            assert(distance_lt(known[i], known.last()));
            if j >= at {
                lemma_distance_order(known[i], known.last(), known[i]);
                if j > at { assert(distance_lt(world[at], world[j])); }
                assert(false);
            }
            assert(world.take(at)[j] == known.drop_last()[i]);
        };
        lemma_live_length(known.drop_last(), world.take(at));
    }
}

/// Each accepted success consumes an outstanding contact; discovery preserves
/// that accounting even when ranks move. Complete is unique and is not Cancel.
pub proof fn theorem_log_accounting(initial: State, log: Seq<Segment>)
    requires log_wf(initial, log), fresh(initial), healthy(initial),
        forall|i: int| 0 <= i < log.len() ==> timely_action(#[trigger] log[i].action),
    ensures
        contacts(log) == contacted(replay(initial, log)),
        successes(log) + replay(initial, log).num_waiting == contacts(log),
        log.len() == contacts(log) + successes(log) + if replay(initial, log).finished { 1nat } else { 0nat },
        replay(initial, log).finished ==> log.len() > 0 && log.last().action == Action::Complete,
        healthy(replay(initial, log)),
    decreases log.len(),
{
    if log.len() == 0 {
        lemma_fresh_counts(initial.peers);
    } else {
        theorem_log_accounting(initial, log.drop_last());
        lemma_replay_wf(initial, log.drop_last());
        let pre = replay(initial, log.drop_last());
        let post = replay(initial, log);
        let action = log.last().action;
        assert(timely_action(action));
        assert(step(pre, post, action));
        assert(!pre.finished);
        match action {
            Action::Contact { index, .. } => {
                lemma_count_update(pre.peers, index, post.peers[index]);
                assert(healthy(post));
            },
            Action::Success { peer, closer } => {
                let index = callback_index(pre, peer);
                assert(waiting(pre.peers[index]));
                lemma_count_update(pre.peers, index, PeerState::Succeeded);
                lemma_marked(pre, peer, PeerState::Succeeded);
                let base = marked(pre, peer, PeerState::Succeeded);
                lemma_discovery_contacted(base, closer);
                lemma_discovered(base, closer);
                assert(healthy(base));
                assert forall|j: int| 0 <= j < post.peers.len() implies
                    #[trigger] post.peers[j] != PeerState::Failed && post.peers[j] != PeerState::Unresponsive by {
                    if post.peers[j] != PeerState::NotContacted {
                        lemma_discovery_origin(base, closer, j);
                        let i = choose|i: int| 0 <= i < base.keys.len()
                            && base.keys[i] == post.keys[j] && base.peers[i] == post.peers[j];
                        assert(base.peers[i] != PeerState::Failed && base.peers[i] != PeerState::Unresponsive);
                    }
                };
            },
            Action::Complete => {},
            _ => { assert(false); },
        }
    }
}

/// Finite stable-universe bound on actual closed segments. An unfinished
/// history has at most 2N transitions; normal completion adds at most one.
pub proof fn theorem_finite_progress(initial: State, log: Seq<Segment>,
    world: Seq<Distance>, referrals: Map<Distance, Seq<Distance>>)
    requires log_wf(initial, log), fresh(initial), healthy(initial), ordered(world),
        subset(initial.keys, world), live_referrals(world, referrals),
        forall|i: int| 0 <= i < log.len() ==> timely_action(#[trigger] log[i].action)
            && complete_response(log[i].action, referrals),
    ensures contacts(log) <= world.len(), successes(log) <= contacts(log),
        log.len() <= 2 * world.len() + 1,
        !replay(initial, log).finished ==> log.len() <= 2 * world.len(),
        replay(initial, log).finished ==> log.len() > 0 && log.last().action == Action::Complete,
{
    theorem_log_accounting(initial, log);
    theorem_log_environment(initial, log, world, referrals);
    lemma_replay_wf(initial, log);
    lemma_live_length(replay(initial, log).keys, world);
}

proof fn lemma_unfinished_prefix(initial: State, log: Seq<Segment>, end: int)
    requires log_wf(initial, log), 0 <= end <= log.len(), !replay(initial, log).finished,
        forall|i: int| 0 <= i < log.len() ==> timely_action(#[trigger] log[i].action),
    ensures !replay(initial, log.take(end)).finished,
    decreases log.len(),
{
    if end == log.len() { assert(log.take(end) =~= log); }
    else {
        let pre = replay(initial, log.drop_last());
        assert(step(pre, replay(initial, log), log.last().action));
        assert(timely_action(log.last().action));
        assert(!pre.finished);
        assert(log.drop_last().take(end) =~= log.take(end));
        lemma_unfinished_prefix(initial, log.drop_last(), end);
    }
}

/// cuts[t] is the number of closed segments after host step t. Equal adjacent
/// values explicitly model no-write waits, rejected callbacks and other stutter.
/// Every B-step window beginning unfinished must contain an accepted Contact,
/// Success or normal Complete. This is an ENVIRONMENT bounded-progress premise,
/// stronger than unbounded weak fairness; it is not a library guarantee. Timely
/// truthful RPC delivery plus polling must establish it for the chosen host.
/// No premise mentions final completion or the returned nearest peers.
pub open spec fn bounded_fair(initial: State, log: Seq<Segment>, cuts: Seq<int>, b: nat) -> bool {
    &&& b > 0 && cuts.len() > 0 && cuts[0] == 0
    &&& forall|t: int| 0 <= t < cuts.len() ==> 0 <= #[trigger] cuts[t] <= log.len()
    &&& forall|t: int| 0 <= t < cuts.len() - 1 ==> #[trigger] cuts[t] <= cuts[t + 1]
    &&& forall|t: int| 0 <= t && t + b < cuts.len()
        && !replay(initial, log.take(cuts[t])).finished ==>
        #[trigger] cuts[t + b] > cuts[t]
}

proof fn lemma_fair_growth(initial: State, log: Seq<Segment>, cuts: Seq<int>, b: nat, windows: nat)
    requires log_wf(initial, log), bounded_fair(initial, log, cuts, b),
        windows * b < cuts.len(), !replay(initial, log).finished,
        forall|i: int| 0 <= i < log.len() ==> timely_action(#[trigger] log[i].action),
    ensures cuts[(windows * b) as int] >= windows,
    decreases windows,
{
    if windows > 0 {
        assert(windows > 0 && b > 0 ==> (windows - 1) * b < windows * b)
            by (nonlinear_arith);
        lemma_fair_growth(initial, log, cuts, b, (windows - 1) as nat);
        let t = ((windows - 1) * b) as int;
        assert(windows > 0 ==> (windows - 1) * b + b == windows * b)
            by (nonlinear_arith);
        assert(t + b == windows * b);
        lemma_unfinished_prefix(initial, log, cuts[t]);
        assert(cuts[t + b] > cuts[t]);
    }
}

/// Completion within B(2N+1) elapsed host steps, despite no-write stuttering.
/// The log may end at that time or later. Public cancel is explicitly excluded
/// by timely_action; the resulting terminal segment is public-next Complete.
pub proof fn theorem_conditional_completion(initial: State, log: Seq<Segment>,
    world: Seq<Distance>, referrals: Map<Distance, Seq<Distance>>, cuts: Seq<int>, b: nat)
    requires log_wf(initial, log), fresh(initial), healthy(initial), ordered(world),
        subset(initial.keys, world), live_referrals(world, referrals),
        forall|i: int| 0 <= i < log.len() ==> timely_action(#[trigger] log[i].action)
            && complete_response(log[i].action, referrals),
        bounded_fair(initial, log, cuts, b), (2 * world.len() + 1) * b < cuts.len(),
    ensures replay(initial, log.take(cuts[((2 * world.len() + 1) * b) as int])).finished,
        replay(initial, log).finished, log.len() > 0, log.last().action == Action::Complete,
{
    let deadline = ((2 * world.len() + 1) * b) as int;
    let prefix = log.take(cuts[deadline]);
    lemma_prefix_wf(initial, log, cuts[deadline]);
    theorem_finite_progress(initial, prefix, world, referrals);
    if !replay(initial, prefix).finished {
        let early = cuts.take(deadline + 1);
        assert forall|t: int| 0 <= t < early.len() implies
            0 <= #[trigger] early[t] <= prefix.len() by {
            // Monotonicity over arbitrary intervals is proved below.
            lemma_cuts_monotone(cuts, t, deadline);
        };
        assert forall|t: int| 0 <= t && t + b < early.len()
            && !replay(initial, prefix.take(early[t])).finished implies
            #[trigger] early[t + b] > early[t] by {
            assert(prefix.take(early[t]) =~= log.take(cuts[t]));
        };
        assert(bounded_fair(initial, prefix, early, b));
        lemma_fair_growth(initial, prefix, early, b, 2 * world.len() + 1);
        assert(false);
    }
    if !replay(initial, log).finished {
        lemma_unfinished_prefix(initial, log, cuts[deadline]);
        assert(false);
    }
    theorem_finite_progress(initial, log, world, referrals);
}

proof fn lemma_cuts_monotone(cuts: Seq<int>, start: int, end: int)
    requires 0 <= start <= end < cuts.len(),
        forall|t: int| 0 <= t < cuts.len() - 1 ==> #[trigger] cuts[t] <= cuts[t + 1],
    ensures cuts[start] <= cuts[end],
    decreases end - start,
{
    if start < end { lemma_cuts_monotone(cuts, start, end - 1); }
}

/// Liveness supplies the Complete premise of the existing actual-log global
/// safety theorem. Referral closure and healthy final states are derived there.
pub proof fn theorem_fair_global_closest(initial: State, log: Seq<Segment>,
    world: Seq<Distance>, referrals: Map<Distance, Seq<Distance>>, cuts: Seq<int>, b: nat)
    requires log_wf(initial, log), fresh(initial), healthy(initial), initial.keys.len() > 0,
        closed_responses(initial, referrals), ordered(world), subset(initial.keys, world),
        live_referrals(world, referrals),
        forall|i: int| 0 <= i < log.len() ==> timely_action(#[trigger] log[i].action)
            && complete_response(log[i].action, referrals),
        bounded_fair(initial, log, cuts, b), (2 * world.len() + 1) * b < cuts.len(),
        k_navigable(world, initial.keys, referrals, initial.k),
    ensures replay(initial, log).finished,
        result_keys(replay(initial, log).keys, replay(initial, log).peers, initial.k)
            == world.take(prefix_length(world, initial.k)),
{
    theorem_conditional_completion(initial, log, world, referrals, cuts, b);
    theorem_logged_global_closest(initial, log, world, referrals);
}
} // verus!

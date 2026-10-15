//! Conditional retrieval and application-directed repair over the actual lookup
//! and volatile MemoryStore logs. Peer identities are target-relative distances;
//! the host must preserve the distance/PeerId association across these logs.
//!
//! Environment: stable live topology and timely truthful referrals, honest live
//! source replies encoded/decoded at representable normalized clocks, acceptance
//! of the delivered view, stable application-selected content, successful store
//! puts at every destination, and each admitted record live through interval end
//! without conflicts. None follows from PUT_ACK; no value quorum/winner rule.
//! Repair below is an application action (e.g. put_record_to on missing-record
//! cache destinations), not automatic conflict resolution. Publisher jobs supply
//! revalidated candidates; discovery supplies destinations, neither supplies
//! successful admission. The conclusions are volatile, not durable or linearizable.
use vstd::prelude::*;
use super::{model, ghost_log, composition_lookup as lookup, records};
use super::model::{Distance, PeerState};
use super::records::{memory, time};

verus! {

pub struct ReplicaLog {
    pub initial: memory::State,
    pub log: Seq<memory::Segment>,
}
pub open spec fn replica_state(replica: ReplicaLog) -> memory::State {
    memory::replay(replica.initial, replica.log)
}
pub struct Reply { pub peer: Distance, pub source: memory::Value, pub value: memory::Value }
pub struct ReplyClock { pub sent: u64, pub received: u64 }

/// Content survives the codec and receiver-local expiry policy; absolute
/// deadlines do not. This is also the application's repair agreement relation.
pub open spec fn same_content(a: memory::Value, b: memory::Value) -> bool {
    a.key == b.key && a.value == b.value && a.publisher == b.publisher
}
pub open spec fn wire_clocks(source: memory::Value, clock: ReplyClock) -> bool {
    clock.sent <= clock.received
        && clock.received as int + time::encoded_ttl(source.expires, clock.sent) as int * time::SECOND <= u64::MAX
}
/// Exactly encode_ttl followed by decode_ttl in the normalized clock domain.
pub open spec fn delivered_value(source: memory::Value, clock: ReplyClock) -> memory::Value {
    let ttl = time::encoded_ttl(source.expires, clock.sent);
    memory::Value { key: source.key, value: source.value, publisher: source.publisher,
        expires: if ttl == 0 { None } else { Some((clock.received as int + ttl as int * time::SECOND) as u64) } }
}
pub proof fn theorem_delivery(source: memory::Value, clock: ReplyClock)
    requires wire_clocks(source, clock),
    ensures same_content(source, delivered_value(source, clock)),
        delivered_value(source, clock).expires.is_none() == source.expires.is_none(),
        !time::expired(delivered_value(source, clock).expires, clock.received),
        source.expires.is_some() ==> delivered_value(source, clock).expires.unwrap() as int
            <= (if source.expires.unwrap() > clock.sent { source.expires.unwrap() as int } else { clock.sent as int })
                + (clock.received - clock.sent) as int + time::SECOND,
{
    if source.expires.is_some() {
        time::theorem_wire_bound(source.expires.unwrap(), clock.sent, clock.received);
        let ttl = time::encoded_ttl(source.expires, clock.sent);
        assert(ttl > 0);
        assert(ttl as int * time::SECOND > 0) by(nonlinear_arith)
            requires ttl > 0, time::SECOND == 1_000_000_000;
    }
}

/// Exactly the positive candidate condition discharged by time::local_get.
/// A served candidate is not necessarily accepted by an application.
pub open spec fn servable(s: memory::State, key: Distance, now: u64, value: memory::Value) -> bool {
    s.records.contains(value) && value.key == key && !time::expired(value.expires, now)
}
pub open spec fn succeeded(s: model::State, peer: Distance) -> bool {
    exists|i: int| 0 <= i < s.keys.len() && s.keys[i] == peer && s.peers[i] == PeerState::Succeeded
}
pub open spec fn success_from(action: model::Action, peer: Distance) -> bool {
    match action { model::Action::Success { peer: source, closer: _ } => source == peer, _ => false }
}

proof fn lemma_successful_origin(keys: Seq<Distance>, peers: Seq<PeerState>, peer: Distance)
    requires keys.len() == peers.len(), model::successful(keys, peers).contains(peer),
    ensures exists|i: int| 0 <= i < keys.len() && keys[i] == peer && peers[i] == PeerState::Succeeded,
    decreases peers.len(),
{
    if peers.len() > 0 {
        if peers.last() == PeerState::Succeeded && keys.last() == peer {
            assert(keys[keys.len() - 1] == peer && peers[peers.len() - 1] == PeerState::Succeeded);
        } else {
            lemma_successful_origin(keys.drop_last(), peers.drop_last(), peer);
            let i = choose|i: int| 0 <= i < keys.drop_last().len()
                && keys.drop_last()[i] == peer && peers.drop_last()[i] == PeerState::Succeeded;
            assert(keys[i] == peer && peers[i] == PeerState::Succeeded);
        }
    }
}

/// A returned successful peer really has a Success segment, not an assumed
/// final-result response. Discovery cannot manufacture successful peer states.
pub proof fn theorem_success_origin(initial: model::State, log: Seq<ghost_log::Segment>, peer: Distance)
    requires ghost_log::log_wf(initial, log), !succeeded(initial, peer),
        succeeded(ghost_log::replay(initial, log), peer),
    ensures exists|i: int| #![auto] 0 <= i < log.len() && success_from(log[i].action, peer),
    decreases log.len(),
{
    if log.len() > 0 {
        let pre = ghost_log::replay(initial, log.drop_last());
        let post = ghost_log::replay(initial, log);
        ghost_log::lemma_replay_wf(initial, log.drop_last());
        let j = choose|j: int| 0 <= j < post.keys.len() && post.keys[j] == peer
            && post.peers[j] == PeerState::Succeeded;
        if success_from(log.last().action, peer) {
            assert(success_from(log[log.len() - 1].action, peer));
        } else {
            match log.last().action {
                model::Action::Success { peer: source, closer } => {
                    let base = model::marked(pre, source, PeerState::Succeeded);
                    model::lemma_marked(pre, source, PeerState::Succeeded);
                    lookup::lemma_discovery_origin(base, closer, j);
                    let i = choose|i: int| 0 <= i < base.keys.len()
                        && base.keys[i] == post.keys[j] && base.peers[i] == post.peers[j];
                    assert(i != model::callback_index(pre, source));
                    assert(pre.keys[i] == peer && pre.peers[i] == PeerState::Succeeded);
                },
                _ => {
                    assert(pre.keys[j] == peer && pre.peers[j] == PeerState::Succeeded);
                },
            }
            assert(succeeded(pre, peer));
            theorem_success_origin(initial, log.drop_last(), peer);
            let i = choose|i: int| #![auto] 0 <= i < log.drop_last().len()
                && success_from(log.drop_last()[i].action, peer);
            assert(success_from(log[i].action, peer));
        }
    }
}

/// Honest responses bind the source snapshot to the received content through
/// the real TTL transformation, not full-record equality. Clock metadata is
/// normalized, with nonnegative transit and representable receiver deadlines.
pub open spec fn honest_stream(stores: Map<Distance, ReplicaLog>, stream: Seq<Reply>,
    clocks: Map<Distance, ReplyClock>, key: Distance) -> bool
{
    forall|i: int| #![auto] 0 <= i < stream.len() ==> stores.dom().contains(stream[i].peer)
        && clocks.dom().contains(stream[i].peer)
        && servable(replica_state(stores[stream[i].peer]), key, clocks[stream[i].peer].sent, stream[i].source)
        && wire_clocks(stream[i].source, clocks[stream[i].peer])
        && stream[i].value == delivered_value(stream[i].source, clocks[stream[i].peer])
}
/// Completeness is per actual successful response event and live source
/// snapshot. It does not assume the desired final received candidate exists.
/// Each peer's response has fixed send/receive metadata during this lookup.
pub open spec fn delivered_candidates(log: Seq<ghost_log::Segment>, stores: Map<Distance, ReplicaLog>,
    stream: Seq<Reply>, clocks: Map<Distance, ReplyClock>, key: Distance) -> bool
{
    forall|i: int, peer: Distance, source: memory::Value| #![auto]
        0 <= i < log.len() && success_from(log[i].action, peer) && stores.dom().contains(peer)
        && clocks.dom().contains(peer)
        && servable(replica_state(stores[peer]), key, clocks[peer].sent, source) ==>
        exists|j: int| #![auto] 0 <= j < stream.len() && stream[j].peer == peer && stream[j].source == source
}

/// A replica overlapping the globally nearest prefix is retrieved under the
/// exact-lookup hypotheses. Acceptance is supplied by the application, never
/// inferred from a query's success or from agreement among returned peers.
pub proof fn theorem_conditional_retrieval(initial: model::State, log: Seq<ghost_log::Segment>,
    world: Seq<Distance>, referrals: Map<Distance, Seq<Distance>>,
    stores: Map<Distance, ReplicaLog>, stream: Seq<Reply>, clocks: Map<Distance, ReplyClock>, key: Distance,
    replica_index: int, value: memory::Value, accepts: spec_fn(memory::Value) -> bool)
    requires
        ghost_log::log_wf(initial, log), log.len() > 0, log.last().action == model::Action::Complete,
        lookup::closed_responses(initial, referrals), lookup::healthy(initial), initial.keys.len() > 0,
        model::ordered(world), lookup::subset(initial.keys, world), lookup::live_referrals(world, referrals),
        forall|i: int| 0 <= i < log.len() ==> lookup::timely_action(#[trigger] log[i].action)
            && lookup::complete_response(log[i].action, referrals),
        lookup::k_navigable(world, initial.keys, referrals, initial.k),
        forall|i: int| 0 <= i < initial.peers.len() ==> initial.peers[i] == PeerState::NotContacted,
        forall|peer: Distance| #![auto] stores.dom().contains(peer) ==>
            memory::log_wf(stores[peer].initial, stores[peer].log)
                && replica_state(stores[peer]).local == peer && clocks.dom().contains(peer),
        0 <= replica_index < lookup::prefix_length(world, initial.k),
        stores.dom().contains(world[replica_index]),
        servable(replica_state(stores[world[replica_index]]), key, clocks[world[replica_index]].sent, value),
        wire_clocks(value, clocks[world[replica_index]]),
        accepts(delivered_value(value, clocks[world[replica_index]])),
        honest_stream(stores, stream, clocks, key), delivered_candidates(log, stores, stream, clocks, key),
    ensures
        model::result_keys(ghost_log::replay(initial, log).keys,
            ghost_log::replay(initial, log).peers, initial.k).contains(world[replica_index]),
        exists|j: int| #![auto] 0 <= j < stream.len() && stream[j].peer == world[replica_index]
            && stream[j].source == value && same_content(stream[j].value, value)
            && stream[j].value == delivered_value(value, clocks[world[replica_index]]) && accepts(stream[j].value),
        forall|j: int| #![auto] 0 <= j < stream.len() ==> stream[j].value.key == key
            && same_content(stream[j].source, stream[j].value)
            && stream[j].value.expires.is_none() == stream[j].source.expires.is_none()
            && !time::expired(stream[j].value.expires, clocks[stream[j].peer].received),
{
    lookup::theorem_logged_global_closest(initial, log, world, referrals);
    ghost_log::lemma_replay_wf(initial, log);
    let post = ghost_log::replay(initial, log);
    let peer = world[replica_index];
    assert(world.take(lookup::prefix_length(world, initial.k))[replica_index] == peer);
    assert(model::result_keys(post.keys, post.peers, initial.k).contains(peer));
    assert(model::successful(post.keys, post.peers).contains(peer));
    lemma_successful_origin(post.keys, post.peers, peer);
    ghost_log::lemma_prefix_wf(initial, log, 0);
    assert(log.take(0) =~= Seq::<ghost_log::Segment>::empty());
    assert(model::wf(initial));
    assert(!succeeded(initial, peer)) by {
        if succeeded(initial, peer) {
            let at = choose|at: int| 0 <= at < initial.keys.len()
                && initial.keys[at] == peer && initial.peers[at] == PeerState::Succeeded;
            assert(at < initial.peers.len());
            assert(initial.peers[at] == PeerState::NotContacted);
        }
    };
    theorem_success_origin(initial, log, peer);
    let i = choose|i: int| #![auto] 0 <= i < log.len() && success_from(log[i].action, peer);
    assert(exists|j: int| #![auto] 0 <= j < stream.len() && stream[j].peer == peer && stream[j].source == value);
    let j = choose|j: int| #![auto] 0 <= j < stream.len() && stream[j].peer == peer && stream[j].source == value;
    theorem_delivery(value, clocks[peer]);
    assert(stream[j].value == delivered_value(value, clocks[peer]));
    assert(accepts(stream[j].value));
    assert forall|at: int| #![auto] 0 <= at < stream.len() implies stream[at].value.key == key
        && same_content(stream[at].source, stream[at].value)
        && stream[at].value.expires.is_none() == stream[at].source.expires.is_none()
        && !time::expired(stream[at].value.expires, clocks[stream[at].peer].received) by {
        theorem_delivery(stream[at].source, clocks[stream[at].peer]);
    }
}

/// Only actual successful store puts count as repair coverage, never ACKs.
/// Content is stable but each admission may have its own received/clamped
/// deadline. Every admitted record must remain live through the interval end;
/// conflicting writes, removals and expiry cleanup are excluded explicitly.
pub open spec fn winner_writes(log: Seq<memory::Segment>, winner: memory::Value, end: u64) -> bool {
    forall|i: int| #![trigger log[i]] 0 <= i < log.len() ==> match log[i].action {
        memory::Action::Put { value } => same_content(value, winner) && !time::expired(value.expires, end),
        _ => false,
    }
}
pub open spec fn key_frame(before: memory::State, after: memory::State, key: Distance) -> bool {
    forall|r: memory::Value| #![auto] r.key != key ==> (before.records.contains(r) <==> after.records.contains(r))
}
pub open spec fn repair_frame(before: memory::State, after: memory::State, key: Distance) -> bool {
    key_frame(before, after, key) && after.providers == before.providers
        && after.provided == before.provided && after.provider_keys == before.provider_keys
        && memory::same_limits(before, after)
}
pub open spec fn repaired_content(s: memory::State, winner: memory::Value, end: u64) -> bool {
    (exists|r: memory::Value| #![auto] s.records.contains(r) && same_content(r, winner))
        && forall|r: memory::Value| #![auto] s.records.contains(r) && r.key == winner.key ==>
            same_content(r, winner) && !time::expired(r.expires, end)
}

/// Nonempty accepted-write coverage installs the selected content; later
/// accepted writes may change only its expiry. All other store state is framed.
pub proof fn theorem_store_repair(initial: memory::State, log: Seq<memory::Segment>,
    winner: memory::Value, end: u64)
    requires memory::log_wf(initial, log), winner_writes(log, winner, end),
    ensures
        memory::wf(memory::replay(initial, log)),
        log.len() > 0 ==> repaired_content(memory::replay(initial, log), winner, end),
        repair_frame(initial, memory::replay(initial, log), winner.key),
    decreases log.len(),
{
    if log.len() > 0 {
        theorem_store_repair(initial, log.drop_last(), winner, end);
        let pre = memory::replay(initial, log.drop_last());
        let post = memory::replay(initial, log);
        assert(winner_writes(log, winner, end));
        match log.last().action {
            memory::Action::Put { value } => {
                assert(same_content(value, winner) && !time::expired(value.expires, end));
                assert(memory::step(pre, post, memory::Action::Put { value }));
                assert(post.records.contains(value));
                assert(exists|r: memory::Value| #![auto] post.records.contains(r) && same_content(r, winner));
                assert forall|r: memory::Value| #![auto] post.records.contains(r) && r.key == winner.key implies
                    same_content(r, winner) && !time::expired(r.expires, end) by {
                    assert(r == value);
                }
                assert forall|r: memory::Value| #![auto] r.key != winner.key implies
                    (initial.records.contains(r) <==> post.records.contains(r)) by {
                    assert(initial.records.contains(r) <==> pre.records.contains(r));
                    assert(post.records.contains(r) <==> r == value || pre.records.contains(r) && r.key != value.key);
                }
            },
            _ => { assert(false); },
        }
    }
}

/// Finite destination coverage is the operational fair-delivery/admission
/// premise: every destination has a nonempty log of successful store writes.
/// An application/network scheduler must supply this prefix; the library does
/// not guarantee delivery, admission, or bounded-time coverage. Non-destination
/// stores have empty interval logs and are exactly framed. Independent local
/// logs allow any interleaving, duplication and ordering of those accepted puts.
pub proof fn theorem_destination_convergence(replicas: Seq<ReplicaLog>, destinations: Set<int>,
    winner: memory::Value, begin: u64, end: u64)
    requires begin <= end,
        forall|node: int| destinations.contains(node) ==> 0 <= node < replicas.len(),
        forall|node: int| 0 <= node < replicas.len() ==>
            memory::log_wf(replicas[node].initial, #[trigger] replicas[node].log)
            && winner_writes(replicas[node].log, winner, end)
            && (destinations.contains(node) ==> replicas[node].log.len() > 0)
            && (!destinations.contains(node) ==> replicas[node].log.len() == 0),
    ensures
        forall|node: int| #![auto] destinations.contains(node) ==> repaired_content(replica_state(replicas[node]), winner, end),
        forall|node: int| #![auto] 0 <= node < replicas.len() ==>
            repair_frame(replicas[node].initial, replica_state(replicas[node]), winner.key),
        forall|node: int| #![auto] 0 <= node < replicas.len() && !destinations.contains(node) ==>
            replica_state(replicas[node]) == replicas[node].initial,
        forall|node: int, r: memory::Value, now: u64| #![auto] destinations.contains(node)
            && replica_state(replicas[node]).records.contains(r) && r.key == winner.key
            && begin <= now <= end ==> !time::expired(r.expires, now),
{
    assert forall|node: int| #![auto] 0 <= node < replicas.len() implies
        repair_frame(replicas[node].initial, replica_state(replicas[node]), winner.key) by {
        assert(memory::log_wf(replicas[node].initial, replicas[node].log));
        assert(winner_writes(replicas[node].log, winner, end));
        theorem_store_repair(replicas[node].initial, replicas[node].log, winner, end);
    }
    assert forall|node: int| #![auto] destinations.contains(node) implies
        repaired_content(replica_state(replicas[node]), winner, end) by {
        assert(0 <= node < replicas.len());
        assert(memory::log_wf(replicas[node].initial, replicas[node].log));
        assert(replicas[node].log.len() > 0);
        theorem_store_repair(replicas[node].initial, replicas[node].log, winner, end);
    }
    assert forall|node: int| #![auto] 0 <= node < replicas.len() && !destinations.contains(node) implies
        replica_state(replicas[node]) == replicas[node].initial by {
        assert(memory::log_wf(replicas[node].initial, replicas[node].log));
        assert(replicas[node].log.len() == 0);
    }
    assert forall|node: int, r: memory::Value, now: u64| #![auto] destinations.contains(node)
        && replica_state(replicas[node]).records.contains(r) && r.key == winner.key
        && begin <= now <= end implies !time::expired(r.expires, now) by {
        assert(repaired_content(replica_state(replicas[node]), winner, end));
        assert(!time::expired(r.expires, end));
    }
}

/// Publisher propagation can use the actual completed lookup destinations.
/// Fair delivery/admission covers the nearest prefix, whose equality to the
/// returned destination sequence is proved from the referral log, not assumed.
/// The selected outgoing candidate may originate in jobs::Job::take_record;
/// its stable content and each accepted write's interval-end liveness are premises.
pub proof fn theorem_lookup_destination_repair(initial: model::State, log: Seq<ghost_log::Segment>,
    world: Seq<Distance>, referrals: Map<Distance, Seq<Distance>>,
    replicas: Seq<ReplicaLog>, winner: memory::Value, begin: u64, end: u64)
    requires
        ghost_log::log_wf(initial, log), log.len() > 0, log.last().action == model::Action::Complete,
        lookup::closed_responses(initial, referrals), lookup::healthy(initial), initial.keys.len() > 0,
        model::ordered(world), lookup::subset(initial.keys, world), lookup::live_referrals(world, referrals),
        forall|i: int| 0 <= i < log.len() ==> lookup::timely_action(#[trigger] log[i].action)
            && lookup::complete_response(log[i].action, referrals),
        lookup::k_navigable(world, initial.keys, referrals, initial.k),
        begin <= end, replicas.len() == world.len(),
        forall|i: int| 0 <= i < replicas.len() ==>
            replicas[i].initial.local == world[i]
            && memory::log_wf(replicas[i].initial, #[trigger] replicas[i].log)
            && winner_writes(replicas[i].log, winner, end)
            && (i < lookup::prefix_length(world, initial.k) ==> replicas[i].log.len() > 0)
            && (i >= lookup::prefix_length(world, initial.k) ==> replicas[i].log.len() == 0),
    ensures
        forall|peer: Distance| model::result_keys(ghost_log::replay(initial, log).keys,
            ghost_log::replay(initial, log).peers, initial.k).contains(peer) ==>
            exists|i: int| #![auto] 0 <= i < replicas.len() && replica_state(replicas[i]).local == peer
                && repaired_content(replica_state(replicas[i]), winner, end),
        forall|i: int| #![auto] 0 <= i < replicas.len() ==>
            repair_frame(replicas[i].initial, replica_state(replicas[i]), winner.key),
        forall|i: int| #![auto] lookup::prefix_length(world, initial.k) <= i < replicas.len() ==>
            replica_state(replicas[i]) == replicas[i].initial,
        forall|i: int, r: memory::Value, now: u64| #![auto] 0 <= i < lookup::prefix_length(world, initial.k)
            && replica_state(replicas[i]).records.contains(r) && r.key == winner.key
            && begin <= now <= end ==> !time::expired(r.expires, now),
{
    lookup::theorem_logged_global_closest(initial, log, world, referrals);
    let indices = Seq::new(lookup::prefix_length(world, initial.k) as nat, |i: int| i);
    let destinations = indices.to_set();
    assert forall|i: int| destinations.contains(i) <==> 0 <= i < lookup::prefix_length(world, initial.k) by {
        if 0 <= i < indices.len() { assert(indices[i] == i); }
        if indices.contains(i) {
            let at = choose|at: int| 0 <= at < indices.len() && indices[at] == i;
            assert(at == i);
        }
    };
    assert forall|i: int| destinations.contains(i) implies 0 <= i < replicas.len() by {
        assert(0 <= i < lookup::prefix_length(world, initial.k));
    }
    assert forall|i: int| 0 <= i < replicas.len() implies
        memory::log_wf(replicas[i].initial, #[trigger] replicas[i].log)
        && winner_writes(replicas[i].log, winner, end)
        && (destinations.contains(i) ==> replicas[i].log.len() > 0)
        && (!destinations.contains(i) ==> replicas[i].log.len() == 0) by {
        assert(memory::log_wf(replicas[i].initial, replicas[i].log));
        assert(destinations.contains(i) <==> 0 <= i < lookup::prefix_length(world, initial.k));
    }
    theorem_destination_convergence(replicas, destinations, winner, begin, end);
    assert forall|i: int| #![auto] lookup::prefix_length(world, initial.k) <= i < replicas.len() implies
        replica_state(replicas[i]) == replicas[i].initial by {
        assert(0 <= i < replicas.len());
        assert(!destinations.contains(i));
        assert(memory::log_wf(replicas[i].initial, replicas[i].log));
        assert(replicas[i].log.len() == 0);
    }
    assert forall|peer: Distance| model::result_keys(ghost_log::replay(initial, log).keys,
        ghost_log::replay(initial, log).peers, initial.k).contains(peer) implies
        exists|i: int| #![auto] 0 <= i < replicas.len() && replica_state(replicas[i]).local == peer
            && repaired_content(replica_state(replicas[i]), winner, end) by {
        let prefix = world.take(lookup::prefix_length(world, initial.k));
        let i = choose|i: int| 0 <= i < prefix.len() && prefix[i] == peer;
        assert(world[i] == peer);
        assert(destinations.contains(i));
        theorem_store_repair(replicas[i].initial, replicas[i].log, winner, end);
        assert(replica_state(replicas[i]).local == peer);
    }
    assert forall|i: int, r: memory::Value, now: u64| #![auto] 0 <= i < lookup::prefix_length(world, initial.k)
        && replica_state(replicas[i]).records.contains(r) && r.key == winner.key
        && begin <= now <= end implies !time::expired(r.expires, now) by {
        assert(destinations.contains(i));
        assert(repaired_content(replica_state(replicas[i]), winner, end));
        assert(!time::expired(r.expires, end));
    }
}

/// Library-supplied missing-record cache destinations are bounded and ordered;
/// the application chooses whether/what to send to them with put_record_to.
/// This theorem does not turn a cache candidate into an accepted store write.
pub proof fn theorem_cache_destinations(initial: records::State, log: Seq<records::Segment>)
    requires records::log_wf(initial, log),
    ensures model::ordered(records::replay(initial, log).cache),
        records::replay(initial, log).cache.len() <= records::replay(initial, log).cache_bound,
{
    records::replay_wf(initial, log);
}

} // verus!

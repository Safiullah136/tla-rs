//! Expiry/admission/snapshot port. Source: record.rs is_expired;
//! protocol.rs record_to_proto/from_proto; behaviour.rs record_received,
//! put_record, start/stop_providing; jobs.rs PutRecordJob/AddProviderJob.
//!
//! Time is monotonic nanoseconds in a host-normalized clock domain. Arithmetic
//! requires representable Instant additions. Relative wire TTL is rounded UP to
//! whole seconds, clamped to u32::MAX, and decoded relative to receive time.
//! Thus finiteness is preserved, NOT the sender's hard deadline. The exact bound
//! is receiver-expiry <= max(sender-expiry, send-time) + transit + 1 second,
//! under a common clock-domain interpretation and nonnegative transit. A hard
//! application deadline needs separate authenticated validity/replay policy.
use vstd::prelude::*;
use super::memory::*;
use super::expiry;
use super::super::model::Distance;
use super::super::{closest::Poll, fixed::{self, Fixed, Entry, Status}};

verus! {

pub const SECOND: u64 = 1_000_000_000;
pub open spec fn expired(expires: Option<u64>, now: u64) -> bool {
    match expires { Some(t) => now >= t, None => false }
}
pub fn is_expired(expires: Option<u64>, now: u64) -> (yes: bool)
    ensures yes == expired(expires, now),
{ match expires { Some(t) => now >= t, None => false } }

pub open spec fn clamp_expiry(incoming: Option<u64>, local: Option<u64>) -> Option<u64> {
    match (incoming, local) {
        (None, x) => x, (x, None) => x,
        (Some(a), Some(b)) => Some(if a < b { a } else { b }),
    }
}
pub fn clamp(incoming: Option<u64>, local: Option<u64>) -> (expires: Option<u64>)
    ensures expires == clamp_expiry(incoming, local),
        incoming.is_some() ==> expires.is_some() && expires.unwrap() <= incoming.unwrap(),
        local.is_some() ==> expires.is_some() && expires.unwrap() <= local.unwrap(),
        expires.is_none() == (incoming.is_none() && local.is_none()),
{
    match (incoming, local) {
        (None, x) => x, (x, None) => x,
        (Some(a), Some(b)) => Some(if a < b { a } else { b }),
    }
}
pub open spec fn encoded_ttl(expires: Option<u64>, now: u64) -> nat {
    match expires {
        None => 0,
        Some(t) => {
            let n = if t <= now { 1nat } else {
                (t - now) as nat / (SECOND as nat) + if (t - now) as nat % (SECOND as nat) == 0 { 0nat } else { 1nat }
            };
            if n > u32::MAX { u32::MAX as nat } else { n }
        },
    }
}
pub fn encode_ttl(expires: Option<u64>, now: u64) -> (ttl: u32)
    ensures ttl as nat == encoded_ttl(expires, now),
        (ttl == 0) == expires.is_none(),
{
    match expires {
        None => 0,
        Some(t) => {
            if t <= now { return 1; }
            let remaining = t - now;
            let seconds = remaining / SECOND;
            let rounded = seconds + if remaining % SECOND == 0 { 0 } else { 1 };
            if rounded > u32::MAX as u64 { u32::MAX } else { rounded as u32 }
        },
    }
}
pub fn decode_ttl(ttl: u32, received: u64) -> (expires: Option<u64>)
    requires received as int + ttl as int * SECOND <= u64::MAX,
    ensures expires == if ttl == 0 { None } else { Some((received + ttl as u64 * SECOND) as u64) },
        expires.is_none() == (ttl == 0),
{
    if ttl == 0 { None } else { Some(received + ttl as u64 * SECOND) }
}
pub proof fn theorem_wire_bound(deadline: u64, sent: u64, received: u64)
    requires sent <= received,
    ensures encoded_ttl(Some(deadline), sent) > 0,
        received as int + encoded_ttl(Some(deadline), sent) as int * SECOND
            <= (if deadline > sent { deadline as int } else { sent as int }) + (received - sent) as int + SECOND,
{
    if deadline > sent {
        let delta = (deadline - sent) as int;
        assert(delta == (delta / (SECOND as int)) * SECOND + delta % (SECOND as int)) by(nonlinear_arith);
        assert(0 <= delta % (SECOND as int) < SECOND) by(nonlinear_arith);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InboundOutcome { AckStored, AckOffered, AckIgnored, Reset }
pub struct Inbound { pub outcome: InboundOutcome, pub record: Record, pub skip_replication: bool }

/// Compute the source's local expiry from configured TTL and its routing-table
/// population estimator, after the local-publisher early return. The source's
/// u32 exponent narrowing is preserved; only representable Instant additions
/// are modeled. Every ACK retains the actual key/value. FilterBoth offers the
/// application candidate without claiming acceptance or storage.
pub fn receive(store: &mut Store, mut record: Record, filtered: bool,
    configured_ttl: Option<u64>, num_between: usize, k: usize, now: u64) -> (r: Inbound)
    requires old(store).inv(),
        record.publisher != Some(old(store).local) ==> expiry::representable(configured_ttl, num_between, k, now),
    ensures store.inv(), store.initial == old(store).initial,
        store.log@.take(old(store).log@.len() as int) == old(store).log@,
        r.record.key == record.key, r.record.value@ == record.value@,
        r.record.publisher == record.publisher,
        r.skip_replication == (record.publisher != Some(store.local)),
        r.outcome == InboundOutcome::AckStored ==> !filtered
            && store.state().records.contains(r.record@) && !expired(r.record.expires, now),
        r.outcome == InboundOutcome::AckOffered ==> filtered && store.state() == old(store).state()
            && !expired(r.record.expires, now),
        r.outcome == InboundOutcome::AckIgnored ==> store.state() == old(store).state(),
        r.outcome == InboundOutcome::Reset ==> !filtered && store.state() == old(store).state(),
        record.publisher == Some(store.local) ==> r.record.expires == record.expires,
        record.publisher != Some(store.local) ==> r.record.expires
            == clamp_expiry(record.expires, expiry::local_deadline(configured_ttl, num_between, k, now)),
        record.publisher != Some(store.local) && configured_ttl.is_some() ==> r.record.expires.is_some()
            && r.record.expires.unwrap() as nat <= now as nat + configured_ttl.unwrap() as nat,
{
    proof { assert(store.log@.take(store.log@.len() as int) =~= store.log@); }
    let local_publisher = match record.publisher { Some(p) => p.equal(&store.local), None => false };
    if local_publisher { return Inbound { outcome: InboundOutcome::AckIgnored, record, skip_replication: false }; }
    let local_limit = expiry::deadline(configured_ttl, num_between, k, now);
    record.expires = clamp(record.expires, local_limit);
    if is_expired(record.expires, now) {
        return Inbound { outcome: InboundOutcome::AckIgnored, record, skip_replication: true };
    }
    if filtered { return Inbound { outcome: InboundOutcome::AckOffered, record, skip_replication: true }; }
    let copy = record.copy();
    match store.put(copy) {
        Ok(()) => Inbound { outcome: InboundOutcome::AckStored, record, skip_replication: true },
        Err(_) => Inbound { outcome: InboundOutcome::Reset, record, skip_replication: true },
    }
}

/// Admission precedes network discovery. Outgoing default expiry is assigned
/// only to the returned clone; it does not mutate the locally admitted record.
pub fn publish_local(store: &mut Store, mut record: Record, default_expiry: Option<u64>) -> (r: Result<Record, Error>)
    requires old(store).inv(),
    ensures store.inv(), store.initial == old(store).initial,
        store.log@.take(old(store).log@.len() as int) == old(store).log@,
        match r {
            Ok(outgoing) => outgoing.key == record.key && outgoing.value@ == record.value@
                && outgoing.publisher == Some(store.local)
                && outgoing.expires == if record.expires.is_some() { record.expires } else { default_expiry }
                && store.state().records.contains(Value { publisher: Some(store.local), ..record@ }),
            Err(_) => store.state() == old(store).state(),
        },
{
    record.publisher = Some(store.local);
    match store.put(record.copy()) {
        Err(e) => Err(e),
        Ok(()) => {
            if record.expires.is_none() { record.expires = default_expiry; }
            Ok(record)
        },
    }
}

/// Local serving removes expired values before returning a candidate. Returning
/// a candidate does not establish application validity or select a winner.
pub fn local_get(store: &mut Store, key: Distance, now: u64) -> (r: Option<Record>)
    requires old(store).inv(),
    ensures store.inv(), store.initial == old(store).initial,
        store.log@.take(old(store).log@.len() as int) == old(store).log@,
        match r {
            Some(record) => record.key == key && !expired(record.expires, now)
                && old(store).state().records.contains(record@) && store.state() == old(store).state(),
            None => !has_record(store.state().records, key),
        },
        (exists|record: Value| #![auto] old(store).state().records.contains(record)
            && record.key == key && !expired(record.expires, now)) ==> r.is_some(),
{
    proof { assert(store.log@.take(store.log@.len() as int) =~= store.log@); }
    proof { lemma_record_members(store.state().records, key); }
    match store.find_record(key) {
        None => None,
        Some(i) => {
            proof {
                assert(store.state().records[i as int] == store.records@[i as int]@);
                lemma_record_index(store.state().records, i as int);
            }
            if is_expired(store.records[i].expires, now) { store.remove(key); None }
            else { Some(store.records[i].copy()) }
        },
    }
}

/// One provider-serving retain step (behaviour.rs GET_PROVIDERS/local lookup).
/// The caller enumerates the store's provider identities; a returned hint is
/// live at `now`, not proof of reachability, possession, or content validity.
pub fn local_provider(store: &mut Store, key: Distance, peer: Distance, now: u64) -> (r: Option<Provider>)
    requires old(store).inv(),
    ensures store.inv(), store.initial == old(store).initial,
        store.log@.take(old(store).log@.len() as int) == old(store).log@,
        match r {
            Some(p) => p.key == key && p.peer == peer && !expired(p.expires, now)
                && old(store).state().providers.contains(p@) && store.state() == old(store).state(),
            None => !has_provider(store.state().providers, key, peer),
        },
        (exists|p: ProviderValue| #![auto] old(store).state().providers.contains(p)
            && p.key == key && p.peer == peer && !expired(p.expires, now)) ==> r.is_some(),
{
    proof { assert(store.log@.take(store.log@.len() as int) =~= store.log@); }
    proof { lemma_provider_members(store.state().providers, key, peer); }
    match store.find_provider(key, peer) {
        None => None,
        Some(i) => {
            proof {
                assert(store.state().providers[i as int] == store.providers@[i as int]@);
                lemma_provider_index(store.state().providers, i as int);
            }
            if is_expired(store.providers[i].expires, now) { store.remove_provider(key, peer); None }
            else { Some(store.providers[i].copy()) }
        },
    }
}

pub enum ProviderInbound { RejectedIdentity, IgnoredLocal, Offered(Provider), Processed(Result<ProviderAdmission, Error>) }
/// Only a direct announcement whose provider equals the authenticated source
/// reaches storage. Third-party GET_PROVIDERS hints are NOT this admission path.
/// No branch sends an ADD_PROVIDER acknowledgement.
pub fn receive_provider(store: &mut Store, provider: Provider, source: Distance, filtered: bool) -> (r: ProviderInbound)
    requires old(store).inv(), old(store).providers.len() < usize::MAX, old(store).provided.len() < usize::MAX,
    ensures store.inv(), store.initial == old(store).initial,
        store.log@.take(old(store).log@.len() as int) == old(store).log@,
        match r {
            ProviderInbound::RejectedIdentity => provider.peer != source && store.state() == old(store).state(),
            ProviderInbound::IgnoredLocal => provider.peer == source && provider.peer == store.local && store.state() == old(store).state(),
            ProviderInbound::Offered(p) => p@ == provider@ && filtered && provider.peer == source
                && store.state() == old(store).state(),
            ProviderInbound::Processed(result) => !filtered && provider.peer == source
                && (result == Ok(ProviderAdmission::Stored) ==> store.state().providers.contains(provider@)),
        },
{
    proof { assert(store.log@.take(store.log@.len() as int) =~= store.log@); }
    if !provider.peer.equal(&source) { return ProviderInbound::RejectedIdentity; }
    if provider.peer.equal(&store.local) { return ProviderInbound::IgnoredLocal; }
    if filtered { ProviderInbound::Offered(provider) }
    else { ProviderInbound::Processed(store.add_provider(provider)) }
}

pub fn start_providing(store: &mut Store, key: Distance) -> (r: Result<(), Error>)
    requires old(store).inv(), old(store).providers.len() < usize::MAX, old(store).provided.len() < usize::MAX,
    ensures store.inv(), store.initial == old(store).initial,
        store.log@.take(old(store).log@.len() as int) == old(store).log@,
        match r { Ok(()) => has_provider(store.state().provided, key, store.local),
            Err(_) => store.state() == old(store).state() },
{
    let provider = Provider { key, peer: store.local, addresses: Vec::new(), expires: None };
    match store.add_provider(provider) {
        Ok(_) => {
            proof { lemma_provider_members(store.state().provided, key, store.local); }
            Ok(())
        },
        Err(e) => Err(e),
    }
}

/// Behaviour schedules ADD_PROVIDER by immediately accepting the selected fixed
/// callback, before NotifyHandler/dial dispatch. Compose the actual iterator
/// writes rather than introducing a synthetic advertisement counter. No remote
/// acknowledgement, transmission or receipt is inferred. Public cancellation
/// is handled by the outer phase lifecycle, not this normal-exhaustion contract.
pub fn next_advertisement(iter: &mut Fixed) -> (poll: Poll)
    requires old(iter).inv(), !old(iter).finished, old(iter).num_waiting == 0,
        forall|i: int| #![auto] 0 <= i < old(iter).peers.len() ==> old(iter).peers@[i].status == Status::Succeeded,
    ensures iter.inv(), iter.num_waiting == 0, iter.backlog@ == old(iter).backlog@,
        forall|i: int| #![auto] 0 <= i < iter.peers.len() ==> iter.peers@[i].status == Status::Succeeded,
        match poll {
            Poll::Contact(i) => i < iter.backlog.len() && !iter.finished
                && !fixed::has_key(old(iter).peers@, iter.backlog@[i as int])
                && iter.peers@ == old(iter).peers@.push(Entry {
                    key: iter.backlog@[i as int], input_index: i, status: Status::Succeeded }),
            Poll::Finished => iter.finished && iter.cursor == iter.backlog.len()
                && forall|i: int| #![auto] 0 <= i < iter.backlog.len() ==> fixed::successful(iter.peers@).contains(iter.backlog@[i]),
            _ => false,
        },
{
    let ghost before = iter.peers@;
    let poll = iter.next();
    if let Poll::Contact(index) = poll {
        let peer = iter.backlog[index];
        let ghost contacted = iter.state();
        proof {
            assert(contacted.peers[before.len() as int].key == peer);
            assert(contacted.peers[before.len() as int].status == Status::Waiting);
        }
        let accepted = iter.on_success(peer);
        proof {
            assert(accepted);
            let at = choose|at: int| #![auto] 0 <= at < contacted.peers.len() && contacted.peers[at].key == peer
                && iter.peers@ == contacted.peers.update(at, Entry { status: Status::Succeeded, ..contacted.peers[at] });
            assert(at == before.len());
            assert(iter.peers@ =~= before.push(Entry { key: peer, input_index: index, status: Status::Succeeded }));
        }
    } else {
        proof {
            assert(poll == Poll::Finished);
            assert forall|i: int| #![auto] 0 <= i < iter.backlog.len() implies
                fixed::successful(iter.peers@).contains(iter.backlog@[i]) by {
                let key = iter.backlog@[i];
                assert(fixed::has_key(iter.peers@, key));
                let j = choose|j: int| #![auto] 0 <= j < iter.peers.len() && iter.peers@[j].key == key;
                assert(iter.peers@[j].status == Status::Succeeded);
                fixed::lemma_successful_membership(iter.peers@, key);
            }
        }
    }
    poll
}

} // verus!

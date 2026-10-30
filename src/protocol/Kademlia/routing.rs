//! [K0b] The routing table (docs/ghost-log/libp2p/roadmap.md §3.2, `survey.md` §3 R1–R4).
//!
//! A bucket holds at most `k` entries (`bucket_size`, failure-log #8) with their connection status,
//! and at most one pending candidate. Sources: the libp2p specification ("Kademlia routing table":
//! `k` peers per shared prefix length, the local node shares the full prefix only with itself;
//! "Client and server mode": a node is added to a routing table iff it runs in server mode) and the
//! Kademlia paper §2.4 (a full bucket admits a newcomer only in place of an entry that failed to
//! answer, after giving it the chance to). The theorems:
//!
//! - placement: every entry and candidate sits in its own bucket, is not the node itself, and a
//!   bucket never holds more than `k` entries;
//! - admission: every entry is a server-mode peer or one the application added itself;
//! - retention: a connected entry stays, connected, through every step but its explicit removal or
//!   its own demotion; in particular automatic replacement never displaces it;
//! - locality: a demotion changes the status of the demoted peer and nothing else.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::dist::*;

verus! {

pub open spec fn empty_bucket() -> Bucket {
    Bucket { entries: Map::empty(), pending: None }
}

pub open spec fn bkt(s: Node, b: nat) -> Bucket {
    if s.table.contains_key(b) { s.table[b] } else { empty_bucket() }
}

pub open spec fn set_bkt(s: Node, b: nat, bk: Bucket) -> Node {
    Node { table: s.table.insert(b, bk), ..s }
}

/// `p` is an entry or the pending candidate of its bucket at `s`.
pub open spec fn known(s: Node, p: PeerId) -> bool {
    let bk = bkt(s, bucket_of(s.id, p));
    bk.entries.contains_key(p) || match bk.pending { Some(pd) => pd.peer == p, None => false }
}

/// `p` is an entry of the routing table of `s`.
pub open spec fn in_table(s: Node, p: PeerId) -> bool {
    bkt(s, bucket_of(s.id, p)).entries.contains_key(p)
}

/// `closer` is a valid list of closer peers for `key` (spec, `FIND_NODE`: "closerPeers is set to the `k`
/// closest Peers"): distinct routing-table entries, at most `k`, and nothing left out unless the list is
/// full of entries no farther from `key` than the one left out. [K3-3, failure-log #12] The requester `req` may be
/// left out regardless (it knows itself).
pub open spec fn closest_reply(c: Config, s: Node, key: Key, closer: Seq<PeerId>, req: PeerId) -> bool {
    &&& closer.no_duplicates()
    &&& closer.len() <= c.replication
    &&& forall|i: int| 0 <= i < closer.len() ==> in_table(s, #[trigger] closer[i])
    &&& forall|q: PeerId| #[trigger] in_table(s, q) && !closer.contains(q) && q != req ==> closer.len() == c.replication
            && forall|i: int| 0 <= i < closer.len() ==> dist(key, #[trigger] closer[i]) <= dist(key, q)
}

pub open spec fn insert_ok(c: Config, s: Node, peer: PeerId) -> bool {
    &&& peer != s.id
    &&& !known(s, peer)
    &&& bkt(s, bucket_of(s.id, peer)).entries.dom().len() < c.bucket_size
}

pub open spec fn with_entry(s: Node, peer: PeerId, connected: bool) -> Node {
    let b = bucket_of(s.id, peer);
    set_bkt(s, b, Bucket { entries: bkt(s, b).entries.insert(peer, connected), ..bkt(s, b) })
}

pub open spec fn routing_step(c: Config, now: nat, s: Node, s2: Node, step: Step) -> bool {
    match step {
        Step::Insert { peer, connected } =>
            c.servers.contains(peer) && insert_ok(c, s, peer) && s2 == with_entry(s, peer, connected),
        Step::ManualInsert { peer, connected } =>
            insert_ok(c, s, peer) && s2 == Node { manual: s.manual.insert(peer), ..with_entry(s, peer, connected) },
        // [K3-8, failure-log #9] `manual`: the application proposes the candidate (as `ManualInsert` adds an entry),
        // which then need not run in server mode and joins the application's peers
        Step::SetPending { peer, connected, deadline, manual } => {
            let b = bucket_of(s.id, peer);
            &&& peer != s.id && (manual || c.servers.contains(peer)) && !known(s, peer)
            &&& bkt(s, b).entries.dom().len() >= c.bucket_size && bkt(s, b).pending.is_none()
            // [K3-8, failure-log #10] not before the reading that sets it; a zero timeout makes it due at once
            &&& now <= deadline
            &&& s2 == Node { manual: if manual { s.manual.insert(peer) } else { s.manual },
                    ..set_bkt(s, b, Bucket { pending: Some(PendingEntry { peer, connected, deadline }), ..bkt(s, b) }) }
        },
        Step::ApplyPending { bucket, victim } => {
            let bk = bkt(s, bucket);
            match bk.pending {
                Some(pd) => {
                    &&& pd.deadline <= now
                    &&& bk.entries.contains_key(victim) && !bk.entries[victim]
                    &&& s2 == set_bkt(s, bucket,
                            Bucket { entries: bk.entries.remove(victim).insert(pd.peer, pd.connected), pending: None })
                },
                None => false,
            }
        },
        // [K3-8, failure-log #7] the pending candidate takes a free slot: a bucket that lost an entry after the
        // candidate was set has room for it, and no entry is replaced
        Step::JoinPending { bucket } => {
            let bk = bkt(s, bucket);
            match bk.pending {
                Some(pd) => {
                    &&& bk.entries.dom().len() < c.bucket_size
                    &&& s2 == set_bkt(s, bucket, Bucket { entries: bk.entries.insert(pd.peer, pd.connected), pending: None })
                },
                None => false,
            }
        },
        Step::DropPending { bucket } => s2 == set_bkt(s, bucket, Bucket { pending: None, ..bkt(s, bucket) }),
        Step::UpdateStatus { peer, connected } =>
            bkt(s, bucket_of(s.id, peer)).entries.contains_key(peer) && s2 == with_entry(s, peer, connected),
        Step::UpdatePendingStatus { bucket, connected } => match bkt(s, bucket).pending {
            Some(pd) => s2 == set_bkt(s, bucket,
                Bucket { pending: Some(PendingEntry { connected, ..pd }), ..bkt(s, bucket) }),
            None => false,
        },
        Step::RemoveEntry { peer } => {
            let b = bucket_of(s.id, peer);
            s2 == set_bkt(s, b, Bucket { entries: bkt(s, b).entries.remove(peer), ..bkt(s, b) })
        },
        _ => false,
    }
}

// ---------------------------------------------------------------- the invariant

pub open spec fn bucket_ok(c: Config, s: Node, b: nat, bk: Bucket) -> bool {
    &&& forall|p: PeerId| #[trigger] bk.entries.contains_key(p) ==> bucket_of(s.id, p) == b && p != s.id
            && (c.servers.contains(p) || s.manual.contains(p))
    &&& bk.entries.dom().len() <= c.bucket_size
    &&& match bk.pending {
            Some(pd) => bucket_of(s.id, pd.peer) == b && pd.peer != s.id
                && (c.servers.contains(pd.peer) || s.manual.contains(pd.peer)) && !bk.entries.contains_key(pd.peer),
            None => true,
        }
}

pub open spec fn routing_ok(c: Config, s: Node) -> bool {
    forall|b: nat| #[trigger] s.table.contains_key(b) ==> bucket_ok(c, s, b, s.table[b])
}

pub open spec fn routing_inv(c: Config, s: DState) -> bool {
    forall|i: int| 0 <= i < s.nodes.len() ==> routing_ok(c, #[trigger] s.nodes[i])
}

proof fn lemma_bkt_ok(c: Config, s: Node, b: nat)
    requires routing_ok(c, s),
    ensures bucket_ok(c, s, b, bkt(s, b)),
{
    if !s.table.contains_key(b) {
        assert(empty_bucket().entries.dom() =~= Set::<PeerId>::empty());
    }
}

/// Replacing one bucket keeps the invariant when the new bucket is fine and the node's identity
/// and manual set only grow.
proof fn lemma_set_bkt_ok(c: Config, s: Node, s2: Node, b: nat, bk: Bucket)
    requires routing_ok(c, s), bucket_ok(c, s2, b, bk), s2.table == s.table.insert(b, bk), s2.id == s.id,
        s.manual.subset_of(s2.manual),
    ensures routing_ok(c, s2),
{
    assert forall|b2: nat| #[trigger] s2.table.contains_key(b2) implies bucket_ok(c, s2, b2, s2.table[b2]) by {
        if b2 != b {
            let bk2 = s.table[b2];
            assert(bucket_ok(c, s, b2, bk2));
            assert forall|p: PeerId| #[trigger] bk2.entries.contains_key(p) implies bucket_of(s2.id, p) == b2
                && p != s2.id && (c.servers.contains(p) || s2.manual.contains(p)) by {}
        }
    }
}

pub proof fn lemma_node_routing(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>,
    step: Step)
    requires routing_ok(c, s), node_step(c, now, s, s2, recv, sent, step),
    ensures routing_ok(c, s2), s2.id == s.id,
{
    match step {
        Step::Insert { peer, connected } => lemma_insert_ok(c, s, s2, peer, connected, false),
        Step::ManualInsert { peer, connected } => lemma_insert_ok(c, s, s2, peer, connected, true),
        Step::SetPending { peer, connected, deadline, manual } => {
            let b = bucket_of(s.id, peer);
            lemma_bkt_ok(c, s, b);
            let bk = bkt(s, b);
            assert forall|p: PeerId| #[trigger] bk.entries.contains_key(p) implies bucket_of(s2.id, p) == b
                && p != s2.id && (c.servers.contains(p) || s2.manual.contains(p)) by {}
            assert(bucket_ok(c, s2, b, s2.table[b]));
            lemma_set_bkt_ok(c, s, s2, b, s2.table[b]);
        },
        Step::ApplyPending { bucket, victim } => {
            let bk = bkt(s, bucket);
            lemma_bkt_ok(c, s, bucket);
            let pd = bk.pending.unwrap();
            let e2 = bk.entries.remove(victim).insert(pd.peer, pd.connected);
            assert(bk.entries.remove(victim).dom() =~= bk.entries.dom().remove(victim));
            assert(e2.dom() =~= bk.entries.dom().remove(victim).insert(pd.peer));
            assert(!bk.entries.dom().remove(victim).contains(pd.peer));
            assert(bucket_ok(c, s2, bucket, s2.table[bucket]));
            lemma_set_bkt_ok(c, s, s2, bucket, s2.table[bucket]);
        },
        Step::JoinPending { bucket } => {
            let bk = bkt(s, bucket);
            lemma_bkt_ok(c, s, bucket);
            let pd = bk.pending.unwrap();
            assert(bk.entries.insert(pd.peer, pd.connected).dom() =~= bk.entries.dom().insert(pd.peer));
            assert(bucket_ok(c, s2, bucket, s2.table[bucket]));
            lemma_set_bkt_ok(c, s, s2, bucket, s2.table[bucket]);
        },
        Step::DropPending { bucket } => {
            lemma_bkt_ok(c, s, bucket);
            lemma_set_bkt_ok(c, s, s2, bucket, s2.table[bucket]);
        },
        Step::UpdateStatus { peer, connected } => {
            let b = bucket_of(s.id, peer);
            lemma_bkt_ok(c, s, b);
            assert(bkt(s, b).entries.insert(peer, connected).dom() =~= bkt(s, b).entries.dom());
            lemma_set_bkt_ok(c, s, s2, b, s2.table[b]);
        },
        Step::UpdatePendingStatus { bucket, connected } => {
            lemma_bkt_ok(c, s, bucket);
            lemma_set_bkt_ok(c, s, s2, bucket, s2.table[bucket]);
        },
        Step::RemoveEntry { peer } => {
            let b = bucket_of(s.id, peer);
            lemma_bkt_ok(c, s, b);
            let e = bkt(s, b).entries;
            assert(e.remove(peer).dom() =~= e.dom().remove(peer));
            lemma_set_bkt_ok(c, s, s2, b, s2.table[b]);
        },
        _ => {
            assert(s2.table == s.table && s2.manual == s.manual && s2.id == s.id);
        },
    }
}

proof fn lemma_insert_ok(c: Config, s: Node, s2: Node, peer: PeerId, connected: bool, manual: bool)
    requires routing_ok(c, s), insert_ok(c, s, peer),
        manual ==> s2 == (Node { manual: s.manual.insert(peer), ..with_entry(s, peer, connected) }),
        !manual ==> c.servers.contains(peer) && s2 == with_entry(s, peer, connected),
    ensures routing_ok(c, s2), s2.id == s.id,
{
    let b = bucket_of(s.id, peer);
    lemma_bkt_ok(c, s, b);
    let e = bkt(s, b).entries;
    assert(e.insert(peer, connected).dom() =~= e.dom().insert(peer));
    assert(bucket_ok(c, s2, b, s2.table[b]));
    lemma_set_bkt_ok(c, s, s2, b, s2.table[b]);
}

pub proof fn lemma_routing_init(c: Config, s: DState)
    requires init(c, s),
    ensures routing_inv(c, s),
{
    assert forall|i: int| 0 <= i < s.nodes.len() implies routing_ok(c, #[trigger] s.nodes[i]) by {
        assert(s.nodes[i] == init_node(i as nat));
    }
}

pub proof fn lemma_routing_next(c: Config, s: DState, s2: DState, ds: DStep)
    requires routing_inv(c, s), next(c, s, s2, ds),
    ensures routing_inv(c, s2),
{
    if let DStep::Node { p, now, step, recv, sent } = ds {
        lemma_node_routing(c, now, s.nodes[p as int], s2.nodes[p as int], recv, sent, step);
        assert forall|i: int| 0 <= i < s2.nodes.len() implies routing_ok(c, #[trigger] s2.nodes[i]) by {
            if i != p { assert(s2.nodes[i] == s.nodes[i]); }
        }
    }
}

pub proof fn lemma_routing_behavior(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int)
    requires is_behavior(c, b, steps), 0 <= i < b.len(),
    ensures routing_inv(c, b[i]),
    decreases i,
{
    if i == 0 { lemma_routing_init(c, b[0]); }
    else {
        lemma_routing_behavior(c, b, steps, i - 1);
        assert(next(c, b[i - 1], b[(i - 1) + 1], steps[i - 1]));
        lemma_routing_next(c, b[i - 1], b[i], steps[i - 1]);
    }
}

// ---------------------------------------------------------------- the theorems

/// Placement and admission: in every reachable state, every routing-table entry of node `n` sits in
/// its own bucket, is not `n`, and is a server-mode peer or one the application added; every bucket
/// holds at most `k` entries; a pending candidate is a server-mode peer outside the bucket's entries.
pub proof fn theorem_table_placement(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, n: int, bk: nat)
    requires is_behavior(c, b, steps), 0 <= i < b.len(), 0 <= n < b[i].nodes.len(),
        b[i].nodes[n].table.contains_key(bk),
    ensures ({
        let s = b[i].nodes[n];
        let t = s.table[bk];
        &&& forall|p: PeerId| #[trigger] t.entries.contains_key(p) ==> bucket_of(s.id, p) == bk && p != s.id
                && (c.servers.contains(p) || s.manual.contains(p))
        &&& t.entries.dom().len() <= c.bucket_size
        &&& match t.pending {
                Some(pd) => bucket_of(s.id, pd.peer) == bk && pd.peer != s.id
                    && (c.servers.contains(pd.peer) || s.manual.contains(pd.peer)) && !t.entries.contains_key(pd.peer),
                None => true,
            }
    }),
{
    lemma_routing_behavior(c, b, steps, i);
    assert(routing_ok(c, b[i].nodes[n]));
}

/// Retention: a connected entry stays in the table, connected, through every step other than its
/// explicit removal and its own demotion. Automatic replacement (`ApplyPending`) only ever replaces
/// a disconnected entry, so it never displaces a connected one.
pub proof fn theorem_connected_retained(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>,
    sent: Set<Packet>, step: Step, p: PeerId)
    requires
        routing_ok(c, s), node_step(c, now, s, s2, recv, sent, step),
        bkt(s, bucket_of(s.id, p)).entries.contains_key(p), bkt(s, bucket_of(s.id, p)).entries[p],
        match step {
            Step::RemoveEntry { peer } => peer != p,
            Step::UpdateStatus { peer, connected } => peer != p || connected,
            _ => true,
        },
    ensures
        s2.id == s.id,
        bkt(s2, bucket_of(s2.id, p)).entries.contains_key(p),
        bkt(s2, bucket_of(s2.id, p)).entries[p],
{
    lemma_node_routing(c, now, s, s2, recv, sent, step);
    let bp = bucket_of(s.id, p);
    lemma_bkt_ok(c, s, bp);
    match step {
        Step::ApplyPending { bucket, victim } => {
            if bucket == bp {
                let bk = bkt(s, bucket);
                let pd = bk.pending.unwrap();
                assert(victim != p);
                assert(pd.peer != p);
                assert(bk.entries.remove(victim).insert(pd.peer, pd.connected)[p] == bk.entries[p]);
            }
        },
        Step::JoinPending { bucket } => {
            if bucket == bp {
                let pd = bkt(s, bucket).pending.unwrap();
                assert(pd.peer != p);
            }
        },
        Step::Insert { peer, connected } => {
            if bucket_of(s.id, peer) == bp { assert(peer != p); }
        },
        Step::ManualInsert { peer, connected } => {
            if bucket_of(s.id, peer) == bp { assert(peer != p); }
        },
        Step::UpdateStatus { peer, connected } => {},
        Step::RemoveEntry { peer } => {},
        _ => {},
    }
}

/// Reply size (spec, `FIND_NODE`: "the `k` closest Peers"): a valid list of closer peers names as many distinct
/// peers as it is long, and these are either `k` of them or the whole routing table but perhaps the requester.
/// [K3-3, failure-log #11, #12]
pub proof fn theorem_reply_size(c: Config, s: Node, key: Key, closer: Seq<PeerId>, req: PeerId)
    requires closest_reply(c, s, key, closer, req),
    ensures
        closer.to_set().len() == closer.len(),
        closer.len() == c.replication
            || forall|q: PeerId| q != req ==> (#[trigger] in_table(s, q) <==> closer.contains(q)),
{
    closer.unique_seq_to_set();
    if closer.len() != c.replication {
        assert forall|q: PeerId| q != req implies (#[trigger] in_table(s, q) <==> closer.contains(q)) by {
            if closer.contains(q) {
                let i = choose|i: int| 0 <= i < closer.len() && closer[i] == q;
                assert(in_table(s, closer[i]));
            }
        }
    }
}

/// Locality: demoting a peer changes that peer's status and nothing else in the table.
pub proof fn theorem_demotion_local(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>,
    sent: Set<Packet>, peer: PeerId, q: PeerId, b: nat)
    requires node_step(c, now, s, s2, recv, sent, Step::UpdateStatus { peer, connected: false }), q != peer,
    ensures
        bkt(s2, b).entries.contains_key(q) == bkt(s, b).entries.contains_key(q),
        bkt(s, b).entries.contains_key(q) ==> bkt(s2, b).entries[q] == bkt(s, b).entries[q],
        bkt(s2, b).pending == bkt(s, b).pending,
        s2.store == s.store && s2.queries == s.queries && s2.providers == s.providers,
{
}

} // verus!

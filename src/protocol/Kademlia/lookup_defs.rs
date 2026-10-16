//! [K0b] Lookup definitions shared by the node and its theorems (docs/ghost-log/libp2p/roadmap.md §3.2):
//! candidates, their state, what a reply teaches, when a lookup may finish normally, and which peers
//! its result may hold. Source: the libp2p specification, "Peer routing" ("the lookup terminates when
//! the initiator has queried and gotten responses from the k closest nodes it has seen"), and the
//! Kademlia paper §2.3.
use vstd::prelude::*;
use super::types::*;

verus! {

/// A request of this query's current step is a lookup request (to a candidate) rather than a
/// publication: every query but a PUT looks up; an ordinary PUT looks up in its first step only.
pub open spec fn is_lookup(qr: Query) -> bool {
    match qr.kind { QueryKind::Put { targets, .. } => targets.is_none() && qr.step == 0, _ => true }
}

/// A request that contacts a lookup candidate (as opposed to a publication).
pub open spec fn lookup_kind(k: RequestKind) -> bool {
    !(k is Put)
}

/// The number of closest peers a FIND_NODE query asks for.
pub open spec fn find_count(qr: Query) -> nat {
    match qr.kind { QueryKind::FindNode { count, .. } => count, _ => 0 }
}

pub open spec fn target_key(qr: Query) -> Key {
    match qr.kind {
        QueryKind::FindNode { key, .. } => key,
        QueryKind::Get { key } => key,
        QueryKind::GetProviders { key } => key,
        QueryKind::Put { record, .. } => record.key,
    }
}

pub open spec fn resolved(x: Cand) -> bool {
    x == Cand::Succeeded || x == Cand::Failed || x == Cand::Unresponsive
}

pub open spec fn succeeded(cands: Map<PeerId, Cand>) -> Set<PeerId> {
    cands.dom().filter(|p: PeerId| cands[p] == Cand::Succeeded)
}

pub open spec fn succeeded_within(cands: Map<PeerId, Cand>, key: Key, d: nat) -> Set<PeerId> {
    cands.dom().filter(|p: PeerId| cands[p] == Cand::Succeeded && dist(key, p) <= d)
}

/// The number of members of `s` strictly closer to `key` than `p`.
pub open spec fn rank(s: Set<PeerId>, key: Key, p: PeerId) -> nat {
    s.filter(|q: PeerId| dist(key, q) < dist(key, p)).len()
}

pub open spec fn succeeded_closer(cands: Map<PeerId, Cand>, key: Key, p: PeerId) -> Set<PeerId> {
    cands.dom().filter(|q: PeerId| cands[q] == Cand::Succeeded && dist(key, q) < dist(key, p))
}

/// `p` answered and fewer than `k` answered peers are strictly closer: a publication target.
pub open spec fn among_closest(cands: Map<PeerId, Cand>, k: nat, key: Key, p: PeerId) -> bool {
    &&& cands.contains_key(p) && cands[p] == Cand::Succeeded
    &&& succeeded_closer(cands, key, p).len() < k
}

/// A lookup may finish normally: every candidate is resolved, or there is a distance within which
/// at least `k` candidates answered and every candidate is resolved.
pub open spec fn ready(cands: Map<PeerId, Cand>, k: nat, key: Key) -> bool {
    (forall|p: PeerId| #[trigger] cands.contains_key(p) ==> resolved(cands[p]))
    || exists|d: nat| #[trigger] succeeded_within(cands, key, d).len() >= k
        && forall|p: PeerId| #[trigger] cands.contains_key(p) && dist(key, p) <= d ==> resolved(cands[p])
}

/// `peers` is the result of the lookup: the answered peers with fewer than `k` answered peers closer.
/// (With distinct distances, as XOR distances to one target are, this is the `min(k, answered)`
/// closest answered peers.)
pub open spec fn closest_set(cands: Map<PeerId, Cand>, k: nat, key: Key, peers: Set<PeerId>) -> bool {
    let succ = succeeded(cands);
    peers == succ.filter(|p: PeerId| rank(succ, key, p) < k)
}

/// A request to candidate `peer` is out.
pub open spec fn contact(qr: Query, peer: PeerId) -> Query {
    Query { cands: qr.cands.insert(peer, Cand::Waiting), ..qr }
}

/// What a reply from `src` with closer peers `closer` teaches the lookup: `src` answered, and every
/// closer peer that is new and not the node itself becomes a candidate referred by `src`. [K7-2] With disjoint
/// paths, the path that contacted `src` learns the same way, and every other path waiting for `src` learns only that
/// it answered; a finished path changes no more.
pub open spec fn learn(qr: Query, src: PeerId, closer: Seq<PeerId>, me: PeerId) -> Query {
    let dom = qr.cands.dom().union(closer.to_set().remove(me));
    Query {
        cands: Map::new(dom, |p: PeerId| if p == src { Cand::Succeeded }
            else if qr.cands.contains_key(p) { qr.cands[p] } else { Cand::NotContacted }),
        referrer: Map::new(dom, |p: PeerId| if qr.referrer.contains_key(p) { qr.referrer[p] } else { Some(src) }),
        replies: qr.replies.insert(src, closer),
        paths: if is_disjoint(qr) { learn_paths(qr, src, closer, me) } else { qr.paths },
        ..qr
    }
}

/// A request to `src` failed. [K7-2] Every path waiting for `src` learns it.
pub open spec fn failed(qr: Query, src: PeerId) -> Query {
    if qr.cands.contains_key(src) {
        Query { cands: qr.cands.insert(src, Cand::Failed),
            paths: if is_disjoint(qr) { outcome_paths(qr.paths, src, Cand::Failed) } else { qr.paths }, ..qr }
    } else { qr }
}

// ---------------------------------------------------------------- [K7-2] disjoint paths

/// The lookup runs disjoint paths (S/Kademlia).
pub open spec fn is_disjoint(qr: Query) -> bool { qr.paths.len() > 0 }

/// A path waiting for `src` (not finished) takes outcome `o`; otherwise it is unchanged.
pub open spec fn path_outcome(pa: Path, src: PeerId, o: Cand) -> Path {
    if !pa.done && pa.cands.contains_key(src) && awaiting_cand(pa.cands[src]) {
        Path { cands: pa.cands.insert(src, o), ..pa }
    } else { pa }
}

/// The candidate is waited for (`Waiting`, or `Unresponsive`: timed out, its reply still accepted).
pub open spec fn awaiting_cand(x: Cand) -> bool { x == Cand::Waiting || x == Cand::Unresponsive }

pub open spec fn outcome_paths(ps: Seq<Path>, src: PeerId, o: Cand) -> Seq<Path> {
    Seq::new(ps.len(), |i: int| path_outcome(ps[i], src, o))
}

/// The path that contacted `src` learns its closer peers, as an ordinary lookup does (if it has not finished).
pub open spec fn path_learn(pa: Path, src: PeerId, closer: Seq<PeerId>, me: PeerId) -> Path {
    if pa.done { pa } else {
        let dom = pa.cands.dom().union(closer.to_set().remove(me));
        Path {
            cands: Map::new(dom, |p: PeerId| if p == src { Cand::Succeeded }
                else if pa.cands.contains_key(p) { pa.cands[p] } else { Cand::NotContacted }),
            referrer: Map::new(dom, |p: PeerId| if pa.referrer.contains_key(p) { pa.referrer[p] } else { Some(src) }),
            done: false,
        }
    }
}

pub open spec fn learn_paths(qr: Query, src: PeerId, closer: Seq<PeerId>, me: PeerId) -> Seq<Path> {
    Seq::new(qr.paths.len(), |i: int| if qr.owner.contains_key(src) && i == qr.owner[src] {
        path_learn(qr.paths[i], src, closer, me) } else { path_outcome(qr.paths[i], src, Cand::Succeeded) })
}

/// `p` is in the result of a path: answered, with fewer than `k` answered peers of the path closer.
pub open spec fn in_closest(cands: Map<PeerId, Cand>, k: nat, key: Key, p: PeerId) -> bool {
    let succ = succeeded(cands);
    succ.contains(p) && rank(succ, key, p) < k
}

/// The result of a lookup with disjoint paths: the union of the paths' results (the code merges them, closest first,
/// without duplicates).
pub open spec fn paths_result(qr: Query, k: nat, key: Key, peers: Set<PeerId>) -> bool {
    forall|p: PeerId| #[trigger] peers.contains(p) <==> exists|i: int| 0 <= i < qr.paths.len()
        && in_closest(#[trigger] qr.paths[i].cands, k, key, p)
}

} // verus!

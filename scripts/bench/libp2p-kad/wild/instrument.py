#!/usr/bin/env python3
"""[K8-3] A copy of upstream rust-libp2p whose kad crate logs (counts) the trigger conditions of KAD-01, KAD-02,
KAD-16 and KAD-18 as they occur; nothing it decides changes. Usage: instrument.py UPSTREAM OUT"""
import shutil, subprocess, sys
from pathlib import Path
up, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)
subprocess.run(["rsync", "-a", "--delete", "--exclude", ".git", "--exclude", "target", f"{up}/", f"{out}/"], check=True)
k = out / "protocols/kad/src"
here = Path(__file__).resolve().parent
shutil.copy(here / "wild.rs", k / "wild.rs")
def patch(rel, old, new, count=1):
    p = k / rel; s = p.read_text()
    assert s.count(old) == count, (rel, old[:60], s.count(old))
    p.write_text(s.replace(old, new))
patch("lib.rs", "mod record;\n", "mod record;\npub mod wild; // [K8-3] log-only counters\n")
s = (k / "query/peers/closest.rs").read_text()
s += '''
// [K8-3] read-only: a peer's state in the iterator
impl ClosestPeersIter {
    pub(crate) fn wild_state(&self, peer: &PeerId) -> u8 {
        let d = self.target.distance(&Key::from(*peer));
        match self.closest_peers.get(&d) {
            Some(p) => match p.state {
                PeerState::NotContacted => b'N', PeerState::Waiting(_) => b'W', PeerState::Unresponsive => b'U',
                PeerState::Succeeded => b'S', PeerState::Failed => b'F',
            },
            None => b'-',
        }
    }
}
'''
(k / "query/peers/closest.rs").write_text(s)
s = (k / "query.rs").read_text()
s += '''
// [K8-3] read-only
impl Query {
    pub(crate) fn wild_state(&self, peer: &PeerId) -> u8 {
        match &self.peers.peer_iter { QueryPeerIter::Closest(i) => i.wild_state(peer), _ => b'?' }
    }
}
'''
(k / "query.rs").write_text(s)
patch("query.rs", "    pub(crate) fn continue_fixed<I>(&mut self, id: QueryId, peers: I, info: QueryInfo)\n    where\n        I: IntoIterator<Item = PeerId>,\n    {\n",
      "    pub(crate) fn continue_fixed<I>(&mut self, id: QueryId, peers: I, info: QueryInfo)\n    where\n        I: IntoIterator<Item = PeerId>,\n    {\n        crate::wild::phase_bump(id); // [K8-3]\n")
s = (k / "query.rs").read_text()
i = s.index("    pub(crate) fn continue_iter_closest<T, I>(")
j = s.index("    {\n", i) + len("    {\n")
s = s[:j] + "        crate::wild::phase_bump(id); // [K8-3]\n" + s[j:]
(k / "query.rs").write_text(s)
patch("behaviour.rs", "                        let event = query.info.to_request(query.id());\n",
      "                        let event = query.info.to_request(query.id());\n                        crate::wild::sent(query.id(), peer_id); // [K8-3]\n")
patch("behaviour.rs", "        event: THandlerOutEvent<Self>,\n    ) {\n        match event {\n",
      "        event: THandlerOutEvent<Self>,\n    ) {\n        self.wild_observe(&source, &event); // [K8-3]\n        match event {\n")
patch("behaviour.rs", "        let Some(peer_id) = peer_id else { return };\n\n        match error {\n",
      "        let Some(peer_id) = peer_id else { return };\n        crate::wild::forget_peer(peer_id); // [K8-3]\n\n        match error {\n")
patch("behaviour.rs", "        self.connections.remove(&connection_id);\n\n        if remaining_established == 0 {\n",
      "        self.connections.remove(&connection_id);\n\n        if remaining_established == 0 {\n            crate::wild::forget_peer(peer_id); // [K8-3]\n")
s = (k / "behaviour.rs").read_text()
s += '''
// [K8-3] read-only observation of a response or a request error
impl<TStore> Behaviour<TStore>
where
    TStore: RecordStore + Send + 'static,
{
    fn wild_observe(&self, source: &PeerId, event: &HandlerEvent) {
        use crate::wild::{bump, bump_by};
        let (qid, kind) = match event {
            HandlerEvent::FindNodeRes { query_id, .. } => (*query_id, 0),
            HandlerEvent::GetProvidersRes { query_id, .. } => (*query_id, 1),
            HandlerEvent::GetRecordRes { query_id, .. } => (*query_id, 2),
            HandlerEvent::PutRecordRes { query_id, .. } => (*query_id, 3),
            HandlerEvent::QueryError { query_id, .. } => (*query_id, 4),
            _ => return,
        };
        bump(if kind == 4 { "request_errors" } else { "responses" });
        let old = crate::wild::answered(qid, *source);
        let Some(q) = self.queries.get(&qid) else {
            bump("for_a_query_no_longer_in_the_pool");
            return;
        };
        let st = q.wild_state(source);
        if kind == 4 { return; }
        // KAD-02: the oldest request to the source still out is of an earlier phase, and the current phase waits for it
        if let Some(ph) = old {
            if ph < crate::wild::phase(qid) {
                bump("kad02_reply_with_an_earlier_phase_request_out");
                if st == b'W' { bump("kad02_taken_by_the_current_phase") }
            }
        }
        // KAD-18: a reply from a peer the query counts as failed
        if st == b'F' {
            bump("kad18_reply_from_a_failed_peer");
            let reports = match event {
                HandlerEvent::GetRecordRes { record, .. } => record.is_some(),
                HandlerEvent::GetProvidersRes { provider_peers, .. } => !provider_peers.is_empty(),
                _ => false,
            };
            if reports { bump("kad18_reported_to_the_application") }
        }
        // KAD-01: a reply of another kind than the request, a record for another key, an echo of another key or value
        let expected = match &q.info {
            QueryInfo::GetRecord { .. } => Some(2),
            QueryInfo::GetProviders { .. } => Some(1),
            QueryInfo::GetClosestPeers { .. } | QueryInfo::Bootstrap { .. } => Some(0),
            QueryInfo::PutRecord { phase: PutRecordPhase::GetClosestPeers, .. } => Some(0),
            QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. } => Some(3),
            QueryInfo::AddProvider { phase: AddProviderPhase::GetClosestPeers, .. } => Some(0),
            QueryInfo::AddProvider { .. } => None,
        };
        if let Some(e) = expected {
            if e != kind { bump("kad01_reply_of_another_kind") }
        }
        if let (HandlerEvent::GetRecordRes { record: Some(r), .. }, QueryInfo::GetRecord { key, .. }) = (event, &q.info) {
            if &r.key != key { bump("kad01_record_for_another_key") }
        }
        if let (HandlerEvent::PutRecordRes { key, value, .. }, QueryInfo::PutRecord { record, .. }) = (event, &q.info) {
            if key != &record.key || value != &record.value { bump("kad01_put_echo_mismatch") }
        }
        // KAD-16: providers that are not among the reply's closer peers become lookup candidates
        if let HandlerEvent::GetProvidersRes { closer_peers, provider_peers, .. } = event {
            bump("kad16_get_providers_replies");
            let me = self.kbuckets.local_key().preimage();
            let extra = provider_peers.iter().filter(|p| &p.node_id != me
                && !closer_peers.iter().any(|c| c.node_id == p.node_id)).count();
            if extra > 0 { bump("kad16_replies_whose_providers_become_candidates") }
            bump_by("kad16_providers_learned_as_candidates", extra as u64);
        }
    }
}
'''
(k / "behaviour.rs").write_text(s)
print("instrumented:", out)

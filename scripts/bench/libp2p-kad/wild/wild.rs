//! [K8-3] Log-only counters for the in-the-wild trigger counts (scripts/bench/libp2p-kad/wild/). Added to a copy of
//! upstream's kad crate by instrument.py; nothing the crate decides reads them.
use std::{collections::{BTreeMap, HashMap}, sync::Mutex};

use libp2p_identity::PeerId;

use crate::QueryId;

static COUNTS: Mutex<BTreeMap<&'static str, u64>> = Mutex::new(BTreeMap::new());
static PHASE: Mutex<Option<HashMap<QueryId, u32>>> = Mutex::new(None);
static OUT: Mutex<Option<HashMap<(QueryId, PeerId), Vec<u32>>>> = Mutex::new(None);

pub(crate) fn bump_by(name: &'static str, n: u64) {
    *COUNTS.lock().unwrap().entry(name).or_insert(0) += n;
}
pub(crate) fn bump(name: &'static str) { bump_by(name, 1) }

/// The query's phase number: how many times it was continued under its identifier.
pub(crate) fn phase(q: QueryId) -> u32 {
    PHASE.lock().unwrap().get_or_insert_with(HashMap::new).get(&q).copied().unwrap_or(0)
}
pub(crate) fn phase_bump(q: QueryId) {
    *PHASE.lock().unwrap().get_or_insert_with(HashMap::new).entry(q).or_insert(0) += 1;
    bump("phase_continuations");
}
/// A request of query `q` to `p`, in the query's current phase.
pub(crate) fn sent(q: QueryId, p: PeerId) {
    let ph = phase(q);
    OUT.lock().unwrap().get_or_insert_with(HashMap::new).entry((q, p)).or_default().push(ph);
    bump("requests_sent");
}
/// A response or error of query `q` from `p`: the phase of the oldest request to `p` still out, which it is taken to
/// answer (responses per peer and query are assumed to come back in order).
pub(crate) fn answered(q: QueryId, p: PeerId) -> Option<u32> {
    let mut g = OUT.lock().unwrap();
    let v = g.get_or_insert_with(HashMap::new).get_mut(&(q, p))?;
    if v.is_empty() { return None; }
    Some(v.remove(0))
}
/// The counters, one per line.
pub fn report() -> String {
    COUNTS.lock().unwrap().iter().map(|(k, v)| format!("WILD {k}={v}\n")).collect()
}

/// A dial to `p` failed or its last connection closed: its outstanding requests are forgotten (a request that never
/// left, or whose connection is gone, must not be taken for the one a later reply answers; conservative for KAD-02).
pub(crate) fn forget_peer(p: PeerId) {
    if let Some(m) = OUT.lock().unwrap().as_mut() {
        m.retain(|(_, peer), _| *peer != p);
    }
}

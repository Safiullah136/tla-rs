//! [A16 2026-10-17] The coupling of the kad node port: the clauses of the handler-boundary invariant
//! `inv` (`behaviour.rs`, where it stays because it reads the behaviour's private fields) that are
//! predicates over the pool, the routing table and the store. The queries as the spec's and the
//! facts the lookups keep (`query_inv`, `queries_view`, `puts_ok`, `waits_ok`, `announce_ok`,
//! `boot_ok`), the routing table as the spec's and its live copy (`table_inv`, `table_of`, `live_ok`),
//! the store's own provider records (`own_ok`). Spec functions only; the lemmas about them stay in
//! `behaviour.rs`, which re-exports these names. The index: `docs/ghost-log/libp2p/audit-surface.md`.
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::protocol::Kademlia::{types as spec, node as snode, ghost_log as gl};
#[allow(unused_imports)]
use crate::ports::kad::shims::libp2p_identity::PeerId;
#[allow(unused_imports)]
use crate::ports::kad::surface::views::peer_rank;
#[allow(unused_imports)]
use crate::ports::kad::{
    addresses::Addresses,
    bootstrap,
    kbucket::{self, KBucketsTable},
    query::{Query, QueryId, QueryPool},
    record::ProviderRecord,
};
#[allow(unused_imports)]
use crate::ports::kad::behaviour::*;
#[allow(unused_imports)]
use crate::ports::kad::surface::transport::queue_ok_seq;
#[allow(unused_imports)]
use crate::ports::kad::surface::views::*;

verus! {

/// [port, K3] The node's own provider records never expire (`start_providing` stores them without a deadline and
/// `provider_received` refuses a record naming the node), so expiring a provider record never touches `provided`.
/// Opaque.
#[verifier::opaque]
pub(crate) open spec fn own_ok(pv: Map<(spec::Key, spec::PeerId), ProviderRecord>, id: spec::PeerId) -> bool {
    forall|k: spec::Key| #[trigger] pv.contains_key((k, id)) ==> pv[(k, id)].expires is None
}

/// [port, K3] The acknowledgements of a query: the peers a PUT's second phase has stored the record at.
pub(crate) open spec fn acks_of(info: QueryInfo) -> Set<spec::PeerId> {
    match info {
        QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { success, .. }, .. } =>
            success@.map_values(|p: PeerId| peer_rank(p)).to_set(),
        _ => Set::empty(),
    }
}

/// [port, K3] A query of the pool as the spec's (coupling.md §9 D2): its candidates while it looks up, its
/// acknowledgements; the rest is ghost.
pub(crate) open spec fn query_view(pq: Query, mq: spec::Query) -> spec::Query {
    spec::Query { cands: if pq.looks_up() { pq.cands() } else { mq.cands }, acks: acks_of(pq.spec_info()),
        // [port, K7-2] a disjoint lookup's paths: each path's candidates and end, how each candidate was learned (ghost)
        paths: if pq.is_disjoint() { Seq::new(pq.npaths(), |i: int| spec::Path { cands: pq.path_cands(i),
            referrer: mq.paths[i].referrer, done: pq.path_done(i) }) } else { mq.paths },
        owner: if pq.is_disjoint() { pq.owner() } else { mq.owner },
        ..mq }
}

/// [port, K3] A pool query and its ghost record agree (coupling.md §10): [K7-1] a bootstrap phase is a node lookup; a
/// closest-peers lookup is for its target's key; a publication's quorum and record are its info's (E3); the query
/// is active, unless it is a provider publication's second phase, whose spec query has ended (D3).
pub(crate) open spec fn pq_ok(pq: Query, mq: spec::Query) -> bool {
    // [port, K7-2] a disjoint lookup has the spec's paths, one per path of the code; a path that has finished is ready
    // (in the gate's scope only `next` finishes a lookup's path: `finish` and `try_finish` are not called on a lookup)
    // (a publication's second phase keeps its lookup's record, paths included: the spec publishes to their results)
    &&& pq.looks_up() ==> pq.is_disjoint() == (mq.paths.len() > 0)
    &&& (pq.looks_up() || pq.spec_info() is PutRecord) ==> pq.spec_phase() == mq.step // [fix, KAD-02, KAD-01] a lookup's,
                                                                                      // a record publication's phase is its step
    &&& pq.is_disjoint() ==> mq.paths.len() == pq.npaths()
    &&& paths_ready(pq)
    // [port, K7-1] a bootstrap phase is a node lookup of its iterator's target, for the replication parameter's number
    // of peers (coupling.md §15 B3)
    &&& (pq.spec_info() is Bootstrap ==> pq.looks_up() && mq.kind == (spec::QueryKind::FindNode {
            key: crate::ports::kad::surface::views::key_of_kb(pq.spec_target()), count: pq.spec_num_results() }))
    &&& (pq.spec_info() matches QueryInfo::Bootstrap { step, .. } ==> !step.last) // [port, K7-1] `step.next()` asserts it
    &&& (pq.spec_info() matches QueryInfo::Bootstrap { peer, .. }
            ==> crate::ports::kad::surface::views::key_of(crate::ports::kad::shims::libp2p_identity::peer_bytes(peer)) == crate::ports::kad::surface::views::key_of_kb(pq.spec_target()))
    &&& (pq.spec_info() matches QueryInfo::GetClosestPeers { num_results, .. } ==> mq.kind == (spec::QueryKind::FindNode {
            key: crate::ports::kad::surface::views::key_of_kb(pq.spec_target()), count: num_results.get() as nat })
            && pq.looks_up() && pq.spec_num_results() == num_results.get() as nat)
    &&& (pq.spec_info() matches QueryInfo::GetClosestPeers { key, .. }
            ==> crate::ports::kad::surface::views::key_of(key@) == crate::ports::kad::surface::views::key_of_kb(pq.spec_target()))
    &&& match pq.spec_info() {
            QueryInfo::PutRecord { record, quorum, .. } => mq.required == quorum.get() as nat
                && (mq.kind matches spec::QueryKind::Put { record: r, .. }
                    && r == crate::ports::kad::surface::views::record_view(record, (r.origin, r.hops))),
            _ => !(mq.kind is Put),
        }
    &&& mq.active || (pq.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. })
    // a publication's acknowledging peers are listed once each (the spec's acknowledgements are a set; the response
    // arm that adds to the list keeps this, K3-5)
    &&& (pq.spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { success, .. }, .. } ==> success@.no_duplicates())
    // a publication that has met its quorum is finished (the response arm calls `try_finish`, K3-5)
    &&& (pq.spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { success, .. }, quorum, .. }
            ==> (success@.len() >= quorum.get() ==> pq.spec_finished()))
    // the code looks up exactly when the spec does (a provider publication's second phase is no spec query, D3); a
    // lookup's target is the spec query's key; a publication to chosen destinations publishes to those only
    &&& (pq.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. })
            || pq.looks_up() == crate::protocol::Kademlia::lookup_defs::is_lookup(mq)
    &&& pq.looks_up() ==> crate::ports::kad::surface::views::key_of_kb(pq.spec_target()) == crate::protocol::Kademlia::lookup_defs::target_key(mq)
    // a lookup is in its first step (only a publication's lookup ends a step without finishing, and then publishes; K3-5;
    // [K7-1] a bootstrap's later phases are later steps)
    &&& pq.looks_up() && !(pq.spec_info() is Bootstrap) ==> mq.step == 0
    &&& (mq.kind matches spec::QueryKind::Put { targets: Some(t), .. }
            ==> forall|p: PeerId| #[trigger] pq.members().contains(p) ==> t.contains(peer_rank(p)))
    // a publication's first phase is the lookup of an ordinary publication; its second phase publishes
    &&& (pq.spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::GetClosestPeers, .. }
            ==> pq.looks_up() && (mq.kind matches spec::QueryKind::Put { targets: None, .. }))
    &&& (pq.spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. } ==> !pq.looks_up())
    // a publication's second phase is in its publication step: the second step of an ordinary publication, the first of a
    // publication to chosen destinations (K3-5b)
    &&& (pq.spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. }
            ==> (mq.kind matches spec::QueryKind::Put { targets, .. } && mq.step == (if targets is None { 1nat } else { 0nat })))
    &&& (pq.spec_info() matches QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { .. }, .. } ==> !pq.looks_up())
    // the keys of the infos are the spec queries'
    &&& (pq.spec_info() matches QueryInfo::GetRecord { key, .. } ==> mq.kind == (spec::QueryKind::Get { key: crate::ports::kad::surface::views::key_view(key) }))
    // a lookup's progress step is not the last (the response arms take the next one, K3-5)
    &&& (pq.spec_info() matches QueryInfo::GetRecord { step, .. } ==> !step.last)
    &&& (pq.spec_info() matches QueryInfo::GetProviders { step, .. } ==> !step.last)
    &&& (pq.spec_info() matches QueryInfo::GetProviders { key, .. }
            ==> mq.kind == (spec::QueryKind::GetProviders { key: crate::ports::kad::surface::views::key_view(key) }))
    &&& (pq.spec_info() matches QueryInfo::AddProvider { key, .. }
            ==> (mq.kind matches spec::QueryKind::FindNode { key: k, .. } && k == crate::ports::kad::surface::views::key_view(key)))
}

/// [port, K7-2] Every finished path of a disjoint lookup is ready.
pub(crate) open spec fn paths_ready(pq: Query) -> bool {
    pq.is_disjoint() ==> forall|i: int| 0 <= i < pq.npaths() && #[trigger] pq.path_done(i)
        ==> crate::protocol::Kademlia::lookup_defs::ready(pq.path_cands(i), pq.spec_num_results(),
            crate::ports::kad::surface::views::key_of_kb(pq.spec_target()))
}

/// [port, K3-5] A publication's second phase in the pool puts to each target once (`FixedPeersIter` emits each peer once,
/// and a PUT_VALUE request leaves only for the target just emitted): its PUT_VALUE requests went to emitted targets,
/// distinct ones; a pending one goes to a target that has not acknowledged; the acknowledging targets were emitted.
/// (A query's PUT_VALUE requests are all of its second phase: its first phase looks up.) Opaque.
#[verifier::opaque]
#[verifier::prophetic]
pub(crate) open spec fn puts_ok(pool: QueryPool, pending: Map<nat, spec::Request>, issued: Map<nat, spec::Request>) -> bool {
    forall|q: QueryId| #[trigger] pool.pool().contains_key(q)
        && (pool.pool()[q].spec_info() matches QueryInfo::PutRecord { phase: PutRecordPhase::PutRecord { .. }, .. })
        ==> put_targets_ok(pool.pool()[q], q.idx(), pending, issued)
}

/// [port, K3-5] `puts_ok` for one publication `pq`, the spec's query `m`.
#[verifier::prophetic]
pub(crate) open spec fn put_targets_ok(pq: Query, m: nat, pending: Map<nat, spec::Request>, issued: Map<nat, spec::Request>) -> bool {
    let em = pq.emitted().map(|p: PeerId| peer_rank(p));
    &&& acks_of(pq.spec_info()).subset_of(em)
    &&& forall|seq: nat| #[trigger] issued.contains_key(seq) && issued[seq].query == m && issued[seq].kind is Put
            ==> em.contains(issued[seq].peer)
    &&& forall|s1: nat, s2: nat| #[trigger] issued.contains_key(s1) && #[trigger] issued.contains_key(s2) && s1 != s2
            && issued[s1].query == m && issued[s1].kind is Put && issued[s2].query == m && issued[s2].kind is Put
            ==> issued[s1].peer != issued[s2].peer
    &&& forall|seq: nat| #[trigger] pending.contains_key(seq) && pending[seq].query == m && pending[seq].kind is Put
            ==> !acks_of(pq.spec_info()).contains(pending[seq].peer)
}

/// [port, K3-4b] A lookup in the pool that has not finished has, for each candidate it waits for (waiting or timed out),
/// a pending lookup request to that candidate (coupling.md §12 C3). Opaque.
#[verifier::opaque]
#[verifier::prophetic]
pub(crate) open spec fn waits_ok(pool: QueryPool, pending: Map<nat, spec::Request>) -> bool {
    forall|q: QueryId| #[trigger] pool.pool().contains_key(q) ==> waits_q(pool.pool()[q], q.idx(), pending)
}

/// [port, K3-4b] `waits_ok` for one query `pq`, the spec's query `m`.
#[verifier::prophetic]
pub(crate) open spec fn waits_q(pq: Query, m: nat, pending: Map<nat, spec::Request>) -> bool {
    pq.looks_up() && !pq.spec_finished() ==> forall|p: spec::PeerId| #[trigger] pq.cands().contains_key(p)
        && crate::protocol::Kademlia::lookup::awaiting(pq.cands()[p]) ==> has_req(pending, m, p)
}

/// [port, K3-4b] A pending lookup request of query `m` to `p`.
pub(crate) open spec fn has_req(pending: Map<nat, spec::Request>, m: nat, p: spec::PeerId) -> bool {
    exists|seq: nat| #[trigger] pending.contains_key(seq) && pending[seq].query == m && pending[seq].peer == p
        && crate::protocol::Kademlia::lookup_defs::lookup_kind(pending[seq].kind)
}

/// [port, K3] Every provider announcement in the pool names the node itself (`query_finished` takes the local peer
/// as the provider). Opaque.
#[verifier::opaque]
pub(crate) open spec fn announce_ok(pool: QueryPool, me: PeerId) -> bool {
    forall|q: QueryId| #[trigger] pool.pool().contains_key(q) ==> announced(pool.pool()[q].spec_info(), me)
}

/// [port, K3] What `announce_ok` asks of one query: a provider announcement names the node; [port, K7-1] a bootstrap's
/// first phase looks up the node's own identity (`query_finished`'s `debug_assert_eq!`).
pub(crate) open spec fn announced(info: QueryInfo, me: PeerId) -> bool {
    match info {
        QueryInfo::AddProvider { phase: AddProviderPhase::AddProvider { provider_id, .. }, .. } => provider_id == me,
        QueryInfo::Bootstrap { peer, remaining: None, .. } => peer == me,
        _ => true,
    }
}

/// [port, K3] The spec's queries: the pool's, and the ghost record of those the pool has removed.
pub(crate) open spec fn queries_view(pool: QueryPool, meta: Map<spec::QueryId, spec::Query>) -> Map<spec::QueryId, spec::Query> {
    Map::new(meta.dom(), |m: spec::QueryId| match pool.at(m) { Some(pq) => query_view(pq, meta[m]), None => meta[m] })
}

/// [ghost-mirrors] Reading a query record through a pool query twice is reading it once.
pub(crate) proof fn lemma_query_view_idem(pq: Query, mq: spec::Query)
    ensures query_view(pq, query_view(pq, mq)) == query_view(pq, mq),
{
    let v = query_view(pq, mq);
    if pq.is_disjoint() {
        assert(query_view(pq, v).paths =~= v.paths);
    }
}

/// [ghost-mirrors] The pool's reading of the query records is idempotent.
pub(crate) proof fn lemma_queries_view_idem(pool: QueryPool, meta: Map<spec::QueryId, spec::Query>)
    ensures queries_view(pool, queries_view(pool, meta)) == queries_view(pool, meta),
{
    let v = queries_view(pool, meta);
    assert forall|m: spec::QueryId| #[trigger] v.contains_key(m) implies queries_view(pool, v)[m] == v[m] by {
        if let Some(pq) = pool.at(m) { lemma_query_view_idem(pq, meta[m]); }
    }
    assert(queries_view(pool, v) =~= v);
}

/// [ghost-mirrors] The queries' invariant holds of the pool's reading of the records it holds of: what it asks of a
/// pool query's record the reading keeps (the paths' number, step, kind, quorum, activity), or reads from the pool.
pub(crate) proof fn lemma_query_inv_norm(pool: QueryPool, meta: Map<spec::QueryId, spec::Query>, c: spec::Config)
    requires query_inv(pool, meta, c),
    ensures query_inv(pool, queries_view(pool, meta), c),
{
    reveal(query_inv);
    let v = queries_view(pool, meta);
    assert forall|m: spec::QueryId| #[trigger] meta.contains_key(m) implies #[trigger] v.contains_key(m) && m < pool.spec_next_id() by {}
    assert forall|m: spec::QueryId| #[trigger] pool.at(m) is Some implies v.contains_key(m) && pq_ok(pool.at(m).unwrap(), v[m])
        && publishes_among_closest(pool.at(m).unwrap(), v[m], c) by {
        let pq = pool.at(m).unwrap();
        let mq = meta[m];
        let vq = query_view(pq, mq);
        pq.lemma_disjoint_looks_up();
        assert(v[m] == vq);
        assert(pq_ok(pq, mq) && publishes_among_closest(pq, mq, c));
        // the reading keeps the record's step, kind, quorum and activity, and the paths' number
        assert(vq.step == mq.step && vq.kind == mq.kind && vq.required == mq.required && vq.active == mq.active);
        assert(vq.paths.len() == mq.paths.len());
        if !pq.looks_up() {
            assert(vq.cands == mq.cands);
            assert(vq.paths == mq.paths);
        }
        assert(pq_ok(pq, vq));
        assert(publishes_among_closest(pq, vq, c));
    }
}

/// [port, K3] The queries (K3-6): the pool is well formed; every query the spec
/// knows is older than the next identifier; every pool query has a ghost record it agrees with (`pq_ok`). An active
/// query the pool no longer holds is one whose end the behaviour is about to log (K3-6d: the pool removed it, its
/// view frozen in the ghost record). Opaque.
#[verifier::opaque]
#[verifier::prophetic]
pub(crate) open spec fn query_inv(pool: QueryPool, meta: Map<spec::QueryId, spec::Query>, c: spec::Config) -> bool {
    &&& pool.wf()
    &&& c.replication == pool.spec_config().replication_factor.get() as nat
    &&& forall|m: spec::QueryId| #[trigger] meta.contains_key(m) ==> m < pool.spec_next_id()
    &&& forall|m: spec::QueryId| #[trigger] pool.at(m) is Some ==> meta.contains_key(m) && pq_ok(pool.at(m).unwrap(), meta[m])
            // a lookup in the pool has not finished (the pool returns it when it does; K3-5: every lookup, not only a
            // closest-peers query)
            && (pool.at(m).unwrap().looks_up() ==> !pool.at(m).unwrap().spec_finished())
            // an ordinary publication publishes to peers among the closest its lookup found (D4)
            && publishes_among_closest(pool.at(m).unwrap(), meta[m], c)
            // a lookup other than a closest-peers query aims at the replication parameter
            && (pool.at(m).unwrap().looks_up() && !(pool.at(m).unwrap().spec_info() is GetClosestPeers)
                ==> pool.at(m).unwrap().spec_num_results() == c.replication)
}

/// [port, K7-1] The pool's bootstrap queries.
pub(crate) open spec fn boot_set(pool: QueryPool) -> Set<QueryId> {
    pool.pool().dom().filter(|q: QueryId| pool.pool()[q].spec_info() is Bootstrap)
}

/// [port, K7-1] The status counts every bootstrap query of the pool as running (its `on_finish` asserts one is).
#[verifier::opaque]
pub(crate) open spec fn boot_ok(pool: QueryPool, st: bootstrap::Status) -> bool {
    boot_set(pool).finite() && boot_set(pool).len() <= st.requests()
}

/// [port, K3] An ordinary publication's second phase publishes to peers among the closest its lookup found (D4).
pub(crate) open spec fn publishes_among_closest(pq: Query, mq: spec::Query, c: spec::Config) -> bool {
    match mq.kind {
        spec::QueryKind::Put { targets: None, record } => !pq.looks_up() ==> forall|p: PeerId| #[trigger] pq.members().contains(p)
            ==> put_target(mq, c.replication, record.key, peer_rank(p)),
        _ => true,
    }
}

/// [port, K3] An ordinary publication's target: among the closest peers its lookup found; [K7-2] with disjoint paths,
/// or in one path's result (`SendRequest`'s guard).
pub(crate) open spec fn put_target(mq: spec::Query, k: nat, key: spec::Key, p: spec::PeerId) -> bool {
    crate::protocol::Kademlia::lookup_defs::among_closest(mq.cands, k, key, p)
        || exists|i: int| 0 <= i < mq.paths.len() && crate::protocol::Kademlia::lookup_defs::in_closest(#[trigger] mq.paths[i].cands, k, key, p)
}

/// [port, K3] The live table `k` is the logged table `t` with each bucket maintained at most once. Opaque.
#[verifier::opaque]
pub(crate) open spec fn live_ok(t: KBucketsTable<kbucket::Key<PeerId>, Addresses>, k: KBucketsTable<kbucket::Key<PeerId>, Addresses>)
    -> bool
{
    &&& k.table_wf()
    &&& k.spec_local_key() == t.spec_local_key()
    &&& k.local_rank() == t.local_rank()
    &&& k.spec_bucket_size() == t.spec_bucket_size()
    &&& k.num_buckets() == t.num_buckets()
    &&& forall|j: int| #![trigger k.bucket_view(j)] 0 <= j < 256 ==> exists|g: nat|
            #[trigger] crate::ports::kad::table_log::maint(t.bucket_view(j), k.bucket_view(j), g, t.spec_bucket_size())
}

/// [port, K3] The routing table (K3-8): well formed, the node's, of the model's capacity, untouched buckets empty.
/// Opaque: only the table's call sites look inside.
#[verifier::opaque]
pub(crate) open spec fn table_inv(kb: KBucketsTable<kbucket::Key<PeerId>, Addresses>, touched: Set<nat>, id: spec::PeerId,
    c: spec::Config) -> bool
{
    &&& kb.table_wf()
    &&& kb.local_rank() == id
    &&& kb.spec_bucket_size() == c.bucket_size
    &&& touched_ok(touched, kb)
    &&& c.replication == 20 // KG16: the closer-peers replies' length (failure-log #13)
}

/// [port, K3] The spec's table that the touched buckets of `kb` make.
pub(crate) open spec fn table_of(touched: Set<nat>, kb: KBucketsTable<kbucket::Key<PeerId>, Addresses>) -> Map<nat, spec::Bucket> {
    Map::new(touched, |b: nat| kb.bucket_view(b as int))
}

/// [port, K3] Only buckets of the table are touched, and an untouched bucket is empty.
pub(crate) open spec fn touched_ok(touched: Set<nat>, kb: KBucketsTable<kbucket::Key<PeerId>, Addresses>) -> bool {
    &&& forall|b: nat| #[trigger] touched.contains(b) ==> b < 256
    &&& forall|b: nat| b < 256 && !touched.contains(b) ==> #[trigger] kb.bucket_view(b as int) == crate::protocol::Kademlia::routing::empty_bucket()
}

/// [A16] The handler-boundary invariant's definition (`inv_body`; `behaviour.rs` keeps `inv` as a one-line
/// `pub closed` wrapper because the port's public entry points name it in their contracts and a public
/// contract may not mention a `pub(crate)` function), with `jobs_ok`.
impl<TStore: crate::ports::kad::record::store::RecordStore> crate::ports::kad::behaviour::Behaviour<TStore> {
    /// [A21] The log's handle is this node's: bound to its configuration, starting from its own initial state.
    pub(crate) open spec fn glog_bound(&self) -> bool {
        self.glog@.consts() == self.gcfg@ && self.glog@.start() == snode::init_node(self.gid())
    }

    // -------------------------------------------------------------------------------------------------------------
    // [StateMatch] The one format (theory/contract-framework.md §8.4; coupling.md §20): StateMatch is
    // `replay(gid, glog) == node_view()`, every field of the view `[code]`, `[replay]` or `[mixed]` (`view_schema.json`,
    // `views_gen.rs`); `replay_fields_inv` ties the replay's fields to the code; `code_inv` is the code's own.
    // -------------------------------------------------------------------------------------------------------------

    /// when: -; relation: true. reason: the code's `Record` keeps no provenance (`origin`, `hops`); the view takes it
    /// from the replay, and no clause compares it with the code.
    pub(crate) open spec fn tie_store(&self, s: snode::Node) -> bool { true }

    /// when: -; relation: true. reason: the code numbers no requests; the spec's sequence numbers name requests only in
    /// the replay (`pending`, `issued`).
    pub(crate) open spec fn tie_next_seq(&self, s: snode::Node) -> bool { true }

    #[verifier::prophetic]
    /// A lookup in the pool that has not finished waits for a candidate only with a lookup request to it pending
    /// (`waits_ok`, K3-4b). when: always; relation: subset (a waited-for candidate has a pending request). `tie_issued`'s
    /// `puts_ok` reads `pending` as well.
    pub(crate) open spec fn tie_pending(&self, s: snode::Node) -> bool {
        waits_ok(self.queries, s.pending)
    }

    #[verifier::prophetic]
    /// A publication's second phase puts to each target once: its PUTs went to targets the pool emitted, distinct ones,
    /// and a pending one goes to a target that has not acknowledged (`puts_ok`, K3-5). when: always; relation: subset,
    /// distinct. It reads `pending` too, and holds one clause of the pool alone (acknowledgements among the emitted
    /// targets); opaque, it is not split (rule 4).
    pub(crate) open spec fn tie_issued(&self, s: snode::Node) -> bool {
        puts_ok(self.queries, s.pending, s.issued)
    }

    #[verifier::prophetic]
    /// Every query of the pool has a record it agrees with (`pq_ok`: its kind, step, quorum and activity, the target of a
    /// lookup), and every record's id is below the pool's next one (`query_inv`, K3-6). when: always; relation: eq per
    /// pool query (`pq_ok`), bound (ids). It holds the pool's own well-formedness too; opaque, it is not split (rule 4).
    pub(crate) open spec fn tie_queries(&self, s: snode::Node) -> bool {
        query_inv(self.queries, s.queries, self.gcfg@)
    }

    /// when: -; relation: true. reason: outputs are handed to the application, not kept; IOMatch binds the queue to
    /// them (`queue_ok_seq` below, `event_ok`).
    pub(crate) open spec fn tie_outputs(&self, s: snode::Node) -> bool { true }

    /// The spec's table is the touched buckets of the logged routing table `gtab` (AUX: the table as far as the log has
    /// reached), which is well formed, the node's and of the model's capacity, its untouched buckets empty
    /// (`table_inv`); the live table is it with each bucket maintained at most once (`live_ok`: the maintenance the
    /// application's walks did, which the next entry point logs, `catch_up`). when: always; relation: eq (through
    /// `gtab`), bound (the live table ahead by maintenance).
    pub(crate) open spec fn tie_table(&self, s: snode::Node) -> bool {
        &&& s.table == table_of(s.table.dom(), self.gtab@)
        &&& table_inv(self.gtab@, s.table.dom(), self.gid(), self.gcfg@)
        &&& live_ok(self.gtab@, self.kbuckets)
    }

    /// when: -; relation: true. reason: the code keeps no record of the peers the application added by hand.
    pub(crate) open spec fn tie_manual(&self, s: snode::Node) -> bool { true }

    #[verifier::prophetic]
    /// The ties, together: all the coupling says of the replay's fields against the code.
    pub(crate) open spec fn replay_fields_inv(&self, s: snode::Node) -> bool {
        &&& self.tie_store(s)
        &&& self.tie_next_seq(s)
        &&& self.tie_pending(s)
        &&& self.tie_issued(s)
        &&& self.tie_queries(s)
        &&& self.tie_outputs(s)
        &&& self.tie_table(s)
        &&& self.tie_manual(s)
    }

    #[verifier::prophetic]
    /// What the code keeps of itself (no replay field): the K2 bounds; the routing table's local key is the node's, and
    /// its hash; the store is the node's, and its own provider records never expire; the periodic jobs; the bootstrap
    /// status counts the pool's bootstrap queries; every announcement names the node; the model's clock is the code's.
    pub(crate) open spec fn code_inv(&self) -> bool {
        &&& self.wf()
        &&& self.kbuckets.spec_local_key().spec_preimage() == self.local_peer_id
        &&& kbucket::honest_key(self.kbuckets.spec_local_key()) // [K7-1] the local key is the node's hash (bootstrap's target)
        &&& self.store.owner_rank() == self.gid()
        &&& own_ok(self.store.providers_view(), self.gid())
        &&& self.jobs_ok() // [K3-7] the periodic jobs (KG24 lifted); [K7-1] automatic bootstrap too (KG22 lifted)
        // [K7-1] the status counts every bootstrap query of the pool as running (its `on_finish` asserts one is)
        &&& boot_ok(self.queries, self.bootstrap_status)
        &&& announce_ok(self.queries, self.local_peer_id)
        &&& self.gcfg@.granularity == crate::ports::kad::surface::views::ticks_per_sec() // the model's clock (`with_config`)
    }

    /// [port, K3] The handler-boundary invariant: the log refines the spec and is closed (LogRefines); it replays to the
    /// view, with the ties (StateMatch, in the one format); the code's own invariant; the queues and the inputs against
    /// the log (IOMatch).
    #[verifier::prophetic] // [port, K3] the pool's invariant reads its fixed iterators' backlogs
    pub(crate) open spec fn inv_body(&self) -> bool {
        &&& self.glog_bound() // [A21] the log's handle is this node's
        &&& gl::log_inv(self.gcfg@, self.gid(), self.glog@@)
        &&& gl::fully_closed(self.glog@@)
        // [StateMatch]
        &&& gl::replay(self.gid(), self.glog@@) == self.node_view()
        &&& self.replay_fields_inv(gl::replay(self.gid(), self.glog@@))
        &&& self.code_inv()
        // [outputs] every message queued for the handler is a `Send` the log records; [K3-10] every event queued for
        // the application is an output it records
        &&& queue_ok_seq(self.queued_events@, self.gid(), self.glog@@)
        // [IOMatch-in] every packet the log has a segment consume, an event the host handed in reads as
        &&& crate::ports::kad::surface::inputs::recv_ok(self.gid(), self.grecvd@@, self.glog@@)
        // [A24, KIO] every message put on a way out, with its packet, is a `Send` the log records
        &&& crate::ports::kad::surface::io::tx_ok(self.gid(), self.gsent@@, self.glog@@)
    }

    /// [port, K3-7] The periodic jobs are well formed, and a provider job's snapshot holds copies of the node's own
    /// provider records (which never expire, `own_ok`).
    #[verifier::prophetic]
    pub(crate) open spec fn jobs_ok(&self) -> bool {
        &&& self.add_provider_job matches Some(j) ==> j.wf() && j.own_snapshot(self.store.owner_rank())
        &&& self.put_record_job matches Some(j) ==> j.wf()
    }
}

} // verus!

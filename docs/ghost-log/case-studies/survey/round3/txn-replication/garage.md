# Garage (quorum-replicated tables + cluster-layout migration)

Surveyed 2026-09-29. Clone: `repos/garage` (GitHub mirror `deuxfleurs-org/garage`, depth 1), HEAD
2b73517d (2026-09-27), version 2.4.1. Test modules stripped with `tools/notest.py`.

## Identity
- GitHub mirror: 4,602 stars (issues disabled there). Main forge https://git.deuxfleurs.fr/Deuxfleurs/garage:
  174 stars, 165 open issues, updated 2026-09-28 (Forgejo API). AGPL-3.0. Active (100+ mirror commits
  since 2026-06-29). NLnet-funded. Used by Deuxfleurs and many self-hosters. Stable (v2.x).
- crates.io `garage_rpc` 44,873 downloads, `garage_table` 43,618 (v2.4.1).

## Core protocol code (non-test code lines)
| area | files | code | async fn / .await |
|---|---|---|---|
| layout history / trackers | `src/rpc/layout/{history.rs 204, helper.rs 194, mod.rs 292}` | 690 | 0 / 0 |
| layout manager (host) | `rpc/layout/manager.rs` | 322 | 6 / 11 |
| layout computation (not safety-relevant) | `version.rs 771, graph_algo.rs 293` | 1,064 | 0 / 0 |
| quorum RPCs | `rpc/rpc_helper.rs` | 547 | 7 / 12 |
| table insert/get + CRDT merge | `table/{table.rs 514, data.rs 306, schema.rs 58, replication/* 211}` | 1,089 | 12 / 15 |
| anti-entropy for layout sync | `table/{sync.rs 524, merkle.rs 373, queue.rs 61, gc.rs 281}` | 1,239 | 17 / 18 |
| CRDT library | `util/crdt/*` | 503 | 0 / 0 |

Other shape: `unsafe` 0. **Atomics: `helper.rs` has `ack_lock: HashMap<u64, AtomicUsize>` counting
in-flight writes per layout version, read with `Ordering::Relaxed` in `update_ack_to_max_free`
(helper.rs:261–285), and incremented/decremented from write tasks (`manager.rs:151, 371`).**
`Mutex/RwLock` 11 (manager 8, rpc_helper 3). `unwrap()` 53. Whole surveyed set: 5,529 code lines, 42 `async fn`, 56 `.await`, 4 `Atomic`.

## Protocol and crisp safety property
Items are CRDTs replicated on 3 nodes per partition with quorum k=2. During a layout change several
layout versions are live. Writes go to a quorum of **every** active version (`write_sets`). Reads switch
to the new version only after the `sync_map` shows all nodes finished syncing. Per-node trackers
(`ack_map`, `sync_map`, `sync_ack_map`, merged as CRDT max-maps) coordinate this (FOSDEM'24 talk,
`doc/talks/2024-02-03-fosdem/talk.tex`: "keep track of data transfer to new nodes; use multiple write
quorums; switching reads to new nodes only once copy is finished").
**Property (read-after-write, stated clock-free): if a write of CRDT value v was acknowledged, then
every later read returns a value ≥ v in the CRDT lattice, including across any number of layout
changes.** This is crisp and does not depend on clocks. The LWW ordering itself does depend on clocks,
but that is a separate property.

## Spec availability
- No TLA+/Quint/formal model in the repo (`find -iname '*.tla' -o -iname '*.qnt'` finds nothing; docs
  grep finds nothing). The design is described in talks and the 0.10/1.0 release notes.
- **Jepsen**: in-repo harness `script/jepsen.garage/` (register + set workloads, clock-scramble and
  partition nemeses). Its README documents failures without the timestamp patch and passes with it.
  The talk claims layout-change handling was "Validated with Jepsen testing".

## Bug signal
Forgejo API `issues?type=issues&state=all&labels=kind/correctness` returns **12**, and
`labels=scope/layout` returns **4**. The relevant ones:
#495 "Read-after-write consistency may not be maintained when layout changes" (2023, closed; this is
what motivated the tracker design), #147 "Bucket and access key tables are not read-after-write
consistent", #151 "Correctness of table GC in asynchronous networks" (open since 2021), #649 "Race
condition in CreateBucket" (open), #1136 "Entries can get revived when a node snapshot is restored"
(open, 2025), #841 "New node failing to sync after layout change".

## Effort and blockers
- The tracker logic is small (about 700 sync lines). The protocol, though, is spread across async
  table/RPC code and, crucially, the **"sync finished" claim**. A node advances its `sync_map` only
  after `sync.rs` has pushed all items of a partition to the new nodes, which relies on the **Merkle-tree
  updater** (`merkle.rs`, a background worker over the DB) being complete. The safety argument
  therefore passes through a background anti-entropy process and a Merkle tree over LMDB/SQLite.
- `ack_lock` Relaxed counters: the safety of "ack" requires that no write under an older version is in
  flight when a node acks a newer version. That is a cross-task invariant implemented with a Relaxed
  atomic plus a RwLock.
- **Biggest blocker**: the safety-critical steps (quorum writes to multiple sets, sync completion) are
  logic spread over async code with background workers, not a sync handler. Second: no spec, so route
  A. Third: AGPL.

## Verdict: **Optional (low)**
The property is attractive and clock-free, it is non-consensus, and there is a real bug history (#495,
#151 still open). But the safety-critical path runs through async quorum RPCs, a background
Merkle-sync worker, and Relaxed in-flight counters. Only about 700 lines are a clean sync core, and
there is no spec. It is better suited to model-level work (write a spec, model-check it) than to
code-level ghost-log refinement.

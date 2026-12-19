# Nisshi (née Tansu) — consumer-group coordinator over a CAS store

- **Repo**: https://github.com/nisshi-io/nisshi (renamed from tansu-io/tansu), pinned
  `16d19cedd9a92c14a47651352ca8290afee8908e` (2026-09-29). Clone:
  `repos/other-nisshi-io_nisshi`.
- **What**: a stateless Kafka-compatible broker; all broker state lives in pluggable storage (Postgres,
  SQLite/libsql, Turso/limbo, SlateDB, an object-store "dynostore", in-memory). Several brokers can serve
  the same storage. The consumer-group coordinator is the authors' own implementation of the Kafka classic
  group protocol (JoinGroup / SyncGroup / Heartbeat / LeaveGroup / OffsetCommit / OffsetFetch), with
  generation and member fencing, run as optimistic transactions against a versioned group record
  (`Storage::update_group(group, detail, version)` → `Ok(new_version)` or `Outdated{current}`).
- **Protocol family**: membership/reconfiguration with epochs (generations) + fencing, coordinated through a
  linearizable store (same family as SlateDB's manifest CAS, different protocol).

## Numbers (`gh api`, crates.io, 2026-09-30)

| | |
|---|---|
| stars / forks / open issues | 1,875 / 78 / 86 (`gh api repos/nisshi-io/nisshi`) |
| created / last push / archived | 2024-08-21 / 2026-09-30 / no |
| activity | 100 commits since 2026-09-01 (`gh api 'repos/nisshi-io/nisshi/commits?since=2026-09-01...'`, capped at 100); 12 contributors |
| crates.io | `tansu-broker` 3,429 total / 323 recent; `nisshi-broker` 159 / 134 (0.7.0-pre.2). Main distribution is a container image; pull counts not determined |
| users | external bug reports from client users (#679 franz-go, #625 second consumer joining); no named production deployment found |

## Core and shape

Core = `nisshi-broker/src/coordinator/group.rs` (91 lines, trait + `OffsetCommit`) and
`nisshi-broker/src/coordinator/group/administrator.rs` (4,672 lines; test module starts at line 3158).
Counted with `out/other/tools/shape.sh` (copies `.rs` files, drops `tests/`, `benches/`, `examples/`,
`fuzz/` and brace-matched `#[cfg(test)] mod … {}` blocks, then `cloc` + `grep -c`):

| code lines | `async fn` | `.await` | `tokio::` | `unsafe` | atomics | `Mutex`/`RwLock` | `Arc<` | `unwrap()` | `expect(` | `panic!/unreachable!/assert!` | `todo!()` |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2,822 | 38 | 35 | 1 | 0 | 0 | 3 | 1 | 0 | 2 | 0 | 2 (lines 2527, 3118) |

Tests: in-file test module 1,342 code lines (cloc of lines 3158–end); integration tests
`tests/it/cg*.rs`, `group_cache_miss.rs`, `new_cg.rs`, `update_group_conditional.rs` = 3,132 code lines.
No TLA+/Quint/Alloy files, no turmoil/madsim/shuttle/loom/Antithesis in any `Cargo.toml`.

Shape (criterion 1):
- The group logic is a typestate machine `Inner<O, Forming>` / `Inner<O, Formed>` wrapped in `Wrapper`;
  each request method consumes the state by value and returns `(new_state, response)`. That is the
  sequential core.
- `async` appears for two reasons: storage calls made *inside* transitions (`commit_offset` →
  `Storage::offset_commit`, `fetch_offset`), and the `Controller` retry loop around `update_group`.
- Shared memory: `Controller.wrappers: Arc<Mutex<BTreeMap<group, (Wrapper, version)>>>`
  (administrator.rs:758–773). Each request *checks the group out* (`remove`) and puts it back after a
  successful CAS; a concurrent request on the same broker therefore sees no entry and starts from an empty
  group with version `None`. The map is a cache; correctness rests on the storage CAS. For verification this
  is equivalent to every request being a separate "virtual broker" with its own (possibly empty or stale)
  cache, which is exactly the multi-broker model a spec needs anyway.
- To port: storage calls inside transitions must become host outputs (that is where the bug below lives).

## Safety property and spec source

For each group: generations increase; a SyncGroup answer carries the assignment of the generation it names;
and **an offset commit changes the stored offsets only if it passes the member/generation fence against the
group state at the commit's linearization point; a rejected commit changes nothing**. Kafka's semantics are
the source (protocol guide, KIP-62 / KIP-345 for session and static membership; Kafka's `ClassicGroup`
offset-commit validation as reference behaviour). No existing formal model of the classic group protocol was
found (search not exhaustive). The model is small and abstract: a versioned group record, an offsets map,
brokers with arbitrary caches, members with generations.

## Bug-hunting pass (classic errors for membership/fencing over CAS)

| # | check | evidence | verdict |
|---|---|---|---|
| N1 | Rejected request has no durable side effect | `Controller::offset_commit` (administrator.rs:1242–1310) runs `wrapper.offset_commit(...)` on the cached state, which calls `offset_commit_fence` (1813–1843) and then `commit_offset` → `self.storage.offset_commit(...)` (1845, 1868) **before** the conditional `update_group` (1266). If the cache was missing or stale, `update_group` returns `Outdated`, the loop reloads, the fence now rejects, and the client gets an error — but the offsets were already written. With no cache (broker restart, or a concurrent request holding the check-out) a generation-less commit meets an empty `Forming` group, and the fence accepts it because `members.is_empty()` (1822–1827) | **bug, confirmed by a test** |
| N2 | Fenced member cannot move its successor's offsets | Same mechanism with two brokers: broker 1's cache still lists member M; broker 2 removes M (LeaveGroup); M commits through broker 1 → fence passes on stale cache → offsets written → CAS `Outdated` → retry → `UnknownMemberId` returned, offset stays written | **bug, confirmed by a test** |
| N3 | Only the current (pre-bump) generation may commit during a rebalance | `offset_commit_fence(.., generation_must_match = false)` while `Forming` (2491) rejects only `generation_id > self.generation_id` (1836–1837), so any *older* generation is accepted while the group is forming. Kafka accepts only the group's current generation. Whether nisshi's generation numbering makes this equivalent for the immediately previous generation was not established; members several generations old are accepted | suspicious from reading |
| N4 | No panic on storage error | `offset_fetch` maps a `fetch_offset` storage error to `todo!()` (2527 Forming, 3118 Formed) | suspicious from reading (panic on a storage-error path, reached from an OffsetFetch request) |
| N5 | Persist before acknowledge (group state) | JoinGroup/SyncGroup/Heartbeat/Leave return only after `update_group` succeeds (882, 1079, 1195, 1372) | OK |
| N6 | Stale SyncGroup generation | `generation_id > self.generation_id` → IllegalGeneration; `<` → RebalanceInProgress (2230–2248, 2894–2913) | OK for safety (Kafka answers ILLEGAL_GENERATION for older generations; different error code only) |

### Reproduction (N1, N2)

`out/other/repro/nisshi_ghostlog_offset_commit.rs` (+ `nisshi_main_rs.patch` adding the module), run in the
scratch clone against the in-memory (dynostore) backend through the public `Controller` / `Coordinator` API:

```
cargo test --test it --no-default-features --features dynostore ghostlog -- --nocapture --test-threads=1
fenced_member_commit_via_stale_broker_still_writes_offsets ... response codes [25], stored offset now Some(777)   ok
rejected_generationless_commit_still_writes_offsets     ... response codes [25] (UnknownMemberId = 25), stored offset now Some(999)   ok
```

(The tests assert the buggy outcome, so "ok" means the bug reproduced.) Consequence: a zombie consumer, or an
admin tool resetting offsets while the group is live, can rewind or advance the committed offsets of
partitions now owned by other members while being told the commit failed — duplicate or skipped processing.
Only the in-memory backend was run; Postgres/SQLite/SlateDB were not.

Upstream search: `gh issue list`/`gh pr list -R nisshi-io/nisshi` show a dense recent bug history in this
exact area (#757 SlateDB `update_group` overwrote a group when called without a version; #763 concurrent
group requests dropped members; #625 UNKNOWN_MEMBER_ID when a second consumer joins; #728 empty JoinGroup
protocols panicked; open #784 DeleteGroups with empty id wiped every group; open #788 out-of-range session
timeout). Nothing about rejected commits being written was found.

## Scores

| criterion | score | note |
|---|---|---|
| 1 shape | partial pass | sequential typestate core, no unsafe/atomics; storage side effects inside transitions and a check-out cache must be lifted to the host |
| 2 distributed, crisp safety | pass | generation/member fencing over a CAS store; "a rejected commit changes nothing" |
| 3 young, some users | pass | 2024, 0.x, very active, external bug reporters; download numbers small (image-distributed) |
| 4 size | pass | 2.8K code lines + `update_group`/offset storage contract |
| bug likelihood | **5/5** | two new bugs reproduced; six related bugs fixed or open in the last month |

Spec situation: write our own from Kafka's protocol semantics. Estimated effort: 2–3 months (model with
brokers × cache × CAS store × offsets; port `Inner` transitions with storage calls as host outputs; the
proof must fail at N1/N2 on the original and close after moving the offset write behind the CAS, or into
the same conditional write). Biggest risk: the Kafka protocol surface (static members, rebalance timeouts,
KIP-848 path in `consumer_group_describe`) — scope must be cut to the classic protocol.

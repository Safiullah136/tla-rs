# neondatabase/neon: attachment generations (storage controller + pageserver deletion queue)

Surveyed 2026-09-29. Clone: `<scratchpad>/cat2/repos/neon` (depth 1, sparse: `storage_controller`,
`pageserver/src/tenant*`, `pageserver/src/deletion_queue*`, `docs`, `libs/pageserver_api`), HEAD fa50421
(2026-08-31). (The safekeeper was scored in round 3, `survey/round3/txn-replication/neon-safekeeper.md`.)

## Identity
- 23,155 stars, pushed 2026-08-31; **1 commit since 2026-06-29**
  (`gh api 'repos/neondatabase/neon/commits?since=2026-06-29T00:00:00Z'`): the public repo is frozen
  after the Databricks acquisition (same finding as round 3).

## Protocol and property
RFC `docs/rfcs/025-generation-numbers.md` (957 lines, prose): the control plane / storage controller
increments a tenant's generation on every attach; the pageserver suffixes every remote object with its
generation, and deletions are queued and executed only after the pageserver has validated with the
control plane that its generation is still current. Safety: in any split-brain (two pageservers
attached, or two nodes with one id), no pageserver deletes an object that a newer-generation attachment
still references, and readers pick the index with the highest generation.

## Size and shape (non-test `cloc` code lines; `tools/shape.sh`)
| file | code | async fn | .await | tokio:: | Mutex/RwLock | spawn | Arc< |
|---|---|---|---|---|---|---|---|
| `storage_controller/src/service.rs` | 7,776 | 106 | 270 | 54 | 2 | 15 | 42 |
| `storage_controller/src/persistence.rs` (Postgres via diesel) | 2,229 | — | — | — | — | — | — |
| `storage_controller/src/tenant_shard.rs` | 1,480 | 2 | 6 | 5 | 3 | 1 | 15 |
| `storage_controller/src/reconciler.rs` | 947 | 11 | 35 | 6 | 0 | 0 | 2 |
| `storage_controller/src/scheduler.rs` | 662 | 0 | 0 | 0 | 0 | 0 | 0 |
| `pageserver/src/deletion_queue{.rs,/*}` | 1,168 | 21 | 53 | 33 | 4 | 4 | 5 |

Reconcilers run as concurrently spawned tasks per shard; the generation is persisted in Postgres; the
deletion validator is async. The generation logic is spread across the controller service (7.8K lines)
and pageserver tenant code, not a single-input state machine.

## Bug signal
`repo:neondatabase/neon is:issue label:t/bug generation`: 45, e.g. #10283 (2025-01, "pageserver:
upload/delete race"), #9471 (404s while migrating). Not examined further.

## Criteria
| # | | evidence |
|---|---|---|
| 1 | ✗ | async services, per-shard concurrent reconcilers, DB-persisted state |
| 2 | ✓ | fencing: no deletion of objects referenced by a newer generation |
| 3 | △ | RFC 025 prose; no model |
| 4 | ✗ | the logic is spread across >10K lines |
| 5 | ✗ | public repo frozen |
| 6 | △ | would need the whole Neon storage stack |
| 7 | △ | #10283 |
| 8 | ✓ | none known |
| 9 | ✓ | generation fencing |

**Verdict: No.**

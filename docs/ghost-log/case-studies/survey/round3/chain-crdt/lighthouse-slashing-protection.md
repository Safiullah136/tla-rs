# Lighthouse validator slashing protection — category-1 candidate

`$S` = `<scratchpad>/cat1/`.
Sparse clone `$S/repos/lighthouse` (`validator_client/slashing_protection` only), HEAD `e423a66`,
2026-08-18.

## Identity
- `sigp/lighthouse`: **3,477 stars**, pushed 2026-09-29; one of the major Ethereum consensus
  clients (large share of mainnet validators). The crate `slashing_protection` is an internal
  workspace crate (not on crates.io; `curl crates.io/api/v1/crates/slashing_protection` → no crate).
- Normative spec: slashing conditions from consensus-specs (`is_slashable_attestation_data`:
  double vote / surround vote; double block proposal) and **EIP-3076** (interchange format).

## Core
`cloc src`: 12 files, **2,927 code lines** incl. tests; the logic is `src/slashing_database.rs`
(1,382 lines): `check_block_proposal` (l.340), `check_attestation` (l.389),
`check_and_insert_*`, `import_interchange_info` (l.807), pruning (l.1029–1132).
Shape (`$S/shape.sh src`): async **0**, unsafe **0**, Atomic 2 (both the identifier
`AtomicBatchAborted`, not atomics), Mutex 0, `unwrap()` 75 (tests), dyn 0.

**But the safety logic is SQL.** `check_attestation` is three SQLite queries
(`WHERE validator_id = ?1 AND target_epoch = ?2` for double votes; `source_epoch < ?2 AND
target_epoch > ?3` for surrounding; `source_epoch > ?2 AND target_epoch < ?3` for surrounded;
`slashing_database.rs:411-470`) plus min-source/min-target lower-bound checks, inside a `rusqlite`
transaction (`with_transaction`, l.191) over an `r2d2` pool.

## Safety property
Crisp: **a validator key never signs two slashable messages** (no double proposal at a slot, no
double vote, no surround vote), including across EIP-3076 import/export and pruning.

## Bug signal
`gh search issues --repo sigp/lighthouse "slashing protection"`: #1873 "Fix bug in slashing
protection import" (2020), #2419 "Import slash protection without checking slashability",
#1537 (open) "Improve atomicity of slashing protection DB creation", #3141 "Validator client
unnecessarily trips slashing protection when publishing blocks via fallback". Mature; no known
slashing incident attributed to it.

## Verdict — **No**
Crisp property and small crate, but (1) it is a **single-node** check with no protocol between
nodes — the ghost-log composition theorem has nothing to compose; (2) the decisive logic is in SQL
queries, which we would have to trust or re-specify, leaving little Rust to verify. It would make a
nice Verus exercise (rewrite as an in-memory interval check), not a refinement case study of
existing code.

**Could not determine**: whether other clients' implementations (Teku/Web3Signer are Java; Prysm
Go) share a spec model we could reuse.

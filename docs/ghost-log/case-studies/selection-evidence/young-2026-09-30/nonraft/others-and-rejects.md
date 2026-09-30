# Non-Raft discovery: secondary candidates and rejects (2026-09-30)

## How discovery was done

- GitHub: `gh search repos "<q>" --language=rust --sort={updated,stars} --limit 50..60` for
  q ∈ {paxos, vsr, viewstamped, epaxos, hotstuff, tendermint consensus, bft consensus, chain
  replication, multi-paxos, byzantine, consensus protocol, state machine replication, atomic
  broadcast, quorum replication, sans-io consensus, caspaxos, accord, flexible paxos, primary
  backup, total order broadcast, narwhal, simplex consensus, pbft}. Raw JSON in
  `../../disc_nonraft/{upd,star}_*.json` (490 distinct repos). The search API limit (30/min,
  shared with sibling agents) forced retries; "flexible paxos" and "sans-io consensus" returned
  nothing; "chain replication" returned 2 repos, neither relevant.
- crates.io: `curl -s -A "ghost-log-survey" 'https://crates.io/api/v1/crates?q=<q>&per_page=100'`
  for q ∈ {paxos, vsr, viewstamped, epaxos, hotstuff, tendermint, bft, consensus, chain
  replication, byzantine, quorum, replication, pbft}; `../../disc_nonraft/cr_*.json`.
- Repo facts: `gh api repos/<o>/<r>` (`../../disc_nonraft/meta.tsv`), commit lists via
  `gh api repos/<o>/<r>/commits`.
- Shape counts: `../../measure_nr.sh NAME paths…` — copies the paths, strips
  `#[cfg(test)] mod …{}` blocks (brace-matched, `strip_test_modules.py` from
  selection-evidence) and deletes files under `tests/`/`benches/` and `*tests.rs`, `*_test.rs`,
  `test_*.rs`, `test.rs`; then `cloc --include-lang=Rust`, and `grep -rE` counts on the stripped
  copy (comment-only lines excluded). Work copies under `../../work_nr/<name>/{raw,strip}`.

## Shape table for everything measured (non-test code lines)

| candidate | path | core LOC | async fn | .await | tokio | unsafe | atomic | Mutex/RwLock | Arc | unwrap | expect | panic! |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| raylsnetwork/rbft @9312413a | crates/rbft/src | 2,968 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 14 | 1 |
| haraldng/omnipaxos @e48d757f | omnipaxos/src | 3,700 | 0 | 0 | 0 | 0 | 0 | 2 (logger) | 0 | 33 | 34 | 4 |
| circlefin/malachite @72143f6c | core-{consensus,driver,state-machine,votekeeper}/src | 5,887 | 34 | 55 | 0 | 0 | 0 | 0 | 1 | 0 | 5 | 5 |
| apache/iggy @3a00b5ba | core/consensus/src | 8,400 | 17 | 18 | 0 | 0 | 0 | 0 | 3 | 13 | 49 | 18 |
| apache/iggy (host) | core/shard/src | 9,928 | 78 | 278 | 0 | 0 | 13 | 0 | 7 | 0 | 5 | 0 |
| NBnet/hotmint @3786fd2e | crates/hotmint-consensus/src | 3,861 | 13 | 29 | 10 | 0 | 0 | 4 | 3 | 3 | 4 | 7 |
| conradludgate/paxosans @933cb76d | src | 822 | 9 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| hyperscalers/hyperscale-rs @af1f856b | crates/{core,shard}/src | 13,586 | 0 | 3 | 0 | 0 | 0 | 0 | 241 | 0 | 16 | 4 |
| kimberlitedb/kimberlite @96c76fad | crates/kimberlite-vsr/src | 11,897 | 0 | 0 | 0 | 0 | 200 (instrumentation.rs) | 19 | 27 | 13 | 45 | 1 |
| al8n/viewstamp @f7fbcd96 | viewstamp-proto/src | 21,306 | 0 | 20 | 0 | 0 | 2 | 0 | 31 | 20 | 75 | 8 |
| noghartt/viewstamped-replication-rs @718e42a0 | crates/vr-replica/src | 846 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 |
| zowens/paxos-rs @3de3f1ed | src | 1,144 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 10 | 0 | 3 |
| josehu07/summerset @ccb59a55 | src/protocols/multipaxos | 2,958 | 29 | 68 | 4 | 0 | 3 | 0 | 0 | 25 | 1 | 2 |
| josehu07/summerset | src/protocols/epaxos | 2,895 | 23 | 53 | 3 | 0 | 0 | 0 | 0 | 17 | 0 | 2 |
| josehu07/summerset | src/protocols/chain_rep | 975 | 14 | 26 | 4 | 0 | 0 | 0 | 0 | 17 | 0 | 0 |
| Nugine/epkv @7f7e2cfc | crates/epkv-epaxos/src | 3,759 | 54 | 201 | 10 | 0 | 11 | 5 | 62 | 8 | 6 | 5 |
| cbighea/rust-quepaxa @fa3a9a08 | src | 8,859 | 43 | 133 | 44 | 0 | 53 | 45 | 140 | 0 | 10 | 0 |
| kellabyte/holostore @087c4294 | crates/holo_accord/src | 5,573 | 57 | 128 | 12 | 0 | 172 | 11 | 17 | 0 | 25 | 0 |
| nuno1212s/febft @10743682 | febft-pbft-consensus/src | 7,509 | 0 | 0 | 0 | 2 | 19 | 22 | 53 | 86 | 8 | 11 |
| rockwotj/chorus @fb81618d | rust/client/src | 17,257 | 339 | 1,489 | 331 | 1 | 39 | 15 | 281 | 529 | 70 | 7 |
| picodata/accord-rs @d4d117cb | src | 3 | – | – | – | – | – | – | – | – | – | – |

## Rejects (one line each)

| repo | reason |
|---|---|
| conradludgate/paxosans (4★) | Ideal sans-io shape, 822 lines, but 3 commits (2026-07-25/26), not on crates.io, no users; already has its own TLA+ (`spec/MultiPaxos.tla`) and stateright model checking. |
| NBnet/hotmint (4★, 921 dl of hotmint-consensus) | HotStuff-2; engine is `async` over tokio (`engine.rs:311` `run`, `:1040` `handle_message`), block store shared as `Arc<parking_lot::RwLock<…>>` (`store.rs:63`); reverse deps are only its own crates; heavily AI-audited (`docs/audit.md`). No users. |
| hyperscalers/hyperscale-rs (30★) | README:3 "Work in progress. Do not use."; core+shard 13.6K; 10 Quint models in `specs/`. Watchlist only. |
| kimberlitedb/kimberlite `kimberlite-vsr` (8★) | 11.9K non-test lines, 200 atomic hits (instrumentation), already has Kani proofs (`kani_proofs.rs`, 1,164 lines) and "formal spec" claims; README "Developer Preview". |
| al8n/viewstamp (1★) | Sans-io VSR but 21.3K core lines, version 0.0.0, ~180 downloads. |
| noghartt/viewstamped-replication-rs (10★) | 846-line learning project, not published. |
| penberg/vsr-rs (133★) | Earlier note: no users, author's own Lean proof (PR #11). Still active (push 2026-09-25). |
| zowens/paxos-rs (82★) | 1.1K lines, sequential, but only dependabot commits in the last 100 (`gh api …/commits`), not on crates.io. |
| stepchowfun/paxos (14★) | Single-decree teaching implementation. |
| josehu07/summerset (19★) | Academic (Crossword, Bodega); every protocol is an async tokio replica loop (multipaxos 29 async fn / 68 awaits). Has a `tla+/` dir. Shape fails. |
| vitorenesduarte/fantoch (133★) | Academic (Atlas/Tempo/EPaxos/Caesar/FPaxos); last push 2024-03-01, no users. Not cloned. |
| Nugine/epkv (16★) | "An experimental distributed key-value database" (README); 54 async fn / 201 awaits / 11 atomics. |
| cbighea/rust-quepaxa (2★) | 8.9K lines, tokio, 53 atomics, 45 locks. |
| kellabyte/holostore (77★) | Accord; 57 async fn, 172 atomic hits. |
| picodata/accord-rs (3★) | Stub (3 code lines). |
| erikgrinaker/rust-accord (4★) | Personal prototype; not measured. |
| nuno1212s/febft (6★) | Arc/Mutex/atomics/unsafe in the PBFT core. |
| rockwotj/chorus (48★) | Quorum WAL over GCS; 339 async fn / 1,489 awaits. |
| matter-labs/era-consensus (70★) | Archived (`gh api` archived=true). |
| parallelchain-io/hotstuff_rs (57★) | Last push 2024-12-29. |
| asonnino/hotstuff (169★) | Research prototype, last push 2024-08. |
| ChainSafe/rust-f3 (0★) | GPBFT port of go-f3 (translation, criterion 2); not measured. |
| commonwarexyz simplex | Earlier: 1,204 awaits. |
| PirateshipOrg/pirateship, PasinduTennage/mahi-mahi-consensus, decipherhub/cipherbft | Research prototypes, no users. |
| yeychenne/trains-rust (7★) | Already "formally verified" (README). |
| spacejam/verus-paxos (2★, 2026-04) | Already Verus (CASPaxos + simulation) — **related work to cite**, not a candidate. |
| goliajp/kevy `kevy-elect`, vacp2p/hashgraph-like-consensus, umbgtt10/faction | Found on crates.io; not measured (0–5★). |
| prisma-risk/tsoracle | Covered earlier (young-slot note). Relevant here as the only reverse dependency of omnipaxos outside its own crates, with `use_snapshots() = true` (`tsoracle-driver-paxos/src/log_entry.rs:101`) and `handle.snapshot(Some(decided_idx), false)` (`state_machine.rs:269`) — so omnipaxos B2 is on its path; its max-merge snapshot makes B2 likely benign for its monotonicity property (reading only). |
| neon safekeeper | Covered earlier; rejected in selection.md §4.9 (shared state / size). |

No viable young Rust chain replication / CRAQ / ABD-register / CASPaxos library turned up
(GitHub "chain replication" search: 2 repos; crates.io: none with users).

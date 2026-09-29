# Range-based set reconciliation: rust-nostr `negentropy` and n0 `iroh-docs` — category-1 candidates

`$S` = `<scratchpad>/cat1/`.
Both implement Aljoscha Meyer's *Range-Based Set Reconciliation* (arXiv:2212.13567, SRDS 2023):
peers exchange fingerprints of key ranges, split ranges whose fingerprints differ, and send explicit
ID lists for small ranges.

---------------------------------------------------------------------------------------------------

## A. `negentropy` (Rust implementation, used by Nostr)

Clone `$S/repos/rust-negentropy` (`git clone --depth 1 https://github.com/rust-nostr/negentropy`,
which redirects to **`nostrdevkit/negentropy`**), HEAD `31b558d`, 2026-08-16. The reference
C++/JS implementation + protocol spec is `hoytech/negentropy` (`$S/repos/negentropy-hoytech`;
121 stars, pushed 2026-08-01; **no Rust in that repo**).

### Identity
- `gh api repos/rust-nostr/negentropy`: **31 stars**, created 2023-09-10, pushed 2026-08-16.
- crates.io `negentropy`: **1,782,213 total / 780,675 recent**, 0.5.1 (2026-08-16).
- Users (reverse deps, 8): **`nostr-sdk`, `nostr-relay-pool`, `nostr-relay-builder`** (rust-nostr,
  NIP-77 "negentropy syncing" between Nostr clients and relays), `nmp-nip77`, `hashtree-nostr`, …
  The high download count comes through `nostr-sdk`.

### Core
`cloc src`: **8 files, 1,191 code lines**; the protocol is `src/lib.rs` (613 lines incl. tests):
`initiate() -> Vec<u8>`, `reconcile(query) -> Vec<u8>` (responder),
`reconcile_with_ids(query, &mut have_ids, &mut need_ids) -> Option<Vec<u8>>` (initiator),
`reconcile_aux` (l.152–307), `split_range` (l.309). `src/storage.rs` 232 (sorted vector + range
fingerprints), `src/sha256.rs` 184, `types.rs` 317. **Sans-IO**: bytes in, bytes out.
`src/lib.rs:7` `#![forbid(unsafe_code)]`, `no_std` capable.

### Shape (`$S/shape.sh src`)
async/await/tokio **0/0/0**; unsafe **0**; Atomic/Ordering **0/0**; Mutex/RwLock **0**;
`unwrap()` 28 / `expect(` 0 / `panic!` 0; `dyn` 2. One wart: protocol logic and wire
encoding are interleaved in `reconcile_aux` (it decodes bounds/modes and encodes the reply in the
same loop), so the refinement mapping must see through the byte buffers.

### Safety property
Crisp, two-party: **soundness** — every id the initiator reports in `have_ids` is in its local set
and not in the remote set, every id in `need_ids` is in the remote set and not local (no
fabrication); **partial correctness** — when `reconcile_with_ids` returns `None` (done), `have_ids`
= L∖R and `need_ids` = R∖L, *assuming fingerprints are collision-free* (a trusted axiom, like hash
collision resistance). Termination is liveness (out of scope).

### Spec
Normative English wire spec `hoytech/negentropy/docs/negentropy-protocol-v1.md` (80 lines) +
article (logperiodic.com/rbsr.html) + Meyer's paper (pen-and-paper correctness argument). No
TLA+/Quint; no prior verification of any implementation found.

### Bug signal
Issues are disabled on `nostrdevkit/negentropy` (`gh search issues` refuses the repo). PRs:
#2 "Testing harness for compatibility with negentropy reference test suite, **fix issues found by
test suite**" (2023-09), #6 "Protocol v1 cleanups and fixes", **#7 "Bugfix to make fingerprint
computation consistent with C++ and JS impls"** (2023-12), then only perf PRs (#12, #13, 2026-08).
hoytech issues: 3 total, all questions. Small, stable, low bug density.

### Verdict — **Optional** (clean but thin)
Perfect code shape (1.2K LOC, forbid-unsafe, sans-IO), large indirect install base, crisp
soundness/partial-correctness property. But it is a two-party, lock-step exchange with one
non-trivial invariant (the ranges exchanged partition the key space and match fingerprints), so the
likely outcome is "everything closes, nothing found" — a small appendix, not a headline.

---------------------------------------------------------------------------------------------------

## B. `iroh-docs` (n0-computer)

Clone `$S/repos/iroh-docs`, HEAD `8cfeacb`, 2026-08-19.

### Identity
- `gh api`: **74 stars**, created 2024-10-23 (split out of the `iroh` monorepo, code from 2023),
  pushed 2026-08-19. crates.io `iroh-docs`: **163,988 total / 78,952 recent**, 0.101.0.
- Reverse deps (8): `caretta-*`, `guardian-db`, `iroh-lan`, `openrtc`, `syncweb-core`, … — small
  apps. Parent project `n0-computer/iroh` has 12,608 stars, but `iroh-docs` is a side crate.

### Core
`cloc src`: 29 files, 11,779 code lines. The protocol is `src/ranger.rs` (1,652 lines, of which
~704 non-test: `Store` trait, `Peer::process_message`, range splitting) + `src/sync.rs` (2,720 lines,
~1,244 non-test: `Replica`, signed entries, LWW-per-key insert with **prefix deletion**,
`validate_entry`). `cloc` on `ranger.rs + sync.rs + heads.rs + keys.rs`: 3,887 code lines.
Engine/actor/net (`engine/live.rs` 1,006, `actor.rs` 1,195, `store/fs.rs` 1,388) are tokio actors.

### Shape
Whole crate: `async fn` 227, `.await` 534, `tokio::` 86. The 4 core files: `async fn` 73 /
`.await` 140 — but almost all in inline tests; the non-test part of `ranger.rs` has **1 `async fn`
(`process_message`, l.324) and 7 `.await`** (awaiting `content_status_cb` / `on_insert_cb` callbacks),
non-test `sync.rs` has 8 / 11. `unsafe` 1, atomics 0, locks 1. So: sync logic with async callbacks —
portable by making the callbacks synchronous.

### Safety property
Two layers: (1) reconciliation soundness as in negentropy; (2) replica semantics — **only entries
signed by the namespace key and an author key are ever stored** (authorization safety), and
**for each (author, key) the replica holds the entry with the greatest (timestamp, hash)** it has
seen, with an entry at a prefix key deleting older entries under that prefix. Replicas that saw
the same entries hold the same set (SEC).

### Spec
Meyer's paper; no n0-authored formal model. Issue #57 (open, 2025-08) "Document keyspace overwrite
behavior & prefix deletion" — the semantics are not even written down in English.

### Bug signal
`gh search issues --repo n0-computer/iroh-docs --limit 300` → 34 issues; semantic/protocol ones:
**#55** "key overwrite issue" (writing a key that is a prefix of other keys deletes them — working as
(undocumented) designed → #57); **#56** (open) "non symmetric sync" (one side never receives
entries; flaky test `test_download_policies`); **#51** (open) "Syncing fails with 0.91.0";
**#97** (closed 2026-05) `MAX_TIMESTAMP_FUTURE_SHIFT` unit mismatch (ms vs µs) made
`validate_entry` reject entries from peers >600 ms ahead; **#120** (open, 2026-09) "has no safe
value …"; **#78** "Docs gets corrupted state when app terminated after `doc.set_bytes()` success";
flaky sync tests #61, #64, #66, #68. Real bug activity, mostly liveness/robustness; #97 is a
validation-predicate bug of the kind a spec would pin down.

### Verdict — **Optional / weak No**
More interesting semantics than negentropy (signed LWW + prefix deletion) and live bug reports,
but modest adoption, the core is entangled with async callbacks and a redb store, and n0's
strategic direction is Willow (`iroh-willow`, 886 downloads, experimental) — risk that iroh-docs is
de-emphasised. Keep as a backup for "local-first sync with a real bug trail".

**Could not determine** (both): who runs negentropy at scale on the relay side in Rust (the
dominant relay, strfry, uses the C++ implementation); whether n0 plans to keep maintaining
iroh-docs long-term.

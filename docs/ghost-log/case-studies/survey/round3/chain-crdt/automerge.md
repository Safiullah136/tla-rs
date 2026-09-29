# Automerge (Rust core + sync protocol) — category-1 candidate

`$S` = `<scratchpad>/cat1/`.
Clone `$S/repos/automerge`, HEAD `ddbff53`, commit date 2026-09-24; `rust/automerge` crate 0.12.0.

## 1. Identity

- `gh api repos/automerge/automerge`: **6,631 stars**, pushed 2026-09-29, very active (Ink & Switch
  + community). crates.io `automerge`: **647,567 total / 257,276 recent** (0.12.0, 2026-09-16);
  the JS package (`@automerge/automerge`, WASM build of this Rust core) is the main distribution
  channel. 37 Rust reverse deps (`automerge_repo`, `autosurgeon`, `automerge-persistent`, …).
- Production users: local-first apps built on automerge-repo (Ink & Switch projects and others);
  I did not quantify.

## 2. Core module(s)

`cloc rust/automerge/src`: **150 files, 44,054 code lines**; plus `rust/hexane` (columnar
encoding library it depends on): 44 files, 25,678 code lines.
- **Document / CRDT core**: `op_set2/` + `op_set2.rs` 11,018 code lines (columnar op storage),
  `change_graph.rs` 1,798 lines, `automerge.rs` 2,361, `transaction/`, `query/`, `patches/`, …
- **Sync protocol**: `sync.rs` 2,495 lines + `sync/{bloom,state,message_builder}.rs` 492 lines;
  `cloc` 2,683 code lines incl. tests. The protocol proper is ~480 lines:
  `generate_sync_message` (l.167), `receive_sync_message_inner` (l.386), `get_hashes_to_send`
  (l.318), `make_bloom_filter` (l.310), plus `sync::State`. It is **sans-IO and synchronous**:
  `fn generate_sync_message(&self, &mut State) -> Option<Message>` /
  `fn receive_sync_message(&mut self, &mut State, Message)`.

## 3. Code-shape metrics (`$S/shape.sh rust/automerge/src`)

| metric | count |
|---|---|
| `async fn` / `.await` / `tokio::` | **0 / 0 / 0** |
| `unsafe` | 1 match, and it is prose (`transaction/manual_transaction.rs:17` "…being in an unsafe…") → effectively **0**; `hexane` has 4 (e.g. `hexane/src/lib.rs:721` `from_utf8_unchecked`) |
| `Atomic*` / `Ordering::` | **0 / 0** |
| `Mutex`/`RwLock` | **0** |
| `unwrap()` / `expect(` / `panic!` | **1,314** / 45 / 71 (heavy, mostly tests and columnar decoding) |
| `dyn ` | 23 |

## 4. Crisp safety property

Two levels:
1. **Document convergence (SEC)**: two documents containing the same set of changes have identical
   state (materialised values, list order, marks). Crisp and important — but it is a property of
   the 11K-LOC columnar `op_set2` (+ `hexane`), i.e. of the whole CRDT engine.
2. **Sync protocol**: no fabricated changes; changes applied only with their dependencies present
   (causal closure); and **"quiescence ⇒ equal heads"**: once neither side has anything to send
   (`generate_sync_message` returns `None` on both, nothing in flight), both have the same heads.
   Reading `generate_sync_message`, a non-read-only peer returns `None` after responding only when
   `heads_equal && message_builder.is_empty()` or when `in_flight` — so the sync-level property is
   close to locally enforced; the proof would be short.

## 5. Spec availability and prior formal work

- No authors' TLA+/Quint. The sync protocol is described in Kleppmann & Howard, *Byzantine Eventual
  Consistency and the Fundamental Limits of Peer-to-Peer Databases* (arXiv:2012.00472) and in the
  automerge binary-format/sync docs (English).
- Algorithm-level proofs: Gomes et al. OOPSLA 2017 (Isabelle, RGA — Automerge's list algorithm
  lineage); Kleppmann et al. "A highly-available move operation for replicated trees" (Isabelle).
  None on the Rust code. Web search found no Verus/Kani/Creusot/Prusti work on automerge, yrs or
  loro.

## 6. Bug signal

`gh search issues --repo automerge/automerge`: 321 issues; `label:bug` 20. Relevant:
- **#870** (2024-03) "Documents are not always eventually consistent: Synchronisation fails in
  specific scenarios" — fast-check found two docs `{"!!":false}` vs `{"!!":"1"}` that **both
  report being in sync (sync messages `null`)** — a violation of property 1 observed through the
  sync layer; closed with "fixed in 3.0.0-beta.0".
- **#1269** (2026-01, bug) "Automerge document different after save/load round-trip".
- **#1327** (2026-03) "MissingOps panic in ChangeCollector during generate_sync_message after
  fork_at + merge".
- Sync liveness: #772 (open) "Dropped messages in the sync protocol cause infinite loops",
  **#1284** (open, 2026-02, bug) "Rust sync can loop infinitely if a message is lost", #489, #702.
- The sync code keeps growing features (read-only peers, v2 whole-doc messages, `SYNC_RESET`
  capability — all visible in `generate_sync_message`), so the sync layer is not frozen.

## 7. Effort and biggest blocker

- Sync-protocol-only study: port ~0.5K LOC of sync + an abstraction of the document as a change
  DAG (`change_graph.rs`, 1.8K lines, would be ghost/trusted). Feasible in weeks — but the property
  it can prove (level 2) is near-trivial, and the bugs users actually hit (#870, #1269) are level 1.
- Convergence study (level 1): port/verify `op_set2` + `hexane` columnar encoding, ~37K LOC of
  performance-tuned code with 1.3K `unwrap`s. **Out of reach** for our pipeline.
- **Biggest blocker**: the interesting property lives in the part that is too big; the part that
  is small has an almost-local property.

## 8. Verdict — **No** (for this method; note as a high-profile "why not")

Most popular Rust CRDT and a clean sans-IO sync API, with a real convergence bug on record. But
the safety property worth proving is a whole-engine property (44K + 26K LOC), and the sync
protocol's own safety is almost locally enforced — a sync-only case study would read as "nothing
to report". The same holds more strongly for the other CRDT engines (see `quick-rejects.md`: yrs
uses raw-pointer linked lists; loro is 68K LOC with atomics/locks).

**Could not determine**: which component #870 was actually fixed in (the issue says only "fixed in
3.0.0-beta.0"); production deployment scale.

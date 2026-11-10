# Qdrant issue drafts (2026-11-09)

Drafts for qdrant/qdrant. **Not posted; on hold (the user, 2026-11-10).** Each draft corresponds to findings in `docs/ghost-log/qdrant/findings.md`.

**Checked on `dev` 2cf6695c5 (2026-11-09).** `consensus_state_machine/` and `collection/mod.rs` are unchanged since
our pin 0dc965afc (2026-11-03). The tests run on `dev` (`scripts/bench/qdrant/upstream_issue/run_all.sh`).

**Tests.** They are the CSM-level witnesses W1–W6, with neutral labels and assertions of the right behaviour: each
fails on `dev`. 01's passes with its patch (`scripts/bench/qdrant/fixes/e1c.patch`, verified in the port on branch
`qdrant-fix`, `docs/ghost-log/qdrant/fixes.md`).

| File | Findings | What breaks | Priority |
|---|---|---|---|
| 01-deactivate-transfer-destination-replay.md | E1c | A failing transfer destination's deactivation, crashed after the abort, is rejected on replay: the transfer stays registered with its driver stopped. With a patch (#10887's fix applied to this path) | high |
| 02-destination-active-during-transfer.md | K1, L8, E1b (and E1's state) | A destination set Active during its transfer (shard snapshot recovery): removing, deactivating or aborting then leaves no Active replica; a second start registers a second record, and peers diverge on the abort; the source's deactivation is not replay-safe | high |
| 03-start-to-destination-in-transfer-state-replay.md | L9 | A start to a replica already in a transfer state (snapshot recovery's `ManualRecovery`) is rejected on replay after `RegisterTransfer` | low |

**Posting.** Issues only, not PRs; 01 carries its patch. Post 01 first; 02 and 03 refer to it (`#DRAFT01` stands for
its number). Qdrant's contribution guide asks AI-assisted contributions to say so; each draft has a disclosure line.

**Not drafted:** E1 is #10894 (open). L5 (node-local configuration in plans) is by design (`NodeContext`'s doc).
L1 (the snapshot's index) is not reachable with the current single-threaded loop (`roadmap.md`, QD5).

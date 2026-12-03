# TiKV transaction layer: the coupling (T-slice)

> Started 2026-10-20 with the slice (`roadmap.md` §5, T-slice). What the verbatim decision core's state means
> in the spec's terms, which code path is which spec action, what each action's certificate reads and writes,
> and how the node logs compose. The spec is `src/protocol/TiKV/model.rs`; the node log's instance is
> `src/protocol/TiKV/ghost_log.rs`; the composition is `src/protocol/TiKV/compose.rs`. The roadmap's §3 is the
> design; this file is its record as it lands, with the decisions the slice forced.

## 0. Status

| Part | State |
|---|---|
| §1 the spec side: projections, evidence, the eight supported actions, the composition lemma | landed 2026-10-20 (`ghost_log.rs`, `compose.rs` verified) |
| §2 the Couple: the MVCC state as a `Snapshot` reads it ↔ the store projection | landed 2026-10-20: `src/ports/tikv/surface/couple.rs` (`couple`, `view_after`, verified) |
| §3 the code-to-action map of the slice's three paths | written here; **Commit landed 2026-10-20**; **Prewrite landed 2026-10-20** (the action: `prewrite_outcome`, `lemma_prewrite_cert`; the command: `prewriter_gate`/`prewriter_cert`, the chain over the mutations); **Point read landed 2026-10-20** (`read_value_ok`, `read_lock_ok`, `lemma_read_cert`): all three paths of the slice carry certificates: `actions::commit::commit` ensures `commit_outcome`, `lemma_commit_cert` lifts it to `local_cert` + the Couple after, `Commit::process_write` ensures the chain over its keys (`commit_chain`); prewrite and the read follow |
| §4 the chain as segments (the candidate change `Δ`), certificate stability; the store contract (effect, completion, receipt, the read's snapshot); the drivers; the latch; **the run composed** | **landed 2026-10-20**: the bridge (`surface/segments.rs`), the `Engine` host trait (`surface/store.rs`: history + view, `store_inv`, `write` / `complete` / `read_snapshot` / `applied`), and the drivers (`surface/drivers.rs`: interleavings (i), (ii), (iv) and the prewrite-then-commit run, 76 items verified with the modules they use); **the latch landed 2026-10-20** (`txn/latch.rs` in `verus!`: the queue facts `owner` / `queued`, `acquire` / `release` contracts; driver (iii) `drive_latch_parked`; `lemma_latched_disjoint`: two holders have disjoint keys); **acceptance point 1 landed 2026-10-21** (§4.6: `compose_ext.rs` extends a composed run by one segment; `compose_bridge.rs` composes every append of the store contract; `theorem_run`: a driver's run is a behaviour of the spec with `inv` at every state) |
| §5 the frame table | Commit, Prewrite and ReadKey rows (2026-10-20); the three spec-side obligations (`store_facts`, `fresh_at`, `fresh_start`) **discharged** from `wf` through `global_chars` |

## 1. The spec side (`ghost_log.rs`, `compose.rs`)

> The per-node specification as a whole (nodes, node state, every action's guard and effect, the system's step and
> the refinement to `model.rs`) is presented in [dist-spec.md](dist-spec.md) and stated in
> `src/protocol/TiKV/dist_spec.rs` (2026-12-02). This section is the record of how its parts landed.

### 1.1 Projections

A node holds a projection `Proj` of the spec's `State`. T0 had three groups (store: per key; primary store:
per transaction; environment: the TSO's and the clients' fields; `roadmap.md` §3.1). The slice adds one
store field:

| Field | Of | Meaning | Written by |
|---|---|---|---|
| `lock_min: Map<key, int>` | the store hosting the key | the minimum commit timestamp the lock record on `k` carries: `max(Lock::min_commit_ts, Lock::ts + 1)` (a classic 2PC lock has `min_commit_ts = 0`; any commit timestamp is above `start_ts` anyway) | `Prewrite` (to `c[t].initial_floor`); removed with the lock |

Why a field, not evidence: a store *reads* this value from its own storage (`commit_ts >= lock.min_commit_ts` in
`actions/commit.rs`, `lock.min_commit_ts > ts` in `Lock::check_ts_conflict` on a read) and decides on it.
The spec reads `lower[t]`, which no store holds. The composition ties them (§1.4): on the primary the
record's minimum **is** `lower[t]`, on a secondary it is at most `lower[t]`. A guard that only ever reads
`lock_min` is therefore sound against `lower`.

### 1.2 Evidence

A label is the spec action plus `Ev`, the facts of its guard that live outside the acting node, as the
request carried them. `admits` (`ev_ok`) checks them against the composed state at the scheduled point; the
local certificate takes them as given.

| Evidence | Meaning in the composed state | Carried by | Used by |
|---|---|---|---|
| `begun` | `lower.dom().contains(t)` | a request's `start_ts` (TSO-issued) | `Prewrite`, `CommitPrimary`, `ObserveStatus` |
| `decided_against` | `aborted ∪ cancelled ∋ t` | a resolver's / the client's knowledge | `Prewrite` of a rolled-back secondary |
| `ticket = Some(ts)` | `tickets[t] == ts` | a commit request's `commit_ts` | `CommitPrimary` |
| `commit = Some(c)` | `commit_auth[t] == c` | a secondary's commit request: the client has the primary's reply | `ResolveCommit` |
| `snapshot` | `snapshots ∋ read_ts` | a read's `read_ts` | `ReadKey` |
| `pending`, `all_locked`, `lower_ok`, `ticket_ok` | `pending(t)`, `all_locked(t)`, `ts >= lower[t]`, the ticket is absent or fenced | the TSO / client node's own claims when it issues `commit_ts` | `IssueCommit` |

The environment node's claims are the host's (the trusted TSO/client hook writes its log); the composition
instance proves them of the global state at the scheduled point, as it does for every other evidence. A
scheduling remark the review fixed (roadmap §9): a stale ticket (`ts < lower[t]` after a `PushMin`) is not
an `IssueCommit` the spec forbids; the schedule places the issue before the push, which the TSO order
allows because the push's basis timestamp precedes the ticket's.

### 1.3 The supported actions and their local guards

`supported`: `Begin`, `Snapshot`, `IssueCommit` (environment); `Prewrite`, `CommitPrimary`, `ResolveCommit`,
`ObserveStatus`, `ReadKey`, and since T1c (2026-10-21) `AbortPrimary`, `ResolveAbort`, `PushMin`, `Collapse`
(stores). `local_guard` mirrors `model::enabled` clause by clause, each clause local or evidence:

| Action | Local clauses (the store's own fields) | Evidence clauses |
|---|---|---|
| `Prewrite{t,k}` | `k` unlocked; `(t,k)` not installed; not rolled back (or a secondary, decided against); every installed version of `k` committed before `t` (the records' commit timestamps) | `begun`; `decided_against` |
| `CommitPrimary{t}` | not committed, not aborted; the primary locked by `t`; `ticket >= lock_min[primary]` | `begun`; `ticket` |
| `ResolveCommit{t,k}` | `k` locked by `t` | `commit` |
| `ObserveStatus{t}` | (reads `commits` / `aborted`) | `begun` |
| `ReadKey{r}` | `readable_local` (§1.1: no lock, a later lock, a non-data lock, or `lock_min > r.ts`); `latest_local` (the installed records' timestamps) | `snapshot` |
| `IssueCommit{t,ts}` | `ts > clock`; `t` not cancelled | `pending`, `all_locked`, `lower_ok`, `ticket_ok` |
| `AbortPrimary{t}` (T1c) | at the primary's store: `t` not committed; the primary's lock goes if it is `t`'s (`unlock`), `t` aborted, rollback `(t, primary)` | `begun` |
| `ResolveAbort{t,k}` (T1c) | at `k`'s store: `k`'s lock goes if it is `t`'s, rollback `(t, k)`; on the primary itself `t` aborted (the store's own field) | `decided_against` (the primary's abort reply, or the client's cancellation: `abort_auth[t]` or `cancelled`) |
| `PushMin{t,lower}` (T1c) | at the primary's store: `t` not committed, not aborted, holding its primary; `lower >= lock_min[primary]` (which is `lower[t]`: §1.4); the push and the primary's lock minimum move together to `lower` | `begun` |
| `Collapse{t,k}` (T1c) | at `k`'s store: `rollback ∋ (t, k)` goes (`Rollback(t,k) := ⊥`); nothing else | — (its transaction known: a rollback record's transaction began, `store_facts`) |
| `Cancel{t}` (T1c) | at the environment node: `t` not ticketed (its own field); `cancelled ∋ t` | `pending` (the client's claim: `t` begun, not committed, not aborted at its primary's store) |

`local_apply` is the spec's `apply` restricted to the node's projection, with the values the spec reads from
other components taken from the evidence (`CommitPrimary` installs `(t, primary) ↦ ticket` and commits at
`ticket`; `ResolveCommit` installs `(t, k) ↦ commit`). `local_sets` lists the `Set` records of a segment, per
field, never a whole map (`CommitPrimary`: `Lock(p) := ⊥`, `LockMin(p) := ⊥`, `Installed(t,p) := ticket`,
`Commit(t) := ticket`; `AbortPrimary` / `ResolveAbort`: the lock records only when the lock is `t`'s, so the
segment is two or four / one or three records; `PushMin`: `Pushed(t) := lower`, `LockMin(primary) := lower`).
The four T1c lifts (`compose.rs`: `lemma_compose_abort_primary`, `lemma_compose_resolve_abort`,
`lemma_compose_push_min`, `lemma_compose_collapse`) carry the partition: an abort satisfies the pushed-transaction
fact through `aborted`; a push keeps `lock_min_ok` because the primary's minimum and `lower[t]` move together and
the secondaries' minima stay below a floor that only rose; a collapse touches no partitioned field.

**The spec widened for `Collapse` (2026-10-21, the user's decision).** TiKV's `rollback_lock` with
`collapse_rollback` (the `Rollback` command's `cleanup(.., protect_rollback = false)`; `check_txn_status`'s
unprotected rollback on a missing lock) deletes an earlier *unprotected* rollback record of another transaction
on the key (`collapse_prev_rollback`), an optimisation that is safe because the client that issued the
unprotected rollback knows its transaction failed, and because any later prewrite of that transaction is refused
by the newer version anyway (tikv#7364 is the history: third-party rollbacks became *protected*). The spec had no
action removing a rollback. `model.rs` gains `Collapse{t, k}` (enabled: `rollback ∋ (t, k)`; effect: the pair
removed), `wf` no longer says an aborted transaction has its primary's rollback record (the record may be
collapsed: TiKV collapses primaries too), and `step_monotone` no longer lists `rollback` (the decisions it
recorded, `aborted` / `cancelled`, stay monotone); `safety.rs` re-verifies with the new action. On the port side
the Couple's abort clause becomes one-way plus a cover (§2), and `Prewrite`'s local guard on the primary says
`t` is not aborted (the certificate derives it from the cover: no rollback of `t` on the key, no version above
`t`). `CommitPrimary`'s guard reads `!aborted` from a port invariant the Couple carries: the lock on a
transaction's primary is not an aborted transaction's (§2; true of TiKV, which refuses a prewrite after the
transaction's rollback by the record, or by the newer version that collapsed it; the spec does not state it, and
need not: `pending` guards the commit). [PL-2] It held only under P-1: a late acquire is granted once the client's own
rollback record is collapsed; §4.39 gives the clauses that replace it. An earlier form (2026-10-21, withdrawn the same day) put "a lock's
transaction is above every version of its key" into `view_ok`; that is false of TiKV: another transaction's
rollback record is written under a lock on `cleanup`'s missing-lock path.

### 1.4 What the composition keeps (`partition_ok`)

Beyond the partition itself (each key's fields on its home store, each transaction's status on its
primary's store, the environment's fields on the environment node), five cross-node facts, each needed by
some certificate's lift and re-proved for every supported action in `lemma_compose_action`:

| Fact | Needed by |
|---|---|
| an installed record's commit timestamp is its transaction's commit: `installed_i[(t,k)] == commits_{home(t)}[t]` | `Prewrite` ("every installed version committed before `t`"), `ReadKey` (`latest_local`), `ResolveCommit`'s new record |
| a pushed transaction is begun, and still holds its primary lock or is decided | `Prewrite` of a primary: `t` is not pushed, so the new lock's minimum (`initial_floor`) is `lower[t]` |
| `lock_min_ok`: a lock's minimum is at most `lower[t]`, and equals it on the primary | `CommitPrimary` (`ticket >= lock_min[primary]` is `tickets[t] >= lower[t]`), `ReadKey` (`lock_min > r.ts` is `lower[t] > r.ts`) |
| the environment's `initial_floor[t]` is the configuration's `c[t].initial_floor` | `Prewrite` (the lock's minimum is written from the configuration) |
| `authority_sound` (inherited from the spec's `inv`): `commit_auth[t] == commits[t]` | `ResolveCommit`: the evidence `commit` is `t`'s commit |

The slice has no `PushMin`, so `pushed` stays empty in every slice run; the invariants are stated in their
general form so that T1b/T1c add actions without restating them.

## 2. The Couple: the applied MVCC state as the store projection

`Couple(c, H)` for a store: the state a `Snapshot` reads (the three column families) is a representation of
`replay(s0, H)`'s store projection, restricted to the keys the store hosts. Keys are byte strings and the
spec's keys are `int`: `kid : Seq<u8> → int`, an injection (the codec contract, roadmap §0: `Key`'s
memcomparable encoding is order-preserving and injective, `truncate_ts`/`decode_ts` invert `append_ts`).
Timestamps are the `u64` as `int`.

| Storage | Projection |
|---|---|
| `CF_LOCK[k] = Lock { ts: t, min_commit_ts: m, lock_type, .. }` | `locks[kid k] = t`, `lock_min[kid k] = max(m, t+1)`; `lock_type ∈ {Put, Delete}` ⟺ `kid k ∈ c[t].data_keys` (the client contract: the mutations of `t` are fixed) |
| `CF_WRITE[(k, c)] = Write { start_ts: t, write_type ≠ Rollback, .. }` | `installed[(t, kid k)] = c`; `write_type ∈ {Put, Delete}` ⟺ `kid k ∈ c[t].data_keys` |
| `CF_WRITE[(k, u)] = Write { start_ts: u, write_type: Rollback }`, or any write record with `has_overlapped_rollback` at `(k, u)` | `rollback ∋ (u, kid k)` |
| `CF_DEFAULT[(k, t)]` | the value of a long `Put`; the spec represents values by their writer (`Read.writer`), so the default CF is representation only |
| no lock on `k` | `k ∉ locks.dom()` |

A **write buffer** (`MvccTxn::modifies`) is a candidate `Δ` outside `H` (roadmap §3.2): a sequence of
`Modify::Put/Delete(cf, key, value)` whose effect on the view, applied at the engine's effect event, is the
`local_sets` of the segment(s) it certifies. The certificate of `process_write` says exactly that
(`write_data == writes(Δ)`), and the store contract appends `Δ` at the effect event.

**As implemented** (`src/ports/tikv/surface/couple.rs`, 2026-10-20). The view a `Snapshot` reads is
`MvccView { lock, write, default }` (`surface/views.rs`: three maps from key bytes to value bytes; `lock_at`,
`write_at(v, k, ts)` = the record at `with_ts(k, ts)`, `has_version`). `kid : Seq<u8> → int` and its inverse
`kof` are the codec contract's (`surface/codec.rs`: a bijection between the encoded keys and the integers; only
injectivity is used). The Couple is the relation `couple(cfg, i, v, s)`, clause by clause the table above, on
the keys store `i` hosts (`mine`): `s.locks[k]` present iff a lock record is, equal to the record's `ts`;
`s.lock_min[k] = lock_floor(record) = max(min_commit_ts, ts + 1)`; `s.installed[(t, k)] = c` iff the record at
`(k, c)` is a non-rollback record with start timestamp `t` (`installs`); `s.rollback ∋ (t, k)` iff the record at
`(k, t)` is a rollback (`rolls_back`); and, for the transactions whose primary the store hosts, `s.commits[t]`
is the primary key's installed record and `s.aborted ∋ t` is *said* by its primary's rollback record and *implies* that record or a later version on
the primary (the record collapsed, `Collapse`; T1c, 2026-10-21) — the primary-store projection is read
off the primary key's records, no separate state. The client contract's row (`lock_type ∈ {Put, Delete}` ⟺
`k ∈ data_keys`) is the last two clauses. The default CF is not in the relation (values are represented by
their writer). The batch's effect on a view is `view_after(v, modifies)` (`apply_modify` entry by entry);
`untouched(ms, kb)` says no entry concerns key `kb`, and `lemma_untouched` that such a batch leaves the key's
lock and versions as they were (the per-key certificates read the snapshot while the batch holds the earlier
keys' entries).

## 3. The code of the slice, action by action

The verbatim files: `storage/txn/commands/{prewrite,commit}.rs` (`process_write`), `txn/actions/
{prewrite,commit}.rs` (one key), `mvcc/txn.rs` (the buffer), `mvcc/reader/{reader,point_getter}.rs`
(the reads). Under the gate (`roadmap.md` §2: optimistic, `secondary_keys = None`, `try_one_pc = false`,
`assertion_level = Off`, API V1, no generation/flush, no shared locks) the paths are:

**Prewrite** (`Prewriter::process_write` → per mutation `actions::prewrite::prewrite_with_generation`):

| Code | Spec |
|---|---|
| `reader.load_lock(key)` → `Some(lock)`, `lock.ts != start_ts` → `KeyIsLocked` | guard `!locks.contains(k)` fails: no action (the error is the reply; `Stutter`) |
| `Some(lock)`, `lock.ts == start_ts` → `LockStatus::Locked` → `Ok((0, ..))`, nothing written | a duplicate prewrite: `Stutter` (the lock is already `t`'s; `Prewrite` is not enabled, nothing changes) |
| `None` → `check_for_newer_version`: `seek_write(key, MAX)` finds `(commit_ts, write)`; `commit_ts > start_ts` → `WriteConflict` | guard `∀u installed(u,k) ⇒ commits[u] < t` fails: `Stutter` with the error reply (`check_committed_record_on_err` may turn it into the duplicate-after-commit reply: `Stutter`) |
| the found write has `commit_ts == start_ts` and is a rollback / overlapped rollback → `SelfRolledBack` | guard `!rollback(t,k)` fails |
| `write_lock` → `txn.put_lock(key, lock)` (+ `put_value` for a long value) | `Prewrite{t, kid k}`: `Lock(k) := t`, `LockMin(k) := c[t].initial_floor` |
| `write_result`: `locks` non-empty → `WriteData::default()` | the command completes without a write (roadmap §3.5, second branch); every key's outcome was `Stutter` |

The write conflict check in the code is `commit_ts > start_ts` on the **newest** write only; the spec
quantifies over all installed versions. The two agree because `seek_write` returns the newest version and
versions are ordered by commit timestamp: if the newest is `< t`, all are (a `Cursor` contract fact, §4).

**Landed (2026-10-20), the action.** `actions::prewrite::prewrite` / `prewrite_with_generation` carry the contract:
`requires` the reader's shape, `view_ok`, an encoded key, `prewrite_gate` (gate.md G3), the reader and the buffer built
from `start_ts`, the skipped-check hypothesis (G4) and the byte-counter bound (`prewrite_fits`); `ensures`
`prewrite_outcome(v, key, props, m, old_txn, new_txn, result)`: a duplicate prewrite (the lock on the key is the
transaction's own) or a `CheckNotExists` writes nothing; otherwise the key was unlocked, no version of it is
committed after `start_ts`, the transaction has no rollback record on it, and the batch gained the lock record
(`lock_shape`: the mutation's kind, the primary, `start_ts`, the TTL, a short value inline, the size, the request's
`min_commit_ts`, the source; none of the excluded features) preceded by the long value's default-CF entry
(`lock_batch`). The proof follows the code: `check_for_newer_version` (its `while let` as a loop with invariants)
reads the newest version through `seek_write_result`, so an `Ok` means `commit_ts <= start_ts` with no rollback at
`start_ts`; `write_lock` builds the record and `put_lock` appends it (the record's size through `lock_bytes_len`).
The pessimistic, shared-lock, async-commit and 1PC arms are dead under the gate (the verifier sees the
contradiction; `amend_pessimistic_lock`, `async_commit_timestamps`, `check_assertion` are trusted at the signature,
`trusted.txt`). The lift is `lemma_prewrite_cert` (`surface/couple.rs`): from the Couple, a fresh start timestamp
(`fresh_start`: no installed record of the key carries it) and the client contract (`lock_floor(l) ==
c[t].initial_floor`; the lock's kind says whether `k ∈ data_keys`), `local_cert` for `Prewrite{t, k}` with the
Couple preserved by `prewrite_view` (the lock inserted) and `view_ok` preserved.

**Landed (2026-10-20), the command.** `commands/prewrite.rs` is in `verus!` with the trait-level `gate`/`cert` of
`WriteCommand` for `Prewrite` (`prewriter_gate`: gate.md G1, G3, G4, G5; `prewriter_cert`: the batch is empty, or it
is the chain over a permutation of the request's mutations). The chain (`prewrite_chain`) threads the batches between
the mutations and each mutation's `prewrite_step` (the primitive-field form of `prewrite_outcome`, over the batches);
a step is a prewrite that went through, or an error the command swallowed with nothing written (a stutter: the
`CommitTsTooLarge` fallback and `AssertionFailed` arms, both outside the gate but visible to the verifier). The
structure follows the code: `PrewriteKind` carries `spec fn optimistic / skips` and `can_skip_constraint_check`'s
contract (the mutations permuted; the skip flag set only over keys with no version), `Optimistic` implementing it
through the sorted forward scan (`sort_mutations_by_key`, `has_data_in_range`, `lemma_range_empty`), `Pessimistic`
through the default; `MutationLock` carries `spec_mutation` and the two request fields; `Prewriter::prewrite`'s
`for` loop names its iterator and keeps the chain, the later keys untouched in the batch
(`lemma_lock_batch_keeps_untouched`) and the byte counter bounded (`prewrite_keys_cost`); a `KeyIsLocked` error
leaves the chain (`locks` non-empty: the batch is discarded by `write_result`), the "committed already" error turns
into the completion without a write (`check_committed_record_on_err`: the buffer cleared, the reply the commit
timestamp), the other errors are replies. `write_result`'s two branches: the batch, or `WriteData::default()`.
Three permutations of the request are in play and the certificate names the one processed (the sorted order) as an
existential. The pessimistic command (`PrewritePessimistic`) keeps the trait's defaults (`gate` false) and is
trusted at the signature. What the spec side still owes (§5): the Couple over the chain (`lemma_prewrite_cert` per
step, threaded as the commit chain will be) and the discharge of `fresh_start`.

**Commit** (`Commit::process_write` → per key `actions::commit::commit`):

| Code | Spec |
|---|---|
| `commit_ts <= lock_ts` → `InvalidTxnTso` | the client contract (d): never under the gate; the error is a reply |
| `load_lock(key)` → `Some(lock)`, `lock.ts == start_ts`, `commit_ts >= lock.min_commit_ts` → `put_write(key, commit_ts, Write{start_ts})`, `unlock_key` | on the primary's store, `k == primary`: `CommitPrimary{t}`; on another key: `ResolveCommit{t, k}` with `commit = Some(commit_ts)` |
| `commit_ts < lock.min_commit_ts` → `CommitTsExpired` | `CommitPrimary` guard `ticket >= lock_min` fails: `Stutter` |
| `load_lock` → `None` or another transaction's lock → `handle_lock_not_found`: `get_txn_commit_record(key)` finds a non-rollback record → `Ok(None)`, nothing written | the **duplicate commit**: nothing to install; on the primary the reply is `ObserveStatus{t}` (the status the client learns), elsewhere `Stutter` |
| … finds a rollback or nothing → `TxnLockNotFound` | outside the slice's runs (needs an abort); the error is a reply |
| `lock.is_pessimistic_lock()` → rollback instead of commit | outside the gate |
| `WriteResult.known_txn_status = [(lock_ts, commit_ts)]` | the status cache's entry: a stable fact (`theorem_no_reversal`) |

The order of actions a multi-key `Commit` command certifies: the keys in request order, each its own
segment; on the primary's store the `CommitPrimary` segment then, at the reply, the `ObserveStatus`
segment (the reply is what makes `commit_auth[t]` true: the client's knowledge the secondaries' requests
will carry as `commit` evidence).

**Landed (2026-10-20), the first certificate.** Three layers, all verified at the default rlimit:

1. *The action* (`actions/commit.rs`, `commit`): `requires` the reader's shape (`rwf`), `view_ok` of the
   snapshot, an encoded key, nothing of the key pending in the batch, the reader and the buffer built from the
   same `start_ts`, `commit_ts > start_ts`, and room in the byte counter (`commit_fits`); `ensures`
   `commit_outcome(v, key, start_ts, commit_ts, old_txn, new_txn, result)`: either the lock on the key was
   `start_ts`'s and admitted `commit_ts` (`min_commit_ts <= commit_ts`), the batch gained exactly the write record
   at `(key, commit_ts)` — `commit_record(lock, start_ts)`: the lock's kind as the write type, its short value,
   its source — then the unlock (`commit_batch`), and the released lock names the key and the timestamps; or the
   duplicate: nothing written and the transaction's record already installed (`installs`), through
   `handle_lock_not_found` → `get_txn_commit_record`. The `TxnLockNotFound` / `CommitTsExpired` errors are
   replies (`r is Ok ==>`). The pessimistic and shared-lock arms are dead under `view_ok` (the verifier sees the
   contradiction; nothing is deleted).
2. *The lift* (`surface/couple.rs`, `lemma_commit_cert`): from `couple(cfg, i, v, s)`, the store's facts
   (`store_facts`), the key hosted and the transaction known, a fresh ticket (`fresh_at`), and the lock the action
   read: `local_cert(cfg, i, s, local_apply(..), commit_label(..))` for `CommitPrimary{t}` on the primary or
   `ResolveCommit{t, k}` elsewhere (the evidence `commit_ev(cts)`: begun, the ticket, the primary's commit), the
   Couple holds again between `commit_view(v, k, cts, bytes)` (the two entries' effect, `lemma_commit_batch_view`)
   and the action's post-projection, and `view_ok` is preserved. The guard's `!commits[t]`, `!aborted[t]` come
   from the lock through `store_facts`; `lock_min[primary] <= ticket` is `commit_ts >= lock.min_commit_ts` and
   `commit_ts > start_ts`.
3. *The command* (`commands/commit.rs`, `Commit::process_write`): `WriteCommand` now carries `spec fn gate` and
   `spec fn cert` (trait-level, so the contract is on the verbatim trait method; commands outside the slice keep
   the defaults `false` / `true`). `gate` = `commit_gate`: `view_ok`, encoded and distinct keys, the byte-counter
   bound. `cert`: `commit_ts > lock_ts`; the batch is the chain of the keys' outcomes (`commit_chain`: buffer states
   `states[0..n]` from an empty buffer of `lock_ts`, each key's `commit_outcome` between consecutive states, the
   written `WriteData` the last state's entries); the reply is `TxnStatus::Committed { commit_ts }`; the status
   cache learns `(lock_ts, commit_ts)`. The loop's invariant threads the ghost `states`/`outs`, keeps every
   later key `untouched` in the batch (`lemma_commit_keeps_untouched`: a commit's two entries concern their key
   only), and bounds the counter by `commit_keys_cost` of the processed prefix.

What is not yet there: the `ObserveStatus` segment at the reply (the reply path is the scheduler's, §4), the
store contract that turns `commit_chain` into appended segments of `H` at the effect event (§4), and the
composition's discharge of `store_facts` and `fresh_at` (§5).

**Point read** (`PointGetter::get` → `load_and_check_lock`, `load_data`):

| Code | Spec |
|---|---|
| `snapshot.get_cf(CF_LOCK, key)` → a lock; `Lock::check_ts_conflict`: `lock.ts > ts` ∨ non-data lock ∨ `lock.min_commit_ts > ts` → proceed | `readable_local` |
| … else `KeyIsLocked` | `readable` fails: `Stutter` (the client resolves and retries) |
| `load_data`: `seek_write(key, ts)` from `ts` downwards, skipping `Lock`/`Rollback` records, to the first `Put`/`Delete` → the value / `None` | `ReadKey{ Read{ts, kid k, writer} }` with `writer` the record's `start_ts` (0 if none): `latest_local` by the cursor's order |

**Landed (2026-10-20).** `mvcc/reader/point_getter.rs` is in `verus!`: `PointGetter::get` `requires` the gate (`pg_gate`,
gate.md G6), `view_ok` and an encoded key, and `ensures` `read_lock_ok` (the lock seen, if any, lets the read
through: `lock_lets_through` under snapshot isolation) and `read_value_ok` (`Some`: the newest data version at or
below `ts` is a `Put` and the value is its short value, or the default CF's entry at its start timestamp, or empty
when values are omitted; `None`: that version is a `Delete`, or there is no data version at or below `ts`:
`no_data_below`). The proof follows the cursor: a prefix seek to `(key, ts)` lands on the newest version
(`lemma_seek_found`; the cursor contract now says a found prefix seek shares the target's user key), the loop
steps to the next older version (`lemma_next_version`, `lemma_next_miss`: nothing in between, nothing below) while
the versions passed are non-data; the last-change hints and the newer-data / RC paths are dead under the gate. The
lift is `lemma_read_cert` (`surface/couple.rs`): with the Couple and the store's facts (a locker's and an installed
record's transaction known to the configuration), `readable_local` from `lock_lets_through` (a lock above the read,
a `Lock`-kind lock on a non-data key, or a lock minimum above the read; bypass empty, `ts < MAX`), `latest_local`
with `newest_writer` (the newest data version's start timestamp, 0 when none; every installed data version at or
below `ts` is at or below it); the view is unchanged and the Couple holds of the post-projection as it stands.
`view_ok` gained the positive-timestamp clauses (a TSO timestamp; `writer != 0`).

**Cleanup / rollback of one key** (`Cleanup`, `Rollback`, `ResolveLock` → per key `actions::cleanup::cleanup` →
`rollback_lock` / `check_txn_status_missing_lock`; landed 2026-10-21: the action contracts; the certificates, the
bridge and the driver follow):

| code path | spec |
|---|---|
| `load_lock(key)` → the transaction's own lock; `current_ts != 0` and `lock.ts.physical() + lock.ttl >= current_ts.physical()` → `KeyIsLocked` | the lock has not expired: no action (the error is a reply); `current_ts` is the request's (the clock, a host fact) |
| own lock, expired (or `current_ts == 0`) → `rollback_lock`: `get_txn_commit_record` finds `t`'s rollback → `unlock_key` alone | `ResolveAbort{t,k}` with the rollback there already (a secondary: `wf` forbids a locked primary with its rollback) |
| … no record of `t` → `delete_value` (a long `Put`), `put_write(key, t, Rollback)` (protected iff `key` is the lock's primary or a pipelined-DML generation), `collapse_prev_rollback` when unprotected rollbacks are collapsed (`Rollback` / `ResolveLock`: `!protect_rollback`), `unlock_key` | `AbortPrimary{t}` at the primary (`begun`) / `ResolveAbort{t,k}` at a secondary (`decided_against`): `Lock(k) := ⊥`, `Rollback(t,k) := ⊤` (+ `Aborted(t)`); then `Collapse{c,k}` for the earlier rollback `(c,k)` deleted, if any |
| … a non-rollback record of `t` → `panic!` | unreachable: `lock_consistent` (a locker has no record on its key: `store_facts`) |
| … `overlapped_write = Some` (another transaction committed at `t`) → the record flagged (`has_overlapped_rollback`, the reader's fence) when protected — the primary, the `Cleanup` / `CheckTxnStatus` commands, the fence — else nothing written | [T3b-5 step 3c-i] the flag: `AbortPrimary{t}` / `ResolveAbort{t,k}` with the flagged record as the rollback; [T3b-5 step 3c (C)] no record: the own lock at a secondary → `ResolveAbort{t,k}` then `Collapse{t,k}` (one stage), a missing lock → `Collapse{c,k}` alone or a stutter |
| no lock of `t` → `check_txn_status_missing_lock`: a commit record of `t` → `Committed` (the `Committed` error) | the transaction committed: no action (the reply) |
| … a rollback of `t` → `RolledBack`, nothing written | a duplicate: `Stutter` |
| … no record → the collapse (iff `MissingLockAction::Rollback`), `mark_rollback_on_mismatching_lock` (a no-op under the gate: it marks async-commit locks only), `put_write(key, t, Rollback)` | `AbortPrimary{t}` / `ResolveAbort{t,k}` with no lock to remove: `Rollback(t,k) := ⊤`; `Collapse{c,k}` first if one was deleted |

The contract (`actions/cleanup.rs`, `actions/check_txn_status.rs`, the outcomes in `surface/abort.rs`): `cleanup`
`requires` the gate (`view_ok`, an encoded key, nothing of the key pending in the batch, the request's `start_ts` in
both the buffer and the reader), the two store facts `lock_consistent(v, k)` and `slot_free(v, k, t)` (through the
Couple from `store_facts` and `fresh_start`: the composition's obligation) and the byte-counter bound
(`rollback_fits`); it `ensures` `cleanup_outcome`: with the own lock, `rollback_outcome` (the lock released at
commit timestamp zero, not pessimistic; the unlock alone when the rollback is on the key already, else
`rollback_batch`: the long value's deletion if the lock carried one, the record, the collapse of an earlier rollback
`c < t` if asked for, the unlock); without it, no lock released, and nothing written when the rollback is there
already, else (no record of `t`) `rollback_put`: the collapse iff unprotected, then the record.
`check_txn_status_missing_lock` reports `missing_lock_outcome` (the four statuses, with `installs` / `rolls_back` /
`no_record` as the record found), `collapse_prev_rollback` `collapse_outcome` (nothing, or the newest version at
or below `t`, a rollback of `c <= t`, deleted), `check_determined_txn_status` `determined_status` (the pessimistic
path's reading of the same records). The label (`AbortPrimary` iff `k == c[t].primary`) is a ghost choice from the
configuration; the lock's `primary` field is not coupled (it decides the record's protection only).

**Landed (2026-10-21), the certificates** (`surface/abort.rs`). `lemma_abort_cert`: from the facts the action read
(the lock `t`'s or not: `unlock`; `t`'s rollback on the key or not: `record`; no commit record of `t` on the key;
the slot at `t` free), the local guard of `AbortPrimary{t}` (on the primary; the evidence `begun`) or
`ResolveAbort{t,k}` (elsewhere; the evidence `decided_against`) holds of the projection, the batch's effect
(`abort_view`: the lock gone if `t`'s, the record at `t` if new, the long value gone if the lock carried one)
carries the Couple to the action's effect, the store's facts survive, and the view stays well formed.
`lemma_collapse_cert`: the rollback record at `(k, c)` deleted while a later version stands on the key (the
collapsing rollback's record, which the batch wrote before or after: the views commute), `Collapse{c,k}`'s guard
is the record itself (its transaction known: `store_facts`), the Couple's cover for `c`'s abort (and for any abort
whose cover witness was `c`'s record) survives through the later version. A rollback that collapses is therefore
two segments, the abort then the collapse, whatever the batch's order.

**Landed (2026-10-21), the bridge and the driver.** `lemma_cleanup_segments` (`surface/abort.rs`) folds a
`cleanup_outcome` into the log stage by stage (`cu_stages`: none for a duplicate without the lock, the rollback's
segment, the collapse's): the witnesses of the outcome's batch (`cu_witness`: the long value's deletion and the
collapse) are read off the outcome, the flags of `lemma_abort_cert` off the view (`cu_own`, the rollback present
or not), the two store facts through the Couple (`lemma_lock_consistent_of`, `lemma_slot_free_of`); the batch's
effect is the view after the stages (`lemma_cleanup_batch_view`: `rollback_batch` writes the record then the
collapse, `rollback_put` the collapse then the record, the same view). `lemma_cleanup_log_composed`
(`surface/compose_bridge.rs`) extends the run: the rollback's evidence (`lemma_ev_abort`: at the primary the
transaction begun; elsewhere the primary's abort observed into the store's history, `abort_auth`, or the client's
cancellation), the collapse's none. `commands/cleanup.rs` is in `verus!` with `gate` = `cleanup_gate` (gate.md G8)
and `cert` = the outcome of the key from an empty buffer, the rollback protected; `drive_cleanup`
(`surface/drivers.rs`) runs it on the store: the gate from the Couple, the segments appended at the write.

**Check of a transaction's status** (`CheckTxnStatus::process_write` → `check_txn_status_lock_exists` with the
transaction's lock, `check_txn_status_missing_lock` without; landed 2026-10-21, end to end):

| code path | spec |
|---|---|
| `load_lock(primary)` → the transaction's lock; `verify_is_primary` and the lock's `primary` is not the key → `PrimaryMismatch` (the lock not pessimistic under the gate) | no action (the error is a reply) |
| the lock's TTL expired (`lock.ts.physical() + lock.ttl < current_ts.physical()`) → `rollback_lock(.., collapse = true)` → `TtlExpire` | `AbortPrimary{t}` (`begun`), then `Collapse{c, k}` if an earlier unprotected rollback was collapsed (the rollback shape, collapsing on the lock path) |
| not expired; `lock.min_commit_ts != 0`, `caller_start_ts` real and `>= min_commit_ts` → `min_commit_ts := max(caller_start_ts + 1, current_ts)`, `put_lock` → `Uncommitted{lock', pushed}` | `PushMin{t, lower}` with `lower = lock_floor(lock')` (`begun`): `Pushed(t) := lower`, `LockMin(k) := lower`; the guard reads `t` pending from the primary's records (not committed) and the Couple's invariant (not aborted) |
| not expired, no push → `Uncommitted{lock, pushed}` | `Stutter` |
| no lock of `t`: a commit record → `Committed` (the status cache learns it); a rollback → `RolledBack` | `Stutter` |
| no lock, no record, `rollback_if_not_exist` → the protected rollback record → `LockNotExist` | `AbortPrimary{t}` with no lock to remove (the rollback shape, protected on the missing-lock path: no collapse) |
| no lock, no record, `!rollback_if_not_exist` → `TxnNotFound` | no action (the reply) |
| the lock pessimistic / async-commit / shared | outside the gate (dead under `view_ok`) |

The contract (`actions/check_txn_status.rs`): `check_txn_status_lock_exists` `requires` the gate, the lock as read
and the two store facts, and `ensures` `lock_exists_outcome` (`surface/abort.rs`: `TtlExpire` with
`rollback_outcome(.., collapse = true)` and `expired`; `Uncommitted` with the pushed record `pushed_lock` and
`push_batch`, or the lock as it was, and the reply's `min_pushed_flag`); the command's `cert` is `check_outcome`
(the lock path or `missing_lock_outcome` with `rollback_spec(rollback_if_not_exist)`), the reply the status, the
status cache a commit found. The certificate `lemma_push_cert`: `t` holds its primary, so it is not committed (its
primary's records) and not aborted (the Couple's invariant); the new record's minimum is at least the old one's;
the rewritten record carries the Couple (`lock_min[k] = lock_floor(lock')`). The bridge `lemma_check_segments`
reads the outcome as the rollback shape `rollback_shape_outcome(.., collapse_own = true, collapse_missing = false)`
(`lemma_check_is_rollback`; the cleanup is the same shape with `(!protect, !protect)`), the push's one segment
(`lemma_push_segment`), or none; `lemma_check_log_composed` extends the run (`begun` for both labels); `drive_check`
runs the command (`check_ready`: the request names the transaction's primary, a client-contract hypothesis).

**Rollback** (`Rollback::process_write` → per key `cleanup(.., current_ts = 0, protect_rollback = false)`; landed
2026-10-21, end to end): each key is the cleanup's rollback shape with the unprotected rollback — collapsing an
earlier unprotected rollback on both paths — in the order of the request, over the running view
(`rollback_chain`, `commands/rollback.rs`: the chain's `cert` as `Commit`'s). The bridge
(`lemma_rollback_chain_segments`, `surface/abort.rs`) folds the chain key by key: a key's outcome, certified at
the snapshot, holds at the running view because the earlier keys' entries do not concern it
(`lemma_cleanup_outcome_stable`, `lemma_cleanup_keeps_untouched`; the keys are distinct, G10), and each key's
stages are the cleanup's (`cleanup_log` at the running view: `rollback_log`); nothing is installed, so every key
stays fresh for the transaction. `lemma_rollback_chain_composed` extends the run with the evidence per key
(`abort_evidence_keys`: at the primary the transaction begun; at a secondary the primary's abort observed into the
store's history, or the client's cancellation — the environment's `Cancel` is not yet a supported action of the
node log, so a run rolling back secondaries goes through `ObserveStatus` after the primary's abort); `drive_rollback`
runs it. The reply is `Res`.

**ResolveLockLite** (`ResolveLockLite::process_write` → per key `commit(.., commit_ts)` when the resolver carries a
commit timestamp, `cleanup(.., 0, protect_rollback = false)` otherwise; landed 2026-10-21, end to end): the command is
the commit chain of the keys (`commit_chain`, as `Commit`; the status cache learns `(start_ts, commit_ts)`) or their
rollback chain (`rollback_chain`, as `Rollback`), by the status the resolver carries (`lite_gate`, gate.md G11; the
`cert` is the one chain or the other). `drive_resolve_lite` runs it with the commit's premises and evidence
(`begun`, `ticketed`, a secondary's commit `authorized` by the primary's reply) or the rollback's
(`abort_evidence_keys`): the resolver has read the primary's status (`CheckTxnStatus`) before, and the run's history
holds it (`ObserveStatus`).

**ResolveLock** (`ResolveLock::process_write` → per lock `(key, lock)` of the read phase's scan: `commit(..)` at the
status map's timestamp for `lock.ts`, or `cleanup(.., 0, protect_rollback = false)` when the status is zero; the loop
stops once the batch reaches `MAX_TXN_WRITE_SIZE` and hands the rest to the next read phase; landed 2026-10-21, end
to end): the command is a heterogeneous chain over a prefix of the locks (`resolve_chain(.., done)`, each lock its
own transaction: `resolve_outcome_at` is the commit's outcome or the cleanup's), certified at the snapshot and
folded at the running view (`lemma_resolve_chain_segments`: a commit's segment with `lemma_commit_cert` and the
commit's frame on the other keys, `lemma_commit_keeps_facts`; a rollback's stages as the cleanup's; each remaining
lock's key stays fresh for its own action, `rl_fresh`, and untouched). `lemma_resolve_chain_composed` extends the
run with the evidence per lock (`resolve_evidence`: a commit's `begun` / `ticketed` / `authorized`, a rollback's as
`Rollback`'s); `drive_resolve` runs it (`resolve_ready`). The status cache learns the commits the chain performed
(`known_txn_status`, sorted and deduplicated by a trusted helper: the entries as a set). The pessimistic arm of the
commit's error handling is dead under the gate (no pessimistic locks); the continuation (`ResolveLockReadPhase`) is
built by a trusted helper (a host command).

## 4. The chain as segments; windows, effect and receipt

**4.1 The bridge (landed 2026-10-20, `src/ports/tikv/surface/segments.rs`).** A command's certificate (§3) is a
chain over the keys it processed at the snapshot's view `v`: the buffer states between the keys and each key's
outcome (`commit_chain`, `prewrite_chain`). The bridge folds such a chain into the store's log, one `action_seg`
per key the command wrote, and nothing for a duplicate commit, a prewrite of the transaction's own lock, a
`CheckNotExists`, or an error the command swallowed (those steps leave the buffer as it was):

```
commit_log(cfg, H, keys, t, cts, outs, j)       the log after the first j keys' segments
prewrite_log(cfg, H, v, ms, start_ts, outs, j)  (the writing test reads the snapshot's view: prewrite_writes)

lemma_commit_segments / lemma_prewrite_segments  (by induction on j)
  requires  log_inv(H) ∧ fully_closed(H) ∧ view_ok(v) ∧ couple(cfg, i, v, replay(H)) ∧ store_facts(replay(H))
            the chain at v; keys_hosted / muts_hosted (encoded, distinct, hosted here, keys of t; for a prewrite the
            client contract: the mutation kinds name t's data keys, the request's floor is t's initial floor);
            tx_known(t); fresh_at(replay(H), k, cts) / fresh_start(replay(H), k, t) for every key
  ensures   log_inv ∧ fully_closed of the log with the first j segments
            couple(cfg, i, view_after(v, states[j]), replay(that log))      -- the Couple threaded through Δ
            view_ok(view_after(v, states[j])) ∧ store_facts(replay(that log))
            the remaining keys still fresh, and untouched by the batch so far
```

Each step applies the key's certificate (`lemma_commit_cert`, `lemma_prewrite_cert`) at the view the batch has
reached: the key's facts there are the snapshot's, because the earlier keys' entries do not concern it
(`lemma_untouched`; keys are distinct), the certificate yields `local_cert`, `lemma_action_seg` appends the
segment, and the batch's effect on the view (`lemma_commit_batch_view`, `lemma_lock_batch_view`) is the view the
certificate coupled. Two facts are carried across the keys: `store_facts` (a commit installs `(t, k)` for a known
`t` and unlocks `k`; a prewrite locks `k` for a known `t` whose guard says `(t, k)` is not installed:
`lemma_commit_keeps_facts`, `lemma_prewrite_keeps_facts`) and the freshness of the other keys (a commit touches
only its own key's installed set). A prewrite's long value lands in the default CF, which neither the Couple nor
`view_ok` reads (`lemma_couple_lock_write`, `lemma_view_ok_lock_write`).

**4.2 Certificate stability (roadmap §3.4, landed with the bridge).** Between the snapshot and the effect, other
commands' batches are applied; under the latches on the command's keys those batches do not concern them. Both
chains read only their keys (`lock_at`, the versions, the rollbacks of `kb`), so `lemma_commit_chain_stable` and
`lemma_prewrite_chain_stable` restate the chain at `view_after(v, delta)` for any `delta` untouched on the keys
(and `prewrite_log` is the same from either view, `lemma_prewrite_log_stable`); `lemma_commit_chain_untouched` /
`lemma_prewrite_chain_untouched` give the other half: a chain of other keys is such a `delta`. So interleaving (i)
of roadmap §5 is a pure-spec composition of these lemmas: `A` snapshots at `H_0`, `B` (other keys) takes effect at
`H_1 = commit_log(H_0, ..)`, `A` takes effect at `H_2 = commit_log(H_1, ..)` with its chain re-read at `H_1`'s
view and its freshness facts re-derived from `wf` at `H_1` (`lemma_fresh_at`, §5). The three remaining
premises at the effect, `couple(cfg, i, v_eff, replay(H_eff))`, `view_ok(v_eff)` and `store_facts`, are the
store's invariant, which the bridge preserves.

**4.2b Certificate stability for the T1c commands (2026-10-21, `surface/abort.rs`).** `lemma_rollback_chain_stable`,
`lemma_resolve_chain_stable` and `lemma_check_outcome_stable` say what `lemma_commit_chain_stable` says of a commit: a
rollback's, a resolve's and a check's certificate reads its keys alone (the lock, the records of the key; the
batches are view-independent), so it holds at any view that differs from the snapshot's on other keys — the
batches other commands append between the snapshot and the effect, under the latches on the command's keys.
`drive_rollback_commit` is interleaving (i) with a rollback: the rollback snapshots, a commit on other keys runs to
its effect, the rollback takes effect; its keys stay fresh (a commit installs on its own keys only) and its
evidence stands (`abort_auth` untouched by a commit).

**4.3 The store contract (landed 2026-10-20, `src/ports/tikv/surface/store.rs`).** Roadmap §3.3, §3.5 and §3.6 (b)
as a host trait, `Engine`, declared and not implemented (a host trait in the index's sense, as `Snapshot`): its
specification state is the store's history `H` (the node log) and its applied view, and

```
store_inv(cfg, i, H, v) ≜ log_inv(H) ∧ fully_closed(H) ∧ view_ok(v) ∧ couple(cfg, i, v, replay(H)) ∧ store_facts(replay(H))

snapshot()                 ensures  s.mvcc_view() == view                     -- a certified prefix, with store_inv
read_snapshot(key, ts)     ensures  s.mvcc_view() == view, H' == read_log(H, view, key, ts)
                                    (the read's segment when the view admits the read, `read_admitted`; else H)
write(batch, H2)           requires extends(H, H2), store_inv(cfg, i, H2, view_after(view, batch))
                           ensures  H' == H2, view' == view_after(view, batch), the receipt names H2    -- the effect
complete(H2)               requires extends(H, H2), store_inv(cfg, i, H2, view)
                           ensures  H' == H2, view' == view                                           -- no write
applied(receipt)           ensures  extends(receipt.H, H)                                              -- the receipt
```

The effect event's trusted append is the `write` contract: the host promises that the batch is applied atomically
and that the certified history explaining it becomes the store's; the proof's part is the `requires`, which the
bridge of §4.1 discharges. The read's window is the snapshot event itself: the segment a read closes is a function
of the view (`read_of`, `readable`), so the snapshot that produced the view appends it, and the getter's result is
bound to it afterwards (`read_value_ok` at that view). `lemma_read_log_inv` shows the appended segment keeps
`store_inv` (through `lemma_read_cert`; the empty bypass set the getter carries is the witness).

**4.4 The drivers (landed 2026-10-20, `src/ports/tikv/surface/drivers.rs`).** The interleavings of roadmap §5 as
verified runs of the verbatim commands on the `Engine` contract, each `requires store_inv` and the requests'
readiness (`commit_ready`: keys hosted, timestamps a TSO pair, commit timestamp fresh at each key;
`prewrite_ready`: `muts_hosted` with the client contract, start timestamp fresh; `disjoint_keys` where the latches
of T2 will stand) and `ensures store_inv` and that the history only grew:

| Driver | Interleaving | What the proof does |
|---|---|---|
| `drive_commit_commit` | (i) `a` snapshots, `b` (other keys) runs to its effect, `a` takes effect | `b`'s chain folded at `H_0`; `a`'s chain, certified at `v_0`, re-read at `v_1` by `lemma_commit_chain_stable` with `lemma_commit_chain_untouched` as the frame; `a`'s freshness carried across `b`'s segments (`outside`) |
| `drive_read_after_effect` | (ii) `b` takes effect, a point read snapshots and reads, then `b`'s receipt | `read_snapshot` appends the read's segment; `lemma_read_log_inv`; the getter's `read_lock_ok` / `read_value_ok` give `read_admitted` at the store's view, so the value returned is the certified segment's |
| `drive_duplicate_in_flight` | (iv) `b` snapshots, `d` (all keys unlocked, i.e. installed already) completes without a write, `b` takes effect | `lemma_commit_chain_unlocked`: every outcome of `d` is the duplicate's, the batch is empty, `complete` appends `commit_log` (no segment); `b` at the unchanged view |
| `drive_prewrite_commit` | the run of the slice: `t` prewrites, then commits the same keys | the prewrite's chain over the sorted mutations (`permuted` now exposed by `prewriter_cert`; `lemma_muts_hosted_perm`), or the completion without a write; the commit at the new history, its freshness facts surviving the prewrite (installed / rollback unchanged) |

| `drive_cleanup` (T1c) | a cleanup runs on the store (the primary's own abort with `begun`, or a secondary's with the abort observed or the client's cancellation) | the two store facts from the Couple; the outcome's one or two segments (`cleanup_log`) appended at the write |
| `drive_check` (T1c) | a check of a transaction's status at its primary (`begun`) | the TTL rollback's segment(s), the push's, or none (`ck_log`) appended at the write |
| `drive_rollback` (T1c) | a rollback of several keys (the chain of unprotected cleanups) | the store's facts per key from the Couple; the chain folded key by key at the running view (`rollback_log`) appended at the write |
| `drive_resolve_lite` (T1c) | a lite resolve: the keys committed or rolled back by the status the resolver carries | the commit chain (as `drive_commit_commit`) or the rollback chain (as `drive_rollback`) appended at the write |
| `drive_resolve` (T1c) | a resolve over the locks a scan found, each committed or rolled back by its status | the heterogeneous chain folded lock by lock (`resolve_log`) appended at the write |
| `drive_rollback_commit` (T1c) | (i) with a rollback `a` and a commit `b` on disjoint keys: `b` takes effect first | `a`'s chain stable at `b`'s effect (`lemma_rollback_chain_stable`), its keys fresh, its evidence untouched |
| `drive_latch_parked` | (iii) `a` holds its latches and runs; `b` acquires partially (a shared hash), is parked; `a`'s release wakes `b`; `b` re-acquires, runs at the store `a` left, releases | `latch.rs` in `verus!` (§4.5): `a`'s `acquire` succeeds (its hashes free); `b`'s pending hash is one of `a`'s, after `a`'s `release` its owner is `b` (nobody else was queued) and `b` is in the wake-up list; `b`'s second `acquire` succeeds; `b` may commit `a`'s keys (distinct commit timestamps: every key keeps its freshness at another timestamp) |

What the drivers do not yet do: tie
their final histories to the composition (`theorem_compose_tikv` over the stores' and the environment node's logs
with a causal schedule: acceptance point 1 proper), and run as differential tests against an in-memory engine.

**4.5 The latch (landed 2026-10-20, `src/ports/tikv/storage/txn/latch.rs` in `verus!`).** The queue of a slot is
specified by its entries with the holes dropped (`compact`); the facts the scheduler's ownership rests on
(roadmap §3.5) are read off it: `owner(h) = first_by_hash(queue(h), h)` (the command at the front of hash `h`) and
`queued(h, c)`. `acquire(lock, who)` requires `lock_ready` (the owned prefix fronted by `who`; the next hash not
queued for `who` or already fronted by it: a first call or a wake-up; the rest not queued) and ensures, per hash,
`queued` as before plus `who` on the hashes it pushed, `owner` as before or `who` where the queue was empty, and
`lock_ok` on success / `lock_waiting` (the pending hash queued behind its owner) on failure. `release(lock, who,
keep)` requires `who` at the front of its owned hashes (the original's `assert_eq!`) and the kept lock a sorted
subset, and ensures `released` per owned hash (`who` out of the queue; a kept hash fronted by the next command,
a released one by whoever is next, who is in the wake-up list), the other hashes untouched. The slot mutex is
sequentialised (`&mut self`; `take_slot` / `put_slot` where the original locks and unlocks): the contracts are
those of the queue logic, and T2's multi-threaded scheduler puts the mutex back around them, where the ownership
tokens of framework §12 will be minted by its cid allocator. What the latches yield for the drivers:
`lemma_latched_disjoint` (two commands holding all their latches have disjoint keys: an equal key has an equal
hash and a hash has one front) discharges the `disjoint_keys` premise of (i) and (iv).


**4.7 The tokens the latches yield (T2-1, landed 2026-10-21, `storage/txn/latch.rs`, `surface/views.rs`).** Roadmap §3.5
asked the latch proof for the ownership tokens of framework §12, and T-slice's `latch.rs` gave the queue facts alone
(`owner` / `queued`). The tokens are now resources (vstd's authoritative-map resource over an infinite map,
`GhostISubmap<u64, HashSlice>`: one entry per hash, its value the hash's slice of the applied view, `slice_of`, which
T2-2 ties to the store). Each slot carries, as ghost state beside its queue, the tokens of its hashes that no command
holds (`toks`) and the set of hashes whose front command holds the token (`collected`); `Latches::wf` says a slot's
tokens are exactly those of its uncollected hashes and that a collected hash has a front command (`slot_wf`). `acquire`
takes the caller's token map (`holds(mine, lock)`: the tokens of the owned hashes) and, for every hash it comes to own —
an empty queue it pushes onto, or a wake-up with `who` already at the front — moves the hash's token from the slot into
`mine` and marks the hash collected; a hash it has to wait for moves nothing. `release` returns the owned hashes' tokens
to their slots (a kept hash's token waits in the slot for the next command, uncollected, as the queue has it at the
front). `Latches::new` receives the whole token map (the store mints it, T2-2) and shares it out by slot.
`lock_ok` now also says the owned prefix is collected and `lock_ready`'s wake-up case says the pending hash is not: the
state between two calls is the token's whereabouts as much as the queue's.

What this buys: exclusivity without a queue argument. Two token maps of one store are disjoint by the resource
(`lemma_tokens_disjoint`: `GhostISubmap::disjoint`), so two commands holding the tokens of all their hashes hold
disjoint hashes, hence disjoint keys (`drivers::lemma_tokens_disjoint_keys`, beside `lemma_latched_disjoint`, which
reads the fronts). Driver (iii) passes the tokens through its two acquires and two releases (`drive_latch_parked`), and
the latch unit tests pass `Tracked::assume_new()` for them (the port ledger, §4.18 of `port-audit.md`). The queue
methods (`pop_front`, `wait_for_wake`, `push_preemptive`, `maybe_shrink`) now say the token fields are untouched: a
`&mut self` method's contract is the whole struct's. Not modelled: the pessimistic path's `force_assume_acquired`
(outside the gate) collects no token; the kept hash's token stays in the slot.

**4.8 The store agrees with the tokens (T2-2, landed 2026-10-21, `surface/store.rs`, `surface/views.rs`,
`surface/segments.rs`, `surface/drivers.rs`).** The token's value is the hash's slice of the applied view
(`slice_of`), and the store is where that is made true: `Engine` names the token map's location (`toks_id`) and
gains three operations. `fresh_tokens` mints the whole map, every token valued at the current view's slice, and opens
a new epoch of the store's tokens (the latches of a run are built from one such map); `agree(toks)` is the trusted
agreement with the authority the host keeps beside the applied state: every token held says what the current view's
slice of its hash is; `write_held(batch, toks)` is the write-effect event under the latches: it requires the tokens
of every hash the batch writes (`batch_held`: a lock entry's user key, a versioned entry's user key) and updates them
to the new view's slices. The token-free `write` stays as the T1 drivers' interface (the latches are the host's there,
`host-contract.md` §3), and it closes the epoch (`toks_id` changes), so no agreement from before it survives: the two
interfaces cannot be mixed into a contradiction (the lesson of kad's environment axioms).

The frame a token gives is `key_same(v, v2, kb)`: the two views agree on the key's lock entry and on its versions at
every timestamp (`lemma_slice_frame`: equal slices at the key's hash). It is exactly what `lemma_untouched` gives from
"the batch does not concern `kb`", so the stability lemmas have a second form that takes `key_same` in place of a
batch (`lemma_commit_chain_stable_same`; the others follow as T2-3 needs them), and `lemma_commit_chain_held` says a
commit chain's batch writes its keys' hashes alone. Driver (i) under the latches, `drive_commit_commit_latched`:
`a` and `b` acquire (their tokens collected), `agree` fixes both token maps at the shared snapshot's view, `b` takes
effect through `write_held`, a second `agree` on `a`'s untouched tokens says the new view has the same slices on
`a`'s hashes, and `a`'s chain is carried over by `lemma_slice_frame` + `lemma_commit_chain_stable_same` — the proof
reads nothing of `b`'s batch; the keys' disjointness (for the composition's `outside`) is the tokens'
(`lemma_tokens_disjoint_keys`). If `b` is parked behind `a`, `a` releases and the driver stops. The harness's
`MemEngine` holds the authority (`auth`) and scenario G runs the driver (trace lines `fresh_tokens`, `(held)`).

**4.6 The run composed: acceptance point 1 (landed 2026-10-21).** `src/protocol/TiKV/compose_ext.rs` keeps a run —
the stores' and the environment node's logs with a causal schedule (`compose.rs`) — *complete* (every segment
scheduled, every log ending at a close) and extends it one segment at a time: `lemma_extend` says that appending
`action_seg` to one node's log and that node to the schedule keeps the run composed, provided the new segment is
certified (`log_inv`) and its evidence holds in the run's final state (`ev_ok`); the final state moves to the
segment's post-state at that node, and in a composed run every node's component is its log's full replay
(`lemma_final_replay`), carrying the spec's invariant (`lemma_final_inv`). The store contract (§4.3) keeps the
environment's log and the schedule beside the store's history (`Engine::env`, `Engine::sched`); `write` and
`complete` require the appended history composed under the new schedule (`compose_bridge::store_composed`), and
the TSO's and the client's actions are hooks that append environment segments (`begin`, `snapshot_ts`,
`issue_commit`, with the claims the composition checks as their preconditions) while the primary's reply appends
`ObserveStatus` (`observe`). `compose_bridge.rs` gives the evidence of the slice's labels from the run's state
(`lemma_run_state`: in the single-store configuration the composed state's `tickets` / `snapshots` / `lower` are
the environment's, its `locks` / `commits` / `commit_auth` the store's) and composes the bridges' folded logs
(`lemma_commit_log_composed`, `lemma_prewrite_log_composed`, `lemma_read_log_composed`, `lemma_observe_composed`,
`lemma_env_begin` / `lemma_env_snapshot` / `lemma_env_issue_commit`). The drivers carry `run_ok` (the store's
invariant and its run composed) through every step, and `theorem_run` is the composition theorem applied: the run
is a behaviour of `model.rs` with `inv` at every state — the chain from the verbatim `process_write`s to the
spec's `step` is closed end to end, not only per command.

The run of the slice (`drive_run`): `t` prewrites its mutations (composed: `Prewrite{t, k}` segments, their evidence
`Begin{t}` in the environment); the client checks every key of `t` carries its lock (`locks_held`, through the
`Snapshot` contract: this is what makes the TSO's `all_locked` claim true) and asks for the commit timestamp
(`issue_commit`: `pending`, `all_locked`, the floor, no ticket yet); `cp` commits the primary alone (the primary's
outcome is a write, since `t` is not committed: `CommitPrimary{t}` with the ticket as evidence), the store replies
(`observe`: `CommitAuth(t)` set from `Commit(t)`); `cs` commits the secondaries (`ResolveCommit{t, k}` with the
reply as evidence). Two client-contract rows follow (gate.md C4): a commit request carries the primary alone or
secondaries only (TiKV's client commits the primary first), and the secondaries' request is sent after the
primary's reply. The other drivers take the evidence as premises (`commit_evidence`: begun and ticketed; a
secondary's authorization in the store's history; `snapshotted` for a read) and compose their appends the same way.
### 4.9 The scheduler invariant (T2-3b)

The scheduler's synchronous parts (`storage/txn/scheduler.rs`, verbatim: `port-audit.md` §4.19–4.21) run as atomic
steps of the model between the host's asynchronous ones; what they keep is `sched_inv` over the task slots, the
latches and the pool's ready queue. **`slots_ok`:** the latches are well formed; every slotted context sits in its
cid's slot, was generated (`cid <= id_alloc`) and is **`ctx_ok`**: its lock is well formed and `lock_ready` (the owned
prefix fronted by the command and collected, nothing queued beyond the pending hash, the pending hash not queued or
already fronted) or `lock_waiting` (queued behind another command at its pending hash); it holds the tokens of its
owned hashes (`holds(toks, lock)`, §4.7); its pessimistic list is empty; a context not yet owned still carries its
callback; a context whose task was taken (in the pool or executing) holds all its latches; a present task is the
context's own command. Every pooled task's command is slotted with its task taken and its latches all held, and the
pool's cids are distinct. **The queue clause:** every queue entry names a slotted command, on one of its lock's hashes
— so a wake-up finds its context, and a command's entries beyond its owned prefix are exactly the pending one.

Three relations carry the steps. **`others_ready_kept(s0, s1, cid)`:** a step of `cid` leaves every other ready
context (slotted, hashes left, at the front of its pending hash) as it was — the wake-up loop of a release relies on
it: the release names its wake-ups as `wake_seq` (`latch.rs`), a sequence of distinct cids each at the front of a hash
that was `cid`'s, so waking one leaves the others ready and never wakes `cid`'s successor twice. **`pool_grew`:** the
ready queue only grows. **`no_new_ctx`:** no context is added — so a finished command stays gone across the wake-ups
its release triggers. The recursion `release_latches` → `try_to_wake_up` → `finish_with_err` (a woken command whose
deadline passed is finished, which releases, which wakes) terminates on `(ctx_count, phase)`: a finish drops a context
(`lemma_dequeue_inv`), the phases 2 / 1 / 0 order the three otherwise.

**The chained command.** `on_read_finished` / `on_write_finished` dequeue the finishing command, schedule its
`NextCommand` if any, then release — so the successor acquires while the queues still name its predecessor. The
invariant between the dequeue and the release is `sched_inv_except(cid, lock)` = `inv_mod(cid, lock)` (the queue
clause admits `cid`'s entries on `lock`'s hashes besides the slotted commands') with `cid` unslotted; `schedule_command`
is proved under `inv_mod(gcid, glock)` (ghost parameters), and `lemma_inv_mod_after_ctx` — one command's context
changed or inserted, a hash's front changed only from free to it, it alone queued anew on its own hashes — serves
both the plain steps (`sched_inv` is `inv_mod` with a slotted command's own lock, `lemma_inv_of_mod_slotted`) and the
chained one. The release's precondition (`cid` at the front of its owned hashes with their tokens collected, queued
nowhere else) survives the successor's acquire because a front changes only from free, collection only grows, and
only the successor is queued anew (`lemma_release_ready`).

**What the handlers take from the host** (`host-contract.md` §3): the finishing command is executing (slotted, its
task taken by `next_ready`, not in the pool) and the finishing path owns its callback (upstream's `try_own` on the
executing path); the engine's write outcome is determined (`is_undetermined_error`); a result to reply with exists
(`pr` or the context's); no pessimistic lock was acquired. The fresh scheduler (`new_for_port`) satisfies the
invariant on well-formed latches with empty queues (`lemma_new_inv`). T2-3c composes the handlers into `drive_any`
and ties `sched_inv` to `run_ok`: the tokens a context holds agree with the store (§4.8), so an in-flight command's
snapshot agrees with the view on its hashes at its effect.

### 4.10 The host invariant (T2-3c)

The host's steps (`scheduler.rs`, `Host`) are the asynchronous events upstream spawns on the pool, run one at a
time over the verified scheduler and the store contract; `host_inv` is what every step keeps. **The store:**
`run_ok` (§4.8). **The scheduler:** `sched_inv` (§4.9), its latches' token map the store's (`tok_id == toks_id`).
**The live commands** — in a context's task (queued or parked), in the pool, or in the host's hands (in flight):
every one is of an admitted kind and ready at the current store with its evidence (`ready.rs::cmd_ready`: a commit's
`commit_ready` ∧ `commit_evidence`, a cleanup's, a rollback's, a check's log part, a lite resolve's, a resolve's
within the write-size bound), and the live
commands act for distinct transactions (`txns_disjoint`; [T2-3d] it was "commits with distinct commit timestamps"). **The in-flight entries:** each names a slotted context whose task the host
took, not pooled, owned by the executing path with its callback (upstream's `try_own` after the snapshot); its
snapshot's view is well formed; its lock covers its keys (`cmd_covers`, from `gen_lock`); its tokens read its
snapshot's slices (`Engine::agree` at `run_next`).

Why it is inductive. **`arrive`:** a fresh cid (above the allocator) is unslotted and queued nowhere; the invariant
holds under `inv_mod(g, _)` for a second fresh `g`, which is queued nowhere afterwards (`lemma_inv_of_mod_unqueued`);
the new command is live with the given request, the others kept (`cmds_kept_but`), the executing contexts untouched
(`exec_kept`). **`run_next`:** the pooled task's command moves from the pool into the host's hands (`cmd_of` →
in flight, the same commit: `live` unchanged); the pool clause gives the context (task taken, all latches held,
lock covering the keys); the deadline check or a failed `try_own` finishes it (`lemma_gone_live`: the live set
shrinks). **`effect`** (`effects.rs::run_effect`, the kind's arm): the certificate at the snapshot is carried to the current
view by the tokens' agreement (`lemma_slice_frame`, `lemma_*_stable_same`); the segment lemmas' frame clauses keep
the other live commands ready (`ready.rs::lemma_ready_kept`) — an effect writes freshness only at its own timestamps
(the commit timestamps it installs, the transactions it rolls back), a readiness reads it only at its own, and the
spec's well-formedness (`run_wf`: tickets injective, never a begun transaction's timestamp) keeps the two apart for
distinct transactions; the evidence fields (`commit_auth`, `abort_auth`) are untouched; the finish (`on_write_finished`) wakes
and may finish others (a woken command whose deadline passed), which only shrinks the live set (`cmds_kept`, the
strong form: a live command afterwards was live before, unchanged); the executing contexts are untouched
(`exec_kept`). **`deadline`:** only `owned` / `cb` of one context change; an executing context is owned already, so
it is untouched.

What the host does not cover yet: `Prewrite` (its readiness is the transaction's status: not committed, not
aborted, not pushed, not ticketed — framed per transaction, a follow-up), a resolve past the write-size bound (it
chains a read phase), two live commands for one transaction (a duplicate commit in flight: `drive_duplicate_in_flight`'s case),
reads (the point getter is not scheduled). The harness's scenario H: a parked command answered by the deadline
event, woken by the holder's release, re-acquired and pooled, then found owned when the host takes it.

### 4.11 The concurrent latches (T2-4a)

Upstream's latches are `Vec<CachePadded<Mutex<Latch>>>` behind `&self`; the sequential port (T-slice, T2) made the
mutex explicit as `&mut self`, and the whole T2 proof reads the latches as a value (`Latches::owner / queued /
collected`, `sched_inv` over it). T2-4a puts the mutexes back without giving that up. **The value is ghost state.**
`LView` (the slots' contents as a sequence) is the sequential latches' view; `CLatches` (`clatch.rs`) keeps every
slot behind vstd's `RwLock<SlotCell, SlotPred>`, the cell holding the latch and one half of a ghost variable
(`GhostVar<Latch>`) that reads it (the slot predicate: the sequential `wf`'s clause for the slot — no duplicates,
the slot's tokens are those of its uncollected hashes, a collected hash has a front — and the half's agreement).
The other halves (`GhostVarAuth<Latch>`, one per slot) are the **client's**: `abs(auths)` is the `LView` they read,
and it equals the slots' contents at every instant because a half moves only together with its authority.

**A critical section is one step.** The thread that holds slot `s`'s lock knows the slot's content and the half; it
calls the client twice (`LatchClient`): `observe` before the step — the client, who sees the authority agreeing
with the half, supplies the facts the step needs of the content (`pre_facts`: for an acquire, `who` is queued only
at the front and then the token is still in the slot; for a release, `who` is at the front, collected, and the kept
command is not queued) — and `step` after it, with the step record (`SlotStep { s, h, who, kind, before, after }`,
`valid_step`: `Own` pushes `who` on a free hash and takes its token, `Wake` takes the token of a hash `who` already
fronts, `Park` pushes `who` behind the front, `Release { keep, wake }` pops `who` and either pushes the kept command
at the front or names the new front, `Collect` takes the pending hash's token), under which the client moves its
authority to the content after. What the sequential `acquire` / `release` took as preconditions of the whole value
(`lock_ready(lock, who)`; the owner at the front of every owned hash) are the `observe` facts; what they ensured of
the whole value is now said step by step: `acq_steps` (one step per scanned hash, each owning its hash, the last
parking iff the call failed), `rel_steps` (one release step per owned hash, kept iff the keep lock names it), the
wake-up list as the steps' `wake`s in order (`wakes_of`). The tokens (T2-1) are untouched: `mine` grows by the
collected hashes' tokens and keeps the old values, as before.

**The step on the value.** `lemma_step_slot_wf`: a valid step keeps its slot well formed. `lemma_step_view`: on a
well-formed `LView`, a step on slot `s` leaves every other hash's owner, queue and collected flag as they were and
changes the step's hash as its kind says (an `Own` makes `who` the owner of a hash nobody was queued for; a
`Release` with `keep` makes the kept command the owner with `who` gone; without, the new front is `wake`, queued, or
nobody is queued). `lemma_step_keeps_others`: a step by another command that does not hand `who` a kept hash keeps
`who`'s `lock_ok` and `lock_ready`, and at `who`'s pending hash keeps whether `who` is queued, keeps `who`'s own
front with its collected flag, and leaves the token in the slot if `who` becomes the front (the owner ahead
released). These are the preservation lemmas of the fine invariant. The client interface carries the call's
position (`who`, `lock`, `mode`, `pos`, `live`), so that a client knows which hash a step is on and whether
another may come.

**What this changes in the plan.** The coarse host invariant (§4.10) already holds of every instant of the fine
model: `ctx_ok`'s `lock_ready ∨ lock_waiting` is exactly the sequential `acquire`'s loop invariant, so a context
mid-acquire satisfies it, and an effect's only cross-thread point the specification sees is the engine's write (the
ghost log's append). So T2-4b is not a reordering argument (Lipton) over fine traces but the scheduler as the
`LatchClient`: its authorities and the ghost `TxnSchedulerInner` value in an atomic invariant whose predicate is
`sched_inv` / `host_inv` over the authorities' value, each `step` opening it, applying `lemma_step_view` /
`lemma_step_keeps_others` and closing it. The scheduler's own task slots and the engine follow the same pattern
(T2-4c). Nothing calls `CLatches` yet; it is verified against the client interface (15 items, no trusted item).

### 4.12 The fine-grained scheduler invariant (T2-4b (b1))

The concurrent scheduler's authorities will read a `SchedView` (`txn/sched_view.rs`): every slot's contexts as
views (`CtxView`: the lock, the tokens' location and map, the task, the flags `owned` / callback present / no
parked reply / no pessimistic wake-ups — `scheduler.rs::ctx_view` reads it off a `TaskContext`), the allocator, the
latches' value `LView` (§4.11), the pool's tasks, and **every live command's state** (`CmdState`, one per command, `cmd: IMap<u64, CmdState>`): `Issued` (from
the allocator to the insertion: unslotted, within the allocator), `Acquiring` (slotted, unparked, its task in its
context), `Parked` (behind the front of its pending hash), `Woken` (at the front, its wake-up on the way:
`ready_ctx`), `Taken(task, pooled)` (its task out of its context, in the pool or with the executing thread),
`Finishing` (woken, its deadline passed, the pending hash collected: unparked, its task present) and
`Releasing(lock, j)` (dequeued, `j` owned hashes released). The state is also a **token** held by whoever acts on
the command — the scheduling thread, the pool, the executor, the releaser — and deposited in the invariant while
the command is parked, so that the release that makes it the front takes it and hands it on as `Woken` (§4.13).
`inv` says what each state means of the command's context, that every slotted command has a live state, that a
pooled task's command is `Taken` and pooled, and that a queue entry is a slotted command's or a releasing one's.
The states replace the four separate sets of an earlier cut (issued, taken, releasing, woken) and settle, once, what
a thread may rely on across a critical section it does not hold: exactly what its token says — the finishing thread
re-locks the slot after the wake-up released it, and its `Finishing` token says the task is still there and the
context unparked. `SchedView::inv` is
`sched_inv`'s text (§4.9: `slots_ok` with `ctx_ok` per context — its `lock_ready ∨ lock_waiting` split by a ghost
**parked** flag of the context, set by a `Park` step and cleared by the next owning one, so that a thread reads
which case holds off its own context: unparked, the command is not queued at its pending hash; parked, it is, and
if it has come to front it the token is in the slot; every queue entry is a slotted command's on one of its
lock's hashes) with `inv_mod`'s one admitted command generalized: a queue entry may also be a releasing command's,
and a releasing command (`releasing_ok`) is not slotted nor pooled, still fronts and has collected the owned hashes
not yet released, and is queued nowhere else. (Several commands may be releasing at once — the sequential model's
single excepted command was one thread's.)

The lemmas are the invariant's preservation **one step at a time**, each the exact shape of a critical section of
the concurrent code: `lemma_acq_pre` / `lemma_collect_pre` / `lemma_rel_pre` read the facts a latch step needs of its
slot (`clatch.rs::pre_facts`) off `inv` — what `LatchClient::observe` will return; `lemma_inv_acq_step` (an `Own` /
`Wake` / `Park` / `Collect` step of a ready slotted context at its pending hash: the context advances as
`ctx_after_acq` says and its state as `state_after_acq` says — a park parks it, a collect makes it finishing, the
others leave it acquiring; the state before fits the kind, `state_before_acq` — one more owned hash and its token for an owning step — the others are untouched and the
ready ones stay ready, by §4.11's `lemma_step_view` and `lemma_step_keeps_others`); `lemma_inv_ctx_insert` (a fresh
context: `schedule_command`), `lemma_inv_ctx_update` (a context changed without touching its lock or tokens:
`on_schedule`, `try_own`, the deadline event), `lemma_inv_ctx_remove` (a dequeue: the command joins the releasing
set, with the premise that it is queued nowhere beyond its owned prefix — its task was taken with all latches held,
or the pending hash was collected into the prefix); `lemma_inv_rel_step` (one `Release` step of a releasing command:
its index advances; the woken command, if any, was `Parked` on that hash behind it — `lemma_behind_is_parked`: the
other states exclude a command queued behind a front — and is `Woken` now), `lemma_inv_rel_done` (the last: the command leaves the set, queued nowhere);
`lemma_inv_pool_push` / `lemma_inv_pool_pop` / `lemma_inv_alloc`. 13 items, no exec code; the sequential
`TxnSchedulerInner`'s lemmas (§4.9) are their whole-method counterparts.

### 4.13 The scheduler as the latches' client (T2-4b (b2))

**The authorities** (`txn/sched_ghost.rs`, `SchedGhost`): one ghost-variable authority per latch slot (the other
half in the slot's cell, §4.11) and per task slot (the other half in the task slot's cell, §4.14), the allocator's
and the pool's, and one authoritative map of the commands' states (`cmd`, §4.12) whose per-key fragments are the
**command tokens** (`CmdTok`): `gen_id` mints a command's token `Issued`; `schedule_command` turns it `Acquiring`
at the insertion and holds it through the acquire; a park deposits it in the invariant (`SchedGhost::parked`, a
map of tokens the invariant owns — `wf` ties it to the `Parked` states exactly); the release step that makes the
command the front takes it out, turns it `Woken` and hands it to the wake-up loop; the woken command's first
acquire step turns it `Acquiring` again, or `Finishing` if its deadline passed (`collect_pending`); the task's
taking turns it `Taken(task, false)`, the pool push `Taken(task, true)` (the pool's cell keeps the pooled tasks'
tokens), the pop `Taken(task, false)` again; the dequeue turns a `Taken`-not-pooled or `Finishing` token
`Releasing(lock, 0)`; every release step advances it; `RelClient::finish` deletes it. A thread opening the invariant
agrees its token with the authority and reads the state's facts off `inv`. The invariant (`SchedInv`, an
`AtomicInvariant` with constant `SchedK`: the locations) says the authorities are the constant's and their value
(`SchedGhost::view`, a `SchedView` of §4.12) satisfies `inv`. The invariant is the theorem's carrier: whatever any
thread does between two openings, the value satisfies `inv` at every instant, by construction of the discipline.

**The client of an acquire** (`AcqClient`, implementing `clatch.rs`'s `LatchClient`): the thread holds the command's
task-slot half (so the view's context is the one it reads and writes) and its token (`Acquiring`, or `Woken` for a
wake-up; kept in a map so that a park can deposit it and `into_parts` returns what remains); the
client records its position in the lock (the trait's `who` / `lock` / `mode` / `pos` / `live`: the call's command,
lock, kind, the index of the next hash, whether another step may come — an acquire until it parks, a collect once).
`observe` opens the invariant for an instant: the slot's half agrees with its authority, the task slot's half with
its, so the view's slot content and context are the thread's; a fresh or continuing context is unparked
(`lemma_ready_of_unparked`), a woken one fronts its pending hash (`lemma_ready_of_woken`); `lemma_acq_pre` /
`lemma_collect_pre` give the step's facts. `step` opens it again: moves the latch authority with the half, the
task-slot authority with its half (the context advanced as `ctx_after_acq` says) and the token to the state after
(a woken command's first step is its `Wake` — the hash is fronted by it, so neither free nor another's — and an
acquiring one's is not: it is not queued at the hash), deposits the token on a park, and closes with
`lemma_inv_acq_step`. The view's context runs one owned hash ahead of the exec lock within the call (the exec
`owned_count` is added at the end, as upstream); they agree when the call returns. `AcqClient::new` builds it from
the slot half and the token, `into_parts` gives them back.

**The client of a release** (`RelClient`): the thread holds the command's `Releasing` token (its lock and the
index of the next hash to release; from the dequeue, `ghost_ctx_remove`); `observe` reads `lemma_rel_pre` off the
invariant through the token's agreement; `step` moves the latch authority with the half, advances the token, and —
when the step names a new front — takes that command's deposited `Parked` token (it is there: `lemma_inv_rel_step`
says the new front was `Parked`), turns it `Woken` and keeps it for the wake-up loop (`wakes`: exactly the steps'
wakes; not woken by an earlier step of this release, whose token would say `Woken`); `finish` deletes the
`Releasing` token (`lemma_inv_rel_done`) and hands the woken tokens out.

**The other critical sections** are ghost steps on the same invariant, each a proof function opening it once:
`ghost_gen_id` (the allocator's half advanced, the new cid's `Issued` token out), `ghost_issued_unslotted` (an
issued cid is not in its slot), `ghost_ctx_insert` (the fresh context under its slot, the token `Acquiring`),
`ghost_ctx_take_task` (the task out of its context, the token `Taken`), `ghost_ctx_flags` (a context's flags
changed by a thread without its token: the deadline event), `ghost_ctx_remove` (the dequeue: a `Taken`-not-pooled
or `Finishing` token turned `Releasing`; such a context is unparked and queued nowhere beyond its owned prefix),
`ghost_pool_push` / `ghost_pool_pop` (the pool's half; the token flagged pooled and back), `ghost_woken_facts` (what
a `Woken` token says of the context: parked, its task present, a pending hash). What remains for (b3) is the exec side: the task slots and
the pool behind locks whose cells carry the halves, the allocator as an atomic with its half, and the scheduler's
methods calling `CLatches` with these clients and these ghost steps around their critical sections.

### 4.14 The store in the fine invariant (T2-4c)

The host's facts of T2-3c (§4.10: `run_ok`, every live command ready, the live commands' transactions disjoint)
move into the atomic invariant beside the scheduler's (`txn/sched_store.rs`). The engine's specification state
becomes a ghost value, `StoreSt { cfg, id, log, view, env, sched, toks_id }` (`st_of(e)`), whose authority
`SchedGhost::store` the invariant holds and whose half lives in the engine's cell behind the engine's lock (the
cell's predicate: the half reads the engine). Two more authorities join it: the transactions in use (`in_use`,
an `ISet<int>`; its half in the engine's cell too) and the pending arrivals (`arr: GhostIMapAuth<u64, Command>`,
by arrival number; the fragments are the arrival tokens).

The store layer of the predicate, `store_ok(tok_id, v, sv)`:

| clause | reads |
|---|---|
| `st_run_ok(sv.st)`, `sv.st.toks_id == tok_id` | the run is a behaviour of the spec at every instant (`theorem_run`); the latches' tokens are the store's |
| every live command has the stable part of its readiness at `sv.st` (`cmd_stable`, T2-4e) | `live_cmd(v, c)`: the context's task's command while acquiring / parked / woken, the token's once `Taken`; none once `Done` (its effect written), `Finishing` or `Releasing` |
| every pending arrival has it too | the request's premise, kept from the arrival to the slotting |

**T2-4e: no disjointness.** The first cut carried the whole of `cmd_ready` and so needed the live commands'
transactions pairwise disjoint (one command's effect spends another's freshness only within its own
transaction), with a set of transactions in use in the engine's cell and a refresh event. The freshness facts
(`fresh_at`, `fresh_start`, `rl_fresh`) are now read off the view at the effect (`ready.rs`:
`lemma_commit_fresh_from_view` — a key the certificate commits has the transaction's lock on it, which the
coupling, the ticket facts of `run_wf` and `store_facts` turn into its freshness; `lemma_fresh_start_of_begun` —
a rolled-back key's freshness is its transaction's having begun; the resolves per lock), and what travels from the
arrival is the stable part alone, which `log_frame`'s evidence clauses keep under every effect
(`lemma_stable_kept`). So two commands of one transaction may be in flight together, as TiKV allows: the later one
finds the keys committed or rolled back already and takes the certificate's `None` outcomes (harness scenario M2).

A fourth token state carries the effect: `Taken(task, pooled, owned)` where `owned: Option<IMap<u64, HashSlice>>`
records the context's token map at the executing thread's ownership (`try_own_c`; `cmd_ok`: the record is the
context's tokens), so that at the effect the thread reads its context's tokens back and knows they are the ones
`agree` valued at its snapshot; the effect (`ghost_ctx_effect`: `write_held` done on the engine under its lock)
re-values them at the new view and turns the token `Done(task)`, out of the live set — its own readiness is spent.

How each step keeps the layer (`lemma_store_ok_*`): a scheduler step adds no live command — every command live
afterwards was live before with the same command (`lemma_store_ok_step`: the states outside the step's cids are
as they were, `lemma_live_cmd_frame`; the step's own cids by cases) — or slots a pending arrival
(`lemma_store_ok_insert`, at `ghost_ctx_insert`, which consumes the arrival token); the effect extends the history
by the command's own segments (`log_frame`), so every other live command and every pending arrival stays ready
(`lemma_ready_kept`, T2-3d's frame) and the effecting command leaves the live set (`lemma_store_ok_effect`); an
environment event grows the environment's log (`env_grows`: the evidence fields `initial_floor`, `tickets`,
`cancelled` only grow), and readiness reads them positively (`lemma_ready_env_grows`); the arrival event
(`ghost_store_arrive`) adds a pending arrival ready at the store whose transactions are not in use, so it is
disjoint from everything live or pending (`lemma_store_ok_arrive`); `ghost_store_gc` refreshes the set in use to
the live and pending commands' transactions (`lemma_store_ok_gc`), so the arrival premise, measured against the
cell's half under the engine's lock, is exact.

**Why the premises are resources.** A premise about the shared state (the request is ready at the *current*
store; no *live* command acts for its transactions) cannot be the precondition of a call that does not hold the
state. The environment's events are therefore calls made under the engine's lock, where the premises are ordinary
preconditions on the locked engine and the cell's halves, and what they establish travels as a token to the
scheduling thread, which consumes it where the command enters the live set. The sequential host's `arrive`
precondition is thus the arrival event's; the executable harness can only respect it, the verified scenario proves
it.

## 5. The frame table

Roadmap §3.4: for each action of the slice, its `K`-fields, the facts its guard reads, each fact's stability
argument. Filled with the exec certificates; Commit's rows landed 2026-10-20.

| Action (code) | `K`-fields written | Facts the guard reads | Stable across `H_snap..H_eff`? |
|---|---|---|---|
| `CommitPrimary{t}` / `ResolveCommit{t, k}` (`actions::commit::commit`, the lock found) | `Lock(k)`, `LockMin(k)`, `Installed(t, k)`; on the primary also `Commit(t)` | `Lock(k) = t` with its minimum (in `K`); `!Installed(t, k)` (`store_facts`; in `K`); on the primary `!Rollback(t, k)`, i.e. `!aborted(t)` (`store_facts`; `k` is the primary and in `K`: `AbortPrimary` needs the primary's lock, so within the window the fact is stable although "t not aborted" is not stable in general, roadmap §3.4); the ticket is fresh at `k` (`fresh_at`: no installed record of `k` carries `cts`, no rollback of `k` sits at `cts`) | in `K` / in `K` / in `K` under the primary's latch / stable: tickets are distinct and never a begun transaction's timestamp (`model.rs` `wf`), and `installed`/`rollback` are append-only, so a fresh position stays fresh |
| the duplicate commit (`handle_lock_not_found` → `Ok(None)`) | none | `Installed(t, k)` (the record found) | stable (append-only), roadmap §3.4 |
| `Prewrite{t, k}` (`actions::prewrite::prewrite`, the lock written) | `Lock(k)`, `LockMin(k)` | `k` unlocked (in `K`); every installed version of `k` committed before `t` (`Installed(·, k)`, in `K`, append-only: a version appearing later would be a later commit, excluded by the latch on `k`); `!Rollback(t, k)` (in `K`); the start timestamp fresh at `k` (`fresh_start`) | in `K` / in `K` / in `K` / stable: a start timestamp is never a commit timestamp (`wf`), and `installed` is append-only |
| the duplicate prewrite (the lock is `t`'s own) and `CheckNotExists` | none | `Lock(k) = t` (in `K`) / the versions of `k` (in `K`) | in `K` |
| `ReadKey{Read{ts, k, writer}}` (`PointGetter::get`) | `Read(r)` | the lock on `k` (none, above `ts`, non-data, or minimum above `ts`); the data versions of `k` at or below `ts` (`Installed(·, k)`) | a read is a one-step window at its snapshot (roadmap §3.1): the facts are those of the certified prefix the snapshot is, nothing is carried across windows |
| `AbortPrimary{t}` / `ResolveAbort{t, k}` (`cleanup` → `rollback_lock` with the lock, `check_txn_status_missing_lock` without; `check_txn_status_lock_exists` on an expired lock) (T1c) | `Lock(k)`, `LockMin(k)` if the lock was `t`'s; `Rollback(t, k)`; on the primary `Aborted(t)` | the lock on `k` (`t`'s, another's, none: in `K`); no commit record of `t` on `k` (`Installed(t, k)`, in `K`); another transaction's record at `t`, if any (`Installed(·, k)` at `t`: in `K`; [T3b-5 step 3c] flagged by a protected rollback, left by an unprotected one — no record then); `t`'s rollback on `k` or not (`Rollback(t, k)`, in `K`) | in `K`; the store fact `lock_consistent` from the Couple at the snapshot, stable under the latches on `k` ([T3b-5 step 3c (C)] `slot_free` withdrawn) |
| `Collapse{c, k}` (`collapse_prev_rollback`, with the rollback above) (T1c) | `Rollback(c, k)` | the earlier unprotected rollback record at `c` (`Rollback(c, k)`, in `K`); the collapsing record above it (written in the same batch) | in `K` |
| `PushMin{t, lower}` (`check_txn_status_lock_exists`, the lock live and pushed) (T1c) | `LockMin(k)`, `Pushed(t)` | `Lock(k) = t` with its minimum (in `K`); `t` not committed (`Installed(t, k)`, in `K`), not aborted (the Couple's invariant: the lock on a primary is not an aborted transaction's) | in `K` |
| the duplicate rollback (`RolledBack`), the committed transaction (`Committed`), the live lock unpushed, `TxnNotFound` (T1c) | none | `Rollback(t, k)` / `Installed(t, k)` / `Lock(k)` (in `K`) | in `K` |
| `Cancel{t}` (the environment node; a client's cancellation) (T1c) | `Cancelled(t)` | `t` not ticketed (the node's own field); `t` pending (the client's claim about the stores: `ev.pending`, checked by `ev_ok`) | the environment's own fields; the claim is checked at the composed state |

The spec-side obligations the composition owes the exec certificates (acceptance point 1): `store_facts(cfg,
i, s)` — a locked key is not installed for its locker, a primary locked by `t` has no rollback of `t` — is the
projection of `model.rs`'s `wf` (the `locks` clause) onto store `i`; `fresh_at(s, k, cts)` for a ticket `cts =
tickets[t]` is the projection of `wf`'s ticket distinctness (`tickets[t] != tickets[u]`, `tickets[t] != u` for
begun `u`) through `installed[(u, k)] = commits[u] = tickets[u]` and rollback positions being begun transactions'
timestamps; `fresh_start(s, k, t)` for a begun `t` is the same clause of `wf` read the other way (`tickets[u] != t`).
All three are **proved** (2026-10-20, `surface/couple.rs`): `lemma_store_facts`, `lemma_fresh_at`, `lemma_fresh_start`
take `partition_ok(cfg, ds)` and `inv(cfg.c, global(cfg, ds))` — what `dinv` holds of every reachable composed state
(`theorem_compose_tikv` gives `inv` along the behaviour) — and read the spec's `wf` back through `global_chars`:
a locked key's transaction is begun hence known, the key is not installed for it, a primary carries no rollback of
its locker; an installed record's commit timestamp is its transaction's ticket (the partition), tickets are distinct
and never a begun transaction's timestamp. `lemma_fresh_at` is stated for a key the ticket's transaction has not
installed (the case the commit certificate is in: the lock is held). The client
contract's two facts a prewrite certificate takes (`lock_floor(l) == c[t].initial_floor`: the request's
`min_commit_ts` is the spec's initial floor, floored at `t + 1`; the mutation's kind matches `c[t].data_keys`) are
hypotheses of the lift, to be stated once as the request-shape premise of the command (roadmap §3.6 (d)).

**T1c (2026-10-21).** `store_facts` gained two clauses the rollback side reads — a rollback record's transaction is
known (`Collapse`'s guard; from `wf`: a rollback's transaction aborted or cancelled, hence begun) — and the Couple
one invariant the certificates keep rather than the spec stating it: the lock on a transaction's primary is not an
aborted transaction's (true of TiKV, which refuses a prewrite after the rollback by the record or by the newer
version that collapsed it; `CommitPrimary`'s and `PushMin`'s guards read `!aborted` from it; `AbortPrimary` unlocks
the primary, `Prewrite`'s certificate proves `!aborted` from the cover). The rollback certificates take the two store
facts in view terms — `lock_consistent` (a locker has no record on its key: `store_facts`) and `slot_free` (no record
of another transaction committed at a begun transaction's timestamp: `fresh_start`) — which the drivers prove through
the Couple (`lemma_lock_consistent_of`, `lemma_slot_free_of`); both are stable across `H_snap..H_eff` for a key under
the latches.

### 4.15 [T3b] The async minimum in the Couple (2026-10-24)

The Couple gains one pair of clauses for the spec's `mins` (re-keyed by key in T3b-2 D1, living with the lock): on a
hosted key `k`, `s.mins ∋ k` exactly when the lock record at `k` has `use_async_commit`, and then `s.mins[k]` is the
record's floor (`lock_floor`: `max(min_commit_ts, ts + 1)`, as `lock_min[k]`). Under the classic gate (`view_ok`:
no async record) the minima are empty, which is what the classic certificates read: `AbortPrimary`'s guard
"not an async-locked primary" from the primary record's flag, and the environment node's claims for `IssueCommit`
(the aggregate covers the minima; the client fell back) and `Cancel` (no async lock) from "none of `t`'s locks is
async" (`lemma_env_issue_commit`, `lemma_env_cancel`). `lemma_couple_same_proj` lists `mins` among the fields the
Couple reads. T3b-2's async prewrite certificate will establish the clauses for the records it writes.

### 4.16 [T3b-2] The async prewrite's certificate and chain (2026-10-24)

**The view admits async records (C1).** `view_ok`'s lock clause keeps only the 1PC denial of the record's flags and
asks of an async record that its minimum is above its start (`async_commit_timestamps` computes `max_ts + 1 >
start_ts`). What the clause used to deny is now `classic_lock(v, k)` per key, a premise of the abort side until
T3b-4: the gates (`cleanup_gate`, `check_gate`, `rollback_gate`, `resolve_gate_at` for a rolled-back lock),
`cmd_classic` per command kind (implied by `cmd_gate`: `lemma_classic_of_gate`), the drivers, and down the proof
to `lemma_abort_cert`, where `AbortPrimary`'s "not an async-locked primary" reads it (the chains carry it at the
start view and read it at the running view through `lemma_untouched`). `lemma_push_cert` takes it too: a push
rewrites the record's minimum, and a spec `mins` entry would have to follow; TiKV never pushes an async lock in
`check_txn_status`. The classic hosts' "no async lock" is no longer derived from the view: `env_issue_commit`
requires that none of the transaction's locks carries a minimum, `drive_run` that the run holds none
(host-contract §4).

**The certificate (C2).** `lemma_prewrite_async_cert` is `lemma_prewrite_cert` for an async record
(`lock_record_async_ok`): the same facts read (the key unlocked, no version above the start, no rollback of the
transaction), the label `PrewriteAsync{t, k, lock_floor(l)}` with the evidence `begun` and `fallen_back = fb`, and
two premises of the guard: at the primary the record's minimum is at least the initial floor (the record's is
`max(request's, computed)` and the request's is the initial floor), and on a data key every read the store recorded
at the key is below the minimum unless `fb`. The Couple's `mins` clauses follow from the record's flag and floor.
The action's contract gained what the chain needs of a duplicate: `check_lock` reports the existing record's
minimum when it is async and 0 otherwise, and a `CheckNotExists` under async commit reports a minimum above the
start (`should_not_write`), so a step reporting 0 under async commit met the transaction's own classic lock.

**The chain (C3).** `prewrite_chain_async`'s steps fold into `prewrite_log_async`: the fallback step's classic
record first (`prewrite_log_async_base`, when `CommitTsTooLarge` wrote it), then per step an async segment
(`async_writes`: went through with the secondaries) or a classic one (`classic_writes`: after the fallback). The
order is the evidence's: an async record written before the fallback claims `fallen_back`, which the composition
checks on the state at its segment (`lemma_ev_prewrite_async`: `fb_witness` — the key locked by the transaction
without a minimum — from the fallback's record placed first, or from the classic duplicate lock the fallback step
met, which the base reads off the snapshot). The running view the log's prefix represents is `async_view`: before
the fallback step, the batch so far applied after the fallback's own entries; after it, the batch itself. The
crossing (`lemma_prewrite_segments_async_cross`) commutes the fallback's entries past the earlier steps' batch:
plain entries on distinct (CF, key) pairs commute on the view (`lemma_view_after_commute`), and a lock batch's
entries are on its key's lock pair and value pair while the batch so far is untouched at the key. Two premises
stay with the host: with no fallback, the fence — every read recorded at an async record's key is below its
minimum (T3c, from the manager's tokens); and "the fallback step wrote its record", true of the action's code on
`CommitTsTooLarge` but stated as a disjunction by its contract (roadmap §5, a T3b-3 item). `async_framed` is the
chain's frame on the locks and minima; the ensures list the async records' minima and the classic records' absence
of one, which the host's `IssueCommit` (`not_all_mins`) and `DecideAsync` (T3b-4) read.

### 4.17 [T3b-3] The fence in the node log and in the Couple (2026-10-24)

**The node log.** `Proj.fence` is the spec's `fence` restricted to the store's keys; `Field::Fence(t, k)`;
`FenceSecondary{t, k}`'s local guard reads `t` begun as evidence and, locally, `k` a secondary of `t` not locked by
`t` with no record of `t` on it; its effect inserts the pair. `Prewrite` / `PrewriteAsync` ask `!fence ∋ (t, k)`
locally (the spec's `prewrite_ok`: a fence is never written over). The composition folds the stores' fences
(`gset`, as the rollbacks), `lemma_compose_fence_secondary` is the collapse lemma's shape, and the per-field
frame lemmas (`lemma_update_chars`, `lemma_store_fields_same`) carry the field.

**The Couple.** The view does not tell a fence from a rollback — both are protected rollback records — so the log
does: a spec rollback or a fence is a rollback record of the key; a rollback record is one of the two; a fence's
record is protected. The old biconditional is these three clauses, re-proved by the commit, prewrite, abort,
collapse and push certificates. Where the direction "a record is a spec rollback" was used, it is now "a record is
a rollback or a fence": `fresh_at` excludes a fence at the ticket as it excludes a rollback (a fence's transaction
began: `wf`, carried by `run_wf`), and `lemma_collapse_cert` takes "the collapsed record is unprotected", which
`collapse_prev_rollback`'s outcome states (it removes no protected record) and the rollback shapes (`rb_witness`)
carry, so the record is a spec rollback and `Collapse`'s guard holds. `store_facts` says a fence is a known
transaction's at one of its secondaries (`wf`), which the Couple's primary clauses read.

**The command (step 3).** `check_secondary_locks` ported and verified: per key the transaction's own lock →
`Locked` (nothing written: a stutter), its record → `Committed` / `RolledBack` (a stutter; the loop stops), no lock
and no record → `RolledBack` with the fence (`fence_outcome`: the protected rollback record at the start timestamp,
then the collapse of an earlier unprotected rollback — the code's order, `fence_put`). The gate (`csl_gate`): encoded,
distinct keys; a TSO start timestamp; the slot at it free on every key (from `fresh_start` through the Couple);
the mismatching lock, if any, classic (the marking of a mismatching async lock, `mark_rollback_on_mismatching_lock`,
is left to T3b-4: it rewrites the record's `rollback_ts`, which `view_ok` still denies); the batch's byte counter
has room. The certificate: the chain over the keys until the first determined status (`csl_chain`: the states
between keys, each key's status, every key before the last processed `Locked`), the reply the chain's
(`csl_status_ok`), the status cache's entry the commit it carries. The segments: `lemma_fence_cert` /
`lemma_fence_segments` per fenced key (the record's stage, the collapse's), `lemma_csl_chain_segments` over the keys
at the running view (`lemma_csl_outcome_stable`), `lemma_fence_log_composed` / `lemma_csl_chain_composed` in the
run (`lemma_ev_fence`: the transaction begun). The host runs the kind (step 4): it joins readiness, the gate, the effect's
certificate and the drivers as the T1c kinds did (roadmap §5, T3b-3 step 4).

### 4.18 [T3b-4] The async decision in the node log (2026-10-25)

`DecideAsync{t, ts}` is recorded at `t`'s primary store: `Proj.decided[t] = ts` beside `commits[t] = ts`. The
decision is the client's or the resolver's, told to the primary (the host hook of T3b-4 step 2 carries their aggregate
of the prewrite replies as the label's evidence: every key locked by `t` with a minimum, `ts` their maximum, at or
above the floor; `t` begun and not cancelled). The composition joins the primaries' decisions into the spec's
`tickets` (a decision wins over a TSO ticket, which `partition_ok` says never coexists with it) and reads
`async_decided` off them; `commits` stays the primaries' fold, so a decided transaction's commit is in its primary's
`commits` before any record is installed — which `commit_ready`'s "committed means installed or still locked" covers
where the classic proofs read "committed means installed". The commit of a decided transaction's keys is
`ResolveCommit` under the primary's reply (`ObserveStatus` reads `commits`), the primary's own included.

The classic run keeps "no decision yet" in `store_composed` until T3b-5 has weakened the freshness facts: a decided
timestamp may coincide with a later transaction's start timestamp (TiKV's overlapped rollback), so the two freshness
derivations that rest on the TSO tickets' uniqueness (`lemma_fresh_start_of_begun`, the commit's `fresh_at`) are
re-proved by the lock order first.

### 4.19 [T3b-5] The overlapped rollback in the view and the Couple (2026-10-25)

TiKV writes the rollback of `t` at a key whose version `t` already holds another transaction's commit record as a
flag on that record (`has_overlapped_rollback`), and gives the flagged record a GC fence naming the next data version
above it. The view admits the pair: `view_ok` says a GC fence sits only on a flagged record, a flagged record is not
a `Rollback` record, and a non-zero fence names a data version of the key above the record (`fence_target`). The
fence clause reaches across versions, which the view's other clauses do not; it is what lets the readers' fence check
(`check_gc_fence_as_latest_version`, run on every record a read lands on) be shown to pass in a slice without GC — the
fenced version stands above the read, since the versions between the record and the read are not data — and it is
preserved by the four CF_WRITE-touching views (commit, abort, fence, collapse) because the position written or
removed is free or a rollback record, never a data version. The `get_write` family's result spec holds under the
caller's guarantee TiKV documents for the limit (`fence_clear`: no data version in `(ts, limit]`).

The Couple reads the pair through `rolls_back(v, k, t)`: a rollback record at `t`, or a record at `t` carrying the
flag; `installs` is unchanged, so a flagged commit record still installs its own transaction. What
`collapse_prev_rollback` removes is a `plain_rollback` — a `Rollback` record without the protected marker, the code's
`write_type == Rollback && !is_protected()` — and the fence clause says a fence is a rollback of `t` that is not plain,
which covers a fence written as a protected record and one carried as a flag on another transaction's record alike.
The readers' `commit_record_result` names the `OverlappedRollback` answer (a flagged record at `start_ts` and no record
of the transaction) and says the overlapped record handed back for a rollback is unflagged with a `fence_target`
fence.

### 4.20 [T3b-5 step 2] Freshness off the view and the lock order (2026-10-25)

Two freshness facts feed the certificates: a commit's `fresh_at` (no installed record of the key carries the
commit timestamp, no rollback or fence sits at it) and a rollback's `fresh_start` (no installed record carries the
start timestamp). The classic run read both from the TSO tickets' uniqueness (`run_wf`: tickets distinct, never a
begun transaction's timestamp). A decided timestamp (T3b-4) may equal a later transaction's start timestamp, so
the derivations move: the installed clause of `fresh_at` follows from the lock order — the committed key holds the
transaction's lock, every installed version of a locked key is at or below the locker's start (`lock_order`,
exported by `run_wf` off the composed invariant), and the start is below its ticket — and the rollback / fence
clauses from the host premise `cmd_overlap_free` (no rollback at the commit timestamp; through the Couple a
rollback or a fence is a record). `fresh_start` follows from the premise's `slot_free` (no commit record at the
start timestamp) through the Couple (`lemma_fresh_start_of_slot_free`: an installed record at that version would be
a commit record). The prewrite needs no freshness at all: the node-log guard admits an installed version at the
start timestamp (`installed[(u, k)] <= t`, the spec's `prewrite_ok`), which is TiKV's overlapped write.

The premise is what step 3 pays back: TiKV writes the overlapping pair as a flag, and once the commit's flag path
and the abort side's overlapped arms are certified, `cmd_overlap_free` leaves `cmd_view_ok`.

### 4.21 [T3b-5 step 3a] The lock's rollback marks in the view (2026-10-25)

TiKV ties the overlapping pair together through the lock: when a protected rollback of `c` lands on a key an
async-commit lock holds, at or above the lock's minimum (the versions its commit may take), the lock is marked
(`rollback_ts.push(c)`), and the commit flags its record at a marked version so that the rollback survives the
overwrite. Only an async lock is ever marked: a classic lock's commit timestamp is a TSO value, which never meets
a begun transaction's timestamp. The view states what the code keeps (`lock_marks_ok`): no marks on a classic lock
(M0); every mark names a rollback recorded on the key that is not a plain record — a protected record, or a flag on
a commit record — so the commit's flag preserves a rollback that stands (M1); and of an async lock every protected
rollback record at or above its minimum is marked (M2'), so the commit never silently overwrites one. The clause
reads the key's lock and records alone: a certificate carries it for the keys its batch leaves alone by the key's
agreement between the views, for a lock it writes by the absence of versions above the start, for a classic lock by
M0, and the collapse by the removed record being plain. The commit's record carries the flag iff its lock's marks
name the commit timestamp (`commit_record` with `rb_marked`); under the classic `fresh_at` the flag is off, since a
mark would name a rollback on the key that the Couple excludes — step 3b admits the marked case.

### 4.22 [T3b-5 step 3b] The commit over a rollback at its timestamp (2026-10-25)

A commit at `cts` needs of the projection only that no installed record of the key carries `cts`
(`fresh_installed`): the version at `cts`, if any, is then a rollback record (through the Couple), and the commit
overwrites it. The certificate asks that such a rollback be marked on the lock (`commit_marked`); with the marks'
clauses (§4.21) the record's flag is then exactly the rollback's presence — a mark names a rollback on the key, a
rollback at `cts` is marked — so `rolls_back` at `cts` is unchanged by the commit, and the Couple's rollback and
fence clauses, and the abort cover of the primary, carry through the flagged record as they did through the
rollback record. The classic chains still supply `fresh_at` (no rollback at `cts` at all: `lemma_marked_of_fresh`
gives both facts); the decided commits of T3b-4 will supply `commit_marked` from the marks (M2') for a protected
rollback and from the residual premise for a plain one, until `commit_log` carries a view and the collapse stage.

### 4.23 [T3b-5 step 3c-i] The flag put on the abort side (2026-10-25)

A rollback of `t` at a key whose version `t` holds another transaction's commit record is written as that
record flagged (`make_rollback` with the overlapped write: `has_overlapped_rollback`, and the reader's fence — the
next data version above `t`, or zero). The outcomes read the put against the view (`rb_put_ok`): at a free slot a
rollback record, over the overlapped write the flagged copy. The abort and fence certificates take it in place of
"the slot free": the flagged record installs what the old one did — the same transaction, the same kind — so the
Couple's `installed` clauses carry; it rolls `t` back by its flag (`rolls_back`), so the rollback and fence clauses
carry as through a rollback record; and its fence names a data version above `t`, untouched by the put, so the
view's fence clause holds of it — as it does of any other record whose fence named the overwritten position,
which still holds a data version of the same kind. The spec sees `AbortPrimary` / `ResolveAbort` / `FenceSecondary`
as before: the flag is the Couple's business.

### 4.24 [T3b-5 step 3c-i (B)] The abort side without the slot (2026-10-25)

With the flag put certified, the abort side needs no freshness of the projection at all: a rollback of `t` at a
key either finds a free slot or the overlapped write, and the certificate handles both (§4.23). `fresh_start` and
`slot_free` leave the gates, the actions, the chains and the readiness of the abort kinds (their readiness is now
their stable part, and nothing of theirs is spent by another command's effect). What remains is where TiKV writes
*nothing*: an unprotected rollback over an overlapped write — the transaction's own lock at a secondary, or a
missing lock under the unprotected action — is the case of step C (a stutter, or the lock's release as
`ResolveAbort` then `Collapse`), and until then the residual view premise `overlap_protected` excludes it. The
protected cases are live: the actions show the overlapped write sits below `t` (a commit record above its start,
`view_ok`), take the flagged copy from `make_rollback` / `construct_write`, and bound its bytes by the old record's
value, which `view_ok` now bounds for every record (the lock's bound, carried by the commit).

### 4.25 [T3b-4 step 2a] The decision composed (2026-10-25)

The staging of §4.18 is lifted. The Couple's commits clause reads `commits ∋ t ⇔ installed(t, primary) ∨ decided ∋ t`,
the value clause for an installed primary alone; `store_facts` says a decided transaction's primary is installed or
still held by it with a minimum (the spec's `wf`: an async-decided transaction owning its primary has a minimum
there — what keeps the abort side off a decided transaction, since its primary's lock is not a classic one). The
bridge's `run_wf` reads a commit's timestamp as its decision's or the TSO's ticket, says a ticketed transaction is
never decided and a decided one is committed at its decision above its start, and re-proves the TSO's injectivity
through the undecided tickets (`g.tickets = e.tickets ∪ decided`, the decision winning). The classic commit's
certificate asks `!decided ∋ t`, which the ticket gives (`run_wf`): the drivers, the effects and
`lemma_env_issue_commit` (`ticket_ok`: no ticket at all) derive it.

The hook `Engine::decide_async(t, ts)` records `DecideAsync{t, ts}` at the primary under the client's aggregate of
the prewrite replies (every key locked by `t` with a minimum at most `ts`, one equal to it; `t` begun, not
cancelled, at or above the floor; neither committed, aborted nor pushed); `lemma_decide_composed` shows the segment
composes (`ev_ok`: `all_locked`, `all_mins`, `max_min`, `lower_ok` off the projection and the environment) and
leaves the view and every field but `commits` / `decided` untouched, so the concurrent host's store invariant is
kept with the live commands' stable readiness (`lemma_stable_decide`: no evidence field or freshness set moves).
Nothing commits a decided transaction yet: that is step 2b.

### 4.26 [T3b-4 step 2b-1] The decided commit (2026-10-25)

A decided transaction's keys are committed by `commit.rs` as every other's; what differs is the action the record's
segment is read as. `commit_action(cfg, s, k, t)` now reads the projection: `CommitPrimary` only at the primary of an
undecided transaction, `ResolveCommit` elsewhere — a decided transaction's primary included, since its commit has been
in `commits` since the decision and the record installs under the primary's own authority (`decide_async` records
the status with the decision, §4.25 / step 2b-2). The chain's labels follow the log's `decided`, which every chain
frames. The certificate's premise is `decided_commit(s, t, cts)`: if `t` is decided, the decision and the store's
own commit are at `cts` — nothing of a ticket, which the composition checks (`lemma_ev_commit`: a ticketed
transaction is never decided, so the evidence's arm is the action's). `lemma_commit_keeps_facts` loses its "not
decided" premise: a decided primary's commit installs what `store_facts` asks of it.

The evidence a commit carries — in `commit_evidence`, `lite_static` and `resolve_evidence_at` — is the plain
disjunction `ticketed(env, t, cts) ∨ (decided_at(log, t, cts) ∧ authorized(log, t, cts))`: monotone in both logs, so
the stable readiness of the live commands survives every effect and the decision itself (`lemma_stable_decide` by
arms, under "the authority and the decisions only grow"); `log_frame` carries `decided`; `run_wf` tells the arms
apart (`lemma_decided_commit_of_evidence`), which replaces the nine "ticketed, hence not decided" derivations. The
commit's freshness off the view needs `t < cts` alone, which both a ticket and a decision give (`run_wf`).

The sequential host (`Host`, `theorem_host`) keeps `cmd_ready` for its live commands, whose freshness facts are
kept across another command's effect by the exclusion of the effect's timestamps (`log_frame`): a decided
timestamp may coincide with another transaction's commit timestamp (two async decisions, or a decision and a later
TSO ticket — the spec's `wf` makes tickets injective among the undecided only), so that host asks its commands
to be TSO-ticketed (`cmd_ticketed`, a premise of `lemma_ready_kept` and of the host's arrival). The concurrent host
(`CHost`) carries the stable part alone and takes decided commits.

### 4.27 [T3b-4 step 2b-2] The decision as the authority; the async run (2026-10-26)

The decision authorizes the commits it drives: `DecideAsync` also sets `commit_auth[t] = ts`, in the spec and in
the node log alike (the client who decided, or a resolver computing the same maximum, commits every key under it —
TiKV's resolver never consults the primary, and the client's own commit of the primary is `ResolveCommit` under
its decision). The composition folds the entry as the primary's; `store_facts` now says an authority is the store's
own commit (`authority_sound`) and a decided transaction's authority is its decision (`wf`): `decided_at ⇒
authorized`, so no status observation sits between the decision and the commits. The floor the decision needs is
the primary's lock floor (`lock_min[primary] <= ts`): the async prewrite raised `lower[t]` with the primary's
minimum, and `partition_ok` (`lock_min_ok`) says the primary's lock floor *is* `lower[t]`.

The hook is idempotent: `decide_async(t, ts)` under "already decided at `ts`" records nothing (`decide_segs`); the
second decider — the resolver, with the client alive — computes the same maximum (`min_sound`), which is what TiKV
needs. Its fresh premise `decide_fresh` is the client's aggregate of the replies: every key of `t` locked by `t` with
a minimum at most `ts`, one equal to it; `t` neither cancelled, committed nor aborted. Under the concurrent host the
decision keeps the live commands' stable readiness because the evidence only grows (`lemma_stable_decide`: the
authority gains `t` alone — an uncommitted transaction has none — and the decisions gain `t`).

`drive_async_run` is the async line's `drive_run`: the async prewrite's chain, the client's read of the minima off
the locks (`async_max_min`; the Couple makes a lock's `min_commit_ts` the projection's minimum, since an async
lock's minimum is above its start, `view_ok`), the decision, the primary's then the secondaries' commits at it. Its
premises beyond the classic run's: no read recorded at a key of `t` (the manager's fence in its simplest form; the
general one is T3b-1's token) and, for a fresh run, no rollback or fence record at a key of `t` (the commits'
freshness is then the lock order's: an installed version of a key `t` locks is at or below `t`, below the
decision). A fallback (the reply's minimum zero) ends the run before the write.

### 4.28 [T3b-4 step 2b-3-i] The check of an async primary: a stutter (2026-10-26)

`check_txn_status` on the transaction's own async lock neither rolls it back nor pushes its minimum: it replies
`uncommitted` and writes nothing (TiKV: the rollback of async-commit locks is `ResolveLock`'s), unless the client
forces the classic path (`force_sync_commit`, after its fallback — a host premise). The outcome's arm says so, the
check's chain has no stage, and the composition is the identity. What the step lifts is the classic-lock premise
on the check's key: what stays is `mismatch_classic` (another transaction's lock at the key is classic: the mark of
a mismatching async lock is 3c-ii's) and the fallback's premise. The view carries the codec's rule that a lock
record has secondaries under the async flag alone, so "not async" is "classic" (`lemma_classic_of_not_async`),
which the rollback path's lemmas use on the `TtlExpire` branch.

### 4.29 [T3b-4 step 2b-3-ii] The resolver's rollback under the fence (2026-10-26)

The resolver rolls back an async transaction's locks — the primary's included — once `check_secondary_locks` has
fenced a secondary: the spec's `AbortPrimary` admits an async-locked primary when the transaction is fenced, and
`ResolveAbort` takes the fence as the decision against it. The node log carries the claim `Ev.fenced`, which the
composition checks against the fences; the rollback's label makes the claim exactly where it is needed — at the
primary, when the lock is the transaction's own async one (`abort_ev` reads the view) — and the resolver's evidence
supplies it: `fenced_at(log, t)` whenever the primary is async-locked by the transaction (in the projection's
terms, so the Couple carries it to the view), or the decision against it elsewhere, the fence admitted.

Two facts hold the certificate: another transaction's lock at the key is classic (`mismatch_classic_t`; the mark of
a mismatching async lock is 3c-ii's), and a fenced transaction is not decided — a fence says it never commits
(`run_wf`, off `wf`), a decision is a commit. The composed chains derive the latter from the evidence; the
host-side helpers (`lemma_rollback_keys_premises`, `lemma_resolve_locks_premises`,
`lemma_resolver_evidence_of_client`) do it for the effects and the drivers.

The evidence survives the other commands' effects by two frame clauses of `log_frame`: the fences only grow, and
no async lock appears (`mins_shrink`: an async lock after an effect was one before, with the same owner — the host
admits no async prewrite yet; each chain ensures it, the classic prewrite's because the key it writes had no lock).
The gates split: the resolver's rollback gate (`rollback_gate_resolver`, the lite resolve; `resolve_gate_at`)
asks `mismatch_classic` of its keys, the client's (`rollback_gate`, `Cleanup`) keep the classic premise — the
client's own rollback of an async transaction follows its fallback (host-contract.md).

### 4.30 [T3b-5 step 3c-ii] The mark of a mismatching async lock (2026-10-26)

A protected rollback of `t` at a key carrying another transaction's async lock whose minimum is at or below `t`
first rewrites that lock with `t` in its `rollback_ts` (`mark_rollback_on_mismatching_lock`), so that the lock's
eventual commit at a version at or above `t` carries the rollback as its record's flag instead of burying it.
The mark is a stage of the view alone: the lock record of `kb` becomes the same lock with one more mark
(`marks_lock`), and the Couple reads nothing of the marks — `lock_txn`, `lock_floor`, the async flag and the kind
are as they were — so the projection is the same (`lemma_couple_marked`) and no segment is added. The batch
shapes carry the optional lock put (`rollback_put`: after the collapse, before the record; `fence_put`: first),
the outcomes pin it down (`mark_ok`: written exactly when `marks(v, kb, t)` holds under a protected record at a
free slot, and then it is the key's lock with `t` marked), and the certificates take it: the view after is the
abort view of the marked view, and the marks' clauses at the key (§4.24's M1 / M2') are re-established with the
record that follows — the old marks name their untouched records, the new one the protected record at `t`, every
protected rollback at or above the minimum is marked (`lemma_lock_marks_marked`); without a mark, a rollback
record under such a lock is unprotected, so nothing is owed (`lemma_lock_marks_record`).

The decided clause of `store_facts` survives without the classic premise: another transaction's decided async
primary keeps its lock and its minimum through the rollback. So `mismatch_classic` / `mismatch_classic_t` leave
every gate, chain and driver; what stays classic is the client's own `Cleanup` / `Rollback` and the check under
`force_sync_commit` (host-contract.md §4), and the byte room for the mark is a view premise like the push's
(`check_view_ok`, the fence's `csl_marks_cost`, the cleanup action's conditional bound).

### 4.31 [T3b-5 step 3c (C)] The unprotected rollback over another transaction's record: no record (2026-10-26)

Where TiKV's rollback of `t` finds another transaction's commit record at version `t` and the rollback is
unprotected — the transaction's own lock at a secondary (`rollback_lock` protects the key the lock names as its
primary), or a missing lock under the unprotected action of `Rollback` / `ResolveLock` / `ResolveLockLite` — it
writes no record at all: the lock goes (with the long value), an earlier plain rollback may collapse, and the
version at `t` is left as it is (a stale prewrite of `t` finds it as it would a rollback record). The spec side
reads it as follows. The own lock's release is one stage of two segments, `ResolveAbort{t, k}` and then
`Collapse{t, k}`: the first makes the rollback's entry (the lock's release, the decision against `t` as its
evidence), the second removes it (the key holds no record of `t`); the Couple holds at the pair's end alone
(`lemma_abort_norec_cert`), and the composition admits both (the evidence of the first, none of the second). The
missing lock's is `Collapse{c, k}` alone when an earlier rollback collapsed, else no step (a stutter: the reply
`LockNotExist` is unbound). `rb_norec` names the case, the batches are `rollback_batch_norec` / `rollback_put_norec`,
and the stages' views and logs branch on it; the schedules count segments (`rb_segs`, `cu_segs`).

The rollback at a transaction's primary always has a record (`AbortPrimary` needs one: the Couple's aborted
clause): `rollback_lock` protects the key the lock names as primary, and that the transaction's primary is such a
key is the client contract through the prewrite. The Couple gains the clause — on a hosted key locked by `t` that
is `t`'s primary, `enc_key(lock.primary) == kof(k)` — which the prewrite certificates establish from the request
(`kid(enc_key(request.primary)) == cfg.c[t].primary`: `prewrite_static` / `prewrite_ready`, carried by the chains)
and every other certificate keeps (the lock untouched, removed, or rewritten with its primary); the chains read it
back with `lemma_own_protected_of_couple`. With that, `overlap_protected` leaves every gate, action, driver and
effect, and `cmd_overlap_free` keeps its commit arm alone (3b's).

### 4.32 [T3b-6] The fence's general form: the manager's token on the read side (2026-10-26)

The async prewrite's spec guard — its minimum above every read recorded at a data key — was the driver's premise
"no read recorded at a key of the transaction" (T3b-4 step 2b, the simplest form). Now it is read off the
concurrency manager, as TiKV keeps it (read-paths.md): every read goes through `cm_peek_key` before its snapshot
(`max_ts` pushed to the read's timestamp, the key's slot read) and checks the memory lock it found as it would the
record in CF_LOCK (`check_ts_conflict`); the check's pass yields the fence token `Fence { key, ts, saw }`, which the
read hands to the store with its segment (`read_snapshot`). The store's contract `fenced(g)` (a host contract,
trusted like the manager's `lemma_fence`): for a key guard holding a published data lock, every recorded read at the
key is below the lock's minimum — each token is below the minimum or saw that lock (`lemma_fence`), and a data lock
lets a read through only above its minimum under the read gate (`lets_through_unbypassed`: no bypass set,
`ts < u64::MAX`; a lock above the read's timestamp has its minimum above it too). The async prewrite drivers hold
the key guards the command hands the write (`guards_of`: one per async record, the published lock the record's,
`lemma_async_written_lock`) and derive the chain's reads clause from `fenced` for each data key; the chain's clause
is narrowed to data keys (the spec's fence is for data locks). The harness shares one manager across a run
(`shared_cm`) and drives a read followed by an async prewrite at its key: the minimum published is above the read.

### 4.33 [T3b-6c-1] Reads in the concurrent host (2026-10-26)

A read is a step of the shared store like the environment's events (§4.14): under the engine's lock, with the
cell in the caller's hands, `CHost::read_snap` goes through the manager (the push, the slot, the check of the memory
lock found) and takes the store's snapshot with the read's segment and the fence token; the store's ghost half in
the atomic invariant follows by the decision's step (`ghost_store_decide`): its frames — the authorities, the
decisions, the fences, the minima and the locks unchanged, the authorized and decided facts monotone — are exactly
what a read keeps (it touches the recorded reads alone), so every live command's stable facts survive (`store_ok`).
The getter runs off the lock on the snapshot taken (`read_get`), as upstream's reads do. The read's timestamp being
the TSO's (`snapshotted`) and its key hosted are the caller's premises, as a command's arrival premises are.

### 4.34 [T3b-6c-2] The async prewrite through the concurrent host (2026-10-26)

An async-commit prewrite's effect is certified as the classic one's (§4.2x): the chain the certificate exhibits at
the snapshot's view holds at the effect's view because it reads its keys alone and the latches keep them
(`lemma_prewrite_chain_async_stable_same`); the segments and the composition are the async driver's (§4.2x), with
the fence read off the engine under its write lock — the key guards the command hands the write hold the published
memory locks until the write lands, and the store's `fenced` says every read it recorded at such a key is below the
lock's minimum (`guards_fenced`). What is new is the frame. Every other effect keeps `mins_shrink` (no async lock
appears), which is what keeps a resolver's fence evidence — "if the transaction's own async lock stands at the
primary, the resolver holds a fence" — stable from its arrival to its effect. An async prewrite installs async locks:
its own transaction's. `log_frame` now says so (`mins_frame`: an async lock after was one before with the same owner,
or it is an async prewrite's own), proved of the chain's log: at a key a step wrote, the projection's record is the
transaction's (an async record) or carries no minimum (a classic one, the fallback's); at a key the step left alone
(a duplicate, a `CheckNotExists`, an error), the chain's batch is untouched (the other steps' records concern their
own keys, the request's keys are distinct), so the Couple at the two ends reads the same lock; at every other key the
chain is framed (`async_framed`). The resolvers' evidence is then kept across the async prewrites of *other*
transactions — `txns_disjoint`, which the sequential host's kept-readiness had from `host_inv` and the concurrent
host's atomic invariant now takes as a premise at the effect (`effect_disjoint`, host-contract.md §3.u). That premise
is the proof's finding for this step: a rollback-resolve of transaction `t` at its primary, arrived before `t`'s own
async prewrite lands, would roll back an async primary lock without a fence, and TiKV's `cleanup` on that path does
not read `use_async_commit`; the client's order (`CheckTxnStatus` / `CheckSecondaryLocks` before a rollback-resolve,
both after the prewrite's reply) is what excludes it — contract-level, as P1 and P2. *[C-2, 2026-10-27] Proved on
the client's side and withdrawn from the host: the resolver's arrival evidence at a primary is the abort authority
or a fence (`resolver_abort_evidence_keys`), kept by every effect; `abort_action` takes the evidence and is
`ResolveAbort` at the primary under the authority — client-model.md §6, host-contract.md §3.u.*

### 4.35 [MS] The run of n stores (2026-10-31)

Until now the bridge (`compose_bridge.rs`) composed one store with the environment node (`single`: `cfg.n == 1`,
`run_logs(log, env) = [log, env]`), so the theorem covered a transaction whose keys all live on one TiKV node. The
protocol-level composition (`compose.rs`, `compose_ext.rs`) was general from the start: `n` store nodes at indices
`0..n-1`, the environment at `n`, the global state glued by `global` with each key's fields at its home and each
transaction's status at its primary's home (`global_chars`).

**The run as the store sees it.** The engine of a store keeps, as ghost state beside its own history and the
environment's log, the other stores' logs (`Engine::others`: indices `1..n-1`; this store is index 0 until MS-2
generalizes the index). `run_logs(cfg, log, env, others) = [log] + others + [env]`; `store_composed(cfg, log, env,
others, sched)` is the composed run. This store's steps and the environment's leave `others`; a step of another
store (`other_step`, MS-3) extends one of them by a certified segment with its evidence — what that store's own
instance of this proof establishes, and the trusted host (raftstore, the cluster) relays. The ghost `others` is the
composition's run shared through the host, as the global ghost network is in the Raft and Kademlia instances
(`../method/`); no store reads another's state except through the facts the composition carries.

**Cross-store evidence.** A secondary's commit (`ResolveCommit`) carries the primary's reply (`ev.commit`), checked
by the composition against the global `commit_auth`, which lives at the primary's store. With one store that was the
store's own `authorized(log, t, c)`; with `n` it is `authorized(others[primary_home(t) - 1], t, c)` — the client's
knowledge of the primary's `ObserveStatus`, a monotone fact of another store's log (MS-1c). The abort side likewise
(`abort_auth` at the primary). The environment node's claims at `IssueCommit` / `DecideAsync` / `Cancel`
(`all_locked`, `mins_ok`, `cp_ok`, ...) are about every key of the transaction, at every home: the hooks' premises
read the home store's log of each key.

**What stays local.** A store's own actions on its own keys certify against its own projection (the Couple, the
segment lemmas: unchanged). `lemma_run_state` gives the global state's fields in the logs' terms: a key's fields from
its home's log, a transaction's status from its primary home's, the environment's from the environment's log.
`run_wf` is restated with the local consequences of the global invariant (an installed record's commit timestamp is
its transaction's ticket; the tickets injective), proved once from `inv` on the composed state.

[MS-2] The index is the engine's own (`Engine::id`); the run is laid out by store index, and the segment lemmas' schedule entries are positions (0 this store) that the composed run maps to indices (`sched_idx`).

[MS-3] Another store's step (`Engine::other_step`) extends that store's log by the segment of an action its own
instance certified (`other_step_ok`: the local guard at its projection, the evidence at the composed state) and the
schedule by its position (`lemma_other_segment`). Its evidence only grows (`evidence_grows`: an authority or a decision
is set once, abort authorities and fences only gain), so every cross-store evidence predicate this store's commands
read is kept, and with it their readiness (`lemma_ready_others`) and the concurrent host's store layer
(`lemma_store_ok_other`).

Steps: MS-1a the threading (`others` through the bridge, the engine, the drivers and the hosts; `single` kept, so
`others` is empty: no proof changes); MS-1b `single` lifted (`n` stores; `lemma_run_state`, `run_wf`, the evidence
lemmas re-proved per key / per transaction); MS-1c the cross-store evidence predicates; MS-2 the store's index
`i` in place of 0 through the drivers and the hosts; MS-3 `other_step` and the hosts' stability across it, a two-store
harness scenario (a primary on one engine, a secondary on another, the environment shared).


### 4.36 [HB] The heartbeat: a stutter (2026-11-01)

`TxnHeartBeat` rewrites the transaction's lock at its primary with the advised TTL when that is larger
(`commands/txn_heart_beat.rs`: `hb_batch`, `hb_lock`), and writes nothing otherwise; without the transaction's lock there it
fails. The pipelined branch (raise a `generation > 0` lock's minimum) is dead under `view_ok`. No spec action: the Couple
reads no lock's TTL but for its bound (`view_ok`: below `TTL_BOUND`, which the gate asks of the advised TTL, G13), so the
rewritten record represents the same projection (`surface/heartbeat.rs`, `lemma_hb_couple`, as `lemma_pess_push_couple`
with the TTL in place of the minimum; the lock's marks kept, `lemma_hb_marks`), and the history and the schedule do not
move (`lemma_hb_write`: `store_inv` at the view after, the batch held). Both hosts admit it: its readiness is static
(`hb_ready`: the primary hosted here, a TSO start, the advised TTL bounded), its byte bound is `cmd_view_ok`'s
(`hb_view_ok`, as the check's), its effect returns the history it was given, and `log_frame` holds trivially.

### 4.37 [RP] The check resolving a pessimistic lock (2026-11-01)

`CheckTxnStatus` with `resolving_pessimistic_lock` (TiDB's resolver meeting another transaction's pessimistic lock) differs
from the plain check in two outcomes only: an expired pessimistic primary is unlocked with no rollback record
(`PessimisticRollBack`), and a primary with neither lock nor record is left alone (`LockNotExistDoNothing`). The action's
contract already named both (`pess_primary_outcome`, `missing_lock_outcome` take the flag); the command's
`check_outcome` now carries the flag (it passed `false`), and the gate (G9) and the readiness drop the exclusion. The
first outcome is the check's existing pessimistic-unlock stage (`ck_pess_unlock`: a `PessimisticRollback`, as for a stale
primary); the second matches no stage, so the check is the identity on the history and the view. No proof changed.

### 4.38 [CS] The paper's three predicates in the TiKV port (2026-11-01)

The framework's contract (Reflex §4.2–4.3: `StateMatch`, `IOMatch`, `LogRefines`) by name in the code:

| paper | TiKV | where |
|---|---|---|
| `StateMatch` | [SM, §4.45] `state_match(cfg, i, v, s) = sview(cfg, i, v, s) == s`, in the one format (`theory/contract-framework.md` §8.4), with its ties `replay_fields_inv`, the code's own clauses `code_inv` (`view_ok` among them) and the replay's `replay_shape`: together `coupled(cfg, i, v, replay(log))`. Until 2026-11-22 it was `view_ok(v) && couple(cfg, i, v, replay(log))` (the Couple, §2), which the proofs still use; `lemma_couple_format` proves the two equal | `surface/state_match.rs` |
| `LogRefines` | `log_refines(cfg, i, log) = log_inv(cfg, i, log) && fully_closed(log)`: every segment of the store's history is closed and certified; across stores, `store_composed` and `theorem_run` (the run is a behaviour of the spec) | `surface/store.rs`, `surface/compose_bridge.rs` |
| `IOMatch`, input | `io_in(cfg, si, log, env, others, cmd)`: a request's claims are records of the run (the transaction begun, its commit ticket, the primary's reply or decision for a secondary's commit or a resolver's rollback); `lemma_io_in_of_stable`: every admitted request has them | `surface/ready.rs` |
| `IOMatch`, output | `io_out(log, outs)` over the replies a host sent (`Reply`: a commit's status, a read's value), each with its record (`reply_matched`): a status reply's `ObserveStatus` segment with the commit it reports authorized there, a read reply's `ReadKey` segment (its value `read_out`'s at that view). [CS-3] Both hosts keep it on their reply path: `CHost` in its fine invariant (`SchedGhost::outs`), `Host` in `host_inv` (`Host::outs`); a commit naming keys appends `ObserveStatus` under the engine's lock before its reply leaves, and its success means the commit at the request's timestamp (`replies::lemma_commit_reply`) | `surface/store.rs`, `surface/replies.rs`, `storage/txn/scheduler.rs` |
| auxiliary invariants | `store_facts(cfg, i, replay(log))`: the facts the certificates read of the replayed state | `surface/couple.rs` |

`store_inv(cfg, i, log, v) = log_refines && coupled && store_facts` (until [SM]: `log_refines && state_match && store_facts`) is the code-step contract: every effect keeps it
(`effect_ok`, `Engine::write`'s precondition). Two differences from the paper's general shape. TiKV's histories are always
fully closed — a command's segments are appended, closed, at its effect — so a code step and a closing proof coincide.
And TiKV's RPC layer is outside the port: a request arrives as a `Command`, so the input half reads the request's claims
against the run's logs, and the output half names the two replies the spec observes (a read's value, the primary's
commit status); the replies a client reads nothing from (`Res`, the per-key results) need no record. [CS-3] ties the
output half to the hosts' actual reply path; the obligation it met — a commit's success at the primary means the commit —
needed the store to keep `prim_lock_live` (TiKV's commit removes the transaction's own pessimistic lock and replies
success: findings.md T-3, the second variant). The reply still leaves through the scheduler's callback (`execute`, a host
call outside the verified region): what is verified is that the reply it carries (`wr.pr`, the certificate's) has its record.

### 4.39 [PL-2] The aborted transaction's lock at its primary: the give-up (2026-11-02)

The T1c port invariant of §1.3 ("the lock on a transaction's primary is not an aborted transaction's") held only under
P-1: TiKV grants a late acquire on a primary once the transaction's rollback record there has been collapsed, and
only the client's own `BatchRollback` with the primary's lock missing leaves a record that can be collapsed
(pessimistic.md §5.9). PL-2 replaces the invariant by what does hold, and moves the rest into the client contract
TiKV states for `BatchRollback`.

- **The give-up.** The primary's store records a transaction its client gave up (`Proj::gave_up`, written by an
  `AbortPrimary` whose evidence says so, `Ev::gave_up`). It is set when the rollback is unprotected and finds the
  transaction's lock missing (`abort::rb_gives_up`), for a transaction not aborted before. Not a spec field: the
  abstraction (`global`) drops it.
- **The Couple's clauses** (`couple.rs`). `giveup_lock`: the lock on an aborted transaction's primary is a given-up
  transaction's. `giveup_plain`: an unprotected rollback record on a primary is a given-up transaction's. `giveup_gone`:
  an aborted transaction whose primary record is gone was given up. `push_held`: a pushed transaction holds its primary
  with a prewrite lock, or committed, or has a protected record there. The first replaces the T1c invariant; the other
  three keep it: the acquire refuses while any rollback record of the transaction stands, so a fresh lock on an aborted
  transaction's primary needs the record gone, hence collapsed, hence unprotected, hence the client's.
- **What reads them.** `CommitPrimary`'s `!aborted` comes from `giveup_lock` and the client contract at the commit (no
  commit of a given-up transaction: `ready::cmd_not_given_up`). The fresh acquire's new local guard (on the primary,
  `t` neither committed nor pushed) comes from `push_held`, `giveup_gone` and the acquire's own checks; it replaces the
  guard's old "neither aborted nor committed", which was P-1's shadow.
- **What changed besides.** The spec's `PushMin` admits an uncommitted transaction (aborted or not: TiKV pushes the lock
  it finds, and a converted late lock is such a lock); `prim_lock_live` left `store_facts`; `rollback_outcome` states
  that a rollback over the transaction's own lock on its primary writes a protected record (as `rollback_lock` does).

### 4.40 [PL-7] The early reply in the scheduler's command states (2026-11-02)

A pipelined acquire replies at its proposal and finishes (the context dequeued, the latches released) at the write's end.
In the fine-grained invariant (§4.12) the executing thread's token goes `Taken(task, false, Some(toks))` → `Done(task)`
at the effect and is consumed at the finish; `cmd_ok(Done)` required the context owned with its callback in it. The state
now carries a flag: `Done(task, replied)`, with `cmd_ok` requiring `cb_some == !replied`. The early reply is one ghost
step (`ghost_ctx_reply`, `SchedView::lemma_inv_ctx_reply`): the holder of `Done(task, false)` takes the callback out of its
context, the token becomes `Done(task, true)`; nothing else changes, and the store layer is untouched (the command left
the live set at its effect). `on_write_finished` admits the taken callback when the token says replied, and requires then
that the command was pipelined (upstream's `assert!(pipelined || async_apply_prewrite)`, now a precondition met rather
than an unreachable branch). A refused proposal (`Engine::proposal_refused`, host-contract.md §1) takes the same
`Taken` → `Done` step with the store's value unchanged (`refused_c`): the command leaves the live set with no segment,
so the coupling of the store's history to its view is untouched and every other live command keeps its readiness (the
log frame of an empty step).

### 4.41 [TG-1] The store's history behind the library's log handle (2026-11-19, the user)

**Why.** The store's history `H` was a value of the engine's specification state (`Engine::log`), and the hosts'
copies of it were plain ghost values (`StoreSt::log` in the fine invariant, read off the engine in the sequential
host). Every append was proved legal (`store_inv` of the new history, a precondition of the engine's write), but not
through the common library's interface: no other case's reader would find TiKV's record operation where the others
have theirs. The user asked (2026-11-19) for the concurrent host to be the framework's shape: the shared ghost state
in an atomic invariant, the lock invariants tying the locked data to it, and every update of the log made through
the record interface while the invariant is open.

**What it is now.** `TikvP` was already an instance of the library (`LogProtocol`, `LocalInv`), and `log_inv` is the
library's `group_ok_from`, so the handle fits as it is: `GLog<TikvP>`.
- **The concurrent host.** The handle is part of the atomic invariant's content (`SchedGhost::glog`), with
  `glog_is(glog, store)` in the invariant's predicate: the handle's records are the store's history, from the initial
  projection, with the store's constants, no segment open. The two critical sections that grow the history, the
  executing thread's effect (`ghost_ctx_effect`) and the async decision and the read (`ghost_store_decide`), open the
  invariant, record the new segments through the handle (`sched_store::glog_record`), move the store's authority
  with the cell's half, and close it with the step lemma as before. No row latch holds the log: a thread holds its
  command's token and the halves of what its locks protect; the log is the invariant's.
- **The sequential host.** `Host::glog`, a `Tracked<GLog<TikvP>>`, with `glog_is` in `host_inv`; `effect` records the
  command's segments (and the status reply's) before the invariant is restated.
- **The record operation** is the library's `extend_closed`: whole closed segments shown legal together. A TiKV
  command computes its segments as a value from its outcome (one per key), so the record is of the chain, not event by
  event (`open`, `set`, `close`); smoltcp records the same way. There is no `Send` in a store's log (the stores do not
  message each other in the model; replies are the I/O record), so the permission check of `send` has nothing to
  check here.
- **The handle starts** from the history the store already has (`glog_start`, `GLog::from_log`), listed with the
  other fresh and restarted handles in `scripts/glog_negative_controls.sh`.

**What did not change.** The engine is still a host trait with its own `log`: the write-effect event's atomicity, and
that the history handed to it becomes the store's, are its contract. The handle is the verified side's copy, and
`glog_is` says the two agree at every point the invariant holds. The appends the engine makes itself (a read's
segment at its snapshot, the status reply's `ObserveStatus`, the async decision) are recorded by the host right after
the call, from the lemma that shows them legal. The T1 drivers (`surface/drivers.rs`), runs of the commands on the
bare engine contract with no host state, are as they were. No executable code changed.

**Gate (2026-11-19):** green on `2536ad2a` (10,384 verified, 0 errors; logs `~/gate-logs/tikv-glog-2536ad2a`; only
this record changed after it). The first run, on `aad58933`, failed in lint alone: the new ghost field `Host.glog`
had no kind in `scripts/ghost_fields_lint.py` (now H). **Control:** `ghost_ctx_effect` without its `glog_record`
fails (`sched_ghost.rs:1316`, the invariant's `wf`): the step depends on the record.

**Merged into main on 2026-11-19 (the user asked):** TG-1, on the gate of `2536ad2a`.


### 4.42 [TIO] The I/O boundary on the library's records, and the run model (A24 step 3; 2026-11-21, the user)

A24's step 3 for TiKV (`theory/contract-framework.md` §8.5): the replies and the requests as the library's `IoRec`,
the reply interface as a verified wrapper whose contract is the record's gain, the arrival as the receive entry,
in both hosts; then the run model, which TiKV has never had. Scope by the user (2026-11-21): both hosts, the
sequential `Host` first; the run model in this line, its design (what a message is) to the user first. Branch
`tikv-io` from origin/main `f35f157a`.

**TIO-0.1 Before (read from the code at `f35f157a`).**
- *Replies out.* Every reply to a client leaves through `SchedulerTaskCallback::execute_recorded(pr, rep)`
  (`[SR]`): it requires `reply_says(pr, rep)` (the result is what the step's recorded reply says) and forwards to
  the trusted `execute` (the client's callback). It has no clause on a record. The record is `Host::outs`
  (`GHist<Reply>`), pushed in a proof block of `Host::effect` (the primary's status reply), before and apart from
  the hand-over, which happens deeper (`TxnScheduler::on_write_finished`). The other hand-overs
  (`finish_with_err`, `on_read_finished`, `early_response`, `host_deadline_exceeded`) pass `Ghost(None)`: an
  error, a prewrite's answer or a status the spec does not observe crosses and nothing records that it did.
  `io_out(log, outs)` (in `host_inv`): every recorded reply has its record in the history (`reply_matched`).
  In `CHost` the record is the atomic invariant's `SchedGhost::outs` (`GhostVarAuth<Seq<Reply>>`), extended by
  the proof function `ghost_store_reply` at the effect and at a read's snapshot.
- *A read's value out.* `CHost::read_snap` records the `ReadKey` segment and the `Reply::Read` at the snapshot;
  the value leaves by `read_get`'s return (`read_out`, `[CS-2]`). The sequential host has no read step.
- *Requests in.* `Host::arrive(c, cb)` requires `cmd_ready` and `cmd_ticketed` of the command against the
  engine's views (`e.log()`, `e.env()`, `e.others()`): the evidence the request carries holds in the composed run
  (a host contract, host-contract.md §4). Nothing records that `c` came in; `arrive` ensures the invariant
  only. `CHost::arrive` takes the arrival token (`GhostIPointsTo<nat, Command>`) and has no `ensures`.
- *The world outside the store* is three ghost views of the engine: the environment node's log `env()` (the
  TSO's issues and the clients' decisions, written by trusted hooks), the other stores' logs `others()` (their
  steps "relayed by the cluster", `other_step`, premise `other_step_ok`), and the schedule `sched()`.
  `run_ok(e)` (`store_composed`) is a composed run of the spec over these views (`composed`: certified logs,
  `sched_ok`, `causal`, complete), kept by every step; `theorem_run` applies `theorem_compose_tikv`.
- *The checker.* `tikv` has a row (`step_contracts.py`: send `io_out`, recv `io_in`); the receive gaps are
  accepted as "the host contract on arrival".

**TIO-0.2 The records (decided here; the same shape as the other cases).**
- *The send record:* `Host::outs: IoRec<Option<Reply>>`. Every hand-over to a client crosses, with its reading:
  `Some(r)` for a reply the spec observes (the status, a read), `None` for the others (an error, a prewrite's
  answer). `io_out` reads the `Some` entries.
- *The send wrapper:* `execute_recorded` forwards to `execute` and then crosses `rep`; its contract is
  `sent_gains(old.outs, new.outs, [rep])`. The record reaches it as a tracked argument through the scheduler's
  five reply paths, and the separate push in `Host::effect` goes away (the reply's record in the history is still
  made before the hand-over: `reply_says` and `io_out` need it there). `CHost`'s hand-overs get the
  concurrent form (TIO-4).
- *The receive record:* `Host::ins: IoRec<Command>`, crossed at `arrive` with the command handed in
  (`recvd_gains(.., [c])`); `host_inv` gains "every live command was handed in" (membership). `cmd_ready` stays
  the arrival's premise until the run model derives it (TIO-5).
- *Steps state both directions* (the checker's strict form): `arrive` takes, `run_next` / `effect` / `deadline`
  may emit (a deadline error, the effect's reply); each states the gain or "as it was".

**TIO-0.3 The run model: what a message is (proposed, for the user).** The composition (`compose.rs`) has no
network: a store action's dependence on the world is the evidence on its label (`admits`), checked against the
composed state. In the real system that evidence travels in messages, and the run model's job is to show it:
- *Nodes:* the `n` stores (the verified hosts) and the environment node (the TSO and the clients: a contract
  node, as delta-rs's object store is).
- *Messages:* a request (client to store `i`: a command, the evidence it claims being the facts its label will
  carry: timestamps issued by the TSO, for a secondary's commit the primary's committed status) and a reply (store
  to client: the record's `Some(r)`; `None` replies carry nothing the spec reads). The stores do not message each
  other: `other_step` is the model's view of another store's run, not an I/O.
- *What is trusted (P1 to P3 and the client contract):* one call at a time per store (`Host`; for `CHost`, the
  atomic updates of the invariant are the calls); the network delivers only what was sent, after it was sent;
  the client sends a request only with evidence it has (each timestamp issued before the send; a secondary's
  commit only after the primary's committed status reply reached it); the TSO's issue order is the environment
  log's order.
- *What becomes a theorem:* `causal` for the schedule ordered by the calls' start times (stamps), over the real
  logs of all `n + 1` nodes, instead of each store's ghost views `env()` / `others()` / `sched()`: a segment's
  evidence held at its stamp because the facts it names were made by earlier calls (the TSO's issue, the
  primary's `ObserveStatus`, recorded before the reply crossed, IOMatch) and evidence only grows. The arrival
  premise `cmd_ready`'s cross-node part and `other_step_ok` stop being per-store host contracts; what stays
  trusted is the client contract and P1 to P3. The statement: `theorem_exec_tikv` (n verified store runs, one
  contract environment run, P1 to P3) gives a composed run, hence a behaviour of the spec (`theorem_compose_tikv`).
- *What each store's step must state for it:* the segments it records carry the evidence of a command in `ins`
  (the receive half, per segment); every `Some` reply has its record (`io_out`, as now).

**Plan.** TIO-1 `Host` send; TIO-2 `Host` receive; TIO-3 the steps strict; TIO-4 `CHost` (both records in the
atomic invariant, the read's reply through a wrapper); TIO-6 checker, lints, controls, docs, gate. TIO-5, the run
model: the user chose (2026-11-21) to do the records first and to revisit TIO-0.3 once they are built. Not merged
into main until the user asks.

**TIO-1 as built: the sequential host's send record.**
- `Host::outs` is an `IoRec<Option<Reply>>`, made empty in `Host::new`. `SchedulerTaskCallback::execute_recorded`
  is the send wrapper: it forwards to the trusted `execute` (the client's callback), then the reply crosses with
  its reading, `sent_gains(old.outs, outs, [rep])`. The record is passed to it as a tracked argument
  (`Tracked<&mut IoRec<..>>`, as smoltcp's `emit_recorded`) through every sequential reply path:
  `finish_with_err`, `release_latches` and `try_to_wake_up` (their recursion: a woken command can fail),
  `on_read_finished`, `on_write_finished`, `early_response`, `check_task_deadline_exceeded`,
  `host_deadline_exceeded`, and the unreachable `wake_pessimistic_port`.
- What a reply path hands out is `replied(o0, o1, rep)` (`surface/store.rs`): the record gained its new suffix
  (`sent_gains`), in which only the first entry may be `rep` (the path's own reply) and every other is `None` (the
  errors of the commands it wakes). Lemmas: `lemma_replied_refl`, `_cross`, `_trans`, and `lemma_io_out_replied`
  (the replies keep IOMatch's output half when the path's own reply has its record).
- `io_out` reads the `Some` entries. `Host::effect` no longer pushes the status reply in a proof block: the reply
  is recorded in the history before the hand-over, as before, and crosses the send record at the hand-over
  (`on_write_finished` with `Ghost(rep)`). `lemma_gone_live` takes "the finish handed out errors only" in place
  of "the replies are unchanged".
- `CHost`'s record holds `Option<Reply>` too (`ghost_store_reply` pushes `Some(r)`); its hand-overs use
  `execute_recorded_c` / `early_response_c`, the interface as it was, until TIO-4.
- Lint: `io_boundary_lint.py` lists TiKV (wrapper `execute_recorded`, constructor `new`, field `Host.outs`).
- No executable line changed: the extra arguments are tracked (ghost). Verified: `scheduler`, `sched_ghost`,
  `surface::store`, 159 / 0.

**TIO-2 and TIO-3 as built: the sequential host's receive record; every step states both directions.**
- `Host::ins` is an `IoRec<Command>`, made empty in `Host::new` and crossed in `arrive` only, with the command
  handed in: `arrive` ensures `recvd_gains(old.ins, ins, [c])` (and `sent_same` of the replies). The crossing is
  the last thing `arrive` does; `lemma_ins_cross` carries the invariant to the host with the grown record.
- IOMatch's input half, `Host::rx_ok`: every live command (queued, parked, pooled or in flight) stands in the
  receive record. `host_inv` is now `host_inv_core && rx_ok` (`host_inv_core` is the invariant as it was);
  `lemma_gone_live` and `lemma_effect_done` take the record as it was and show `rx_ok` from the kept live
  commands. The evidence a request carries (`cmd_ready`, `cmd_ticketed`) is still the arrival's premise: the run
  model is what would derive it (TIO-5).
- The steps, strict (`step_contracts.py`, row `tikv`): `arrive` takes (`recvd_gains`, `sent_same`); `run_next` and
  `deadline` hand out errors at most (`replied(.., None)`) and take nothing (`recvd_same`); `effect` hands out its
  reply and the woken commands' errors (`exists rep. replied(.., rep)`) and takes nothing. The receive gaps
  accepted until now as "the host contract on arrival" are gone from `KNOWN_GAPS`.
- No executable line changed. Verified: `scheduler`, 119 / 0, no trigger note.

**TIO-4 as built: the concurrent host's records, in the atomic invariant.**
- *Receive.* `SchedGhost::ins` (`IoRec<Command>`) is crossed at the arrival event, inside the invariant
  (`ghost_store_arrive`, called by `CHost::env_arrive`: the environment delivers a request). The store layer of the
  fine invariant (`store_ok`) gains IOMatch's input half: every live command and every pending arrival stands in the
  record (`StoreView::ins`); `lemma_store_ok_arrive` shows it for the new arrival, the other keeping lemmas take the
  record as it was.
- *Send.* `SchedGhost::outs` is an `IoRec<Option<Reply>>`. The engine cell's half of the replies (`ECell::out_half`,
  `EPred::out_id`) is gone: a reply is handed over after the engine's lock is released, so the record cannot sit
  behind that lock. Instead a reply the spec observes is recorded with a ticket: `ghost_store_reply` (under the
  engine's lock, the reply's record in the history) puts it in the invariant's pending map (`SchedGhost::pend`,
  `pend_ok`: every pending reply has its record, kept as the history grows by `lemma_pend_extends`) and gives the
  recording thread its ticket. The hand-over takes it: `ghost_store_hand_over` (inside the invariant) removes the
  pending entry and crosses `Some(r)`; any other reply crosses as `None`. `io_out` over the record is in `wf`.
- *The hand-overs.* `execute_recorded_c` (the callback) and `early_response_c` take the invariant and the ticket and
  call `ghost_store_hand_over` after `execute`; the scheduler's reply paths pass `Tracked(None)` for their errors,
  `CHost::effect` passes the status reply's ticket to `on_write_finished` (or, for a pipelined command, to the early
  reply). A read: `read_snap` records the read's reply and puts its ticket in a `ReplyTicket` (a tracked struct; a
  plain `&mut Option<..>` is an exec place in Verus), and `read_get` hands the value out and crosses the reply; its
  two `?` exits are spelled out so that the error reply crosses too (`[port, T3]`, port-audit.md §4.140).
- *Lint.* `io_boundary_lint.py`: TiKV's wrappers `execute_recorded`, `arrive` (`scheduler.rs`),
  `ghost_store_arrive`, `ghost_store_hand_over` (`sched_ghost.rs`); the record fields `Host.outs`, `Host.ins`,
  `SchedGhost.outs`, `SchedGhost.ins` (the lint now also reads a tracked struct's plain `IoRec<..>` field); fresh
  records in `Host::new` and `cnew_parts`. TiKV is off the lint's pending list.
- Verified: `sched_store`, `sched_ghost`, `scheduler`, `surface::store`: 179 / 0, no trigger note. The harness
  passes the new ghost arguments as `Tracked::assume_new()` (it is compiled without verification, as it passes
  `Ghost::assume_new()` to `env_arrive`).
- *What the concurrent form did not state (closed by TIO-4c, below).* The record held the reading the caller passed
  (`rep`), checked one way only (`reply_says`: a status reading is the result handed out), so a hand-over could
  record an observed reply as `None`; in `CHost` no step could even state what its record gained.

**TIO-4c: the record holds what crossed (2026-11-22, the user).** An entry of the send record is now
`Out { handed, rep }`: `handed` is the real thing handed to the client, written by the wrapper from its own argument
(`Handed::Result { pr }`, the callback's argument; `Handed::Value { v }`, the getter's return, `None` for an
error), and `rep` the spec's reading of it. `out_fits` ties the two: a status reading is the result handed out
(`reply_says`, which now also refuses a read's reading for a command's result), a read's reading is the value
returned, the right one at the read's view (`read_out`). `io_out` requires `out_fits` of every entry, `replied` of
every new one. So "what was sent is what the record says" holds by construction in both hosts: only the wrappers
cross (the lint), and they cross their argument. Whether a reply the client got is one the spec observes is now
readable off the record (`handed`), which is what the run model will need. The two crossings of `CHost` are proof
functions; the lint now also checks their callers (`callers`: `ghost_store_hand_over` from `execute_recorded_c`
and `read_get` only, `ghost_store_arrive` from `env_arrive` only). Verified: the four modules, 178 / 0, no
trigger note.

**TIO controls** (`scripts/tikv/negative_controls.py`; each verifies its one function in a scratch copy of `src/`,
three at a time; 2026-11-22, all rejected):

| control | mutation | rejected by |
|---|---|---|
| `tio-send` | the sequential reply interface does not cross | `execute_recorded`'s postcondition (`sent_gains`) |
| `tio-recv` | `Host::arrive` does not cross | `lemma_ins_cross`'s precondition; `arrive`'s postcondition (`recvd_gains`) |
| `tio-c-recv` | `ghost_store_arrive` does not cross | the arrival's view (`StoreView { ins: .. }`) |
| `tio-c-unrecorded` | the hand-over's ticket need not be the reply's | `lemma_io_out_cross` (the reply has no record) |
| `tio-c-noticket` | `CHost::effect` hands the status reply over without its ticket | `on_write_finished`'s precondition |
| `tio-lint` | a crossing in `Host::run_next` | `io_boundary_lint.py` (`run_next` is not a listed wrapper) |
| `tio-content` (TIO-4c) | the sequential wrapper records another result than the one it handed over | `execute_recorded`'s postcondition (`sent_gains` with the real result) |
| `tio-c-caller` (TIO-4c) | `CHost`'s hand-over crossing called in `CHost::deadline` | `io_boundary_lint.py` (`deadline` may not call it) |

**Gate (2026-11-22):** green on `2b3bbd6a`, the six jobs: 10,444 verified, 0 errors, no trigger note; the four steps
of `tikv` strict in `step_contracts.py` (`arrive` `sent_same` / `recvd_gains`; `run_next`, `effect`, `deadline`
`sent_gains` / `recvd_same`), no new gap; the TiKV harness identical (671 lines). Logs
`~/gate-logs/tikv-io-2b3bbd6a`. Not merged into main (waits for the user). TIO-5, the run model: to revisit with
the user.

**Gate (2026-11-22, after TIO-4c):** green on `463a2c16`, the six jobs: 10,443 verified, 0 errors (one fewer than at
`2b3bbd6a`: `lemma_io_out_push` is gone), no trigger note; step contracts no new gap; the harness identical (671
lines). Logs `~/gate-logs/tikv-io-463a2c16`. Not merged into main.

**Merged into main on 2026-11-22 (the user asked):** origin/main (`139a00f6`, quinn's StateMatch format) merged in
without conflict (`c3c58d6c`); the gate on the merged tree green: 10,446 verified, 0 errors, no trigger note, step
contracts no new gap, the harness identical (logs `~/gate-logs/merge-tikv-io-c3c58d6c`).

### 4.43 [TIO-5] The run theorem (2026-11-22, the user: "继续做run theorem")

TIO-0.3 proposed the run model; the user chose to build the records first (§4.42) and now to go on. Branch
`tikv-run` from origin/main `b80ac422`.

**What it changes.** Today each store's run is composed with its own ghost views of the world (`env()`,
`others()`, `sched()`): `store_composed` per store, kept by the store's proof from its host contracts (the
arrival's `cmd_ready`, the environment hooks' premises, `other_step_ok`). Two stores' views of a third are never
compared. The run theorem composes the stores' **real** logs and the environment's into one run, ordered by the
calls' start times (stamps), and proves that order causal (`admits` at every position) from what the code records
and a few physical facts. The views stop being part of the end-to-end statement.

**The evidence is monotone under the port's own contracts.** A segment's label carries the facts outside its store
that its action needs (`Ev`). Some spec fields can move back (a ticket can be re-issued, `lower` is pushed, the safe
point advances), but the port already excludes that where evidence is read: the environment's log only grows in the
fields evidence reads (`env_grows`: tickets set once, no cancellation, the safe point fixed during host events) and
another store's evidence only grows (`evidence_grows`: commit and abort authority, decisions, fences). So every
evidence fact, once made by some segment, holds at every later position. The argument is then one shape for all
kinds: *a segment's evidence was made by a segment with a smaller stamp*.

**Where "smaller stamp" comes from.**
- The command a segment acts for was handed in (`ins`, TIO-2/4) at an arrival that returned before the call that
  records the segment began (one call at a time per store; for `CHost`, the atomic steps).
- The client sent it after the evidence existed (the client contract): a timestamp after the TSO issued it (the
  environment node's segment, stamped at the issue); a secondary's commit after the primary's committed status
  reached the client.
- That status reply crossed the primary's send record (TIO-4c: `Out { handed: Result { pr: Committed(c) }, rep:
  Some(Status { t, c, at }) }`) with its record in the primary's log at `at` (`reply_matched`), so the commit
  authority was made by a segment the primary recorded no later than the call that handed the reply out.
- The network delivers only what was sent, after it was sent.

**What stays trusted.** The physical facts (one call at a time; the network); the client contract (it sends a
request only with evidence it has obtained, as above); the environment contract as today (`env_grows`, the claims
at the environment's own actions: `issue_premises`). What becomes a theorem: the cross-node half of `cmd_ready` at
every arrival, `other_step_ok`, and one composed behaviour of the spec over all stores' real logs.

**Plan (first slice, then widen).**
1. *The core, in the library's terms* (`ghost_log_compose`): for a `ComposeProtocol` whose evidence is monotone, a
   schedule by stamps is causal if every segment's evidence holds in the state of the segments stamped before it.
2. *TiKV, the sequential host, the classic commit path*: the evidence kinds `begun`, `ticket`, `commit` (the
   environment's issues and the primary's status reply), from the records and the contracts above;
   `theorem_exec_tikv` for runs of `Host` steps.
3. Then the other kinds (abort and resolve evidence, fences, async decisions), and `CHost` (stamps at the atomic
   steps).

**TIO-5a as built (`940a1132`).** `protocol/TiKV/run.rs`: `theorem_stamp_causal`. The nodes' real logs ordered by
stamps (`ghost_log_run::stamp_sched`) are causal, every segment once, each node's in order, given
`evidence_earlier` (every store segment's claimed fact was made, in its holder's projection, by a segment stamped
before it), `env_admitted` (the environment contract at the stamps' positions) and `slice_run` (the classic commit
path; no safe-point advance, no async decision, a ticket issued once). The proof is an induction along the schedule
(`prefix_ok`): a fact made by a segment already run holds in the composed state (`lemma_holds_of_node`, through
`lemma_global_chars`) and the spec's steps keep it (`lemma_step_keeps_fact`), so the next segment is admitted
(`lemma_admits_at`). The library gained `ghost_log_compose::lemma_ds_step_at` (one step, with this segment's admission
in place of the whole schedule's). 40 verified, 0 errors.

**TIO-5b, the plan: `evidence_earlier` from the runs.** A run per node in the library's shape
(`ghost_log_exec::NodeRun`: the log and both records at each call boundary, each call's start and return), the
stamps the library's (`exec_stamp`: a segment's stamp is the start of the call that recorded it). What each store's
run must give (TIO-5c discharges these from `Host`'s step contracts):
- *the receive half per segment* (`rx_seg`): a segment recorded in call `z` serves a request handed in at an earlier
  call, and the facts its label claims are among the facts that request carries (`cmd_facts`: a commit carries its
  transaction begun, its ticket, and for a secondary key the primary's commit status; a prewrite its transaction
  begun);
- *the send half at every boundary* (`tx_ok`): every status reply handed out has its record in the log then
  (`io_out`), for a transaction whose primary is this store.

What stays trusted, as one premise (`req_ok`, the client and the network): a request handed in at call `x` carries
only facts that existed before `x` began: a timestamp the environment issued at a stamp before it, a commit status
a primary handed out in a call that began before it (as built in TIO-5b: "returned before it"; corrected by
TIO-6.0, §4.44). The proof: the request was handed in before the segment's
call (P1: the store's calls do not overlap), the environment's segment is stamped before the request arrived, and the
primary's `ObserveStatus` segment, whose record the reply carried (`reply_matched`), was recorded no later than the
call that handed the reply out.

**TIO-5b as built (`e20e34fd`).** `surface/run_model.rs`. A store's run is a `NodeRun` over `TWire` (`Req(Command)`
handed in, `Rep(Out)` handed out); `run_shape` is its shape with every boundary's log a prefix of the last and P1
(`timing_ok`); `rx_seg` is `seg_served` at every segment of the final log; `tx_ok` and `req_ok` as planned. The facts a
request carries (`cmd_facts`) also include the transaction above the safe point, which a request may claim when its
timestamp is above the initial one. `lemma_evidence_earlier` derives TIO-5a's `evidence_earlier`: the fact comes from
the request the segment serves, handed in at a call `x` before the segment's call `z` (so `ts[x] <= ts[z]`, P1), and
`req_ok` places its maker before `x` began: the environment's segment, or the primary's status reply, whose
`ObserveStatus` Close ends a segment of the primary's final log (`lemma_close_is_seg_hi`) recorded no later than the
call that handed the reply out (`lemma_status_made`). `theorem_exec_tikv` chains it with the stamps' order
(`lemma_exec_stamps_ok`, C1) into `theorem_stamp_causal`. 7 verified, 0 errors.

**TIO-5c as built: `rx_seg` and `tx_ok` from `Host`'s step contracts.**
- *The effect* (`bc88f6f1`). `effects::effect_ok` gained one clause: a first-slice effect (`slice_eff`: a classic
  commit of a TSO-ticketed transaction, a classic prewrite) adds only segments whose labels claim facts its command
  carries (`segs_claim`). Proved along the commit chain (`run_model::lemma_commit_log_claims`; the transaction is
  undecided at the store at every prefix, `run_wf`, through `compose_bridge::lemma_commit_log_claims_eff`; a
  pessimistic rollback inside a commit claims nothing) and along the prewrite chain (`lemma_prewrite_log_claims`).
  `Host::effect` adds the status segment (`ObserveStatus` claims the transaction begun, a fact the commit carries) and
  now ensures the clause for its in-flight command, with the store's index kept.
- *One call.* `host_call(h0, h1)` (in `scheduler.rs`): the invariant at both ends; configuration, index and
  environment kept; the history extended; both records grown; and a changed history serves a request in the receive
  record, TSO-ticketed, whose facts the new segments claim when it is a first-slice effect. All four steps (`arrive`,
  `run_next`, `effect`, `deadline`) ensure `host_call(*old(self), *self)`.
- *A run.* `theorem_host_run`: a sequence of hosts related by `host_call` (`host_run`), from a fresh store
  (`host_fresh`: empty history, nothing handed in), handed only first-slice requests (`slice_reqs`, a client premise),
  its times satisfying P1, read as a `NodeRun` (`host_trun`), satisfies `run_shape`, `rx_seg` and `tx_ok`. For
  `rx_seg` (`lemma_seg_served`): the call that recorded a segment's first record changed the history; the history after
  any call is closed (`log_refines`), so it holds the whole segment (`ghost_log_exec::lemma_closed_cut`), and the
  history before the call ends before it; so the segment is one the call added (`run_model::lemma_seg_in_prefix`,
  `lemma_seg_past_prefix`), and the request it serves was handed in at an earlier call (the store started with none).
  For `tx_ok` (`lemma_status_home`): the reply's record closes a certified `ObserveStatus` segment (`log_refines` is
  `node_cert_from`), whose local guard says the transaction's primary is this store. No new invariant.
- *n hosts.* `theorem_hosts_tikv`: `n` stores each running the host from a fresh store at its index
  (`store_run_ok`), and the environment's run, give a schedule by stamps that is causal, every segment once. The store
  certificates come from the host invariant; what the stores record is no premise. Premises left: P1 (in
  `store_run_ok`), `req_ok` (the client and the network), the environment's run (its certificate, shape and contract,
  `env_admitted`), and the first slice (`slice_run`, `slice_reqs`).
- *Where.* The run lemmas sit in `scheduler.rs`, not a module of their own: a function naming `Host` outside its file
  panics Verus (`vir/context.rs:233`, as for `TaskContext`, 2026-10-22).
- *Verified* at the default rlimit: `run_model` 19, the `scheduler` module 133, 0 errors, no trigger notes. The first
  gate (on `cfd8ce0b`) ran `theorem_hosts_tikv` out of rlimit in the full crate, though it passed alone; it is now split
  (`lemma_store_run` per store, `lemma_hosts_runs` collecting them), and these, `theorem_hosts_tikv` and
  `lemma_seg_served` each pass at half the rlimit (5). The regression harness's crate
  (`scripts/bench/tikv/protocol/mod.rs`) now names the two library modules the run theorem reads (`ghost_log_run`,
  `ghost_log_exec`); its trace is unchanged (671 lines).
- *Controls* (`scripts/tikv/negative_controls.py`, `tio5-*`), each rejected: a commit request without its ticket
  (`tio5-ticket`); a run from a store already handed requests (`tio5-fresh`); a call serving a request it was never
  handed (`tio5-handed`); any store recording a transaction's status (`tio5-home`); overlapping calls (`tio5-p1`); a
  request carrying a status before the reply's call returned (`tio5-req`).

Not yet: `CHost` (stamps at its atomic steps), and the slice widened (abort and resolve evidence, fences, async
decisions, reads).

**Gate (TIO-5a–5c).** Green on `8c347625` (origin/main `50a52100` merged in), six jobs: 10,489 verified, 0 errors, 0
trigger notes; step contracts no new gap; harness 671 lines identical; controls `tio5-*` 6/6 rejected. Logs:
`~/gate-logs/tikv-run-8c347625`.

### 4.44 [TIO-6] The run theorem for the concurrent host: design (2026-11-22, the user: "先写设计")

Branch `tikv-crun` from origin/main `9a5a8ff9`. Design only; nothing built. Goal: `CHost` runs satisfy what
`theorem_exec_tikv` asks of a store (`run_shape`, `rx_seg`, `tx_ok`, its certificate), so the theorem of §4.43 holds
with concurrent stores, unchanged.

**TIO-6.0, a correction to §4.43 first (`req_ok` is stronger than a real client gives).** `req_ok`'s third case says
the primary's call that handed the status out *returned* before the request arrived (`te[y] < ts[x]`). A reply leaves
in the middle of a call (`Host::effect` sends, then finishes its bookkeeping), so a fast client can deliver the next
request to another store before that call returns: the premise can be false on a legal run, and the theorem then
says nothing about it. The proof needs less: the status segment's stamp is at most the *start* of that call
(`lemma_status_made`: `seg_stamp <= ts[y]`), and a reply cannot leave before the call that sends it began. Change
the case to `ts[y] < ts[x]`; the proof gets shorter, the premise becomes one a real client and network satisfy. To do
before anything else.
*Done:* `req_ok` reads `ts[y] < ts[x]`; `lemma_evidence_earlier` loses one line; `run_model` 19 verified, 0 errors,
no trigger notes; control `tio5-req` (the clause dropped) still rejected. `theorem_hosts_tikv`'s statement names
`req_ok` and so carries the weaker premise.

**What differs from `Host`.**
1. *No call boundaries.* `Host`'s state is a value; a step relates the value before and after (`host_call`), and a
   run is a sequence of values. `CHost`'s log and records live in the atomic invariant (`SchedGhost`: `store`,
   `ins`, `outs`, `pend`, `glog`), which states one-state facts only. Threads interleave; a function's pre/post
   brackets no state of the store.
2. *No P1 for calls.* Worker calls overlap. What is ordered is the atomic steps (each opening of the invariant).
3. *The send is recorded after it left.* `execute_recorded_c` and `read_get` hand over, then cross the record
   (`ghost_store_hand_over`). The crossing's time is no bound on when the reply left.

**The idea: the run is ghost state, its requirements are invariant clauses.** The three sequences are append-only and
all in the invariant, so a boundary is three lengths. Add to `SchedGhost` a ghost history of events
`hist: Seq<Bound>`, `Bound { log: nat, ins: nat, outs: nat, served: Option<nat> }`, one entry appended by each
atomic step that changes one of the three:
- the arrival (`ghost_store_arrive`): `ins + 1`;
- a history update (`ghost_ctx_effect`, `ghost_store_decide`, and whichever of `ghost_store_env` /
  `ghost_store_other` change `st.log`; to be listed from the code): `log` grows, `served = Some(u)` the index in
  `ins` of the command it acts for (the token's command is live, so it is in `ins`: `store_ok`'s TIO-4 clause);
- the hand-over (`ghost_store_hand_over`): `outs + 1`.

The run the model reads is `logs[c] = log.take(hist[c].log)`, and so for the records (`chost_trun`). The invariant
gains `run_inv(st, ins, outs, hist)`, every clause one-state:
- *shape*: `hist[0]` is all zero; lengths non-decreasing; the last entry is the current lengths; consecutive entries
  differ in one field; the log is closed at every `hist[c].log` (it is: updates add closed segments,
  `GLog::extend_closed`);
- *receive half*: at a history update `c`, `served[c] = Some(u)` with `u < hist[c].ins`, and, when the command is a
  first-slice effect, the segments in `[hist[c].log, hist[c+1].log)` claim only `cmd_facts(ins[u])` (`segs_claim`,
  which `effect_ok` already gives: TIO-5c-1);
- *send half*: `io_out(log.take(hist[c].log), outs.take(hist[c].outs))` at every `c` (today's `io_out` clause, at
  every boundary instead of the last).

`theorem_chost_run`: from `run_inv` at any state of the invariant, the run `chost_trun` satisfies `run_shape` (but
P1), `rx_seg` and `tx_ok`. The proof is §4.43's `lemma_seg_served` and `lemma_status_home` with the induction over
calls replaced by reading the clauses; the segment-alignment lemmas of `run_model` are reused as they are. The
certificate is `st_run_ok` (in `store_ok`), as for `Host`.

**Time.** An event is atomic, so `ts[c] == te[c]` is the instant of the step, and P1 reads: the instants are in
the order of `hist`. That is the meaning of atomicity (the steps of one invariant are totally ordered); it replaces
"a store's calls do not overlap" and is the trusted physical fact for `CHost`.

**The send order.** With the crossing after the hand-over, `ts[y]` of the crossing can be later than the moment the
reply left, and (TIO-6.0's) `ts[y] < ts[x]` is again more than a client gives. Move the crossing before the
hand-over in `execute_recorded_c` and `read_get` (ghost statements only; the send rule's "record before hand-out",
already the rule of the other cases). Then the reply left after its crossing, and the premise is honest. The ticket
(`pend`) still shows the status segment was recorded before the crossing.
Known limit, unchanged: `CHost` holds no half of the send record, so "crossed exactly this reply and no other" is
the lint's (`callers`), not the verifier's.

**The first slice for `CHost`, and what it leaves out.**
- A commit's readiness in `CHost` is `commit_evidence` (not `cmd_ticketed`): `slice_eff` must be restated at the
  environment of the update, or shown monotone under `env_grows` (a ticket is set once). To settle in step 1.
- Reads: a `ReadKey` segment is a slice label and claims `Snap`, but a read is no `Command` in `ins` and `cmd_facts`
  has no case for it. First cut: runs without reads (a premise on the final log); reads as a later step (the read
  request as a wire message, `Snap` from the environment).
- Async decisions (`ghost_store_decide` adding `DecideAsync`): not slice labels, so `slice_run` excludes them; the
  invariant clause must still be kept there (`served` of such an update names its command; no claim clause).

**What stays trusted after it.** The instants' order (above); `req_ok` (TIO-6.0's form); the environment's run and
contract; the slice (`slice_run`, first-slice requests, no reads); a store that starts empty (`hist[0]`; `CHost::new`
must start the records and the history empty, to check).

**Steps.**
0. TIO-6.0: `req_ok` with `ts[y]`; `Host` unaffected otherwise. Controls `tio5-req` re-aimed.
1. `hist` and `run_inv` in `SchedGhost::wf`; each event keeps it (the arrival, the updates, the hand-over). The
   expensive part: `ghost_ctx_effect` needs `segs_claim` from its callers (`effect_c` and the in-memory variant), the
   decide and environment events their own clause.
2. The crossing before the hand-over.
3. `theorem_chost_run`, then `theorem_chosts_tikv` (n concurrent stores and the environment).
4. Controls (an update serving no handed-in request; a crossing after the hand-over; `hist` not extended at an
   event; the instants' order dropped), lint row, gate.

**Risks.** (a) `SchedGhost::wf` is in every opening of the invariant: a new quantified clause can cost rlimit across
`sched_ghost.rs` (keep `run_inv` closed behind a spec fn, opened only in the three events). (b) The module is large;
functions naming scheduler datatypes must stay in their file (the `vir/context.rs:233` panic). (c) If an
environment event changes `st.log`, its segments need a reading in the run (an update that serves no request);
to read from the code before step 1.

**TIO-6.1a as built: the run as ghost state, its shape and the send half.** `sched_store.rs`: `Bound { log, ins,
outs }`, `run_inv(log, ins, outs, hist)` (opaque): the run starts with nothing handed in or out, ends at the current
lengths, only grows (`hist_step`), and at every boundary the history then was closed and every reply handed out by
then had its record in it (`bound_ok`: `io_out` over the prefixes). `SchedGhost` holds `hist` and `wf` states
`run_inv`. One lemma extends the run (`lemma_run_push`), called by the four events that change the history or a
record: `ghost_store_arrive`, `ghost_ctx_effect`, `ghost_store_decide` (the status segment, a read's, an async
decision), `ghost_store_hand_over`. The environment's and other stores' events leave all three alone (checked in
the code: `st1.log == old.log`), and `CHost::new` starts the records empty (`lemma_run_start`). No `served` field
yet: the receive half is TIO-6.1b. Verified at the default rlimit: `sched_store` + `sched_ghost` 52, `scheduler`
133, 0 errors, no trigger notes; the opaque clause cost no other opening of the invariant anything.


**TIO-6.1b as built: the receive half.** `Bound` gained `served` (the index in the receive record of the request a
history update served) and `sl` (whether that request was a first-slice effect at the environment of the step);
`run_inv` gained `recv_ok` at every step: the served request had been handed in before the step, and, a first-slice
effect, the step's new segments claim only the facts it carries (`segs_claim` over the prefixes).
- `ghost_ctx_effect` names the request itself: the command is live (`Taken`), so it is in the receive record
  (`store_ok`). It now requires `slice_eff ==> segs_claim` of its caller; `effect_c` and `effect_mem_c` pass it up to
  `CHost::effect`, where `effect_ok` gives it (TIO-5c-1); a refused proposal adds no segment.
- The commit's status segment is recorded in a later atomic step, when the command is no longer live (`Done`). A
  difference from the design: the thread takes a *ticket* while the command is live (`ghost_store_served`, a new
  authority `srv` in the invariant, `srv_ok`: every ticket names a request of the receive record) and shows it at the
  status update (`ghost_store_decide_for`).
- Updates that name no request (`ghost_store_decide`: a read's segment, an async decision) have `served: None`.
- The scope premise for the run theorem will read on the ghost run: every update serves a first-slice request
  (no reads, no async decisions); the environment changes during a concurrent run, so it cannot be stated on the
  receive record against one environment as `slice_reqs` is for `Host`.
Verified at the default rlimit: `sched_store` + `sched_ghost` 54, `scheduler` 133, 0 errors, no trigger notes.

**TIO-6.2 as built: the crossing before the hand-over.** `execute_recorded_c` crosses the send record, then hands
the result over (ghost statements moved; `read_get` already crossed before its return). The verifier cannot tell the
two orders apart (both verify): the order is what makes `req_ok`'s `ts[y] < ts[x]` a premise a real client meets
(the reply leaves after its crossing's instant), so it is stated here and at the wrapper, not controlled.

**TIO-6.3 as built: the run theorem for the concurrent hosts.** `sched_store.rs`, over plain values (no scheduler
datatype): `CStore { st, ins, outs, hist, ts }`, the run `chost_trun` (a call is an atomic step, `te == ts`;
boundary `c` is the history and the records as long as `hist[c]` says).
- `cstore_ok(cfg, i, x)`: what the invariant gives (`st_run_ok`, `run_inv`; `sched_ghost::lemma_inv_run`: any state
  of the atomic invariant has both), and the run's premises: an empty history at the start (`hist[0].log == 0`), the
  first slice on the run (`slice_updates`: every step that updated the history served a first-slice request), and
  the steps' instants in the run's order (`timing_ok`: atomicity, the trusted physical fact in place of P1).
- `theorem_chost_run`: `run_shape`, `rx_seg`, `tx_ok` and the certificate. `lemma_chost_seg_step` (the step that
  recorded a segment's first record updated the history, and the segment is one it added), `lemma_chost_handed` (a
  request in the record before a step was handed in at an earlier one), `run_model::lemma_status_primary` (the
  primary's home, from the certified `ObserveStatus` segment).
- `theorem_chosts_tikv`: `n` concurrent stores and the environment's run give a causal schedule by the instants,
  every segment once, through `theorem_exec_tikv` unchanged.
- Verified at the default rlimit: `sched_store` 24, `sched_store` + `sched_ghost` 60, `run_model` 20, 0 errors, no
  trigger notes; `lemma_chost_seg_step`, `lemma_chost_seg_served`, `theorem_chost_run` pass at rlimit 5 (the first
  cut of the segment lemma did not, and was split).
- Controls `tio6-*` (6/6 rejected): an update serving a request handed in after it (`tio6-early`); a hand-over that
  does not extend the run (`tio6-hist`); an effect with no account of its segments' claims (`tio6-claim`); a run from
  a store with a history (`tio6-fresh`); the instants in no order (`tio6-instants`); a ticket for a command no
  longer live (`tio6-ticket`).

Left out, as designed: reads and async decisions (updates that name no request; `slice_updates` excludes them), and
"crossed exactly this reply" for `CHost` (the lint's, not the verifier's).

**Gate (TIO-6.0–6.3).** Green on `eaf51f5d` (origin/main `333794de` merged in), six jobs: 10,502 verified, 0 errors, 0
trigger notes; step contracts no new gap; harness 671 lines identical; controls `tio6-*` 6/6 and `tio5-req` rejected.
Logs: `~/gate-logs/tikv-crun-eaf51f5d`.

### 4.45 [SM] StateMatch in the one format (2026-11-22, the user: "那你做tikv吧")

The ninth case in the format of `theory/contract-framework.md` §8.4. Form only: no exec change, no strength change, the
top theorems as they were.

**Before.** `state_match(cfg, i, log, v) = view_ok(v) && couple(cfg, i, v, replay(log))`, in `surface/store.rs`. The
Couple (`couple.rs`, §2) is a relation of about twenty clauses between the store's applied MVCC state `v` (the lock
column, the in-memory pessimistic locks included, and the write column) and the store's projection `Proj` (23 fields).
It is used 186 times in 16 files, and `store_inv` 50 times in 16 files, both hosts included (`Host`, and `CHost`
through `sched_store::store_ok`). Rule 5 already held: every predicate takes the spec state `s: Proj` as an argument,
and the port has no mirror fields.

**What a reviewer reads now** (`surface/state_match.rs`):
- `sview(cfg, i, v, s)`: the view, each of `Proj`'s fields marked. Four are `[mixed]` by key: `locks`, `installed`,
  `mins` and `pess` are the code's on the keys the store hosts (`mine`: the lock record's transaction; the installing
  record's commit timestamp; an async or raised lock's minimum; a pessimistic lock's `for_update_ts`) and the replay's
  on the other keys. The other 19 are `[replay]`. No field is plain `[code]`: the equation over a whole map would need
  the replay to have no entry for a key another store hosts, a fact about the history the Couple does not state.
- `state_match(cfg, i, v, s) = sview(cfg, i, v, s) == s`.
- `replay_fields_inv`: 23 ties in `Proj`'s order. Seven connect a field to the code: `tie_rollback` (subset, and the
  cover of the rollback records by rollbacks and fences), `tie_lock_min` (a lock record's minimum; a pessimistic one's
  is the transaction's initial floor), `tie_fence`, `tie_cp` (a pessimistic lock's conflict point), `tie_aborted`,
  `tie_gave_up` (`giveup_plain`, `giveup_gone`), `tie_pushed` (`push_held`). Sixteen are `true` with a reason: the
  other keys' part of the four mixed fields, `reads` (IOMatch's), `commits` and `decided` (connected through
  `replay_shape`), the two authorities (`store_facts`'s), and the environment's seven fields (a store keeps them at
  their initial values).
- `code_inv(cfg, i, v)`: `view_ok`, one installing record per transaction and hosted key (what makes `installed` a
  function of the view; the Couple implies it), a pessimistic lock record's three facts (its transaction known, its
  floor at a secondary, no rollback of its transaction on the key), and the client contract on the records' kinds and
  on the lock on a primary.
- `replay_shape(cfg, i, s)` (rule 4, the replay alone): committed iff the primary's write is installed or the
  transaction decided, at the record's timestamp; `giveup_lock`.
- `coupled = state_match && replay_fields_inv && code_inv && replay_shape`, opaque, is what `store_inv` states
  (`log_refines && coupled(cfg, i, v, replay(log)) && store_facts`).

Clauses on a hosted key read the code-sourced fields from the code (`lock_at(v, kof(k))`, not `s.locks[k]`), so each
clause is placed by what it then mentions: the code alone goes to `code_inv`, the code and a replay field to that
field's tie, the replay alone to `replay_shape`. Clauses about a transaction's primary keep reading `s`, since the
Couple does not say the primary is a hosted key.

**The Couple kept (quinn's way (a)).** `lemma_couple_format`: `coupled(cfg, i, v, s) <==> view_ok(v) && couple(cfg,
i, v, s)`, a broadcast lemma triggered on `coupled`. The proofs are unchanged: the modules that use `store_inv` or
the certificates state `broadcast use lemma_couple_format`, at module level (Verus allows one module-level
`broadcast use` per module, so it joins the existing line). Three modules state it inside the functions that need it
instead: `couple.rs` in its three certificates, since the lemma reads `couple.rs`; `segments.rs` (six functions) and
`onepc_pess.rs` (three), because at module level the axiom's presence alone made two unrelated proofs fail
(`lemma_pinv_others_step`, a map frame, and the spelled-out fold of `lemma_async_step_async`; both pass as before
without it). The lemma is proved through what the mixed maps hold key by key
(`lemma_lock_maps`, `lemma_installed_map`); a map is built over a finite domain (vstd's `Map` is finite), the ids of
the lock column's keys and of the write column's records.

**The audit surface.** The TiKV index's roots include eight certificate lemmas whose statements named the Couple
(`lemma_commit_cert`, `lemma_prewrite_cert`, `lemma_read_cert`, `lemma_abort_cert`, `lemma_collapse_cert`,
`lemma_commit_segments`, `lemma_prewrite_segments`, `lemma_commit_marked_from_view`). Keeping them would keep the Couple
on the surface beside the format, and the lemma's statement with them. Their statements now take and give `coupled`
(`view_ok(v), couple(..)` in a requires became `coupled(..)`; `couple(..), view_ok(..)` in an ensures became
`coupled(..)`); their bodies are unchanged. So the Couple and `lemma_couple_format` are internal, and no reviewer
reads them.

**Verified.** `state_match` 7/0; the 92 TiKV modules of origin/main `d1ebbbc5` 1,521/0, as at the base (10m00 against
8m45), at the default rlimit. `scripts/statematch_lint.py` has a `tikv` row (23 fields: 4 mixed, 19 replay).
Negative controls, each rejected with one error, in `lemma_couple_of_format` (the format gives the Couple), as quinn's
way (a) predicts: the view's `locks` read whole from the replay (`view-locks`); `tie_fence` emptied (`tie-fence`);
`code_inv` without one installing record per transaction and key (`code-unique`); `replay_shape` without
`giveup_lock` (`shape-giveup`).

**The audit index**, regenerated: `couple` and the old `state_match` leave it; `sview` (views), `coupled`, `code_inv`,
`replay_shape`, `replay_fields_inv`, the 23 ties and the mixed maps' helpers (coupling) join it. The coupling category
grows from 35 items in 251 lines to 70 in 323: the format spells out what the Couple held in one conjunction, and 16
of the ties are `true` with their reason.

**Gate.** Green on `b158f937` (origin/main `30643201` merged in), six jobs: 10,567 verified, 0 errors, 0 trigger
notes; the audit surfaces match their indexes (TiKV 1,000 items, 17 roots); step contracts no new gap; harness 671
lines identical; tests 2,733/0; Mako 413/0; drift clean. Logs: `~/gate-logs/tikv-statematch-b158f937`.

**The field table** (generated: `python3 scripts/statematch_lint.py tikv --table`):

| `Proj` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `locks` | mixed: hosted keys code (the lock record's transaction), other keys replay | `locks_of(cfg, i, v, s.locks)` | `tie_locks`: `true` | when: -; relation: true. reason: the code part is the hosted keys' (the view); the other keys are another store's, and nothing here stands for them. |
| `installed` | mixed: hosted keys code (the installing record's commit timestamp), other keys replay | `installed_of(cfg, i, v, s.installed)` | `tie_installed`: `true` | when: -; relation: true. reason: as `tie_locks`, for the installed records of the other keys. |
| `rollback` | replay | `s.rollback` | `tie_rollback`: `&&& forall\|t: int, k: int\| mine(cfg, i, k) ==> (#[trigger] s.rollback.contains((t, k)) ==> rolls_back(v, kof(k), t)) &&& forall\|t: int, k: int\| mine(cfg, i, k) && #[trigger] rolls_back(v, kof(k), t) ==> s.rollback.contains((t, k)) \|\| s.fence.contains((t, k))` | when: a hosted key. relation: subset (every rollback is a rollback record, `rolls_back`) and cover (every rollback record is a rollback or a fence: the one clause about two fields, under this one; `tie_fence` names it). |
| `reads` | replay | `s.reads` | `tie_reads`: `true` | when: -; relation: true. reason: a read changes no state of the store; its reply is matched to its record by IOMatch (`read_out`, `reply_matched`). |
| `lock_min` | replay | `s.lock_min` | `tie_lock_min`: `forall\|k: int\| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some ==> s.lock_min.dom().contains(k) && (!is_pess_lock(lock_at(v, kof(k)).unwrap()) ==> s.lock_min[k] == lock_floor(lock_at(v, kof(k)).unwrap())) && (is_pess_lock(lock_at(v, kof(k)).unwrap()) ==> s.lock_min[k] == cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].initial_floor)` | when: a hosted key with a lock record. relation: eq — present; a prewrite record's minimum (`lock_floor`); a pessimistic record's minimum is not coupled: the transaction's initial floor (pessimistic.md §4). |
| `mins` | mixed: hosted keys code (an async or raised lock record's minimum), other keys replay | `mins_of(cfg, i, v, s.mins)` | `tie_mins`: `true` | when: -; relation: true. reason: as `tie_locks`, for the minima of the other keys. |
| `fence` | replay | `s.fence` | `tie_fence`: `forall\|t: int, k: int\| mine(cfg, i, k) ==> (#[trigger] s.fence.contains((t, k)) ==> rolls_back(v, kof(k), t) && !plain_rollback(v, kof(k), t))` | when: a hosted key. relation: subset (a fence is a protected rollback record: `check_secondary_locks`'s, never collapsed); the cover of the rollback records is `tie_rollback`'s. |
| `pess` | mixed: hosted keys code (a pessimistic lock record's for_update_ts), other keys replay | `pess_of(cfg, i, v, s.pess)` | `tie_pess`: `true` | when: -; relation: true. reason: as `tie_locks`, for the pessimistic marks of the other keys. |
| `cp` | replay | `s.cp` | `tie_cp`: `forall\|k: int\| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some && is_pess_lock(lock_at(v, kof(k)).unwrap()) ==> s.cp.dom().contains((lock_txn(lock_at(v, kof(k)).unwrap()), k)) && s.cp[(lock_txn(lock_at(v, kof(k)).unwrap()), k)] == lock_at(v, kof(k)).unwrap().for_update_ts.0` | when: a hosted key with a pessimistic lock record. relation: eq (the lock's transaction's conflict point on the key is the record's `for_update_ts`); the other entries stay after their lock goes, and no clause reads them. |
| `commits` | replay | `s.commits` | `tie_commits`: `true` | when: -; relation: true. reason: no clause reads the view; a commit is its primary's installed record or the decision (`replay_shape`), and the installed record is the view's. |
| `decided` | replay | `s.decided` | `tie_decided`: `true` | when: -; relation: true. reason: the async decision is told to the primary and is not in its storage until the commit lands there; `replay_shape` connects it to `commits`. |
| `aborted` | replay | `s.aborted` | `tie_aborted`: `&&& forall\|t: int\| tx_known(cfg, t) && primary_home(cfg, t) == i && rolls_back(v, kof(cfg.c[t].primary), t) ==> #[trigger] s.aborted.contains(t) &&& forall\|t: int\| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s.aborted.contains(t) ==> rolls_back(v, kof(cfg.c[t].primary), t) \|\| exists\|c: int\| #[trigger] crate::ports::tikv::surface::views::has_version(v, kof(cfg.c[t].primary), c) && c > t` | when: a known transaction whose primary this store homes. relation: a rollback record of the transaction on its primary says it aborted; an aborted transaction has that record or a later version on its primary (the record collapsed, `Collapse`). An aborted transaction without the record is a given-up one (`tie_gave_up`). |
| `gave_up` | replay | `s.gave_up` | `tie_gave_up`: `&&& giveup_plain(cfg, i, v, s) &&& giveup_gone(cfg, i, v, s)` | when: a known transaction whose primary this store homes. relation: superset — an unprotected rollback record on the primary (`giveup_plain`), and an aborted transaction whose record there is gone (`giveup_gone`, the clause about `aborted` too), were given up by the client. Its clause on the replay alone (`giveup_lock`) is `replay_shape`'s. |
| `pushed` | replay | `s.pushed` | `tie_pushed`: `push_held(cfg, i, v, s)` | when: a known transaction whose primary this store homes. relation: bound — a pushed transaction holds its primary with a prewrite lock, or committed, or has a protected rollback record there (`push_held`). |
| `commit_auth` | replay | `s.commit_auth` | `tie_commit_auth`: `true` | when: -; relation: true. reason: the commit authority the store gives out; `store_facts` ties it to `commits`. |
| `abort_auth` | replay | `s.abort_auth` | `tie_abort_auth`: `true` | when: -; relation: true. reason: the abort authority the store gives out; `store_facts` ties it to `aborted`. |
| `clock` | replay | `s.clock` | `tie_clock`: `true` | when: -; relation: true. reason: the environment node's field (the TSO's clock); a store's projection keeps its initial value (`compose.rs`'s `dinv`). |
| `snapshots` | replay | `s.snapshots` | `tie_snapshots`: `true` | when: -; relation: true. reason: the environment node's field, as `tie_clock`. |
| `tickets` | replay | `s.tickets` | `tie_tickets`: `true` | when: -; relation: true. reason: the environment node's field, as `tie_clock`. |
| `cancelled` | replay | `s.cancelled` | `tie_cancelled`: `true` | when: -; relation: true. reason: the environment node's field, as `tie_clock`. |
| `bypass` | replay | `s.bypass` | `tie_bypass`: `true` | when: -; relation: true. reason: the environment node's field, as `tie_clock`. |
| `initial_floor` | replay | `s.initial_floor` | `tie_initial_floor`: `true` | when: -; relation: true. reason: the environment node's field, as `tie_clock`. |
| `safe_point` | replay | `s.safe_point` | `tie_safe_point`: `true` | when: -; relation: true. reason: the environment node's field, as `tie_clock`. |

### 4.46 IOMatch at the step, against the history, in the library's words (§8.6 of the contract framework, 2026-11-24)

The sequential `Host`'s four steps stated half 1 since TIO-3 (`replied`, `recvd_gains`, `recvd_same`). Half 2: the
send half was only in the invariant (`io_out`); the receive half was `host_call`'s clause in the case's own words.
Both are now in `host_call`, which every step names, in the library's forms. The concurrent `CHost` is outside the
step table (its steps are critical sections); its run invariant states the same per boundary (§4.44).

**As built.**
- *Send, among.* `store::out_rec(log)`: a reply the spec observes is matched in `log` (`reply_matched`); one it does
  not observe has no record to have; the reading fits what crossed (`out_fits`). `host_call` states
  `sent_among(outs0, outs1, out_rec(the history after the step))`. It follows from `io_out` after the step
  (`lemma_sent_among_io_out`). *Among*, not *equal*: the history's records are not all replies, and a reply the spec
  does not observe adds none.
- *Receive, within: a new form in the library.* A request is handed in at `arrive`, which writes nothing into the
  history; its segments are written by a later `effect`. So at `effect` the history gains segments and the receive
  record gains nothing, and `recvd_among` (every receipt the log gained reads a message *the record gained in this
  step*) is false there; at `arrive` it is true and says nothing. The library gained the mirror of `sent_among`
  (the user's decision, 2026-11-24): `recvd_within(r0, r1, lo, l1, reads)`, every receipt the log gained reads a
  message of the record after the step, handed in by this step or an earlier one; `recvd_among` implies it
  (`lemma_recvd_within_of_among`). The check knows the name (`in record`).
  `run_model::seg_reads(cfg, env)`: a segment's `Close` is a receipt, and it reads a request that is TSO-ticketed
  and, a first-slice effect, carries every fact the segment's label claims. `host_call` states
  `recvd_within(ins0, ins1, |history0|, history1, seg_reads(cfg, env))`, from its own older clause
  (`lemma_segs_read`: a new `Close` ends a segment past the old history's, whose label the clause speaks of).
- *What the case keeps beside it.* The older clause stays: the segments of one step all serve *one* request, and
  it was in the record *before* the step (`h0.ins`). `recvd_within` says neither (each receipt may read a different
  message, of the record after the step).
- *The check.* TiKV is `log_io`: `run_next`, `effect`, `deadline` read `in log` (send); `arrive` reads `in record`
  (receive). The table shows the receive mark at the step that takes a request; the statement with content is at
  `effect`, which records the segments (its receive column is `recvd_same`: it is handed nothing).
- No exec function's contract or body changed: the three lemmas that prove `host_call` (`lemma_call_quiet`,
  `lemma_call_arrive`, `lemma_call_effect`) prove the two new clauses.

**Controls** (`scripts/tikv/negative_controls_step.py`, each rejected): `host_call` without the send half
(`tk8-def`: the step check reports the three reply steps); `deadline` without `host_call` (`tk8-step`); a reply
matched in the history *before* the step (`tk8-before`: a commit's status is recorded by the step itself);
`recvd_among` in place of `recvd_within` (`tk8-gain`: the request arrived at an earlier step).

Verified at the default rlimit: `ghost_log_io` + `run_model` 41, `store` 10, `scheduler` 133, 0 errors, no trigger notes.

**Gate.** Green on `58f1f7e9` (from origin/main `a30f4af6`), six jobs: 10,610 verified, 0 errors, 0 trigger notes; step
contracts no new gap; harness 671 lines identical. Logs: `~/gate-logs/tikv-iostep-58f1f7e9`.

### 4.46 [TCH] The storage channel of the sequential host, recorded (2026-11-29, the user; raft-rs A26's kinds, `theory/contract-framework.md` §8.8)

The requests and the replies of a store are recorded I/O (§4.42). The other large crossing is the write batch handed to
the engine. It was tied to the history only inside the trusted `Engine` trait's precondition (`write_held` requires
`store_inv` of the new history and of `view_after(view, batch)`); nothing recorded what crossed. This step records it
for the sequential host. No executable line changed.

- **The record.** `Host::writes` is an I/O record (`IoRec<Seq<Modify>>`): every batch handed to the engine, as it
  crossed, in order. Made empty by `Host::new`, extended in `Host::effect` only, at the call that hands the batch over
  (`effect_hook`, which calls `Engine::write_held`). The lints list the field and the wrapper.
- **The statement.** `store::wrote(w0, w1, v0, v1)`: over one call the write record gained nothing and the engine's
  applied view stands, or it gained one batch `b` and the view is `view_after(v0, b)`. It is a clause of `host_call`,
  which each of the host's four steps states. So the engine's view moves by the recorded batches and by nothing else;
  with `store_inv` at both ends (the view coupled to the replay of the history, §4.45) the batch that crossed is the
  one the history's new segments account for.
- **Proof.** The three lemmas that conclude `host_call` take the new fact as a premise (`lemma_call_quiet`,
  `lemma_call_arrive`: nothing written; `lemma_call_effect`: `wrote`); the four steps meet them with no further proof.

**Not done.**
- The concurrent host (`CHost`): done in §4.47.
- The drivers that call `Engine::write` directly (`surface/drivers.rs`) keep no record: they are the earlier,
  host-less runs. Excluded on purpose (2026-11-29): a record belongs to a host, and they have none; the same holds for
  their calls of `Engine::applied` and `Engine::lose_mem_locks`.
- The side holders of state (the transaction status cache, the concurrency manager): §4.49. No restart (§8.8).
- The engine's reports and the fields' visibility: done in §4.48.

**Verified.** `storage::txn::scheduler`: 133 verified, 0 errors. Controls, each rejected at `lemma_call_effect`'s
premise in `Host::effect`: the batch written and not crossed; another batch crossed (the empty one); the batch crossed
twice.

### 4.47 [TCH-2] The storage channel of the concurrent host, recorded (2026-11-29, the user)

§4.46 for `CHost`. Its two write paths (`effect_c`: `Engine::write_held`; `effect_mem_c`: `Engine::try_write_in_memory`,
the peer's in-memory table) run under the command's latches and the engine's lock, and both end in one ghost step,
`ghost_ctx_effect`, which opens the atomic invariant. No executable line changed.

- **The record.** `SchedGhost::writes` (`IoRec<Seq<Modify>>`), in the atomic invariant beside `ins` and `outs`: every
  batch an executing thread handed to the engine, in order. Made empty in `cnew_parts`; extended in `ghost_ctx_effect`
  only, which now takes the batch (`wb`): `Some(b)` requires the engine's new view to be `view_after` of the old one and
  `b`; `None` (a refused proposal, `refused_c`) requires the view unchanged. The lint lists the field, the crossing and
  its three callers.
- **The statement.** A thread of the concurrent host cannot speak of "before and after its call": other threads
  write in between. So the statement is a clause of the invariant, over the whole record:
  `store.view == views_after(k.wbase, writes)` — the engine's applied view is the view the host was made with
  (`SchedK::wbase`, in the invariant's constant, so it cannot move) with the recorded batches applied in order.
  `lemma_inv_writes` reads it off a state of the invariant.
- **Nothing else moves the view.** The four other ghost steps that update the store's value (`ghost_store_env`,
  `ghost_store_other`, `ghost_store_decide`, `ghost_store_decide_for`) each gained the premise that the view stands;
  their callers meet it from the `Engine` trait's postconditions with no further proof.

**Not done.** The record says which batches reached the engine and in what order; it does not say which command wrote
which batch (the history's segments do, through `store_inv`). A crossing of an empty batch at a step that wrote nothing
would not be caught by the invariant (the view is the same); what excludes it is that the crossing is called at the
three listed places only. The rest of §4.46's list stands.

**Verified.** `storage::txn::scheduler`, `storage::txn::sched_ghost`, `surface::store`: 184 verified, 0 errors.
Controls, each rejected: `effect_c` passing no batch after `write_held` (the crossing's premise); in
`ghost_ctx_effect`, the crossing left out, another batch crossed (the empty one), the batch crossed twice (the
invariant, `g.wf(k)`).
**Gate.** `c2e6bcbf` (§4.46 and §4.47 together): six jobs pass, 10,630 verified, 0 errors, 0 notes.

### 4.48 [TCH-3, TCH-4] The engine's reports, and the hosts' fields private to their module (2026-11-29, the user)

**[TCH-3] The reports.** Of the reports §4.46 listed, the two hosts call one: `Engine::proposal_refused`, in the
concurrent host's write step (the engine refuses the proposal: an error and whether the proposal was made first;
nothing written). `Engine::applied` and `Engine::lose_mem_locks` are called by the host-less drivers alone
(`surface/drivers.rs`), and `precheck_write_with_ctx` by nobody; they stay trait events with no record. The
sequential host has no refusal path.

- **The record.** `SchedGhost::refusals` (`IoRec<Refusal>`: the command, the error, whether proposed first), in the
  atomic invariant: every refusal the engine reported to an executing thread, in order. Extended in
  `ghost_ctx_effect` only, which now takes what the step did at the engine (`Eff`): `Wrote(batch)` (§4.47) or
  `Refused(err, proposed)`. `refused_c` passes the engine's answer (two ghost arguments; no executable line changed).
- **The statement.** At a refused step the store's value is unchanged (the whole value, not the view alone) and the
  error is a determined one — premises of the crossing; and a clause of the invariant: every recorded refusal is
  determined. So an undetermined outcome never leaves through this path.
- **Not caught by the invariant:** a refused step that leaves the crossing out (the record is the engine's answers,
  with nothing counting them). What excludes it is the lint's list of callers.

**[TCH-4] Visibility.** The sequential host's records (`outs`, `ins`, `writes`, `cached`, the log handle `glog`) and
its scheduler and snapshots are private to `storage::txn::scheduler` (no `pub`, tighter than `pub(crate)`): that module
alone can read or write them. The regression harness (`scripts/bench/tikv/harness.rs`, a module of the same crate) is
the host's client: it reads the engine and the commands in flight (`e`, `inflight`: `pub(crate)`) and calls the five
steps (`new`, `arrive`, `run_next`, `effect`, `deadline`: `pub(crate)`), whose contracts now read the fields through
closed accessors (`e_s()`, `sched_s()`, `inflight_s()`, `snaps_s()`, `outs_s()`, `ins_s()`, `writes_s()`,
`cached_s()`) and closed predicates (`host_inv`, `host_call`, `live`). The module's other functions over `Host` (the
lemmas, the run theorems) lost their `pub(crate)`: nothing outside used them. `CHost` and `ECell` keep crate
visibility: they hold no record (the concurrent host's records are `SchedGhost`'s), and the harness and the lock
predicate read their fields. `SchedGhost`'s fields stay `pub`: its predicates (`wf`, `view`, `FinePred::inv`) are open
and read by `scheduler.rs`; its records are reached through the ghost steps of `sched_ghost.rs`, which the lint lists.
(First cut `d35e68e9` made `CHost` and `ECell` private too and broke the harness's build; the gate caught it.)

**Verified.** `storage::txn::scheduler`, `storage::txn::sched_ghost`, `surface::store`: 184 verified, 0 errors.
Controls, six, each rejected: a write passed as a refusal; a refusal with no determinacy premise; a refused step
allowed to change the store's value; and §4.47's three on the write record (left out, another batch, twice).

### 4.49 [TCH-5] The side holders of state: the status cache's writes recorded; the concurrency manager (2026-11-29, the user)

**The transaction status cache** (`TxnStatusCache`: upstream's LRU, carried verbatim, not verified). Two crossings:

- *Written* at a write's finish (`on_write_finished`, both schedulers): `insert_committed` for each entry of
  `WriteResult.known_txn_status`, when the write succeeded. The call is under an `assume_specification` with no
  contract (the cache is opaque).
- *Read* by the pessimistic prewrite (`status_cache_committed`, `external_body`, no postcondition): a hit sets
  `ctx.is_retry_request`, which forbids skipping the constraint check. The proof holds for either value of the flag (it
  is the client's to set), so no property of the answer is used.

This step records the writes. No executable line changed.

- **The record.** Sequential host: `Host::cached` (`IoRec<(TimeStamp, TimeStamp)>`), passed to `on_write_finished`
  and crossed there at each insert. Concurrent host: `SchedGhost::cached`, crossed by the ghost step
  `ghost_cache_cross`, called at each insert of the concurrent `on_write_finished`. The lints list both.
- **The statement, sequential host.** `on_write_finished` ensures the record gained `cache_gain(result is Ok,
  known_txn_status@)`: exactly the statuses the write reports, in order, when it succeeded; nothing otherwise. What
  the statuses are is the command's certificate (`csl_known`, `check_known`, `lite_known`, `known_ok`, the commit's
  and the one-phase commits' own pairs: `effect_ok`). And in `host_call`: `cache_learns` — the record only grows, and
  grows only at a call in which a batch crossed to the engine.
- **The statement, concurrent host.** The record alone: the finish runs with no lock held and the invariant says
  nothing of its content yet.

**Not done (the next step, larger).** The record's meaning against the history: every status handed to the cache is a
commit the store's history holds (`replay(log).commits`), an invariant stable under the history's growth
(`theorem_no_reversal`), and with a contract on the cache (it answers only what it was handed) the read becomes a
projection of the replay. It needs one lemma per kind of command that reports a status (seven kinds), from the
certificates above; `ResolveLockLite`'s status is the client's claim when it finds no lock, so that kind rests on
the client contract (`client-model.md` C-2). In the concurrent host the fact must travel from the effect (under the
engine's lock) to the finish (no lock): a persistent token of the commit, or the crossing moved under the lock.

**The concurrency manager** (`shims/concurrency_manager.rs`: the port's own shim, a working lock table and `max_ts`).
Not recorded, and on purpose: it is a component with a stated contract, not a channel. Its interface functions
(`cm_lock_key`, `cm_lock_slot`, `slot_max_ts`, `slot_set`, `cm_unlock_slot`, `cm_peek_key`) carry postconditions over
the guards' ghost fields (what the slot holds, the `max_ts` read); a read takes a `Fence` token at its key and hands
it to the store (`Engine::read_snapshot`), and `Engine::fenced` gives back, against the history, that no read above a
published memory lock's minimum exists (`guards_fenced`, used by the async-commit prewrite). The tie to the history is
that contract (`host-contract.md` §1; `trusted.txt`); `max_ts` is bumped and never read for a decision outside it.

**Verified.** `storage::txn::scheduler`, `storage::txn::sched_ghost`, `surface::store`: 185 verified, 0 errors.
Controls, four, each rejected: in the sequential `on_write_finished`, the crossing left out, another status crossed
(the pair swapped), the status crossed twice; a status crossed at the arrival (`lemma_call_arrive`'s premise).


**Gate.** `3820c0f2` (§4.48 and §4.49 together): six jobs pass, 10,631 verified, 0 errors, 0 notes; the regression
harness identical (671 lines). The gate on `d35e68e9` failed at the harness's build (§4.48, visibility).

### 4.50 [TCH-6] The queries: a snapshot is a projection of the replay (2026-11-29, the user)

The host's queries of the engine are its snapshots: the one a command runs on (`Engine::snapshot`) and a reader's
(`Engine::read_snapshot`). The trait says each is the engine's applied view; the store's invariant couples that view
to the replay of the history (`coupled`, §4.45). The two were never put together at the place the snapshot is handed
out. Now they are. No executable line changed, and no proof was needed beyond the statements.

- `store::snap_of(cfg, i, log, sv)`: the snapshot's view `sv` is coupled to `replay(log)` — the replayed fields the
  view determines are the view's reading, with the ties.
- **Sequential host.** `Host::run_next`: when the step took a snapshot for the command, `snap_of` of it at the
  store's history.
- **Concurrent host.** `CHost::read_snap`: a reader's snapshot is `snap_of` at the history with the read's segment
  in it (the history after the call).

**Not done.** `CHost::run_next` (a worker taking a command's snapshot): it returns with the engine's lock released
and names no history, so it has no place to say `snap_of`; what it gives the effect is `exec_ok` at the snapshot's
view, and the effect re-bases onto the then-current history under the latches (`keys_carried`). `read_get` (the
getter on the reader's snapshot, off the lock) is stated against the snapshot's view already (`read_out`).

**Verified.** `storage::txn::scheduler`, `storage::txn::sched_ghost`, `surface::store`: 185 verified, 0 errors.
Controls, three wrong claims, none accepted: the reader's snapshot as a projection of the empty history, and of
another store's (both: postcondition not satisfied); the command's snapshot as a projection of the empty history (not
proved: the resource limit ran out).

**Gate.** `0b01aa84`: six jobs pass, 10,631 verified, 0 errors, 0 notes; the regression harness identical (671 lines).

### 4.51 [CIO] IOMatch at an atomic step of the concurrent host, in the library's words (2026-12-02, the user: "CHost能提升到和Host一样强度吗")

§4.46 put both halves of IOMatch at the step into the sequential host's `host_call`, in the library's forms, and left
the concurrent host with the invariant form (§4.44: `io_out` and `recv_ok` at every boundary of the run). This closes
the difference that was real, and records the two that were not.

**The step of a concurrent host is an atomic step.** `Host`'s step form is the postcondition of a call. `CHost`
cannot state one there: once a call's atomic step is over, other threads move the shared state, so a postcondition
about the history holds of no state the caller can name. The step is two neighbouring boundaries of the run the
atomic invariant holds (`hist[c]`, `hist[c + 1]`): one opening of the invariant that changed the history or a record.

**As built** (`storage/txn/sched_store.rs`).
- `Bound` gained `env`: the environment's log as the store saw it at the step. `recv_ok` gained a clause: a boundary
  marked first-slice (`sl`) names a request that *is* a first-slice effect at that environment (`slice_eff`). Before,
  `sl` was a mark the effect chose; marking it obliged the claim (`segs_claim`), and nothing said what the mark meant.
  `lemma_run_push` asks it; the two events that mark (`ghost_ctx_effect`, `ghost_store_decide_for`) had it already.
- `cstep_sent(x, c)`: `sent_among(outs before, outs after, out_rec(history after the step))`, the sequential host's
  reading. `theorem_chost_step_sent`: at **every** atomic step, from `run_inv` alone, no premise of scope.
- `cstep_recvd(cfg, x, c)`: `recvd_within(ins before, ins after, |history before|, history after, seg_reads(cfg, env
  of the step))`, the sequential host's reading. `cstep_serves`: the older clause beside it, as in `host_call` (the
  segments of one step serve one request, handed in before the step, TSO-ticketed, claiming only its facts).
  `theorem_chost_step`: at every atomic step of a first-slice run (`crun_ok`).
- `lemma_slice_ticketed`: a first-slice effect is TSO-ticketed. The sequential host asks `cmd_ticketed` of every
  live command, as a host contract at `arrive`, and keeps it because its environment's log is fixed across a call.
  The concurrent host's environment grows under it (`ghost_store_env`) and a ticket is not stable, so it admits
  commands on the stable part of their readiness and does not carry `cmd_ticketed`; for the first slice it follows
  from the slice.

**What is the same in both hosts** (a first reading listed these two as the concurrent host's weaknesses; they are not).
- *Scope.* The receive half with content is first-slice in both hosts: `host_call` asks `segs_claim` under
  `slice_eff`, and `theorem_host_run` has the premise `slice_reqs`; `theorem_chost_step` has `slice_updates`. Past the
  first slice is dist-spec.md §7.4 (M3, M5), one piece of work for both.
- *Instants.* Both run theorems take `timing_ok`: a node's instants are in the order of its steps. It cannot be
  discharged by taking the step's index as its instant, because the instants are compared across nodes (`req_ok`,
  `net_req`: a reply left before the request that carries its fact arrived). It is the clock condition of a run with
  stamps (A18's C1), a part of what a stamped run is, in both hosts. What the concurrent host does prove is that the
  order exists: `hist` is extended inside the atomic invariant, one boundary per opening.

**What stays different.** A segment a step records while naming no request (`ghost_store_decide`: an async
decision) has no reading in `seg_reads`; the sequential host has no such step. `theorem_chost_step_sent` covers that
step; `theorem_chost_step` excludes it by `slice_updates` (control `cio-noscope`).

**Controls** (`scripts/tikv/negative_controls.py`, each rejected): `recvd_among` in place of `recvd_within`
(`cio-among`: the request arrived at an earlier atomic step); the receive half with `run_inv` alone (`cio-noscope`);
the effect marking its boundary first-slice whatever its command (`cio-mark`); `lemma_run_push` without the new
clause (`cio-slice`); the message run theorem without the client's send guard (`cio-client`, dist-spec.md §7.7).

**Verified** at the default rlimit: `sched_store` 29, `sched_ghost` 40, `scheduler` 133, 0 errors, no trigger notes.
No executable line changed.

**Gate.** `4c416509`: six jobs pass, 10,774 verified, 0 errors, 0 trigger notes. Logs: `~/gate-logs/tikv-dist-spec-4c416509`.

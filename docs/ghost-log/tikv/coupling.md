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
| §2 the Couple: the MVCC state as a `Snapshot` reads it ↔ the store projection | written here; the Verus views follow with the exec certificates |
| §3 the code-to-action map of the slice's three paths | written here |
| §4 windows, effect and receipt, the latch tokens | planned (roadmap §3.3, §3.5) |
| §5 the frame table | planned (roadmap §3.4) |

## 1. The spec side (`ghost_log.rs`, `compose.rs`)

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
`ObserveStatus`, `ReadKey` (stores). `local_guard` mirrors `model::enabled` clause by clause, each clause
local or evidence:

| Action | Local clauses (the store's own fields) | Evidence clauses |
|---|---|---|
| `Prewrite{t,k}` | `k` unlocked; `(t,k)` not installed; not rolled back (or a secondary, decided against); every installed version of `k` committed before `t` (the records' commit timestamps) | `begun`; `decided_against` |
| `CommitPrimary{t}` | not committed, not aborted; the primary locked by `t`; `ticket >= lock_min[primary]` | `begun`; `ticket` |
| `ResolveCommit{t,k}` | `k` locked by `t` | `commit` |
| `ObserveStatus{t}` | (reads `commits` / `aborted`) | `begun` |
| `ReadKey{r}` | `readable_local` (§1.1: no lock, a later lock, a non-data lock, or `lock_min > r.ts`); `latest_local` (the installed records' timestamps) | `snapshot` |
| `IssueCommit{t,ts}` | `ts > clock`; `t` not cancelled | `pending`, `all_locked`, `lower_ok`, `ticket_ok` |

`local_apply` is the spec's `apply` restricted to the node's projection, with the values the spec reads from
other components taken from the evidence (`CommitPrimary` installs `(t, primary) ↦ ticket` and commits at
`ticket`; `ResolveCommit` installs `(t, k) ↦ commit`). `local_sets` lists the `Set` records of a segment, per
field, never a whole map (`CommitPrimary`: `Lock(p) := ⊥`, `LockMin(p) := ⊥`, `Installed(t,p) := ticket`,
`Commit(t) := ticket`).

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

**Point read** (`PointGetter::get` → `load_and_check_lock`, `load_data`):

| Code | Spec |
|---|---|
| `snapshot.get_cf(CF_LOCK, key)` → a lock; `Lock::check_ts_conflict`: `lock.ts > ts` ∨ non-data lock ∨ `lock.min_commit_ts > ts` → proceed | `readable_local` |
| … else `KeyIsLocked` | `readable` fails: `Stutter` (the client resolves and retries) |
| `load_data`: `seek_write(key, ts)` from `ts` downwards, skipping `Lock`/`Rollback` records, to the first `Put`/`Delete` → the value / `None` | `ReadKey{ Read{ts, kid k, writer} }` with `writer` the record's `start_ts` (0 if none): `latest_local` by the cursor's order |

## 4. Windows, effect and receipt (planned)

Roadmap §3.3 and §3.5, to be instantiated with the latch tokens (T2-fw) once `latch.rs` is in `verus!`.

## 5. The frame table (planned)

Roadmap §3.4: for each action of the slice, its `K`-fields, the facts its guard reads, each fact's stability
argument. Filled with the exec certificates.

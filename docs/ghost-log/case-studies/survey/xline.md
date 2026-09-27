# xline-kv/Xline (CURP) — case-study suitability

Scratch paths used below:
- clone: `scratchpad/repos/Xline` (`git clone --depth 1`, later `git fetch --unshallow`; HEAD `71479a4fabdd12fe67eec0bee95e652976937541`, **2024-12-03**, workspace `master`, 1356 commits total)
- Specula records: `scratchpad/specula-cs/systems/xline/` (`overview.md`, one run: `modules/curp/runs/sysmobench-early-curp/`)

Citation correction up front: CURP is **NSDI'19**, not SOSP'19 — Seo Jin Park & John Ousterhout,
"Exploiting Commutativity For Practical Fast Replication", USENIX NSDI 2019
(https://www.usenix.org/system/files/nsdi19-park.pdf, arXiv 1710.09921). The repo's own
`crates/curp/tla+/README.md` cites the same PDF.

---

## 1. Identity

- Repo: https://github.com/xline-kv/Xline — "A geo-distributed KV store for metadata management".
  etcd-API-compatible KV store whose consensus front-end is a **modified CURP** layered on a
  home-grown Raft back-end ("We extended CURP into a consensus protocol front-end and paired it
  with the Raft Consensus Algorithm" — `crates/curp/tla+/README.md`). Vendor: DatenLord.
- `gh api repos/xline-kv/Xline`: **716 stars**, 79 forks, `archived: false`, 40 open issues,
  `created_at 2022-05-05`, `pushed_at 2026-09-04`.
  **`pushed_at` is a lie**: `gh api 'repos/xline-kv/Xline/commits?sha=master'` shows the newest
  master commit is `2024-12-03` ("chore: bump tonic and rustls version"). Every push since is a
  dependabot branch — `gh api repos/xline-kv/Xline/branches` returns 7 `dependabot/*` branches plus
  `master`, `refactor-curp-client`, `refactor-v0.7.0-new`.
- Commit volume by month (`git log --format='%ad' --date=format:'%Y-%m' | sort | uniq -c`):
  2024-08 = 77, **2024-09 = 15, 2024-10 = 5, 2024-11 = 6, 2024-12 = 1, then nothing**. Zero human
  commits in 2025 and 2026 (21 months).
- Newest open issue is `#971` (2024-08-27); newest closed bug `#1065` (2026-01-20) is
  "Outdated documentation on website". Nobody is working on the protocol.
- **CNCF: accepted 2023-06-30, moved to Archived maturity level 2025-09-19**
  (https://www.cncf.io/projects/xline/). Officially a dead project.
- Latest release **v0.7.0, 2024-08-26** (`gh api .../releases`). 9 releases, all 0.x, no 1.0.
- Sibling org repos (`gh api users/xline-kv/repos`) are all dormant too: `jepsen-xline` (1★, last
  push 2024-03-04), `jepsen-rs` (1★, 2024-10-15), `interval_map` (3★, 2024-08-26), `xline-operator`
  (16★, 2024-02-19), `go-xline` (7★), `java-xline` (2★), `py-xline` (2★).
- Language mix (`cloc --quiet crates`): Rust 256 files / **45,326 code**, Markdown 951, TOML 510,
  Protobuf 53. Pure Rust; two proto submodules (`curp-proto`, `xline-proto`) are not vendored.
  Per crate (`cloc --include-lang=Rust crates/<c>`): **curp 14,330** (55 files), xline 13,114,
  xlineapi 2,857, utils 2,748, engine 2,425, simulation 1,461, curp-external-api 279.

**Maintenance status: effectively abandoned.** No successor project found.

---

## 2. Core protocol module(s)

The CURP state machine lives in `crates/curp/src/server/`. The header of
`crates/curp/src/server/raw_curp/mod.rs` is explicit:

```
//! READ THIS BEFORE YOU START WRITING CODE FOR THIS MODULE
//! To avoid deadlock, let's make some rules:
//! 1. ... one for utils(don't grab lock here), one for tick, one for handlers
//! 2. Lock order should be: 1. self.st  2. self.cst  3. self.log
...
/// The curp state machine
pub struct RawCurp<C: Command, RC: RoleChange> {
    st: RwLock<State>, lst: LeaderState, cst: Mutex<CandidateState<C>>,
    log: RwLock<Log<C>>, ctx: Context<C, RC>, task_manager: Arc<TaskManager>,
}
```

### Layering (this is the good news)

`RawCurp` **is** a sync inner layer under an async shell, exactly as suspected. `curp_node.rs`
(`CurpNode`) is the async shell; `raw_curp/` is the decision layer. Handler inventory in
`raw_curp/mod.rs` (all `pub(super) fn`, none `async`):
`tick_election`, `check_term`, `follower_record`, `leader_record`, `push_logs`,
`handle_shutdown`, `handle_propose_conf_change`, `handle_publish`, `handle_lease_keep_alive`,
`handle_append_entries`, `handle_append_entries_resp`, `handle_vote`, `handle_pre_vote`,
`handle_vote_resp`, `handle_pre_vote_resp`, `verify_install_snapshot`, `handle_snapshot_resp`,
`handle_fetch_read_state`, `handle_move_leader`, `handle_try_become_leader_now`, `sync`,
`apply_conf_change`, `fallback_conf_change`, `deduplicate`. That is ~24 step-shaped entry points.

The CURP-specific (non-Raft) pieces:

| piece | where | LOC |
|---|---|---|
| witness insert on follower | `raw_curp/mod.rs:509 follower_record` | 15 |
| leader spec-pool + ucp insert | `raw_curp/mod.rs:525 leader_record` | 18 |
| fast-path superquorum count | `client/unary/propose_impl.rs:197 send_record` | 30 |
| fast/slow decision | `client/unary/propose_impl.rs:41 propose_mutative` | 32 |
| quorum arithmetic | `curp/src/lib.rs:212-232 super_quorum/quorum/recover_quorum` | 21 |
| **leader-change recovery** | `raw_curp/mod.rs:1800 recover_from_spec_pools` + `:1862 recover_ucp_from_log` | 65 + 22 |
| spec-pool piggyback on vote | `handle_vote` returns `Vec<PoolEntry<C>>`; `handle_vote_resp(.., spec_pool)` stores into `cst.sps`, drains on `VoteResult::Won` | ~60 |
| conflict pools (union types) | `server/conflict/{spec_pool_new,uncommitted_pool}.rs` | 54 + 46 |
| conflict *predicate* (real one) | `crates/xline/src/conflict/{mod,spec_pool,uncommitted_pool}.rs` over `rb-interval-map` | **483** |

### LOC accounting (`cloc --quiet --include-lang=Rust <files>`)

| group | files | code |
|---|---|---|
| **A. sync protocol core** (`raw_curp/{mod,log,state}.rs`, `conflict/{spec_pool_new,uncommitted_pool}.rs`, `log_entry.rs`, `lib.rs`, `tracker.rs`, `members.rs`) | 9 | **3,738** |
| B. async server shell (`curp_node.rs`, `server/mod.rs`, `cmd_board.rs`, `cmd_worker/mod.rs`, `gc.rs`, `lease_manager.rs`) | 6 | 2,221 |
| C. client (`client/**`) | 7 | 1,679 |
| D. rpc + WAL storage + snapshot | 22 | 3,687 |
| curp crate, non-test total | 43 | **11,208** |
| curp crate, test-only files | 10 | 3,053 |
| + xline conflict-pool impls (must be ported: they *are* the commutativity predicate) | 3 | 483 |
| **verified region if the fast path is in scope (A + C + xline conflict)** | 19 | **≈ 5,900** |

**Separability verdict: qualified yes for the server, no for the protocol as a whole.**
`RawCurp` is a genuine `step`-shaped sync layer (see §3), so a Verus port of A is plausible. But
CURP's fast-path safety condition is **not decided on any server** — it is decided by the *client*
counting non-conflicting `record` responses against `super_quorum` in
`client/unary/propose_impl.rs::send_record`, which is async, stream-combinator code
(`stream::select`, `for_each_follower(...).filter_map(...).take(expect).count()`). There is no
server-side object that ever observes "this command reached a superquorum of witnesses". So the
property we most want to prove is stated across an async client and N sync servers, and the
`step(msg) -> outputs` carve-out does not contain it. That is the structural problem.

---

## 3. Code-shape metrics

Per-file, run from `crates/curp/src` (`grep -c 'async fn'`, `grep -c '\.await'`,
`grep -cE 'tokio::|futures::'`, `grep -cw unsafe`, `grep -cE 'Atomic[A-Za-z]*|Ordering::'`,
`grep -cE 'Mutex<|RwLock<|Arc<'`, `grep -c 'dyn '`, `grep -cE '\.unwrap\(\)|\.expect\('`,
`grep -cE 'panic!|unreachable!|todo!|unimplemented!'`, `grep -cE 'HashMap|HashSet|DashMap'`):

| file | code | `async fn` | `.await` | tokio/futures | unsafe | Atomic/Ordering | Arc/Mutex/RwLock | `dyn` | unwrap/expect | panic-ish | hash |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `server/raw_curp/mod.rs` | 1660 | **1** | **1** | 3 | 0 | 15 | 35 | 2 | 0 | 21 | 18 |
| `server/raw_curp/log.rs` | 699 | **0** | **0** | 0 | 0 | 3 | 10 | 0 | 4 | 3 | 6 |
| `server/raw_curp/state.rs` | 307 | **0** | **0** | 1 | 0 | 10 | 0 | 1 | 0 | 0 | 17 |
| `server/conflict/spec_pool_new.rs` | 54 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 0 | 0 | 3 |
| `server/conflict/uncommitted_pool.rs` | 46 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| `log_entry.rs` | 76 | 0 | 0 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 |
| `tracker.rs` | 289 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 |
| `members.rs` | 409 | 1 | 1 | 1 | 0 | 7 | 1 | 0 | 1 | 1 | 10 |
| **A subtotal (sync core)** | **3,738** | **2** | **2** | 5 | **0** | **35** | 50 | 5 | 6 | 25 | 55 |
| `server/curp_node.rs` | 1195 | **20** | **38** | 16 | 0 | 0 | 33 | 3 | 12 | 5 | 3 |
| `server/mod.rs` | 304 | 16 | 8 | 1 | 0 | 0 | 12 | 2 | 0 | 2 | 0 |
| `server/cmd_board.rs` | 160 | 4 | 4 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 9 |
| `server/cmd_worker/mod.rs` | 278 | 4 | 6 | 1 | 0 | 0 | 0 | 0 | 1 | 6 | 0 |
| `server/gc.rs` | 171 | 3 | 11 | 13 | 0 | 0 | 0 | 0 | 2 | 0 | 0 |
| `server/lease_manager.rs` | 113 | 2 | 3 | 6 | 0 | 0 | 1 | 0 | 0 | 1 | 3 |
| **B subtotal (async shell)** | **2,221** | **49** | **70** | 37 | 0 | 0 | 47 | 5 | 15 | 14 | 15 |
| `client/unary/mod.rs` | 302 | 15 | 37 | 1 | 0 | 7 | 4 | 1 | 0 | 1 | 0 |
| `client/unary/propose_impl.rs` | 267 | **9** | **30** | 1 | 0 | 0 | 0 | 2 | 3 | 5 | 0 |
| `client/retry.rs` | 263 | 8 | 21 | 3 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `client/state.rs` | 373 | 13 | 17 | 3 | 0 | 12 | 11 | 6 | 0 | 3 | 9 |
| **C subtotal (client)** | **1,679** | **≈47** | **≈107** | 8 | 0 | 19 | 15 | 9 | 3 | 10 | 9 |

Whole `crates/curp/src` (non-test-filtered where noted):
`async fn` **180**, `.await` **232**, `tokio::` 69, `futures::` 18, **`unsafe` 0**,
`Atomic*` 38 / `Ordering::` 39, `Arc<` 125, `Mutex<` 13, `RwLock<` 9, `dyn` 34,
`.unwrap()` 65 (non-test), `.expect(` 5, `unwrap_or_else(|| unreachable!` 23, `panic!` 5,
`unreachable!` 70, `assert*` 187, `HashMap` 64, `DashMap` 11, `bincode` 25.
`#[cfg(madsim)]` / `#[cfg(not(madsim))]` conditional compilation: 24 sites in `crates/curp/src`.

### Blockers, ranked

1. **The fast-path decision is async and client-side.** 9 `async fn` / 30 `.await` in
   `propose_impl.rs`; the superquorum is counted by a `futures::stream` combinator chain. Not
   portable as sequential handler code without a rewrite. (§2)
2. **35 atomic operations inside the "sync" core**, and they are not all benign flags:
   `raw_curp/state.rs:97 leader_transferee: AtomicU64` with `swap(node_id, Ordering::SeqCst)`,
   `:108 applied: AtomicBool` with `Release`/`Acquire`, `raw_curp/mod.rs:323 election_tick: AtomicU8`
   with `fetch_add(1, Ordering::AcqRel)`, `:341 last_conf_change_idx: AtomicU64` with `Release`
   store. Verus forbids this; you would drop them to plain fields and *assume* the sequential
   semantics — a soundness gap you'd have to state.
3. **Interior mutability with a documented deadlock discipline.** All handlers take `&self` and
   grab `parking_lot::{RwLock, Mutex}` on `st`/`cst`/`log`/`spec_pool`/`uncommitted_pool` in a
   hand-maintained lock order. Porting to `&mut self` is mechanical but changes the atomicity
   granularity: today a handler can observe `st` and `log` at *different* instants (it drops and
   re-takes guards, e.g. `RwLockWriteGuard::downgrade` in `push_logs`), and races between
   `follower_record` and `handle_append_entries` are real interleavings the code permits. A
   `&mut self` port silently makes each handler atomic, which is a **stronger** model than the
   code — so a proof against it would not cover the real system. This is the deepest issue.
4. **Trait objects everywhere in the conflict layer**: `Box<dyn SpeculativePoolOp<...>>`,
   `Box<dyn UncommittedPoolOp<...>>`, `Vec<Arc<dyn InnerConnectApi>>`. The commutativity predicate
   is a `dyn` call into a *different crate* over an external red-black interval map
   (`interval_map = { version = "0.1", package = "rb-interval-map" }`, `crates/utils/Cargo.toml:28`).
   That crate must be either ported or trusted; trusting it makes the headline property vacuous
   (see §9/§10).
5. `bincode` serialization *inside* the logic (`raw_curp/log.rs::push` calls
   `bincode::serialized_size(&entry).unwrap_or_else(|_| unreachable!(...))` to maintain the log-size
   accounting that drives compaction).
6. Wall clock / randomness in the core: `tick_election` uses an `AtomicU8` tick counter plus
   `rand::random()` jitter; `handle_vote_resp` mints a propose id with
   `ProposeId(rand::random(), 0)` (`raw_curp/mod.rs:1051`, next to `// TODO: Generate client id in
   the same way as client`).
7. `HashMap` iteration order dependence: `recover_from_spec_pools` builds `entry_cnt: HashMap<...>`
   and then does `entry_cnt.into_values()` to decide **which commands get appended to the log and in
   what order** (`raw_curp/mod.rs:1826-1845`). The recovered log order is therefore
   `HashMap`-iteration-order-dependent. Whether that is safe is exactly the CURP-commutativity
   argument — a genuine proof obligation, and a genuine smell.

`unsafe`: **0** across the whole `curp` crate. That much is clean.

---

## 4. Spec & proof availability

### A hand-written CURP TLA+ spec exists in-repo — and it is stale

`crates/curp/tla+/` contains `curp.tla` (**263 lines**), `curp.pdf` (typeset), `README.md` (10 lines).
`README.md`: *"This directory contains the TLA+ specification of the modified CURP consensus
algorithm used in Xline. … Since Raft is already proven to be correct, we only need to prove the
correctness of the CURP consensus protocol we implemented. The details of syncing commands and
electing leaders are omitted."*

Content:
- CONSTANTS `commands`, `replicas`. 10 variables (`leader, epoch, proposedCmds, proposeRequests,
  proposeResponses, specPools, uncommittedCmds, committedCmds, commitMsgs, specExecPrevCmd`).
- **5 actions**: `Propose`, `ProcessProposeLeader`, `ProcessProposeNonLeader`, `Commit`,
  `ProcessCommitMsg`, `LeaderChange` (6 counting `LeaderChange`).
- `quorums` = ≥ f+1, `superQuorums` = ≥ f + (f+1)÷2 + 1, `recoverQuorums` = ≥ (f+1)÷2 + 1 —
  matching `curp/src/lib.rs` exactly.
- Properties: `TypeOK` (invariant) and **`Stability`** (the CURP safety+liveness property):
  if the leader is in `proposeResponses[cmd][e]` and that set is a superQuorum, then the command
  eventually appears in `committedCmds` **and** no same-key command sits between it and the
  recorded previous same-key command. Closed with
  `THEOREM Spec => []TypeOK /\ <>Stability` — an *unproved* theorem statement.
- **No `.cfg` file, no `MC.tla`, no TLC output committed, and no CI job runs TLC**
  (`grep -rn 'tlc\|TLC' .github/workflows ci scripts` → nothing;
  `.github/workflows/pull_request.yml` runs only `nextest`, a madsim matrix leg, clippy, fmt,
  `cargo audit`, `cargo machete`, `cargo hakari`).
- History (`git log --format='%ci %h %s' -- 'crates/curp/tla+' 'curp/tla+'`):
  `aaf20fac 2023-04-18 add TLA+ specification for CURP`,
  `fadc6567 2023-08-21 fix: CURP TLA+ quorum calculation & property check` (−219/+151 lines),
  `ef35c2ce 2023-09-15 fix: CURP TLA+ quorum calculation` (again),
  `881e967a 2023-09-15 refactor: refactor the TLA+ model`,
  `38a1c668 2024-01-31 chore: move crates into crates/` (path move only).
  **Last semantic change: 2023-09-15.** The client/propose protocol was rewritten in 2024
  (`propose_stream` + `record` split, `ResponseSender`, `read_index`) and the spec was never
  updated. It models a single broadcast `Propose` to all replicas; the shipped code has a
  leader `propose_stream` (a *stream* returning SpecExec then AfterSync) plus a separate
  `record` RPC to followers, plus a `read_index` path. **The in-repo spec does not describe the
  code that ships.**

Also stale relative to the code: the spec has no terms/`check_term`, no dedup/`ProposeId`, no
`uncommitted_pool` (only `specPools`), no conf change, no snapshot, no learners, no read-only
commands, no `Zombie`/`Redirect` errors, no leader lease. Model-checkable size unknown (no cfg).

### Published external work

- The CURP paper itself has **no** TLA+/Ivy/Coq artifact (WebSearch over the NSDI'19 paper, arXiv
  1710.09921, ACM DL, the morning paper and Murat Demirbas' review turned up none).
- No Ivy/Coq/Isabelle/Verus/Kani work on CURP found.
- Xline's own CNCF blog "Thinking about programs from a mathematical perspective to verify their
  correctness" (2023-03-08) advertises the TLA+ effort but gives no invariants, no TLC runs, no
  bugs found.
- **Jepsen**: `xline-kv/jepsen-xline` (1★, last push 2024-03-04) plus issue **#467 "(Partial)
  Jepsen test analysis"** (open since 2023-09-28) and the CNCF blog "Analysis of Xline Jepsen
  tests" (2024-02-19). Results in #467, verbatim: Register "Failed once, haven't investigate what
  happend yet"; Set "Ok"; **Append "Mostly Failed"; Wr "Mostly Failed"** — with a G2-item
  anti-dependency cycle quoted. The blog's conclusion is that 1-RTT revision generation is
  *impossible* ("commands recorded on CURP witnesses lack ordering") and that Xline therefore
  **weakened its advertised consistency model from strict serializability to serializability**.
  Jepsen is not in CI and the issue is still open.

### Specula's record

`systems/xline/overview.md`: *"Specula found no bugs for this system in the recorded experiments."*

Read the record before believing that means anything. `catalog/runs.jsonl` and
`.record/manifest.json` say: `record_id sysmobench-early:curp`, `role: **partial-pipeline**`,
`status: report-present`, `run_id_status: provisional`, `identity.confidence: **low**`
(`identity_derived_from_directory_name`), models `claude-haiku-4-5` + `claude-opus-4-7[1m]`,
`source_bytes: 60,760`, `copied_files: 15`.

The 15 files (`.record/files.tsv`) are, with sizes:
`.prompt-extra.md` 2,655 B; `.specula-output/{.spec-gen-prompt.md 6,432, modeling-brief.md 10,263,
pipeline-summary.md 431, pipeline.log 2,924, spec-gen.log 1,245, spec-gen.raw.json 2,651,
spec-gen.usage.json 1,504}`; `spec/{base.tla 13,324, base.cfg 147, MC.tla 2,766, MC.cfg 174,
Trace.tla 6,365, Trace.cfg 181, instrumentation-spec.md 9,698}`.

Two things follow.

1. **The blobs are not in the checkout.** `git ls-tree -r HEAD systems/xline` returns exactly four
   paths (`overview.md`, `README.md`, `.record/files.tsv`, `.record/manifest.json`). The generated
   `base.tla`/`MC.tla`/`Trace.tla`, the `.cfg` invariant lists, the modeling brief and the
   instrumentation spec were **never committed** — only their sizes and sha256s. I could not read
   them, so I cannot report Specula's invariant names or action count for Xline. (`git
   sparse-checkout add systems/xline` materialised nothing further; the objects are absent from the
   repo, not merely un-checked-out.)
2. **The pipeline never ran to completion.** The manifest lists `spec-gen.log`, `spec-gen.raw.json`
   and `pipeline-summary.md` (431 bytes) but **no TLC log, no trace-validation output, no
   `bug-report.md`, no `analysis-report.md`, no `confirmed-bugs.md`, no independent review, and no
   instrumentation patch**. `role: partial-pipeline` is literal. So "Specula found no bugs for this
   system" means **spec generation was run and nothing downstream was**, not that a model checker
   explored Xline's CURP and came back clean. Contrast openraft, where the record carries 447M+
   states across 5 configs and both a validated and an un-validated run. Anyone reading Specula's
   Table 1 as "CURP checked, clean" is reading it wrong, and that is a point we can make.

### Reuse from our repo

Nothing. Our `LNextAtomic` + safety proof is Raft. CURP's back-end *is* Raft-shaped
(`handle_append_entries`, `handle_vote`, `handle_pre_vote`, terms, log matching), so the Raft half
of a CURP spec could plausibly be forked from ours — but the CURP half (witness pools,
commutativity, superquorum, spec-pool recovery) is entirely new, and the interesting property
(`Stability`) is stated over the *interaction* of the two.

---

## 5. Specula's bug list for this system

**Empty, and for a procedural reason.** `overview.md` records zero bugs; the single run is a
`partial-pipeline` spec-generation run with no model checking and no bug report (§4). There is no
`confirmed-bugs.md` and no `bug-report.md` in the checkout, and the paper's Table 1 numbers are not
present in the sparse checkout for this system.

**But Xline's own tracker is full of exactly the bug class we target.** From
`gh search issues --repo xline-kv/Xline --state closed --label bug --limit 60` and
`gh api 'repos/xline-kv/Xline/issues?state=open'`:

| # | title | state | class | would our method surface it? |
|---|---|---|---|---|
| **583** | "wrong response of `fast_round` if there are two leaders" | **OPEN since 2023-12-20** | **safety (linearizability)** — a client on an old leader accepts a fast-path result while a new leader has committed a different value; the repro test is checked in `#[should_panic]` with `/// FIXME: two leader` | **Yes** — this is precisely a fast-path segment that cannot be closed against a spec where the fast-path response requires the *current* leader in the superquorum. Best single target in the repo. |
| **635** | "The calculation methods of quorums in CURP are wrong" | closed 2024-01-25 | **safety** — `super_quorum` derived from `fault_tolerance = size/2`, wrong for even N; the reporter derives the correct `fault = N − quorum`, `super = fault + recover` | **Yes** — a quorum-arithmetic obligation (superquorum ∩ recoverQuorum overlap) fails outright. The current `lib.rs:212-232` matches the fixed formula and the in-repo `curp.tla`. |
| **438** | "command may execute out of order after re-elect" | closed 2023-09-22 | **safety (ordering)** — "commands may be executed out of order due to the missing conflict check in speculative pool" | **Yes** — the recovery action's postcondition on spec-pool contents. |
| **457** | "Restore a leader might cause two leader at the same time" | closed 2023-09-26 | **safety** — restarted leader keeps `is_leader` and re-`become_leader()`s without an election; client hits "should not set exe result twice" | Partly — needs a crash/restart model, which our method does not include by default. |
| **470** | "Txn child request keys get ignored during conflict check" | closed 2023-12-01 | **safety (commutativity unsoundness)** — found by Jepsen (G2-item cycle in #467); the key-range built for conflict checking omitted txn child-request keys | **Yes**, and this is the money case: it is a soundness failure of the `is_conflict` predicate, which is exactly the ghost-log's precondition for `LeaderRecord`/`FollowerRecord`. |
| **410** | "`check_intervals` will not validate correctly in certain nested txn scenarios" | closed 2024-08-27 | same class as #470 | Yes |
| **471 / 498** | "requests in a single txn do not execute in sequence" / "sync txn request does not execute in the order of child request" | closed 2024-08 | safety (ordering) | Yes, with a txn-level spec |
| **497 / 501** | "Read State" / "Read different values in execute during read state" | closed 2024-08 | safety (read linearizability) | Yes, if the read path is in the spec |
| 848 | "[etcdapi] Repeated revision" | closed 2024-08-27 | safety (revision uniqueness) | Yes with a revision spec |
| 368 | "batch_index in raw_curp will overflow eventually" | closed 2024-06-13 | panic / overflow | **Yes** — Verus overflow obligation; note `raw_curp/mod.rs:9` has `#![allow(clippy::arithmetic_side_effects)]` crate-locally |
| 968 / 919 / 640 / 623 / 531 | "Log would panic sometimes", "task manager panic", "frozen after panic from put invalid lease", … | closed | panic | **Yes** — panic-freedom |
| **467** | "(Partial) Jepsen test analysis" — Append and Wr workloads *mostly failed* | **OPEN since 2023-09-28** | safety | the anomalies are conflict-check unsoundness (#470) and revision ordering |
| 971 | "Implement Chaos Engineering for Xline" | **OPEN, never done** | — | — |
| 970 | "Implement Joint Consensus for CURP Protocol" | **OPEN, never done** | — | membership change is single-node-at-a-time only |

Found-by attribution: #470/#410 by **Jepsen**, #583 by a **unit test the maintainers then disabled**,
#438/#457/#514 by **madsim** integration tests, #635 by **code review**. Not one by model checking.

---

## 6. Effort estimate

| stage | estimate | notes |
|---|---|---|
| spec writing | **3-5 wk** | `curp.tla` is a real head start on the *shape* (6 actions, the three quorum families, `Stability`) but is 263 lines against a ~5.9K-LOC implementation and 3 years stale. A refinement target needs: terms + `check_term`, the `propose_stream`/`record` split, dedup by `ProposeId`, the uncommitted pool as a separate structure from the spec pool, the leader's blank `EntryData::Empty` entry, read-index, and a commutativity relation as an uninterpreted symmetric predicate with the soundness axiom stated. The Raft back-end half can fork from our `LNextAtomic` (~1 wk of that). |
| safety proof | **6-10 wk** | This is the real cost and there is no prior art anywhere: no published CURP proof exists (§4). The inductive invariant must relate (a) client-observed superquorum records, (b) N per-node spec pools, (c) the uncommitted pool, (d) the Raft log, across leader change with `recoverQuorum` overlap. CURP's own recovery argument is the subtle bit and the paper gives only a prose proof. Assume this is a research-sized subtask, not an engineering one. |
| Verus port | **5-7 wk** | ~3.7K sync core + 483 LOC conflict predicate + a rewritten client fast path. Cost drivers: 35 atomics to eliminate, `RwLock`/`Mutex` interior mutability → `&mut self` (and the atomicity-strengthening argument that comes with it, §3 item 3), `Box<dyn SpeculativePoolOp>` → a Verus trait with a spec, `rb-interval-map` either ported (unknown LOC, external crate) or trusted, `bincode` in `Log::push`, 65 `unwrap()` + 70 `unreachable!` + 5 `panic!` as obligations. |
| ghost-log instrumentation | **2-3 wk** | No instrumentation map exists (Specula's `instrumentation-spec.md` was never committed). ~24 handlers plus a client-side aggregation point that has no natural home. |
| composition | **2-3 wk**, *not* mostly reusable | Our composition theorem lifts per-node certificates. CURP's fast-path property is a *client-side* quorum statement over N nodes' witness pools; the routed-entry/rank-index machinery from raft-rs does not obviously carry it. Expect real work here. |
| **total** | **18-28 wk** | vs raft-rs ~1 wk (spec+proof pre-existing) and openraft ~7-9 wk |

---

## 7. Story value

- **Protocol family: genuinely different, and that is the one strong argument for Xline.** CURP is
  a commutativity-based fast-path protocol (Generalized-Paxos / EPaxos lineage), not Raft. A
  ghost-log refinement of a *speculative* protocol whose safety rests on a commutativity predicate
  rather than on log matching would be a real second data point — the ghost log would have to carry
  the witness pool and the proof would have to state commutativity soundness explicitly, which is
  methodologically interesting.
- **Notability: was, isn't.** 716★, CNCF Sandbox 2023-06-30 → **CNCF Archived 2025-09-19**, no
  commits in 21 months, no 1.0. "The first product to use CURP" is the honest framing and it is a
  past-tense claim.
- **Specula overlap: nominal only.** The run is `partial-pipeline` with no model checking (§4), so
  there is no head-to-head. On the other hand that is itself publishable: "Specula reports no bugs
  for Xline; the recorded run generated a spec and never model-checked it, while the project's own
  tracker holds an open fast-path safety bug (#583) and an open Jepsen report with failing Append
  and Wr workloads (#467)."
- **Safety-typed bugs: abundantly yes** (§5) — but almost all *already fixed*, and the fixes
  predate the frozen HEAD. The live ones are #583 (fast_round with two leaders) and the Jepsen
  anomalies whose root causes were fixed in the *conflict predicate* but whose workloads were never
  re-run.

---

## 8. Verdict: **No** (reject), with one narrow exception noted

CURP is the most interesting protocol in the round-2 shortlist and `RawCurp` is a genuinely
synchronous, `unsafe`-free, step-shaped inner layer (2 `async fn` / 2 `.await` across 3,738 LOC of
core) — so the code shape is far better than a tokio-heavy project has any right to be. But three
things sink it. First, the project is **dead**: last human commit 2024-12-03, zero commits in 21
months, CNCF-archived 2025-09-19, whole org dormant — RUBRIC2's young slot demands "young/immature,
**not abandoned**", and a bug filed against Xline in 2026 goes nowhere, which strips the practical
payoff from any finding. Second, the property we would most want to prove — the fast-path
superquorum — is **not decided on any server**: it lives in `client/unary/propose_impl.rs`
(9 `async fn`, 30 `.await`, `futures::stream` combinators), outside anything a `step(msg) ->
outputs` carve-out contains. Third, there is **no CURP safety proof anywhere in the literature**
and the in-repo `curp.tla` (263 lines, last semantic edit 2023-09-15, no `.cfg`, never in CI, and
describing a propose protocol the 2024 refactor replaced) gives us a starting shape but no proof;
budget 6-10 weeks of genuinely novel invariant work on top of a 5-7 week port. Total 18-28 weeks
against raft-rs's 1 and openraft's 7-9.

**Narrow exception**: if a *third* case study is ever wanted purely for protocol-family diversity
and 6+ months is available, CURP is the right protocol and the in-repo TLA+ spec plus issue #583
make a clean story. It is not a fit for the "young, actively developed, will-find-bugs" slot,
because Xline is not young and not developed — it is finished.

**Single biggest risk**: the spec+proof is a research project, not a port. No CURP safety proof
exists; the recovery argument (`recover_from_spec_pools`, 65 lines, superquorum ∩ recoverQuorum
overlap, `HashMap`-iteration-ordered log appends, `// TODO: better dedup mechanism`) is the part
the CURP paper argues only in prose, and we would be inventing the inductive invariant from
scratch on a codebase nobody will merge a fix into.

---

## 9. Bug-likelihood assessment — **4 / 5** (bugs are very likely; the payoff is not)

Scored honestly: the *probability that a careful refinement proof fails to close somewhere* is
high. What drags the candidate down is §8, not this score.

### Maturity signals

- **Age of protocol-critical code**: `git log --follow` — `raw_curp/mod.rs` and `curp_node.rs` both
  originate `2023-02-24 7a6ab6d9 add RawCurp layer` / `2023-03-05 7dd38662 add CurpNode layer`.
  So the CURP state machine is **~22 months of development (Feb 2023 – Dec 2024), then frozen**.
  37 commits touch `raw_curp/mod.rs` post-move. That is young code, abandoned mid-refactor.
- **Release status**: **v0.7.0**, 0.x forever, no 1.0, no stability guarantee. Two unmerged
  refactor branches (`refactor-curp-client`, `refactor-v0.7.0-new`) left behind.
- **Test suite vs core**: curp crate non-test **11,208** code vs test-only files **3,053**
  (0.27×). Whole repo has 500 `#[test]`/`#[tokio::test]`/`#[madsim::test]` attributes and 100
  `#[cfg(test)]` modules. For comparison openraft ships 5,517 lines of pure-state engine tests
  against 3,929 lines of engine (1.4×). Xline's protocol test density is ~5× thinner.
- **Deterministic simulation**: yes, madsim, and it *is* in CI
  (`.github/workflows/pull_request.yml` matrix leg `Madsim`, `RUSTFLAGS="--cfg madsim"`,
  `nextest run --package=simulation`). But it is **14 hand-scripted scenarios, ~710 test LOC**:
  `crates/simulation/tests/it/curp/server_recovery.rs` (516 LOC:
  `leader_crash_and_recovery`, `follower_crash_and_recovery`,
  `leader_and_follower_both_crash_and_recovery`, `new_leader_will_recover_spec_cmds_cond1/cond2`,
  `old_leader_will_keep_original_states`, `minority_crash_and_recovery`,
  `recovery_after_compaction`, `overwritten_config_should_fallback`) and
  `server_election.rs` (194 LOC: `wait_for_election`, `election`, `reelect`,
  `propose_after_reelect`, `conflict_should_detected_in_new_leader`). No randomized nemesis, no
  linearizability checker in the loop, no seed sweep. This is scripted crash testing, not DST in
  the TigerBeetle/FoundationDB sense.
- **Fuzzing / property testing**: **none.** `grep -rn 'proptest\|quickcheck\|arbitrary'
  crates/*/Cargo.toml Cargo.toml` → zero hits. No `cargo-fuzz`, no Kani, no Loom, no Miri in CI.
- **Model checking in CI**: none. The TLA+ spec has no `.cfg` and is not run.
- **Jepsen**: attempted once, **Append and Wr workloads "Mostly Failed"**, issue #467 open since
  2023-09-28, `jepsen-xline` repo abandoned 2024-03. The response to the failures was to
  **weaken the advertised consistency model** (CNCF blog, 2024-02-19), not to keep testing.
- **Correctness bugs in the tracker**: see §5 — at least 12 closed safety/ordering/consistency
  bugs plus one open fast-path safety bug (#583) in ~2 years of development.
- **Prior formal-methods study**: only the maintainers' own TLA+ (263 lines, unchecked) and the
  partial Jepsen run. No academic study, no Specula model checking.

### Structural signals

- **Own invention vs faithful port — this is the strongest signal and it points straight up.**
  Practically all of it is Xline's own. The README of the spec says so: *"We extended CURP into a
  consensus protocol front-end and paired it with the Raft Consensus Algorithm"* — the CURP paper
  pairs witnesses with a *primary-backup master*, not Raft, so the composition is novel. On top of
  that, Xline invented: the `propose_stream` + separate `record` RPC split (2024), the
  `ResponseSender`/`entry_process_multi` fast-path response machinery, `ProposeId`-based dedup
  (`deduplicate`, `tracker.rs` 289 LOC — not in the paper), `read_index` for read-only commands,
  the `uncommitted_pool` as a second pool distinct from the spec pool, `lease_manager` client-id
  leases, conf change / learners / `fallback_conf_change`, and the whole conflict predicate over
  etcd semantics (txn key ranges, lease revoke → implied KV keys, `is_exclusive_cmd`) in
  `crates/xline/src/conflict/` (483 LOC) over an org-authored `rb-interval-map` crate. The Raft
  back-end is *also* hand-written, not a `raft-rs`/etcd port. There is **no well-trodden reference
  implementation anywhere in this stack.** In raft-rs terms, this codebase is 100% "tikv's own
  additions".
- **TODO/FIXME density in protocol paths**: 36 hits in `crates/curp/src` +
  `crates/curp-external-api/src` (`grep -rn 'TODO\|FIXME\|XXX\|HACK\|unimplemented!\|todo!'`).
  The interesting ones, verbatim:
  - `raw_curp/mod.rs:1123` — **`// FIXME: is this correct`**, immediately above the
    `install_snapshot` acceptance predicate:
    `let validate = log_r.last_log_index() < last_included_index && log_r.last_log_term() <= last_included_term;`
  - `raw_curp/mod.rs:1836` — `// TODO: better dedup mechanism`, inside `recover_from_spec_pools`,
    on the filter that decides which recovered commands are *not* already in the log.
  - `raw_curp/mod.rs:1922` — **`/// FIXME: The state of `ctx.cluster_info` might be inconsistent
    with the log. A potential fix would be to include the entire cluster info in the conf change
    log entry and overwrite `ctx.cluster_info` when switching`** (on `switch_config`), followed at
    `:1949` by `// TODO: Review all the usages of `ctx.cluster_info` to ensure all the assertions
    are correct.`
  - `raw_curp/mod.rs:1050` — `// TODO: Generate client id in the same way as client`, next to
    `ProposeId(rand::random(), 0)` for the leader's blank entry.
  - `raw_curp/log.rs:446` — `// FIXME: persistent other log entries` on `Log::push`.
  - `curp_node.rs:267` — `// TODO: Disable dedup if the command is read only or commute`.
  - `raw_curp/mod.rs:485` — `// TODO: Tidy up the handlers`.
  - `client/unary/propose_impl.rs:79` — `/// TODO: Provide an implementation that delegates the
    read index to the leader for batched processing.`
- **Disabled tests — 10 `#[cfg(ignore)]` sites, and they are the fast-path safety tests.**
  `grep -rn '#\[cfg(ignore)\]' crates`: 7 in `crates/curp/src/server/raw_curp/tests.rs`
  (`leader_handle_propose_will_succeed`, `leader_handle_propose_will_reject_conflicted`,
  `leader_handle_propose_will_reject_duplicated`, `follower_handle_propose_will_succeed`,
  `follower_handle_propose_will_reject_conflicted`, `leader_retires_should_cleanup`,
  `leader_will_reject_propose_when_transferring`), each tagged
  `// TODO: rewrite this test for propose_stream`; 2 in `crates/curp/tests/it/server.rs`
  (`concurrent_cmd_order`, and one labelled `// To verify PR #86 is fixed`); 1 in
  `client/tests.rs`. `#[cfg(ignore)]` compiles the code out silently — no `#[ignore]` report, no
  warning. **The 2024 propose refactor disabled every unit test of leader/follower conflict
  rejection and never rewrote them, and then the project stopped.** Zero `#[ignore]` in the repo,
  so this is the only mechanism and it hides them completely.
- **Rarely exercised paths**: the fast path itself. `crates/xline/src/server/kv_server.rs:94`
  proposes with `use_fast_path = false` for *every* etcd-API Put/Delete/Txn/Range
  (`self.client.propose(&cmd, None, false)`, with
  `unreachable!("sync response should always exist in slow path")` right below) because revisions
  cannot be assigned in 1 RTT. Only the native `xline-client` (`clients/kv.rs:97,148,191,301`)
  passes `true`. So **the CURP fast path — the entire novelty and the entire safety risk — is
  never exercised by the etcd-compatible surface that all the integration and compatibility
  testing runs through.** Plus: conf change (`switch_config`, `fallback_conf_change`, with the
  FIXME above), learner promotion (`MAX_PROMOTE_GAP`), `install_snapshot` (with the FIXME),
  `move_leader`/`try_become_leader_now`.

### Property signals

Yes, crisp, and stated by the project itself. `crates/curp/tla+/curp.tla` `Stability`:
if a command's propose-response set includes the leader and is a superQuorum, then the command
appears in the committed sequence and no same-key command is interposed between it and the
previously recorded same-key command. That decomposes cleanly into what we can prove:
(a) **witness/log agreement** — every command that a superquorum of witnesses accepted is in the
new leader's log after recovery; (b) **commutativity soundness** — no two conflicting commands are
simultaneously in one spec pool; (c) **no divergence on leader change** — recovery from
`recoverQuorum` spec pools plus the Raft log yields a log extending every previously fast-path-
committed command. All three are safety. Liveness (`<>` in `Stability`) we drop, as usual.

### Score: **4/5**

Young frozen code (22 months), 100 % own-invention protocol logic with no reference implementation,
no proptest/fuzz/model-checking, a Jepsen run that failed and was answered by weakening the
consistency claim, 7 disabled fast-path conflict tests, 3 `FIXME`s sitting on the snapshot, config
and recovery predicates, and one **open** fast-path safety bug with a checked-in `#[should_panic]`
repro. Not 5/5 only because the highest-risk logic — the fast/slow decision — sits in async client
code that our method would have to *rewrite* rather than *verify*, so a failure there is arguably
our port's failure rather than a finding about Xline.

### Three most promising prove-or-find targets

1. **`crates/curp/src/client/unary/propose_impl.rs::propose_mutative` / `::send_record`
   (lines 41-72, 197-227) against `raw_curp/mod.rs::check_term`.**
   The fast-path decision is `require_asr = !use_fast_path || conflict | conflict_l` after only the
   *first two* stream events, and `send_record` filters follower responses on
   `!resp.get_ref().conflict` **with no term or cluster-version check** (contrast `send_read_index`
   at :173, which does `.filter(|resp| resp.get_ref().term == term)`). Issue **#583** ("wrong
   response of `fast_round` if there are two leaders", open, with a `#[should_panic]` repro
   checked in) is the pre-existing evidence that this is broken. Prove-or-find: the ghost-log
   segment for a fast-path return cannot be closed unless the superquorum is anchored to the term.
2. **`crates/curp/src/server/raw_curp/mod.rs::recover_from_spec_pools` (lines 1800-1860) and
   `::recover_ucp_from_log` (1862-1884).**
   65 + 22 lines that decide which speculatively-executed commands survive a leader change. Three
   specific obligations: the `recover_quorum(voters_len())` threshold must overlap every superquorum
   for even *and* odd cluster sizes (issue **#635** shows this arithmetic was wrong once already);
   the dedup filter is `!existing_log_ids.contains(&entry.id)` under `// TODO: better dedup
   mechanism`; and the append order comes from `entry_cnt.into_values()` on a `std::HashMap`, i.e.
   the recovered prefix order is hash-order-dependent and is only safe if the recovered set is
   pairwise commutative — which nothing in the code checks.
3. **`crates/xline/src/conflict/{spec_pool.rs,uncommitted_pool.rs,mod.rs}` (483 LOC) — the
   commutativity predicate.**
   `spec_pool.rs` states the contract in its own header: *"CURP requires that a witness only
   accepts and saves an operation if it is commutative with every other operation currently stored
   by that witness."* Soundness of `insert_if_not_conflict` is the precondition of every fast-path
   action in the ghost log. This is where Jepsen actually found the bugs (#470 txn child keys
   ignored, #410 nested-txn `check_intervals`), and the last three commits on master before the
   project died are `refactor(xlineapi): improve is_conflict` and `refactor(xlineapi): add cache
   for conflict rule` (2024-11-11) — a performance refactor of the safety kernel, shipped a month
   before the project stopped, and never Jepsen-tested afterwards. Note the interval structure
   itself is the external `rb-interval-map` crate; trusting it via `external_body` would hollow out
   the result, so it must be ported or given a spec.

---

## 10. What would our result look like?

**(a) Everything closes.** *"We ported Xline's `RawCurp` (3.7 KLOC) and its conflict pools to Verus
and proved that every handler segment refines a hand-written atomic model of Xline's modified CURP,
yielding the first machine-checked safety proof of a CURP-family protocol: any command acknowledged
on the fast path by a superquorum of witnesses is present, in a commutativity-compatible position,
in every subsequent leader's committed log."* That is a strong sentence — a first-of-its-kind proof
for a speculative-execution protocol, in a family with no prior mechanised proof, and it does not
depend on Xline being alive. It is also the sentence that costs 18-28 weeks, most of it inventing
an inductive invariant nobody has written down.

**(b) Something does not close.** *"The fast-path acknowledgement in `propose_impl.rs::send_record`
counts follower `record` responses without binding them to the leader's term, so the segment
returning a fast-path result cannot be closed against any spec in which the superquorum witnesses a
single leader's proposal — the same defect Xline's own maintainers filed as issue #583 in December
2023 and left open."* Publishable and concrete, with an open upstream issue as corroboration. The
caveat is honest and has to be stated: the offending code is async client code that our port
rewrites into sequential form, so a reviewer can ask whether the finding is about Xline or about
our transcription — and the answer, unusually, is that the pre-existing `#[should_panic]` repro test
settles it independently.

**Neither reading is worthless.** What kills the candidate is that (b) reports a bug in a
CNCF-archived project with no commits in 21 months: there is nobody to file it with, no fix to
land, and no user to protect. Compared with a live project where the same finding is actionable,
the *evidence value* is the same and the *impact value* is zero.

---

## Things I could not determine

- **Specula's generated `base.tla` / `MC.tla` / `Trace.tla`, their `.cfg` invariant names, the
  modeling brief and the instrumentation spec.** They are listed in
  `.record/files.tsv` with sizes and sha256s but the blobs are absent from the
  specula-case-studies repo (`git ls-tree -r HEAD systems/xline` → 4 paths only; sparse-checkout
  add materialises nothing more). So I can report that Specula generated a 13.3 KB `base.tla`,
  a 2.8 KB `MC.tla`, a 6.4 KB `Trace.tla` and a 9.7 KB `instrumentation-spec.md`, but not their
  content, action count, or invariants — and there is **no independent review file for this
  system** to read (the run is `role: partial-pipeline`).
- Which Xline commit Specula analysed (no `source-ref.json` content, no source snapshot,
  `identity.confidence: low`).
- Whether TLC was ever run on `crates/curp/tla+/curp.tla` — no `.cfg`, no logs, no CI job; the
  two "fix: CURP TLA+ quorum calculation" commits suggest *something* was run locally in 2023.
- Any production deployment of Xline. The only deployment material is `xline-operator` (16★, dead
  since 2024-02) and a CNCF blog on running Xline under Karmada as an experiment. No named
  production user found; CNCF archived the project in Sept 2025.
- LOC and quality of the external `rb-interval-map` crate (not vendored in this checkout).

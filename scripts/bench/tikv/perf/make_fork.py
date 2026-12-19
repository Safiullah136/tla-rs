#!/usr/bin/env python3
"""[TiKV perf] Build B1's source tree (docs/ghost-log/tikv/perf.md §3): TiKV v8.5.8 with the port's verified files in
place of TiKV's, the ghost code left to Verus's `verus!` macro to erase in a plain cargo build.

The port was seeded from TiKV by scripts/port_seed_tikv.py (mechanical rewrites only: imports re-anchored under
`crate::ports::tikv`, thiserror derives expanded, unported modules and commands dropped) and then edited by hand.
This script undoes the seeding and keeps the hand edits, file by file, by a three-way merge:

    base   = R(seed(T))   the seeder's output on TiKV's file, mapped back to TiKV's paths
    ours   = R(P)         the port's file, mapped back the same way
    theirs = T            TiKV's file

`git merge-file` takes TiKV's text wherever the port did not edit (the dropped commands come back, the derives, the
original spelling of an import the mapping cannot invert) and the port's text wherever it did. R is the inverse of
the seeder's anchoring: `crate::ports::tikv::txn_types::` -> `txn_types::` (`crate::` inside txn_types),
`crate::ports::tikv::storage::kv::` -> `tikv_kv::`, `crate::ports::tikv::shims::X::` -> the real crate `X::` (or
`crate::fork_shims::X::` for the shims with port-only helpers, which re-export the real crate), the port's own
modules (`surface`) to the crate root. `#[verifier::..]` written outside `verus!` becomes a `cfg_attr` (Verus's
attribute namespace is unknown to rustc). The port's own modules (surface, the spec under `protocol`) are mounted
in the tikv crate; vstd (the release that verified the port) becomes a dependency of tikv and txn_types.

  make_fork.py --tikv PINNED_TIKV --repo REPO --out OUT [--step core|sched]

PINNED_TIKV: the TiKV checkout at the pin (build_tikv.sh setup); REPO: this repository (or the parts the script
reads: scripts/, src/ports/tikv, src/protocol); OUT: written afresh. `--step core` (the first milestone) leaves TiKV's
scheduler, task and latch in place; `--step sched` (B1) adds the port's concurrent scheduler (§3.1, §3.3).
"""
import argparse, importlib.util, os, re, shutil, subprocess, sys, tempfile

VSTD = 'vstd = { git = "https://github.com/verus-lang/verus.git", rev = "7d829946231d6413a398f6e4160cdfe951261dad" }'
# the port-only helpers, by shim: a `use X::..` naming one of them is pointed at the fork's `crate::fork_shims::X`
# (which re-exports the real crate X); every other shim path goes to the real crate
HELPERS = {
    "concurrency_manager": ["RawKeyGuard", "RawSlotGuard", "SlotGuard", "Fence", "lock_min", "cm_lock_key", "cm_lock_slot",
                            "slot_max_ts", "slot_set", "cm_unlock_slot", "cm_peek_key"],
    "engine_traits": ["NoMetrics"],
}
# shims that are not crates of their own in TiKV's tree
SHIM_PATH = {"thiserror": "std::error", "collections": "collections", "macros": "tikv_util"}
# files of the port that stay TiKV's at each step (hand-written subsets, or the scheduler before --step sched; at
# --step sched TiKV's scheduler.rs stays as the host's glue and the port's is mounted beside it, see CSCHED)
KEEP_TIKV = {
    "core": {"storage/txn/scheduler.rs", "storage/txn/task.rs", "storage/txn/latch.rs"},
    "sched": {"storage/txn/scheduler.rs"},
}
# the surface modules the ported exec code calls (the rest of the surface, and the spec under `protocol`, are the
# verifier's: mounted for it only)
EXEC_SURFACE = {"core": {"host_types"}, "sched": {"host_types", "store", "views"}}
# whether the spec (`protocol`) is compiled in the plain build: at --step sched the scheduler's ghost state names its
# types (the history's `Entry`, the configuration `TCfg`) inside the `Tracked` / `Ghost` wrappers of exec signatures,
# and Verus keeps datatypes in the plain build (only spec and proof bodies are erased)
PROTOCOL_COMPILED = {"core": False, "sched": True}
# port-own modules of src/ports/tikv/storage/txn mounted at --step sched
SCHED_MODS = ["clatch", "sched_view", "sched_ghost", "sched_store"]
# --step sched (perf.md §3.3): the port's scheduler.rs, mounted whole as `storage::txn::cscheduler` (a fork-only name)
# beside TiKV's scheduler.rs, which keeps TiKV's asynchronous steps and calls the port's concurrent scheduler
# (`CTxnSchedulerInner`) in place of its own inner struct (fork/scheduler-glue.patch). Taken out of the mounted file:
# the port's models of the host, which TiKV's real host replaces -- the sequential scheduler and its driver (`Host`),
# the concurrent driver over the model engine (`CHost`, `ECell`, and the inner struct's calls under the model
# engine's lock), and the shim-valued constructor (`cnew_for_port`, `CMisc`; the glue builds the inner struct from
# the verified `cnew_parts` and TiKV's configuration). Each entry: a header line, how many times it occurs.
CSCHED = "cscheduler"
CSCHED_DROP = [
    (r"pub\(crate\) struct TxnSchedulerInner<L: LockManager> \{", 1),
    (r"impl<L: LockManager> TxnSchedulerInner<L> \{", 3),
    (r"pub struct TxnScheduler<E: Engine, L: LockManager> \{", 1),
    (r"impl<E: Engine, L: LockManager> TxnScheduler<E, L> \{", 3),
    (r"unsafe impl<E: Engine, L: LockManager> Send for TxnScheduler<E, L> \{\}", 1),
    (r"pub assume_specification<E: Engine, L: LockManager>\[ TxnScheduler::<E, L>::on_acquired_locks_finished \]\(", 1),
    (r"pub struct InFlight \{", 1), (r"pub struct InFlights \{", 1),
    (r"pub struct Host<E: Engine, L: LockManager> \{", 1), (r"impl<E: Engine, L: LockManager> Host<E, L> \{", 1),
    (r"pub\(crate\) proof fn theorem_host<", 1),
    (r"pub\(crate\) struct CMisc<L: LockManager> \{", 1), (r"fn cmisc_fields<L: LockManager>\(", 1),
    (r"    pub\(crate\) fn cnew_for_port\(", 1),
    (r"    pub\(crate\) fn try_own_agree<E: Engine>\(", 1), (r"    pub\(crate\) fn agree_c<E: Engine>\(", 1),
    (r"    pub\(crate\) fn effect_c<E: Engine>\(", 1), (r"    pub\(crate\) fn effect_mem_c<E: Engine>\(", 1),
    (r"    pub\(crate\) fn refused_c<E: Engine>\(", 1),
    (r"pub struct ECell<E: Engine> \{", 1), (r"pub struct EPred \{", 1),
    (r"impl<E: Engine> RwLockPredicate<ECell<E>> for EPred \{", 1),
    (r"pub struct CHost<E: Engine, L: LockManager> \{", 1), (r"impl<E: Engine, L: LockManager> CHost<E, L> \{", 1),
    (r"pub open spec fn exec_ok\(", 1), (r"pub\(crate\) fn spawn_worker<", 1),
]


# The mounted file's fork-only edits (exact text, each must apply; `all` replaces every occurrence):
# - the pool cell's type is the port's model queue (`sched_pool_model`), TiKV's real pool the glue's;
# - the real crates' types: `SmallVec`'s array parameter, `PessimisticLockKeyCallback` a boxed closure (the shim's
#   newtype field `.0` goes);
# - the two pessimistic-lock bodies the port leaves outside the gate (`external_body`: an `unreachable!` once a
#   write acquired locks while requests wait, a no-op wake-up) get TiKV's code, as perf.md §3.1 decided: lock waiting
#   is TiKV's real code, unverified. TiKV spawns the queues' update on the high-priority pool from 30 locks up; the
#   port's inner struct has no pool handle, so the fork updates inline;
# - crate visibility for the items the glue calls from TiKV's scheduler.rs (VIS_RX below).
CSCHED_EDITS = [
    ("sched_pool::{SchedPool, tls_collect_query, tls_collect_scan_details},",
     "sched_pool::{tls_collect_query, tls_collect_scan_details}, sched_pool_model::SchedPool, // [fork, sched] the model queue", False),
    ("type SVec<T> = SmallVec<T>;", "type SVec<T> = SmallVec<[T; 4]>; // [fork, sched] the real crate's array parameter;", False),
    ("(cb.0)(", "cb(", True),
    ("use crate::ports::tikv::shims::smallvec::{SmallVec};", "use crate::ports::tikv::shims::smallvec::{SmallVec, smallvec};", False),
    ("let map: HashMap<u64, TaskContext> = HashMap::new();", "let map: HashMap<u64, TaskContext> = HashMap::default();", False),
    ("use vstd::pervasive::proof_from_false;", "#[cfg(verus_keep_ghost)] use vstd::pervasive::proof_from_false;", False),
    ("use vstd::prelude::*; // [port, T2-3b] the sync parts are in `verus!`\n",
     "use vstd::prelude::*; // [port, T2-3b] the sync parts are in `verus!`\n"
     "use crate::fork_shims::tikv_util::InstantNanos as _; // [fork, sched] the port's nanosecond helpers on `Instant`\n", False),
    ("enum PessimisticLockMode {", "pub(crate) enum PessimisticLockMode {", False),
    ("        let _ = (request_source, metadata);\n        unreachable!(\"outside the gate: a write that acquired pessimistic locks\");\n",
     "        // [fork, sched] outside the gate: TiKV's code (inline, see make_fork.py CSCHED_EDITS)\n"
     "        let _ = (request_source, metadata);\n"
     "        self.lock_wait_queues.update_lock_wait(new_acquired_locks);\n", False),
    ("        let _ = (lock, cid, toks, woken_up_resumable_lock_requests);\n",
     "        // [fork, sched] outside the gate: TiKV's `on_write_finished` wake-up branch -- the resumed acquire takes the\n"
     "        // released latches over (the verified latches' `keep_latches_for_next_cmd`) and is scheduled with them\n"
     "        let mut woken_up_resumable_lock_requests = woken_up_resumable_lock_requests;\n"
     "        let key_callbacks: Vec<_> = woken_up_resumable_lock_requests.iter_mut()\n"
     "            .map(|i| i.key_cb.take().unwrap().into_inner()).collect();\n"
     "        let (next_cid, itok) = self.gen_id();\n"
     "        let mut next_latches = Lock::new(woken_up_resumable_lock_requests.iter().map(|entry| &entry.key));\n"
     "        self.release_latches(lock, cid, Some((next_cid, &next_latches)), toks, Tracked::assume_new());\n"
     "        next_latches.force_assume_acquired();\n"
     "        let cmd = crate::ports::tikv::storage::txn::commands::AcquirePessimisticLockResumed::from_lock_wait_entries(\n"
     "            woken_up_resumable_lock_requests);\n"
     "        let task = Task::force_create(next_cid, cmd.into());\n"
     "        self.schedule_command(task, SchedulerTaskCallback::LockKeyCallbacks(key_callbacks), Some(next_latches), itok,\n"
     "            Tracked::assume_new());\n", False),
]
# private fns (top level and in inherent impls; not the trait impls' `drop` / `from`) and SchedulerDetails' fields
VIS_RX = [(r"^(    )?fn (?!drop\b|from\b)", r"\1pub(crate) fn "),
          (r"^    (tracker|stat|start_instant|cmd_process_nanos|block_read_nanos|quota_limit_delay_nanos|flow_control_nanos"
           r"|async_snapshot_nanos|async_write_nanos): ", r"    pub(crate) \1: ")]


def csched_edit(text):
    for old, new, every in CSCHED_EDITS:
        if old not in text:
            sys.exit("cscheduler edit did not apply: %r" % old[:70])
        text = text.replace(old, new) if every else text.replace(old, new, 1)
    for rx, rep in VIS_RX:
        text = re.sub(rx, rep, text, flags=re.M)
    return text


def drop_items(text, specs):
    """Remove items by header line: from the line (with the attributes, doc and line comments directly above it, and
    an attribute above a blank line) to its closing brace at the header's indentation, or to the first `;` for an
    `assume_specification`. The file's layout (rustfmt-style closing braces) is what makes this exact."""
    lines = text.splitlines(keepends=True)
    kill = [False] * len(lines)
    for rx, want in specs:
        hits = [i for i, l in enumerate(lines) if re.match(rx, l) and not kill[i]]
        if len(hits) != want:
            sys.exit("drop: %r matched %d times, expected %d" % (rx, len(hits), want))
        for i in hits:
            ind = re.match(r"^( *)", lines[i]).group(1)
            s = i
            while s > 0 and not kill[s - 1] and (re.match(r"^" + ind + r"(#\[|///|//)", lines[s - 1])
                                                  or (not lines[s - 1].strip() and s > 1 and lines[s - 2].startswith(ind + "#["))):
                s -= 1
            if "assume_specification" in lines[i]:
                e = next(j for j in range(i, len(lines)) if lines[j].rstrip().endswith(";"))
            elif lines[i].rstrip().endswith("}") and lines[i].count("{") == lines[i].count("}"):
                e = i
            else:
                e = next(j for j in range(i + 1, len(lines)) if lines[j].rstrip() == ind + "}")
            for j in range(s, e + 1):
                kill[j] = True
    return "".join(l for l, k in zip(lines, kill) if not k)


def pool_model(text):
    """The port's model of the worker pool (its sched_pool.rs after the feature switch): the ready queue the
    concurrent scheduler's pool cell holds. TiKV's real sched_pool.rs stays; the model is the fork's
    `sched_pool_model` (the per-thread statistics at its end are TiKV's, dropped here)."""
    start = text.index("// [T2-3, T9-subset] The worker pool")
    end = text.index("/// The per-thread query and scan statistics")
    return ("// [TiKV perf fork, sched] The port's model of the worker pool (src/ports/tikv/storage/txn/sched_pool.rs):\n"
            "// the ready queue inside the concurrent scheduler's pool cell. The glue drains it onto TiKV's real pool.\n"
            "use vstd::prelude::*;\n" + text[start:end])
LIB_MOUNT = "\n// [TiKV perf fork] the port's own modules (docs/ghost-log/tikv/perf.md §3): the surface and the spec, ghost\n" \
            "// except what the ported code calls; the port-only helpers over the real crates\n" \
            "#[allow(dead_code, unused_imports, non_snake_case)]\npub mod surface;\n" \
            "{protocol_cfg}#[allow(dead_code, unused_imports, non_snake_case)]\npub mod protocol;\n" \
            "#[allow(dead_code, unused_imports)]\npub mod fork_shims;\n"


def load_seed(repo):
    spec = importlib.util.spec_from_file_location("port_seed_tikv", os.path.join(repo, "scripts/port_seed_tikv.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def reverse(text, crate):
    """R: the port's paths back to TiKV's."""
    if crate == "txn_types":
        text = re.sub(r"\bcrate::ports::tikv::txn_types::", "crate::", text)
    else:
        text = re.sub(r"\bcrate::ports::tikv::txn_types\b", "txn_types", text)
    text = re.sub(r"\bcrate::ports::tikv::storage::kv\b", "tikv_kv", text)

    text = re.sub(r"\bcrate::ports::tikv::shims::([a-z_0-9]+)\b", lambda m: SHIM_PATH.get(m.group(1), m.group(1)), text)
    text = re.sub(r"\bcrate::ports::tikv::shims::", "tikv_util::", text)   # `shims::likely` & co.
    text = re.sub(r"\bcrate::ports::tikv::", "crate::", text)
    if crate != "txn_types":
        for x, names in HELPERS.items():
            rx = re.compile(r"(?<![\w:])(" + x + r")::(?=[^;]*\b(?:" + "|".join(names) + r")\b[^;]*;)")
            text = rx.sub(r"crate::fork_shims::\1::", text)
    return text


VERIFIER_ATTR = re.compile(r"^(\s*)#(!?)\[verifier::([^\]]*)\]", re.M)


def outside_verus_attrs(text):
    """`#[verifier::x]` outside `verus! { .. }` -> `#[cfg_attr(verus_keep_ghost, verifier::x)]`."""
    out, depth, i = [], 0, 0
    for line in text.splitlines(keepends=True):
        if depth == 0 and VERIFIER_ATTR.match(line):
            line = VERIFIER_ATTR.sub(lambda m: "%s#%s[cfg_attr(verus_keep_ghost, verifier::%s)]" % m.groups(), line)
        if re.match(r"^\s*verus!\s*\{", line):
            depth = 1
        elif depth and re.match(r"^\}\s*(//.*)?$", line):
            depth = 0
        out.append(line)
    return "".join(out)


def merge3(ours, base, theirs, label):
    with tempfile.TemporaryDirectory() as d:
        paths = []
        for n, t in (("ours", ours), ("base", base), ("theirs", theirs)):
            p = os.path.join(d, n); open(p, "w").write(t); paths.append(p)
        r = subprocess.run(["git", "merge-file", "-p", "-L", "port", "-L", "seeded", "-L", "tikv"] + paths,
                           capture_output=True, text=True)
        if r.returncode < 0 or r.returncode > 127:
            sys.exit("merge-file failed on %s: %s" % (label, r.stderr))
        return r.stdout, r.returncode   # returncode = number of conflicts


SEEDER_COMMENT = re.compile(r"^(\s*)// \[port, T9-(?:mod|import)\] (.*?)(?:  \((?:not ported|the port links)[^)]*\))?\s*$")
# declaration-like lines the seeder dropped and a conflict may carry on TiKV's side: restored in a union
DECL = re.compile(r"^\s*((pub(\([a-z]+\))?\s+)?mod \w+;|pub use [^;]+;|\w+\(\w+\),|Command::\w+\(t\) => .*)\s*$")


def norm(line):
    return re.sub(r"\s+", " ", re.sub(r"//.*$", "", line)).strip()


def resolve_hunk(port, tikv):
    """The port's side (its seeder-commented lines restored) plus TiKV's declaration-like lines it lacks."""
    port = [SEEDER_COMMENT.sub(lambda m: m.group(1) + m.group(2) + "\n", l) if SEEDER_COMMENT.match(l) else l for l in port]
    have = {norm(l) for l in port}
    added = [l for l in tikv if DECL.match(l) and norm(l) not in have]
    dropped = [l.rstrip("\n") for l in tikv if l.strip() and norm(l) not in have and l not in added]
    return port + added, dropped


def take_port_side(text):
    """Resolve every conflict hunk (resolve_hunk); return the text and the TiKV-side lines left out."""
    out, dropped, state, port, tikv = [], [], None, [], []
    for line in text.splitlines(keepends=True):
        if line.startswith("<<<<<<< port"):
            state, port, tikv = "port", [], []; continue
        if line.startswith("=======") and state == "port":
            state = "tikv"; continue
        if line.startswith(">>>>>>> tikv") and state == "tikv":
            lines, d = resolve_hunk(port, tikv)
            out.extend(lines); dropped.extend(d); state = None; continue
        (port if state == "port" else tikv if state == "tikv" else out).append(line)
    return "".join(out), dropped


USE_STMT = re.compile(r"^[ \t]*(?:pub(?:\([a-z]+\))?\s+)?use\s[^;]*\n[^;]*;", re.M)
SPEC_IMPL = re.compile(r"^(\s*)(impl(?:<[^>]*>)?\s+(?:vstd::std_specs::\w+::)?\w*SpecImpl\b)", re.M)


def cleanup(text, crate):
    """What the merge cannot settle by itself:
    - impls of vstd's spec traits (`FromSpecImpl`, `PartialOrdSpecImpl`, ..: vstd has them only under the verifier)
      are kept for the verifier only;
    - in txn_types, the imports of the tikv crate's `surface` (ghost items only) likewise."""
    text = SPEC_IMPL.sub(r"\1#[cfg(verus_keep_ghost)]\n\1\2", text)
    # the port's statistics counters are a newtype (storage/kv/stats.rs, T9-call `.0`); TiKV's are usize
    text = re.sub(r"(\bstat\w*(?:\.\w+)+)\.0( as u64)", r"\1\2", text)
    # TiKV exports some test helpers from normal builds (the scanner's test_util uses txn::tests); the port gated them
    text = re.sub(r"^\s*#\[cfg\(test\)\] // \[port, T9-cfg\][^\n]*\n", "", text, flags=re.M)
    # line comments inside a multi-line `use` (the ghost-import guard reads use trees as text)
    text = USE_STMT.sub(lambda m: re.sub(r"//[^\n]*", "", m.group(0)), text)
    if crate == "txn_types":
        text = re.sub(r"^(use crate::surface::)", r"#[cfg(verus_keep_ghost)] \1", text, flags=re.M)
    return text


def thiserror_form(seed, text):
    """TiKV's file with its thiserror derives expanded exactly as the seeder expands them (and nothing else of the
    seeding), so that all three sides of the merge agree on the expanded form and the port's version survives."""
    text = seed.MULTILINE_DERIVE.sub(lambda m: "#[derive(" + " ".join(m.group(1).split()) + ")]", text)
    text, n_exp = seed.expand_thiserror(text, {})
    out = []
    for line in text.splitlines(keepends=True):
        if seed.DROP_ATTR.match(line):
            continue
        if seed.THISERROR_USE.match(line):
            out.append("// [port, T9-derive] " + line.strip() + "  (the derive is expanded at the end of this file)\n")
            continue
        out.append(seed.strip_derives(line, {}))
    return "".join(out) + (n_exp or "")


MOD_DECL = re.compile(r"^\s*(?:pub(?:\([a-z]+\))?\s+)?mod (\w+);")
BRACE_USE = re.compile(r"^(\s*(?:#\[[^\]]*\]\s*)?(?:pub(?:\([a-z]+\))?\s+)?use \{)([^{}]*)(\};.*)$")


def dedupe(text):
    """A module declared twice (the port's and a restored one) keeps the first; a flat `use {..}` loses repeated leaves."""
    seen, out = set(), []
    for line in text.splitlines(keepends=True):
        m = MOD_DECL.match(line)
        if m:
            if m.group(1) in seen:
                continue
            seen.add(m.group(1))
        u = re.match(r"^\s*pub use ([\w:]+);", line)
        if u:
            if ("use", u.group(1)) in seen:
                continue
            seen.add(("use", u.group(1)))
        b = BRACE_USE.match(line.rstrip("\n"))
        if b:
            leaves, uniq = [x.strip() for x in b.group(2).split(",") if x.strip()], []
            for x in leaves:
                if x not in uniq:
                    uniq.append(x)
            line = b.group(1) + ", ".join(uniq) + b.group(3) + "\n"
        out.append(line)
    return "".join(out)


# Fork-only edits, file by file (each one recorded in perf.md's fork ledger): (step or None for all, path, old, new)
STORE_REEXPORT = ("    store::{\n        EntryBatch, FixtureStore, FixtureStoreScanner, Scanner, SnapshotStore, Store, TxnEntry,\n"
                  "        TxnEntryScanner, TxnEntryStore,\n    },\n")
FIXUPS = [
    # TiKV's other code imports these through `storage::txn` (the port dropped the unported `store` module's re-exports)
    (None, "src/storage/txn/mod.rs", "    commands::{Command, RESOLVE_LOCK_BATCH_SIZE}, \n",
     "    commands::{Command, RESOLVE_LOCK_BATCH_SIZE}, \n    scheduler::TxnScheduler,\n" + STORE_REEXPORT),
    # step core: TiKV's latch, scheduler and task stay; the port's concurrent modules wait for step sched
    ("core", "src/storage/txn/mod.rs", "    latch::{Latches, Lock, Toks, hash_set, lock_for_keys, lemma_first_none, lemma_tokens_disjoint}, \n",
     "    latch::{Latches, Lock},\n"),
    ("core", "src/storage/txn/mod.rs", "pub(crate) mod clatch;", "// [fork, core] pub(crate) mod clatch;"),
    ("core", "src/storage/txn/mod.rs", "pub(crate) mod sched_view;", "// [fork, core] pub(crate) mod sched_view;"),
    ("core", "src/storage/txn/mod.rs", "pub(crate) mod sched_ghost;", "// [fork, core] pub(crate) mod sched_ghost;"),
    ("core", "src/storage/txn/mod.rs", "pub(crate) mod sched_store;", "// [fork, core] pub(crate) mod sched_store;"),
    # step sched: the merged latch.rs's tests are the sequential latches' (the port's adapted ones and TiKV's restored
    # ones, which call TiKV's old signatures); the fork runs the concurrent latches, and TiKV's latch tests run against
    # those instead (fork/clatch_tests.rs, appended to clatch.rs)
    ("sched", "src/storage/txn/latch.rs", "#[cfg(test)]\nmod tests {",
     "// [fork, sched] the sequential latches' tests: TiKV's run against the concurrent latches (clatch.rs fork_tests)\n"
     "#[cfg(any())]\nmod tests {"),
    # step sched: the port's scheduler and its pool model mounted beside TiKV's scheduler (the glue)
    ("sched", "src/storage/txn/mod.rs", "pub(crate) mod sched_store;",
     "pub(crate) mod cscheduler; // [fork, sched] the port's scheduler.rs (make_fork.py CSCHED)\n"
     "pub(crate) mod sched_pool_model; // [fork, sched] the port's model of the worker pool (the pool cell's queue)\n"
     "pub(crate) mod sched_store;"),
]


def apply_fixups(out, step):
    missing = []
    for st, path, old, new in FIXUPS:
        if st not in (None, step):
            continue
        q = os.path.join(out, path)
        text = open(q).read()
        if old not in text:
            missing.append((path, old.strip()[:60]))
            continue
        open(q, "w").write(text.replace(old, new, 1))
    for m in missing:
        print("WARNING: fixup did not apply: %s: %r" % m)


def tikv_dst(out, orig, crate):
    return os.path.join(out, orig)   # FILES' source paths are relative to the TiKV tree for both crates


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--tikv", required=True); a.add_argument("--repo", required=True); a.add_argument("--out", required=True)
    a.add_argument("--step", default="core", choices=["core", "sched"])
    a.add_argument("--raft", action="store_true", help="B3: also the raft-rs port as TiKV's `raft` crate (make_raft.py)")
    o = a.parse_args()
    tikv, repo, out = (os.path.abspath(p) for p in (o.tikv, o.repo, o.out))
    port = os.path.join(repo, "src/ports/tikv")
    here = os.path.dirname(os.path.abspath(__file__))

    if os.path.exists(out):
        shutil.rmtree(out)
    shutil.copytree(tikv, out, ignore=shutil.ignore_patterns(".git", "target"), symlinks=True)
    subprocess.run(["git", "-C", tikv, "diff", "--quiet"], check=False)

    seed = load_seed(repo)
    sdir = tempfile.mkdtemp(prefix="seeded-")
    seed.ORIG, seed.PORT = tikv, sdir
    sys.argv.append("--force-frozen")
    keep = KEEP_TIKV[o.step]
    conflicts, written, clog, ported = [], 0, [], []
    for (orig, dest, crate) in seed.FILES:
        if crate not in ("tikv", "txn_types") or dest in keep:
            continue
        seed.seed((orig, dest, crate), True)
        s = open(os.path.join(sdir, dest)).read()
        p = open(os.path.join(port, dest)).read()
        t = open(os.path.join(tikv, orig)).read()
        base = outside_verus_attrs(reverse(s, crate))
        ours = outside_verus_attrs(reverse(p, crate))
        merged, n = merge3(ours, base, thiserror_form(seed, t), orig)
        if n:
            conflicts.append((orig, n))
            merged, dropped = take_port_side(merged)
            for line in dropped:
                clog.append("%s: tikv side dropped: %s" % (orig, line))
        open(tikv_dst(out, orig, crate), "w").write(dedupe(cleanup(merged, crate)))
        ported.append(tikv_dst(out, orig, crate))
        written += 1
    print("ported files merged: %d; with conflicts: %s" % (written, ", ".join("%s (%d)" % c for c in conflicts) or "none"))
    open(os.path.join(out, "FORK-CONFLICTS.txt"), "w").write("\n".join(clog) + "\n")
    print("conflict hunks resolved to the port's side; TiKV's side of them: %d lines (FORK-CONFLICTS.txt)" % len(clog))

    # the port's own modules: the surface and the spec (protocol), mounted in the tikv crate
    shutil.copytree(os.path.join(port, "surface"), os.path.join(out, "src/surface"),
                    ignore=shutil.ignore_patterns("*.txt"))
    pdir = os.path.join(out, "src/protocol"); os.makedirs(pdir)
    shutil.copytree(os.path.join(repo, "src/protocol/TiKV"), os.path.join(pdir, "TiKV"))
    libs = sorted(f[:-3] for f in os.listdir(os.path.join(repo, "src/protocol")) if f.startswith("ghost_log_") and f.endswith(".rs"))
    for f in libs:
        shutil.copy(os.path.join(repo, "src/protocol", f + ".rs"), pdir)
    open(os.path.join(pdir, "mod.rs"), "w").write(
        "// [TiKV perf fork] the TiKV spec and the protocol-independent ghost-log library the port names (ghost)\n"
        "#[allow(non_snake_case)]\npub mod TiKV;\n" + "".join("pub mod %s;\n" % f for f in libs))
    sched_files = []
    if o.step == "sched":
        txn = os.path.join(out, "src/storage/txn")
        for m in SCHED_MODS:
            shutil.copy(os.path.join(port, "storage/txn", m + ".rs"), os.path.join(txn, m + ".rs"))
        open(os.path.join(txn, CSCHED + ".rs"), "w").write(
            csched_edit(drop_items(open(os.path.join(port, "storage/txn/scheduler.rs")).read(), CSCHED_DROP)))
        open(os.path.join(txn, "sched_pool_model.rs"), "w").write(
            pool_model(open(os.path.join(port, "storage/txn/sched_pool.rs")).read()))
        sched_files = SCHED_MODS + [CSCHED, "sched_pool_model"]
        # the port's task.rs is merged at this step; TiKV's `allocate` (the host's memory quota) comes back beside it
        with open(os.path.join(txn, "task.rs"), "a") as fh:
            fh.write(open(os.path.join(here, "fork/task_allocate.rs")).read())
    for root in (os.path.join(out, "src/surface"), pdir) + ((os.path.join(out, "src/storage/txn"),) if o.step == "sched" else ()):
        for r, _, fs in os.walk(root):
            for f in fs:
                if f.endswith(".rs"):
                    q = os.path.join(r, f)
                    if root.endswith("storage/txn") and f[:-3] not in sched_files:
                        continue
                    text = open(q).read()
                    if o.step == "sched":   # the port's scheduler is `cscheduler` here (TiKV's is the glue)
                        text = re.sub(r"\b(super|txn)::scheduler::", r"\1::%s::" % CSCHED, text)
                    open(q, "w").write(cleanup(outside_verus_attrs(reverse(text, "tikv")), "tikv"))
    shutil.copy(os.path.join(here, "fork/surface_host_types.rs"), os.path.join(out, "src/surface/host_types.rs"))
    sm = os.path.join(out, "src/surface/mod.rs"); text = open(sm).read()
    text = re.sub(r"^(pub mod (\w+);)", lambda m: m.group(1) if m.group(2) in EXEC_SURFACE[o.step]
                  else "#[cfg(verus_keep_ghost)] " + m.group(1), text, flags=re.M)
    open(sm, "w").write(text)
    gated = ([] if PROTOCOL_COMPILED[o.step] else ["crate::protocol"]) + ["crate::surface::" + m for m in re.findall(r"#\[cfg\(verus_keep_ghost\)\] pub mod (\w+);", text)]
    shutil.copytree(os.path.join(here, "fork/fork_shims"), os.path.join(out, "src/fork_shims"))
    # the real concurrency manager gains the slot lock the port's split `with_lock` needs (trusted, see the file)
    kh = os.path.join(out, "components/concurrency_manager/src/key_handle.rs")
    text = open(kh).read() + open(os.path.join(here, "fork/concurrency_manager_slot.rs")).read()
    open(kh, "w").write(text)
    cl = os.path.join(out, "components/concurrency_manager/src/lib.rs"); text = open(cl).read()
    assert "key_handle::{KeyHandle, KeyHandleGuard}," in text
    open(cl, "w").write(text.replace("key_handle::{KeyHandle, KeyHandleGuard},", "key_handle::{KeyHandle, KeyHandleGuard, SlotLock},", 1))
    lib = os.path.join(out, "src/lib.rs")
    open(lib, "a").write(LIB_MOUNT.replace("{protocol_cfg}", "" if PROTOCOL_COMPILED[o.step] else "#[cfg(verus_keep_ghost)]\n"))

    # vstd for the crates that now hold verus! code
    for toml in ("Cargo.toml", "components/txn_types/Cargo.toml"):
        q = os.path.join(out, toml); c = open(q).read()
        c = c.replace("[dependencies]\n", "[dependencies]\n" + VSTD + "  # [TiKV perf fork] the port's verus! code\n", 1)
        open(q, "w").write(c)

    # Verus's macro crates need newer proc-macro2 / synstructure than TiKV's lockfile has (compile-time crates only;
    # nothing at run time changes); the rest of the lockfile stays as pinned
    r = subprocess.run(["cargo", "update", "-p", "proc-macro2", "-p", "synstructure"], cwd=out, capture_output=True,
                       text=True, env=dict(os.environ, RUSTUP_TOOLCHAIN=os.environ.get("RUSTUP_TOOLCHAIN", "1.99.1")))
    if r.returncode:
        print("WARNING: cargo update failed here (run it where TiKV builds):", r.stderr.strip().splitlines()[-1:])

    # imports of ghost items: guarded for the plain build (smoltcp's fork script, generic over directories)
    apply_fixups(out, o.step)
    sys.path.insert(0, here)
    import ghost_imports
    # the files that came from the port: the merged ones, the mounted surface and spec, the scheduler's modules
    files = list(ported)
    for d in ("src/surface", "src/protocol"):
        for r, _, fs in os.walk(os.path.join(out, d)):
            files += [os.path.join(r, f) for f in fs if f.endswith(".rs")]
    if o.step == "sched":
        files += [os.path.join(out, "src/storage/txn", m + ".rs") for m in sched_files]
        # TiKV's scheduler.rs becomes the glue around the port's concurrent scheduler (perf.md §3.3)
        r = subprocess.run(["patch", "-p1", "--no-backup-if-mismatch", "-i", os.path.join(here, "fork/scheduler-glue.patch")],
                           cwd=out, capture_output=True, text=True)
        if r.returncode:
            sys.exit("scheduler-glue.patch did not apply:\n" + r.stdout + r.stderr)
    if o.step == "sched":
        with open(os.path.join(out, "src/storage/txn/clatch.rs"), "a") as fh:
            fh.write(open(os.path.join(here, "fork/clatch_tests.rs")).read())
    print("ghost imports guarded: %d leaves in %d statements" % ghost_imports.guard(out, files, gated, port))
    if o.raft:
        add_raft(o.repo, out)
    print("fork written to %s (step %s%s)" % (out, o.step, ", raft" if o.raft else ""))


RAFT_CRATE = "components/raft_port"


# B3: TiKV's sites that hand raft-proto values to the port's state directly, through `raft_group.raft` (the facade
# converts at the API; b2-survey.md §2.3), or that the deref changes: (regex, replacement, expected count), over
# raftstore and raftstore-v2. Trusted glue, like the scheduler's.
RAFT_TIKV_SUBS = [
    # the port's id sets have their own hasher: TiKV's set converted (leader checks, hibernation, disk full)
    (r"\.has_quorum\(([^()]*(?:\([^()]*\))?[^()]*)\)", r".has_quorum(&raft::conv::port_set(\1))", None),
    # the port's `Union::iter` returns the ids as a `Vec`
    (r"\.voters\(\)(\s*)\.iter\(\)", r".voters()\1.iter()\1.into_iter()", None),
    # hand-built messages pushed into raft's outbox (lease answers, the transfer-leader handshake)
    (r"\.msgs\.push\(([^()]*)\)", r".msgs.push(raft::conv::msg_from_pb(\1))", None),
    # commit merge appends the source's entries without raft
    (r"\.maybe_append\(log_idx, log_term, ([^,()]*(?:\(\))?), entries\)",
     r".maybe_append(log_idx, log_term, \1, &raft::conv::entries_from_pb(entries.to_vec()))", 2),
    # the commit-merge size check reads raft's log
    (r"for entry in self\.raft_group(\(\))?\.raft\.raft_log\.entries\(((?:.|\n)*?)\n(\s*)\)\? \{",
     r"for entry in raft::conv::entries_to_pb(raft::conv::res(self.raft_group\1.raft.raft_log.entries(\2\n\3))?) {", 2),
    # through the deref, `raft_group.raft` borrows the whole node mutably: the term is read first
    (r"self\.fsm(\s*)\.peer(\s*)\.raft_group(\s*)\.raft(\s*)\.become_follower\(self\.fsm\.peer\.term\(\), raft::INVALID_ID\);",
     r"{ let t = self.fsm.peer.term(); self.fsm.peer.raft_group.raft.become_follower(t, raft::INVALID_ID); }", 2),
]


def raft_tikv_edits(out):
    counts = [0] * len(RAFT_TIKV_SUBS)
    for d in ("components/raftstore/src", "components/raftstore-v2/src"):
        for r, _, fs in os.walk(os.path.join(out, d)):
            for f in fs:
                if not f.endswith(".rs"):
                    continue
                p = os.path.join(r, f)
                t = n = open(p).read()
                for i, (rx, rep, _) in enumerate(RAFT_TIKV_SUBS):
                    n, k = re.subn(rx, rep, n)
                    counts[i] += k
                if n != t:
                    open(p, "w").write(n)
    for (rx, _, want), k in zip(RAFT_TIKV_SUBS, counts):
        if (want is not None and k != want) or k == 0:
            sys.exit("raft edit %r: %d sites (expected %s)" % (rx[:50], k, want))
    print("raft edits in TiKV: %s sites" % counts)


def add_raft(repo, out):
    """B3 (perf.md §4): the raft-rs port, behind raft-rs's API (fork/raft_facade.rs), as the workspace's `raft`."""
    import make_raft
    make_raft.build(repo, os.path.join(out, RAFT_CRATE))
    p = os.path.join(out, "Cargo.toml")
    t = open(p).read()
    old = 'raft = { git = "https://github.com/tikv/raft-rs", branch = "master" }\n'
    if t.count(old) != 1:
        sys.exit("Cargo.toml: the raft patch line not found")
    t = t.replace(old, 'raft = { path = "%s" }  # [TiKV perf fork, B3] the verified port (perf.md §4)\n' % RAFT_CRATE)
    m = re.search(r"^\[workspace\]\n(?:.*\n)*?members = \[\n", t, re.M)
    if not m:
        sys.exit("Cargo.toml: workspace members not found")
    t = t[:m.end()] + '  "%s",\n' % RAFT_CRATE + t[m.end():]
    open(p, "w").write(t)
    raft_tikv_edits(out)


if __name__ == "__main__":
    main()

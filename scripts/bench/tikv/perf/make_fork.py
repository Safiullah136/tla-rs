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
scheduler, task and latch in place; `--step sched` (B1) adds the port's concurrent scheduler (§3.1).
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
# files of the port that stay TiKV's at each step (hand-written subsets, or the scheduler before --step sched)
KEEP_TIKV = {
    "core": {"storage/txn/scheduler.rs", "storage/txn/task.rs", "storage/txn/latch.rs"},
    "sched": set(),
}
# the surface modules the ported exec code calls (the rest of the surface, and the spec under `protocol`, are the
# verifier's: mounted for it only)
EXEC_SURFACE = {"core": {"host_types"}, "sched": {"host_types", "effects", "store"}}
# port-own modules of src/ports/tikv/storage/txn mounted at --step sched
SCHED_MODS = ["clatch", "sched_view", "sched_ghost", "sched_store"]
LIB_MOUNT = "\n// [TiKV perf fork] the port's own modules (docs/ghost-log/tikv/perf.md §3): the surface and the spec, ghost\n" \
            "// except what the ported code calls; the port-only helpers over the real crates\n" \
            "#[allow(dead_code, unused_imports, non_snake_case)]\npub mod surface;\n" \
            "#[cfg(verus_keep_ghost)]\n#[allow(dead_code, unused_imports, non_snake_case)]\npub mod protocol;\n" \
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
    if o.step == "sched":
        for m in SCHED_MODS:
            shutil.copy(os.path.join(port, "storage/txn", m + ".rs"), os.path.join(out, "src/storage/txn", m + ".rs"))
    for root in (os.path.join(out, "src/surface"), pdir) + ((os.path.join(out, "src/storage/txn"),) if o.step == "sched" else ()):
        for r, _, fs in os.walk(root):
            for f in fs:
                if f.endswith(".rs"):
                    q = os.path.join(r, f)
                    if root.endswith("storage/txn") and f[:-3] not in SCHED_MODS:
                        continue
                    text = open(q).read()
                    open(q, "w").write(cleanup(outside_verus_attrs(reverse(text, "tikv")), "tikv"))
    shutil.copy(os.path.join(here, "fork/surface_host_types.rs"), os.path.join(out, "src/surface/host_types.rs"))
    sm = os.path.join(out, "src/surface/mod.rs"); text = open(sm).read()
    text = re.sub(r"^(pub mod (\w+);)", lambda m: m.group(1) if m.group(2) in EXEC_SURFACE[o.step]
                  else "#[cfg(verus_keep_ghost)] " + m.group(1), text, flags=re.M)
    open(sm, "w").write(text)
    gated = ["crate::protocol"] + ["crate::surface::" + m for m in re.findall(r"#\[cfg\(verus_keep_ghost\)\] pub mod (\w+);", text)]
    shutil.copytree(os.path.join(here, "fork/fork_shims"), os.path.join(out, "src/fork_shims"))
    # the real concurrency manager gains the slot lock the port's split `with_lock` needs (trusted, see the file)
    kh = os.path.join(out, "components/concurrency_manager/src/key_handle.rs")
    text = open(kh).read() + open(os.path.join(here, "fork/concurrency_manager_slot.rs")).read()
    open(kh, "w").write(text)
    cl = os.path.join(out, "components/concurrency_manager/src/lib.rs"); text = open(cl).read()
    assert "key_handle::{KeyHandle, KeyHandleGuard}," in text
    open(cl, "w").write(text.replace("key_handle::{KeyHandle, KeyHandleGuard},", "key_handle::{KeyHandle, KeyHandleGuard, SlotLock},", 1))
    lib = os.path.join(out, "src/lib.rs")
    open(lib, "a").write(LIB_MOUNT)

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
        files += [os.path.join(out, "src/storage/txn", m + ".rs") for m in SCHED_MODS]
    print("ghost imports guarded: %d leaves in %d statements" % ghost_imports.guard(out, files, gated, port))
    print("fork written to %s (step %s)" % (out, o.step))


if __name__ == "__main__":
    main()

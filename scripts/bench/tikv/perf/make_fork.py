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
# port-own modules of src/ports/tikv/storage/txn mounted at --step sched
SCHED_MODS = ["clatch", "sched_view", "sched_ghost", "sched_store"]
LIB_MOUNT = "\n// [TiKV perf fork] the port's own modules (docs/ghost-log/tikv/perf.md §3): the surface and the spec, ghost\n" \
            "// except what the ported code calls; the port-only helpers over the real crates\n" \
            "#[allow(dead_code, unused_imports, non_snake_case)]\npub mod surface;\n" \
            "#[allow(dead_code, unused_imports, non_snake_case)]\npub mod protocol;\n" \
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
    conflicts, written, clog = [], 0, []
    for (orig, dest, crate) in seed.FILES:
        if crate not in ("tikv", "txn_types") or dest in keep:
            continue
        seed.seed((orig, dest, crate), True)
        s = open(os.path.join(sdir, dest)).read()
        p = open(os.path.join(port, dest)).read()
        t = open(os.path.join(tikv, orig)).read()
        base = outside_verus_attrs(reverse(s, crate))
        ours = outside_verus_attrs(reverse(p, crate))
        merged, n = merge3(ours, base, t, orig)
        if n:
            conflicts.append((orig, n))
            merged, dropped = take_port_side(merged)
            for line in dropped:
                clog.append("%s: tikv side dropped: %s" % (orig, line))
        open(tikv_dst(out, orig, crate), "w").write(merged)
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
                    open(q, "w").write(outside_verus_attrs(reverse(open(q).read(), "tikv")))
    shutil.copytree(os.path.join(here, "fork/fork_shims"), os.path.join(out, "src/fork_shims"))
    lib = os.path.join(out, "src/lib.rs")
    open(lib, "a").write(LIB_MOUNT)

    # vstd for the crates that now hold verus! code
    for toml in ("Cargo.toml", "components/txn_types/Cargo.toml"):
        q = os.path.join(out, toml); c = open(q).read()
        c = c.replace("[dependencies]\n", "[dependencies]\n" + VSTD + "  # [TiKV perf fork] the port's verus! code\n", 1)
        open(q, "w").write(c)

    # imports of ghost items: guarded for the plain build (smoltcp's fork script, generic over directories)
    dirs = [os.path.join(out, d) for d in ("src/storage", "src/surface", "src/protocol", "components/txn_types/src")]
    subprocess.run([sys.executable, os.path.join(repo, "scripts/bench/smoltcp/fork/fork_ghost_imports.py")] + dirs, check=True)
    print("fork written to %s (step %s)" % (out, o.step))


if __name__ == "__main__":
    main()

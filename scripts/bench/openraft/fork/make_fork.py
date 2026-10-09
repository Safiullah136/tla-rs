#!/usr/bin/env python3
"""[O6 fork] An openraft whose protocol code is the verified port (port-audit.md §13).

OUT/ws is a copy of the pinned workspace (third_party/openraft). In its `openraft` crate:
 (1) the port is mounted verbatim at `crate::ports::openraft`, with the RaftOR spec it names at
     `crate::protocol::RaftOR` and the set lemmas at `crate::common::collections` (as in the main crate);
 (2) every original file the port carries (scripts/port_openraft_modules.txt) is replaced by a glob
     re-export of the port's module, keeping the declarations of its children the port does not carry;
 (3) every other original file (the runtime: `RaftCore`, the replication streams, the state-machine
     worker, the storage helper, the `Raft` API, ...) is monomorphized to the port's type configuration
     `C` by the seed's own rule (scripts/port_seed_openraft.py `monomorphize`), except that the state
     machine `SM` stays generic where the runtime is generic over it (the port erased it only in its
     own types);
 (4) the adapter edits listed in ADAPT, each one at a call site whose shape the port changed;
 (5) in the port copy: `mod` declarations widened to `pub(crate)` and the lifted methods to
     `pub(crate)` (visibility only), the runtime shims mapped to the real crates (fork_shims), and the
     ghost-only imports guarded for a plain cargo build (fork_ghost_imports.py, from the Timely fork).
Usage: make_fork.py OUT
"""
import os, re, shutil, subprocess, sys

G = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(G, "../../../.."))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import port_seed_openraft as seed  # noqa: E402
from port_openraft_expansions import LIFTS  # noqa: E402

OUT = os.path.abspath(sys.argv[1])
WS = os.path.join(OUT, "ws")
F = os.path.join(WS, "openraft/src")
P = os.path.join(F, "ports/openraft")
ORIG = os.path.join(ROOT, "third_party/openraft/openraft/src")
PORT = os.path.join(ROOT, "src/ports/openraft")

os.makedirs(WS, exist_ok=True)
subprocess.check_call(["rsync", "-a", "--delete", "--exclude", "target", "--exclude", ".git",
                       os.path.join(ROOT, "third_party/openraft") + "/", WS + "/"])

# ---- (1) mount the port, the spec and the set lemmas ----
os.makedirs(os.path.join(F, "ports"), exist_ok=True)
shutil.copytree(PORT, P)
os.remove(os.path.join(P, "compose_bridge.rs"))
shutil.copytree(os.path.join(ROOT, "src/protocol/RaftOR"), os.path.join(F, "protocol/RaftOR"))
os.makedirs(os.path.join(F, "common/collections"), exist_ok=True)
shutil.copy(os.path.join(ROOT, "src/common/collections/sets.rs"), os.path.join(F, "common/collections/sets.rs"))
open(os.path.join(F, "ports/mod.rs"), "w").write("pub mod openraft;\n")
open(os.path.join(F, "protocol/mod.rs"), "w").write("#[allow(non_snake_case)]\npub mod RaftOR;\n")
open(os.path.join(F, "common/mod.rs"), "w").write("pub mod collections;\n")
open(os.path.join(F, "common/collections/mod.rs"), "w").write("pub mod sets;\n")

# ---- (5) the port copy: visibility, shims, ghost imports ----
n_vis = 0
for r, _, fs in os.walk(P):
    for f in fs:
        if not f.endswith(".rs"):
            continue
        p = os.path.join(r, f)
        s = open(p).read()
        s2, k = re.subn(r"^(\s*)mod (\w+);", r"\1pub(crate) mod \2;", s, flags=re.M)
        if k:
            n_vis += k
            open(p, "w").write(s2)
s = open(os.path.join(P, "core/protocol.rs")).read()
for k, name in LIFTS[("openraft", "core/raft_core.rs")]["items"]:
    if k == "method":
        s = re.sub(r"^    (pub\(super\) |pub\(crate\) )?fn %s\b" % name, "    pub(crate) fn %s" % name, s, flags=re.M)
open(os.path.join(P, "core/protocol.rs"), "w").write(s)
subprocess.check_call([sys.executable, os.path.join(G, "fork_shims.py"), P, F])
subprocess.check_call([sys.executable, os.path.join(G, "fork_ghost_imports.py"), P, os.path.join(F, "protocol/RaftOR")])
for r, _, fs in os.walk(os.path.join(F, "ports")):
    for f in fs:
        p = os.path.join(r, f)
        s = open(p).read()
        s2 = re.sub(r"^(\s*)#\[verifier::external\]\s*$", r"\1#[cfg_attr(verus_keep_ghost, verifier::external)]", s, flags=re.M)
        if s2 != s:
            open(p, "w").write(s2)

# ---- (2) the carried files become re-exports ----
carried = set()
for line in open(os.path.join(ROOT, "scripts/port_openraft_modules.txt")):
    line = line.strip()
    if line.startswith("openraft:"):
        carried.add(line[len("openraft:"):])

def modpath(rel):
    p = rel[:-3]
    if p.endswith("/mod"):
        p = p[:-4]
    return p.replace("/", "::")

def children(rel):
    """the child module files of `rel` in the original tree: (name, relpath)"""
    d = os.path.dirname(rel) if rel.endswith("mod.rs") else rel[:-3]
    out = []
    full = os.path.join(ORIG, d)
    if not os.path.isdir(full):
        return out
    for e in sorted(os.listdir(full)):
        if e.endswith(".rs") and e != "mod.rs":
            out.append((e[:-3], os.path.join(d, e)))
        elif os.path.isdir(os.path.join(full, e)) and os.path.exists(os.path.join(full, e, "mod.rs")):
            out.append((e, os.path.join(d, e, "mod.rs")))
    return out

MOD_DECL = re.compile(r"^\s*(?:#\[[^\]]*\]\s*)*(pub(?:\([a-z]+\))? )?mod (\w+);", re.M)
n_reexp = 0
for rel in sorted(carried):
    fp = os.path.join(F, rel)
    if not os.path.exists(fp):
        continue
    orig = open(fp).read()
    decl = {m.group(2): m.group(0).strip() for m in MOD_DECL.finditer(orig)}
    kept = []
    # the children the port leaves out (test modules, the std leader-id mode, test helpers) are not
    # needed by the runtime: none is kept
    body = "//! [O6 fork] The verified port's module (crate::ports::openraft::%s), re-exported.\n" % modpath(rel)
    body += "#![allow(unused_imports)]\n"
    body += "pub use crate::ports::openraft::%s::*;\n" % modpath(rel)
    for k in kept:
        body += k + "\n"
    open(fp, "w").write(body)
    n_reexp += 1

# ---- (3) the runtime, monomorphized to C (SM stays generic outside the port's own types) ----
PORT_SM_HEADS = {"Command", "CommandScheduler", "Engine", "EngineOutput", "FollowingHandler", "LeaderHandler",
                 "LogHandler", "ReplicationHandler", "SmSnapshotOf", "SnapshotDataOf", "SnapshotHandler",
                 "VoteHandler"}
C_ONLY = re.compile(r"^\s*C\s*(:\s*RaftTypeConfig\b.*)?$")
SM_ELEM = re.compile(r"^\s*SM\s*(=\s*\(\)|:\s*RaftStateMachine\b.*)?$")

def mono_rt(s):
    out = s; i = 0
    while True:
        k = out.find("<", i)
        if k < 0:
            break
        prev = out[k - 1] if k > 0 else " "
        if not (prev.isalnum() or prev == "_" or out[max(0, k - 2):k] == "::"):
            i = k + 1; continue
        j = seed._matching_gt(out, k)
        if j < 0:
            i = k + 1; continue
        head = re.search(r"([A-Za-z_][A-Za-z_0-9]*)(::)?$", out[:k])
        head = head.group(1) if head else ""
        inner = mono_rt(out[k + 1:j])
        parts = seed._split_top(inner)
        alias = re.search(r"[A-Za-z]Of(::)?$", out[:k]) is not None
        kept = [q for q in parts if not C_ONLY.match(q) and not (alias and q.strip() == "Self")
                and not (head in PORT_SM_HEADS and SM_ELEM.match(q))]
        if len(kept) != len(parts):
            if not kept and out[:k].endswith("PhantomData"):
                kept = ["()"]
            if not kept:
                pre = out[:k]
                if pre.endswith("::"):
                    pre = pre[:-2]
                out = pre + out[j + 1:]
                i = len(pre)
            else:
                ni = ", ".join(q.strip() for q in kept)
                out = out[:k + 1] + ni + out[j:]
                i = k + 1 + len(ni) + 1
        else:
            if inner != out[k + 1:j]:
                out = out[:k + 1] + inner + out[j:]
            i = k + 1 + len(inner) + 1
    return out

C_BOUND_LINE = re.compile(r"^\s*(where\s+)?C\s*:\s*RaftTypeConfig(<[^>]*>)?\s*,?\s*$")
C_BOUND_INLINE = re.compile(r"\s*\bwhere\s+C\s*:\s*RaftTypeConfig(<[^>]*>)?\s*,\s*")
C_BOUND_INLINE_END = re.compile(r"\s*\bwhere\s+C\s*:\s*RaftTypeConfig(<[^>]*>)?\s*(?=[{;]|$)")
C_BOUND_MID = re.compile(r"\bC\s*:\s*RaftTypeConfig(<[^>]*>)?\s*,\s*")

def monomorphize_rt(lines):
    out = []
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.strip().startswith("//"):
            out.append(line); i += 1; continue
        if C_BOUND_LINE.match(line):
            nxt = lines[i + 1].strip() if i + 1 < len(lines) else ""
            if out and out[-1].strip() == "where" and (nxt == "" or nxt[0] in "{;=}" or not re.match(r"^[A-Za-z_'(<]", nxt)):
                out.pop()
            i += 1
            continue
        new = C_BOUND_INLINE.sub(" where ", line)
        new = C_BOUND_INLINE_END.sub("", new)
        new = C_BOUND_MID.sub("", new)
        new = seed.C_ASSOC.sub(r"<C as crate::ports::openraft::RaftTypeConfig>::\1", new)
        new = new.replace("Responder<Self, T>", "Responder<T>")
        new = mono_rt(new)
        out.append(new)
        i += 1
    return out

n_mono = 0
for r, _, fs in os.walk(F):
    if r.startswith(os.path.join(F, "ports")) or r.startswith(os.path.join(F, "protocol")) or r.startswith(os.path.join(F, "common")):
        continue
    for f in fs:
        if not f.endswith(".rs"):
            continue
        p = os.path.join(r, f)
        rel = os.path.relpath(p, F)
        if rel in carried:
            continue
        s = open(p).read()
        lines = monomorphize_rt(s.split("\n"))
        if seed._names_c(lines):
            k = 0
            while k < len(lines) and (lines[k].startswith("//!") or lines[k].startswith("#![") or lines[k].strip() == ""):
                k += 1
            lines = lines[:k] + [seed.IMPORT_C] + lines[k:]
        t = "\n".join(lines)
        if t != s:
            open(p, "w").write(t)
            n_mono += 1

# ---- host shims of the port that are openraft's own code in the fork ----
# the configuration: openraft's `Config` (the port carries the slice of fields and accessors the Engine reads)
open(os.path.join(P, "config/mod.rs"), "w").write(
    "//! [O6 fork] openraft's own `Config` (the port carries the slice the Engine reads).\n"
    "pub use crate::config::Config;\npub(crate) mod runtime_config;\npub(crate) use runtime_config::RuntimeConfig;\n")
# the read-deadline notifier: openraft's (it spawns the timer task; the port's records the deadline)
shutil.copy(os.path.join(F, "core/linearizable_read/pending_read_deadline_notifier.rs"),
            os.path.join(P, "core/linearizable_read/pending_read_deadline_notifier.rs"))
subprocess.check_call([sys.executable, os.path.join(G, "fork_core.py"), F])
subprocess.check_call([sys.executable, os.path.join(G, "fork_slices.py"), F])
subprocess.check_call([sys.executable, os.path.join(G, "fork_adapt.py"), F])

# ---- lib.rs: the mounted modules ----
lib = os.path.join(F, "lib.rs")
s = open(lib).read()
s = s.replace("\npub mod testing;\n", "\n// [O6 fork] `testing` (the storage test suite, generic over C) is not built\n")
s = s.replace("#![deny(unused_qualifications)]", "#![allow(unused_qualifications)] // [O6 fork] the port and the monomorphized runtime name C's types by path")
s += "\n// [O6 fork] the verified port, the spec it names, and the set lemmas\npub mod ports;\npub mod protocol;\npub mod common;\n"
open(lib, "w").write(s)

# ---- Cargo.toml: vstd ----
ct = os.path.join(WS, "openraft/Cargo.toml")
s = open(ct).read()
s = s.replace("[dependencies]\n", "[dependencies]\nvstd = { git = \"https://github.com/verus-lang/verus.git\", rev = \"3cf18325f0fd0c3040fbdec8c0f2255c0504c91a\" }\n", 1)
open(ct, "w").write(s)

print(f"fork: {F}\n  port mod decls widened: {n_vis}; carried files re-exported: {n_reexp}; runtime files monomorphized: {n_mono}")

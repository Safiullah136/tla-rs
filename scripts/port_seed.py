#!/usr/bin/env python3
"""Seed src/ports/raftrs/<file> from the pinned raft-rs original.

The ONLY edits applied are import re-anchoring (the port lives inside a
larger crate, so `crate::` means something else) and redirecting the
external crates raft-rs depends on to src/ports/raftrs/shims.rs. Every
rewritten line is counted and printed; the counts go into the audit
ledger (docs/ghost-log/raftrs/port-audit.md §4) under class T9-import.

Usage: scripts/port_seed.py [module ...]   (default: all mapped modules)
A module that already has body content is NOT overwritten unless --force.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIG = os.path.join(ROOT, "third_party/raft-rs/src")
PORT = os.path.join(ROOT, "src/ports/raftrs")
ANCHOR = "crate::ports::raftrs"

MODULES = [
    "raft.rs", "raft_log.rs", "log_unstable.rs", "raw_node.rs", "storage.rs",
    "tracker.rs", "tracker/progress.rs", "tracker/inflights.rs", "tracker/state.rs",
    "quorum.rs", "quorum/majority.rs", "quorum/joint.rs",
    "config.rs", "errors.rs", "status.rs", "util.rs",
    "read_only.rs", "confchange.rs", "confchange/changer.rs", "confchange/restore.rs",
]

# (regex, replacement, ledger tag)
RULES = [
    (re.compile(r"\bcrate::"), ANCHOR + "::", "crate-root re-anchor"),
    # External crates raft-rs depends on -> shims.rs (use lines and inline paths alike).
    (re.compile(r"(?<!shims::)\bslog::"), ANCHOR + "::shims::slog::", "slog -> shim"),
    (re.compile(r"(?<!shims::)\braft_proto::"), ANCHOR + "::shims::raft_proto::", "raft_proto -> shim"),
    (re.compile(r"(?<!shims::)\brand::"), ANCHOR + "::shims::rand::", "rand -> shim"),
    (re.compile(r"(?<!shims::)\bfail::"), ANCHOR + "::shims::fail::", "fail -> shim"),
    # std::cmp::{min,max} have no vstd spec; shims::cmp supplies contracted
    # replacements and re-exports Ordering, so `cmp::` bodies stay verbatim.
    (re.compile(r"^(\s*)use std::cmp;"), r"\1use " + ANCHOR + "::shims::cmp;", "std::cmp -> shim"),
    (re.compile(r"\bstd::cmp::(min|max)\("), ANCHOR + r"::shims::cmp::\1(", "std::cmp::min/max -> shim"),
    # `warn` cannot be imported by `use` (built-in attribute name clash); mod.rs
    # defines it textually, so drop it from slog import lists.
    (re.compile(r"(use .*shims::slog::\{[^}]*), warn\}"), r"\1}", "warn dropped from import"),
    (re.compile(r"^\s*use .*shims::slog::warn;\n"), "", "warn import line dropped"),
]

def header(orig):
    return (f"//! Port of raft-rs `src/{orig}` (pinned: third_party/raft-rs.lock).\n"
            f"//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);\n"
            f"//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.\n"
            f"//! Measure against the original with scripts/port_diff.sh.\n\n")

def seed(mod, force):
    src = os.path.join(ORIG, mod)
    dst = os.path.join(PORT, mod)
    if not os.path.exists(src):
        print(f"{mod}: original missing"); return
    if os.path.exists(dst) and not force:
        body = [l for l in open(dst) if not l.startswith("//!") and l.strip()]
        if body and not all(l.startswith("pub mod ") for l in body):
            print(f"{mod}: already has a body, skipped (use --force)"); return
    counts = {}
    out = []
    for line in open(src):
        new = line
        for rx, rep, tag in RULES:
            if rx.search(new):
                new2 = rx.sub(rep, new)
                if new2 != new:
                    counts[tag] = counts.get(tag, 0) + 1
                    new = new2
        out.append(new)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, "w") as f:
        f.write(header(mod))
        f.writelines(out)
    total = sum(counts.values())
    detail = ", ".join(f"{v} {k}" for k, v in sorted(counts.items()))
    print(f"{mod}: {len(out)} lines, {total} import lines re-anchored ({detail})")

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    force = "--force" in sys.argv
    for m in (args or MODULES):
        seed(m if m.endswith(".rs") else m + ".rs", force)

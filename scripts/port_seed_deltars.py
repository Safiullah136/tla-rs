#!/usr/bin/env python3
"""Seed the delta-rs port (docs/ghost-log/delta-rs/port-audit.md): copy the carried part of each original file from
the pinned checkout (third_party/delta-rs, scripts/fetch_deltars.sh) into src/ports/deltars/. A port file that
already exists is left alone unless --force: the port is the seed plus the hand edits that port-audit.md registers.

The carried part of a file is a list of 1-based inclusive line ranges of the original; test modules and the
pieces of transaction/mod.rs outside the commit path are not carried.

  scripts/port_seed_deltars.py           # seed missing files
  scripts/port_seed_deltars.py --force   # reseed every file (drops hand edits)
  scripts/port_seed_deltars.py --force kernel/transaction/mod.rs   # reseed the files named
"""
import os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
UPSTREAM = os.path.join(ROOT, "third_party", "delta-rs")
PORT = os.path.join(ROOT, "src", "ports", "deltars")

# port path -> (original path, carried line ranges)
FILES = {
    "kernel/transaction/conflict_checker.rs": ("crates/core/src/kernel/transaction/conflict_checker.rs", [(1, 741)]),
    "kernel/transaction/protocol.rs": ("crates/core/src/kernel/transaction/protocol.rs", [(1, 351)]),
    "kernel/transaction/mod.rs": ("crates/core/src/kernel/transaction/mod.rs",
                                  [(171, 223), (302, 313), (538, 545), (626, 720), (778, 1047)]),
    "logstore/committer.rs": ("crates/core/src/logstore/committer.rs", [(1, 182)]),
}


def original_lines(rel):
    path = os.path.join(UPSTREAM, FILES[rel][0])
    return open(path).read().split("\n")


def carried_lines(rel, _cache=None):
    lines = original_lines(rel)
    out = []
    for lo, hi in FILES[rel][1]:
        out.extend(lines[lo - 1:hi])
    while out and out[-1] == "":
        out.pop()
    return out


def header(rel):
    src, ranges = FILES[rel]
    r = ", ".join(f"{lo}-{hi}" for lo, hi in ranges)
    return f"//! [DL1] Port of delta-rs `{src}` (lines {r}) at the pin of third_party/delta-rs.lock.\n" \
           f"//! Edits are marked `[port, T..]` and registered in docs/ghost-log/delta-rs/port-audit.md.\n"


def main():
    force = "--force" in sys.argv
    named = [a for a in sys.argv[1:] if not a.startswith("--")]
    for rel in FILES:
        if named and rel not in named:
            continue
        dst = os.path.join(PORT, rel)
        if os.path.exists(dst) and not force:
            print(f"keep  {rel}")
            continue
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(dst, "w") as f:
            f.write(header(rel) + "\n" + "\n".join(carried_lines(rel)) + "\n")
        print(f"seed  {rel}")


if __name__ == "__main__":
    main()

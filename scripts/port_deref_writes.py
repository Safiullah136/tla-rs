#!/usr/bin/env python3
"""T4-b: spell DerefMut write-through sites explicitly.

raft-rs reaches RaftCore's fields from `Raft` through Deref/DerefMut. Verus
models reads through `Deref` precisely but not writes through `DerefMut`, so
the port drops `impl DerefMut` (T4-a) and rewrites exactly the sites rustc
then rejects (E0594 cannot assign / E0596 cannot borrow as mutable) from
`self.<field>` to `self.r.<field>` -- the spelling raft-rs itself already
uses in 45 places. Nothing else is touched; the site list is rustc's.

Runs `cargo check --message-format=json` in the scratch harness given as
argv[1] and edits src/ports/raftrs in place; prints the count per file.
"""
import json, os, subprocess, sys, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
harness = sys.argv[1]
cargo = "/tmp/verus-test/rustup/toolchains/1.97.1-x86_64-unknown-linux-gnu/bin/cargo"

total = collections.Counter()
for wave in range(10):
    env = dict(os.environ)
    env["PATH"] = os.path.dirname(cargo) + ":" + env.get("PATH", "")
    out = subprocess.run([cargo, "check", "--message-format=json"], cwd=harness,
                         capture_output=True, text=True, env=env).stdout
    sites = collections.defaultdict(set)
    for line in out.splitlines():
        try:
            m = json.loads(line)
        except ValueError:
            continue
        if m.get("reason") != "compiler-message":
            continue
        msg = m["message"]
        code = (msg.get("code") or {}).get("code")
        if code not in ("E0594", "E0596"):
            continue
        for sp in msg["spans"]:
            if sp["is_primary"]:
                sites[sp["file_name"]].add((sp["line_start"], sp["column_start"]))
    if not sites:
        break
    for fname, locs in sites.items():
        lines = open(fname).read().split("\n")
        # right-to-left within a line so earlier columns stay valid
        for (ln, col) in sorted(locs, reverse=True):
            s = lines[ln - 1]
            i = col - 1
            # The span starts at the receiver (`self.x`, `&mut self.x`, or a
            # local such as `raft.x` in raw_node.rs). Insert `r.` after the
            # receiver's first `.`; rustfmt may put that `.` on the next line.
            j = s.find(".", i)
            if j == -1:
                nxt = lines[ln]
                k = nxt.find(".")
                assert k != -1 and not nxt.startswith(".r.", k), (fname, ln + 1, nxt)
                lines[ln] = nxt[:k + 1] + "r." + nxt[k + 1:]
            else:
                assert not s.startswith(".r.", j), (fname, ln, col, s)
                lines[ln - 1] = s[:j + 1] + "r." + s[j + 1:]
            total[os.path.relpath(fname, ROOT)] += 1
        open(fname, "w").write("\n".join(lines))
for f, n in sorted(total.items()):
    print(f"{f}: {n} write-through sites -> self.r.")
print("total", sum(total.values()))

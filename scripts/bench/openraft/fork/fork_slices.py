#!/usr/bin/env python3
"""[O6 fork] One definition for the items the port carries as slices of a host file.

The port copies a few items out of host files (TO1 slices: the error types the Engine returns, the
read handle, the reply channels' aliases, `ReadPolicy`, `StreamAppendResult`). In the fork the host
file is compiled too, so each such item would exist twice. The host file keeps everything else and
re-exports the port's item; the port's item is the one the verified code builds. The one exception is
`metrics::SerdeInstant`, a host type the port copies bare (no impls): the port's copy re-exports the
host's. Usage: fork_slices.py FORK_SRC"""
import os, re, sys

F = sys.argv[1]
P = os.path.join(F, "ports/openraft")
SLICES = ["errors/mod.rs", "raft/mod.rs", "raft/linearizable_read/linearizer.rs", "core/raft_msg/mod.rs",
          "raft/stream_append.rs"]

HEAD = re.compile(r"^(pub(?:\([a-z]+\))? )?(struct|enum|type|trait|fn|union) (\w+)")
IMPL = re.compile(r"^(?:unsafe )?impl\b(?:<[^>]*>)?\s*(.*?)\s*(?:where\b.*)?\{?\s*$")

def last(seg):
    seg = re.sub(r"<.*", "", seg.strip())
    return seg.split("::")[-1].strip()

def impl_key(h):
    h = re.sub(r"^(?:unsafe )?impl\s*", "", h)
    if h.startswith("<"):
        d = 0
        for i, c in enumerate(h):
            d += (c == "<") - (c == ">")
            if d == 0:
                h = h[i + 1:]; break
    h = re.split(r"\bwhere\b|\{", h)[0]
    if " for " in h:
        t, ty = h.split(" for ", 1)
        return ("impl", last(t), last(ty))
    return ("impl", "", last(h))

def items(lines):
    """top-level items: (key, start, end, vis, name)"""
    out = []
    i = 0
    while i < len(lines):
        l = lines[i]
        m = HEAD.match(l)
        key = None
        if m:
            key = ("def", m.group(3)); vis = m.group(1) or ""; name = m.group(3)
        elif re.match(r"^(unsafe )?impl\b", l):
            key = impl_key(l); vis = ""; name = None
        if key is None:
            i += 1; continue
        s = i
        while s > 0 and lines[s - 1].strip() != "" and not lines[s - 1].startswith(("#![", "//!", "use ", "pub use", "pub(crate) use", "mod ", "pub mod", "pub(crate) mod")) \
                and not lines[s - 1].rstrip().endswith(("}", ";")):
            s -= 1
        d = 0; j = i; seen = False
        while j < len(lines):
            d += lines[j].count("{") - lines[j].count("}")
            if "{" in lines[j]:
                seen = True
            if (seen and d == 0) or (not seen and lines[j].rstrip().endswith(";")):
                break
            j += 1
        out.append((key, s, j, vis, name))
        i = j + 1
    return out

def modpath(rel):
    p = rel[:-3]
    if p.endswith("/mod"):
        p = p[:-4]
    return p.replace("/", "::")

total = 0
for rel in SLICES:
    hp = os.path.join(F, rel); pp = os.path.join(P, rel)
    h = open(hp).read().split("\n"); pl = open(pp).read().split("\n")
    pitems = items(pl)
    pkeys = {k for k, *_ in pitems if not (k[0] == "impl" and k[1] == "")}
    pinherent = {}
    for k, s_, e_, *_ in pitems:
        if k[0] == "impl" and k[1] == "":
            for l in pl[s_:e_ + 1]:
                m = re.match(r"^    (?:pub(?:\([a-z]+\))? )?(?:const )?fn (\w+)", l)
                if m:
                    pinherent.setdefault(k[2], set()).add(m.group(1))
    drop = [(k, s, e, v, n) for (k, s, e, v, n) in items(h) if k in pkeys]
    keep = h[:]
    for k, s, e, v, n in sorted(drop, key=lambda x: -x[1]):
        del keep[s:e + 1]
    # the host's inherent impls of a port-owned type keep their other methods
    for k, s_, e_, v, n in sorted(items(keep), key=lambda x: -x[1]):
        if k[0] == "impl" and k[1] == "" and k[2] in pinherent:
            blk = keep[s_:e_ + 1]
            j = 0; nb = []
            while j < len(blk):
                m = re.match(r"^    (?:pub(?:\([a-z]+\))? )?(?:async )?(?:const )?fn (\w+)", blk[j])
                if m and m.group(1) in pinherent[k[2]]:
                    a = j
                    while nb and nb[-1].strip().startswith(("///", "#[")):
                        nb.pop()
                    d = 0; seen = False
                    while j < len(blk):
                        d += blk[j].count("{") - blk[j].count("}")
                        seen = seen or "{" in blk[j]
                        if seen and d == 0:
                            break
                        j += 1
                    j += 1
                    continue
                nb.append(blk[j]); j += 1
            keep[s_:e_ + 1] = nb
    reexp = [(v, n) for (k, s, e, v, n) in drop if n]
    add = ["", "// [O6 fork] the items the verified port carries (its slice of this file), re-exported"]
    for v, n in reexp:
        add.append(f"{v or 'pub(crate) '}use crate::ports::openraft::{modpath(rel)}::{n};")
    open(hp, "w").write("\n".join(keep + add) + "\n")
    total += len(drop)
    print(f"  {rel}: {len(drop)} items now the port's ({', '.join(n for _, n in reexp)})")

open(os.path.join(P, "metrics/mod.rs"), "w").write(
    "//! [O6 fork] openraft's own `SerdeInstant` (the port copies the bare struct for the alias module).\n"
    "pub use crate::metrics::SerdeInstant;\n")
print(f"fork slices: {total} host items replaced by the port's; port metrics::SerdeInstant -> the host's")

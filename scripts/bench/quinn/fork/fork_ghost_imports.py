"""[Q6 fork] Guard imports of ghost items for a plain `cargo build` (Verus erases spec / proof items outside
verification, so a `use` naming one fails): every `use` leaf that names only a spec / proof item moves to a
`#[cfg(verus_only)] use` (the guard Verus's docs prescribe). After libp2p-kad's (scripts/bench/libp2p-kad/fork).
Ghost names are collected from SCAN_DIRS (the fork's crate, the port's support files); only REWRITE files change.
Leaves under `crate::support_specs`, `crate::ports::raftrs` (not in the fork) and `vstd::` (but the prelude) are ghost.
Usage: fork_ghost_imports.py CRATE_SRC SCAN_DIR[,SCAN_DIR...] FILE..."""
import sys, re, os
crate, scan, rewrite = sys.argv[1], sys.argv[2].split(","), sys.argv[3:]
scan_files = [d for d in scan if os.path.isfile(d)] + [os.path.join(r, f) for d in [crate] + [x for x in scan if os.path.isdir(x)]
                                                   for r, _, fs in os.walk(d) for f in fs if f.endswith(".rs")]
G = re.compile(r"\b(?:spec\s+fn|proof\s+fn|spec\s+const)\s+([A-Za-z_][A-Za-z_0-9]*)")
E = re.compile(r"(?<!spec )(?<!proof )\bfn\s+([A-Za-z_][A-Za-z_0-9]*)|\b(?:struct|enum|trait|type|mod|const|static|union)\s+([A-Za-z_][A-Za-z_0-9]*)|macro_rules!\s*([A-Za-z_][A-Za-z_0-9]*)")
ghost, execs = set(), set()
for p in scan_files:
    s = open(p).read()
    for m in G.finditer(s): ghost.add(m.group(1))
    for m in E.finditer(s):
        pre = s[max(0, m.start()-12):m.start()]
        if m.group(1) and re.search(r"(spec|proof)\s*$", pre): continue
        n = m.group(1) or m.group(2) or m.group(3)
        if n: execs.add(n)
only_ghost = ghost - execs

def split_top(s):
    out, depth, cur = [], 0, ""
    for c in s:
        if c == "," and depth == 0: out.append(cur); cur = ""; continue
        if c == "{": depth += 1
        if c == "}": depth -= 1
        cur += c
    if cur.strip(): out.append(cur)
    return [x.strip() for x in out if x.strip()]

def flatten(prefix, tree):
    tree = tree.strip()
    m = re.match(r"^(.*?)::\{(.*)\}$", tree, re.S)
    if m:
        base = (prefix + "::" if prefix else "") + m.group(1).strip()
        return [leaf for t in split_top(m.group(2)) for leaf in flatten(base, t)]
    if tree.startswith("{") and tree.endswith("}"):
        return [leaf for t in split_top(tree[1:-1]) for leaf in flatten(prefix, t)]
    return [((prefix + "::" if prefix else "") + tree)]

def leaf_name(path):
    return re.sub(r"\s+as\s+\w+$", "", path).split("::")[-1].strip()

# by path as well: a leaf `crate::<mods>::name` whose module file defines `name` only as a spec / proof item is ghost,
# whatever other files call `name` (as kad's)
ghost_in, exec_in = {}, {}
for p in scan_files:
    s0 = open(p).read()
    ghost_in[os.path.abspath(p)] = set(m.group(1) for m in G.finditer(s0))
    ex = set()
    for m in E.finditer(s0):
        pre = s0[max(0, m.start()-12):m.start()]
        if m.group(1) and re.search(r"(spec|proof)\s*$", pre): continue
        n = m.group(1) or m.group(2) or m.group(3)
        if n: ex.add(n)
    exec_in[os.path.abspath(p)] = ex

def ghost_by_path(leaf):
    q = re.sub(r"\s+as\s+\w+$", "", leaf).strip().split("::")
    if len(q) < 3 or q[0] != "crate": return False
    mods, name = q[1:-1], q[-1]
    for f in (os.path.join(os.path.abspath(crate), *mods) + ".rs", os.path.join(os.path.abspath(crate), *mods, "mod.rs")):
        if f in ghost_in:
            return name in ghost_in[f] and name not in exec_in[f]
    return False

def is_ghost(l):
    l = l.strip()
    if ghost_by_path(l): return True
    if l.startswith("vstd::") and not l.startswith("vstd::prelude"): return True
    if l.startswith("crate::support_specs") or l.startswith("crate::ports::raftrs"): return True
    return leaf_name(l) in only_ghost

USE = re.compile(r"^(\s*)(pub(?:\([^)]*\))?\s+)?use\s+([^;]+);", re.M)
moved = 0
for p in rewrite:
    s = open(p).read(); out = []; last = 0; changed = False
    for m in USE.finditer(s):
        ind, vis, tree = m.group(1), m.group(2) or "", m.group(3)
        if "*" in tree and "{" not in tree and not is_ghost(tree): continue
        leaves = flatten("", tree)
        g = [l for l in leaves if is_ghost(l)]
        if not g: continue
        k = [l for l in leaves if l not in g]
        rep = ""
        if k: rep += ind + vis + "use {" + ", ".join(k) + "};"
        rep += ("\n" if k else "") + ind + "#[cfg(verus_only)] " + vis + "use {" + ", ".join(g) + "};"
        out.append(s[last:m.start()]); out.append(rep); last = m.end(); changed = True; moved += len(g)
    if changed:
        out.append(s[last:]); open(p, "w").write("".join(out))
print("ghost-only names:", len(only_ghost), "; leaves guarded:", moved)

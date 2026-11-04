"""[K5 fork] Guard imports of ghost items for a plain `cargo build` (Verus erases spec / proof
items outside verification, so a `use` naming one fails): every `use` leaf that names only a
spec / proof item moves to a `#[cfg(verus_only)] use` (the guard Verus's docs prescribe).
Usage: fork_ghost_imports.py DIR..."""
import sys, re, os
dirs = sys.argv[1:]
files = [os.path.join(r, f) for d in dirs for r, _, fs in os.walk(d) for f in fs if f.endswith(".rs")]
ghost, execs = set(), set()
G = re.compile(r"\b(?:spec\s+fn|proof\s+fn|spec\s+const)\s+([A-Za-z_][A-Za-z_0-9]*)")
E = re.compile(r"(?<!spec )(?<!proof )\bfn\s+([A-Za-z_][A-Za-z_0-9]*)|\b(?:struct|enum|trait|type|mod|const|static|union)\s+([A-Za-z_][A-Za-z_0-9]*)|macro_rules!\s*([A-Za-z_][A-Za-z_0-9]*)")
for p in files:
    s = open(p).read()
    for m in G.finditer(s): ghost.add(m.group(1))
    for m in E.finditer(s):
        pre = s[max(0, m.start()-12):m.start()]
        if m.group(1) and re.search(r"(spec|proof)\s*$", pre): continue
        n = m.group(1) or m.group(2) or m.group(3)
        if n: execs.add(n)
only_ghost = ghost - execs

# [perf] by path as well: a leaf `crate::<mods>::name` whose module file defines `name` only as a spec / proof item is
# ghost, whatever other files call `name` (`pending`, `sorted`, `remove` are exec names elsewhere)
ghost_in, exec_in = {}, {}
for p in files:
    s0 = open(p).read()
    ghost_in[os.path.abspath(p)] = set(m.group(1) for m in G.finditer(s0))
    ex = set()
    for m in E.finditer(s0):
        pre = s0[max(0, m.start()-12):m.start()]
        if m.group(1) and re.search(r"(spec|proof)\s*$", pre): continue
        n = m.group(1) or m.group(2) or m.group(3)
        if n: ex.add(n)
    exec_in[os.path.abspath(p)] = ex
CRATE = os.path.abspath(dirs[0]) if dirs else None

def ghost_by_path(leaf):
    q = re.sub(r"\s+as\s+\w+$", "", leaf).strip().split("::")
    if CRATE is None or len(q) < 3 or q[0] != "crate": return False
    mods, name = q[1:-1], q[-1]
    for f in (os.path.join(CRATE, *mods) + ".rs", os.path.join(CRATE, *mods, "mod.rs")):
        if f in ghost_in:
            return name in ghost_in[f] and name not in exec_in[f]
    return False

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
    p = re.sub(r"\s+as\s+\w+$", "", path)
    return p.split("::")[-1].strip()

USE = re.compile(r"^(\s*)(pub(?:\([^)]*\))?\s+)?use\s+([^;]+);", re.M)
moved_total = 0
spec_traits = set()  # vstd spec traits imported by name (their impls are guarded below)
for p in files:
    s = open(p).read(); out = []; last = 0; changed = False
    for m in USE.finditer(s):
        ind, vis, tree = m.group(1), m.group(2) or "", m.group(3)
        if "*" in tree and "{" not in tree: continue
        leaves = flatten("", tree)
        if tree.strip().startswith("vstd::std_specs"):
            g = list(leaves)
            spec_traits.update(leaf_name(l) for l in g)
        else:
            g = [l for l in leaves if leaf_name(l) in only_ghost
                 or (l.strip().startswith("vstd::") and re.match(r"(lemma|axiom)_", leaf_name(l)))
                 or (l.strip().startswith("crate::protocol::Kademlia") and leaf_name(l) in ghost)
                 or ghost_by_path(l)]
        if not g: continue
        k = [l for l in leaves if l not in g]
        rep = ""
        if k: rep += ind + vis + "use {" + ", ".join(k) + "};"
        rep += ("\n" if k else "") + ind + "#[cfg(verus_only)] " + vis + "use {" + ", ".join(g) + "};"
        out.append(s[last:m.start()]); out.append(rep); last = m.end(); changed = True; moved_total += len(g)
    if changed:
        out.append(s[last:]); open(p, "w").write("".join(out))
# impls of vstd's spec traits exist under Verus only
names = "|".join(sorted(re.escape(n) for n in spec_traits if n[:1].isupper())) or "$^"
IMPL = re.compile(r"^([ \t]*)(impl\b[^\n{]*(?:vstd::std_specs::|\b(?:" + names + r")\s+for\b)[^\n{]*\{)", re.M)
n_impl = 0
for p in files:
    s = open(p).read()
    t, k = IMPL.subn(lambda m: m.group(1) + "#[cfg(verus_keep_ghost)]\n" + m.group(1) + m.group(2), s)
    if k:
        open(p, "w").write(t); n_impl += k
print("spec-trait impls guarded:", n_impl)
print("ghost-only names:", len(only_ghost), "; leaves guarded:", moved_total)

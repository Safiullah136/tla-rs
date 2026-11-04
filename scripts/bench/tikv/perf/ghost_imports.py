"""[TiKV perf fork] Guard the imports of ghost items for a plain cargo build, path by path.

Verus erases spec and proof items (and tracked structs) outside verification, so a `use` naming one fails to resolve
in the fork. smoltcp's fork guards a leaf when its NAME is ghost-only anywhere (fork_ghost_imports.py); in TiKV's tree
many names are both (`couple` a module and a spec fn, a spec const beside an exec one), so here a leaf is resolved to
the module file it names and guarded when (a) that module is verifier-only in the fork (the spec under `protocol`, the
surface modules no exec code calls), or (b) that file defines the name only as a ghost item. A leaf that cannot be
resolved, or is defined as an exec item there, is kept. A guarded leaf moves to `#[cfg(verus_keep_ghost)] use ..;`.
"""
import os, re

# spec and proof items (Verus keeps datatypes, ghost and tracked ones too, in the plain build: they can appear inside
# `Ghost<..>` / `Tracked<..>`, so an import of one stays)
GHOST_DEF = r"(?:(?:open|closed|uninterp|broadcast|pub(?:\([^)]*\))?)\s+)*(?:spec|proof)\s+(?:fn|const)\s+{n}\b|\baxiom\s+fn\s+{n}\b"
EXEC_DEF = r"(?<!spec )(?<!proof )(?<!tracked )\b(?:fn|struct|enum|trait|type|mod|const|static|union)\s+{n}\b|macro_rules!\s*{n}\b|\bpub\s+use\b[^;]*\b{n}\b[^;]*;"
USE = re.compile(r"^([ \t]*)((?:#\[[^\]]*\]\s*)*)((?:pub(?:\([^)]*\))?\s+)?)use\s+([^;]*);", re.M)


def split_top(s):
    out, depth, cur = [], 0, ""
    for c in s:
        if c == "," and depth == 0:
            out.append(cur); cur = ""; continue
        if c == "{": depth += 1
        if c == "}": depth -= 1
        cur += c
    if cur.strip():
        out.append(cur)
    return [x.strip() for x in out if x.strip()]


def flatten(prefix, tree):
    tree = re.sub(r"\s+", " ", tree).strip()
    m = re.match(r"^(.*?)::\{(.*)\}$", tree, re.S)
    if m:
        base = (prefix + "::" if prefix else "") + m.group(1).strip()
        return [leaf for t in split_top(m.group(2)) for leaf in flatten(base, t)]
    if tree.startswith("{") and tree.endswith("}"):
        return [leaf for t in split_top(tree[1:-1]) for leaf in flatten(prefix, t)]
    return [(prefix + "::" if prefix else "") + tree]


class Index:
    """Module path -> file, for the tikv crate (crate::..) and txn_types (txn_types::.. / crate:: inside it); and, for
    the names the port added to a crate the fork takes from TiKV (tikv_kv), the port's own module as the source."""

    def __init__(self, out, port=None, roots=None):
        self.files = {}
        self.port = port
        if roots is None:
            roots = [("crate", os.path.join(out, "src")), ("txn_types", os.path.join(out, "components/txn_types/src"))]
            if port:
                roots.append(("tikv_kv", os.path.join(port, "storage/kv")))
        for crate, root in roots:
            for r, _, fs in os.walk(root):
                for f in fs:
                    if not f.endswith(".rs"):
                        continue
                    rel = os.path.relpath(os.path.join(r, f), root)[:-3].split(os.sep)
                    if rel[-1] in ("mod", "lib"):
                        rel = rel[:-1]
                    self.files[tuple([crate] + rel)] = os.path.join(r, f)
        self.text = {}

    def read(self, p):
        if p not in self.text:
            self.text[p] = open(p).read()
        return self.text[p]


def module_of(index, path):
    """The (crate, ..) module key a file path stands for."""
    for k, v in index.files.items():
        if v == path:
            return k
    return None


def resolve(index, here, leaf, crate_name):
    """(module key, item name) a use leaf names, or None."""
    leaf = re.sub(r"\s+as\s+\w+$", "", leaf).strip()
    if leaf.endswith("::*") or leaf.endswith("self") or leaf == "*":
        return None
    parts = [p for p in leaf.split("::") if p]
    if not parts:
        return None
    if parts[0] == "crate":
        mod = [crate_name]
    elif parts[0] == "self":
        mod = list(here)
    elif parts[0] == "super":
        mod = list(here)
        while parts and parts[0] == "super":
            mod = mod[:-1]; parts = parts[1:]
        parts = ["_"] + parts
    elif parts[0] in ("txn_types", "tikv_kv"):
        mod = [parts[0]]
    elif tuple(list(here) + [parts[0]]) in index.files:   # a path relative to this module (edition 2018)
        mod = list(here); parts = ["_"] + parts
    else:
        return None
    path, name = parts[1:-1], parts[-1]
    key = tuple(mod + path)
    while key not in index.files and len(key) > 1:   # a nested inline module or an item path: the nearest file
        key = key[:-1]
    return (key, name) if key in index.files else None


GATED_ATTR = re.compile(r"#\[cfg\((?:verus_keep_ghost|verus_only)\)\]\s*(?:pub(?:\([^)]*\))?\s+)?use\b[^;]*;")


def is_ghost(index, gated, here, leaf, crate_name, depth=0):
    flat = re.sub(r"\s+as\s+\w+$", "", leaf).strip()
    if flat.startswith("vstd::std_specs"):   # vstd's specifications of std exist only under the verifier
        return True
    if crate_name == "crate":
        for g in gated:
            if flat == g or flat.startswith(g + "::"):
                return True
    r = resolve(index, here, leaf, crate_name)
    if not r:
        return False
    key, name = r
    text = index.read(index.files[key])
    n = re.escape(name)
    # a port-only helper the fork's `fork_shims::X` does not define: ghost when the port's shim of X defines it so
    if key[:2] == ("crate", "fork_shims") and len(key) == 3 and index.port and not re.search(
            r"\b(?:fn|struct|enum|trait|type|const|static)\s+%s\b" % n, text):
        shim = os.path.join(index.port, "shims", key[2] + ".rs")
        if not os.path.exists(shim):
            shim = os.path.join(index.port, "shims", key[2], "mod.rs")
        if os.path.exists(shim):
            return bool(re.search(GHOST_DEF.format(n=n), index.read(shim)))
    if re.search(GHOST_DEF.format(n=n), text):
        return not re.search(EXEC_DEF.format(n=n), text)
    if re.search(r"(?<!spec )(?<!proof )(?<!tracked )\b(?:fn|struct|enum|trait|type|mod|const|static|union)\s+%s\b|macro_rules!\s*%s\b" % (n, n), text):
        return False
    # a re-export: ghost when every `pub use` naming it is verifier-only, or what it names is ghost
    uses = [m.group(0) for m in re.finditer(r"(?:#\[[^\]]*\]\s*)?(?:pub(?:\([^)]*\))?\s+)use\b[^;]*\b%s\b[^;]*;" % n, text)]
    if uses:
        if all(GATED_ATTR.match(u) for u in uses):
            return True
        if depth < 4:
            for u in uses:
                if GATED_ATTR.match(u):
                    continue
                tree = re.sub(r"^(?:#\[[^\]]*\]\s*)?(?:pub(?:\([^)]*\))?\s+)use\s+", "", u).rstrip(";")
                for l in flatten("", tree):
                    if re.search(r"(?:^|::)%s(?:\s+as\s+\w+)?$" % n, l) or re.search(r"\bas\s+%s$" % n, l):
                        return is_ghost(index, gated, key, l, key[0], depth + 1)
        return False
    # through a glob re-export (`pub use a::{b::*, c::*};`): ghost when the module that defines it there says so
    if depth < 4:
        for u in re.finditer(r"(?:#\[[^\]]*\]\s*)?pub(?:\([^)]*\))?\s+use\s+([^;]*\*[^;]*);", text):
            if GATED_ATTR.match(u.group(0)):
                continue
            for l in flatten("", u.group(1)):
                if not l.endswith("::*"):
                    continue
                cand = l[:-3] + "::" + name
                r2 = resolve(index, key, cand, key[0])
                if not r2:
                    continue
                t2 = index.read(index.files[r2[0]])
                if re.search(GHOST_DEF.format(n=n), t2) or re.search(EXEC_DEF.format(n=n), t2):
                    return is_ghost(index, gated, key, cand, key[0], depth + 1)
    # not defined there at all: in the fork's reduced surface, an item of the port's the fork does not carry; elsewhere
    # (a nested module) left alone
    return key[:2] == ("crate", "surface")


def guard(out, files, gated, port=None, roots=None):
    """Rewrite the use statements of the given .rs files; return (leaves guarded, statements touched). `roots`: the
    (crate name, source dir) pairs to index, for a crate other than TiKV's (the raft-rs port's, make_raft.py)."""
    index = Index(out, port, roots)
    n_leaves = n_stmts = 0
    for p in files:
                if not p.endswith(".rs"):
                    continue
                here = module_of(index, p)
                if here is None:
                    continue
                crate_name = here[0]
                text = open(p).read()

                def rewrite(m):
                    nonlocal n_leaves, n_stmts
                    indent, attrs, vis, tree = m.groups()
                    if "verus_keep_ghost" in attrs or "verus_only" in attrs:
                        return m.group(0)
                    leaves = []
                    for l in flatten("", tree):
                        if l not in leaves:
                            leaves.append(l)
                    ghost = [l for l in leaves if is_ghost(index, gated, here, l, crate_name)]
                    if not ghost:
                        if len(leaves) < len(flatten("", tree)):
                            return "%s%s%suse {%s};" % (indent, attrs, vis, ", ".join(leaves))
                        return m.group(0)
                    keep = [l for l in leaves if l not in ghost]
                    n_leaves += len(ghost); n_stmts += 1
                    s = "%s#[cfg(verus_keep_ghost)] %suse {%s};" % (indent, vis, ", ".join(ghost))
                    if keep:
                        s = "%s%s%suse {%s};\n" % (indent, attrs, vis, ", ".join(keep)) + s
                    return s
                new = USE.sub(rewrite, text)
                if new != text:
                    open(p, "w").write(new)
                    index.text[p] = new
    return n_leaves, n_stmts

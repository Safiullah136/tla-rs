#!/usr/bin/env python3
"""Seed src/ports/openraft/<file> from the pinned openraft original and the
pinned quorum-set crate (both pinned by third_party/openraft.lock; fetch with
scripts/fetch_openraft.sh). Plan: docs/ghost-log/openraft/roadmap.md §4 O1.

The ONLY edits applied are:
 (1) import re-anchoring: the port lives inside a larger crate, so `crate::`
     means something else; openraft's `crate::` becomes `crate::ports::openraft::`,
     quorum-set's `crate::` becomes `crate::ports::openraft::quorum_set::`, and
     the external crates the tier depends on (display_more, validit, maplit,
     rand, tracing, futures_util, anyerror, openraft_rt) are redirected to
     src/ports/openraft/shims.rs;
 (2) dropping proc-macro attributes no shim can supply (TO2): `#[since(..)]`,
     `#[tracing::instrument(..)]`, `#[add_async_trait]`, thiserror's
     `#[error(..)]`, derive_more's `#[display(..)]`, openraft_macros'
     `#[variant_name(..)]`, and the derives `thiserror::Error`,
     `derive_more::{Display, From, TryInto}`, `VariantName` (their expansions,
     where the tier needs them, are written by hand in shims.rs and counted
     there); the now-dangling `use openraft_macros::...;` lines go with them.
     the expansions the tier needs are appended per file from
     scripts/port_openraft_expansions.py;
 (3) splitting `if .. && let ..` chains (edition 2024) into nested `if`s
     (edition 2021 of this crate), T3: no site has an `else` branch, so the
     rewrite is a pure re-nesting;
 (4) one removal (T9): quorum-set's `impl QuorumSet for QuorumTree` and its
     helper, dead code for a type openraft never builds (the `tree` module is
     not carried, it needs sha2).
 (5) lifts (TO1): the protocol decisions that live in a host file
     (`core/raft_core.rs`) are extracted by item name, verbatim, into a port-own
     carrier file (`core/protocol.rs`), whose preamble (imports, the carrier
     struct and the impl header) is the port's own text in
     scripts/port_openraft_expansions.py (`LIFTS`). Each lifted item's original
     line range is printed for the ledger.
Everything else, including `#[cfg(test)]` modules and `#[cfg_attr(feature =
"serde", ..)]` attributes (which evaluate to false in this crate), stays
verbatim. Every rewritten or dropped line is counted and printed; the counts go
into the audit ledger (docs/ghost-log/openraft/port-audit.md) under TO2 and
T9-import.

Usage: scripts/port_seed_openraft.py [module ...]   (default: all listed modules)
A module that already has body content is NOT overwritten unless --force.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIG = {
    "openraft": os.path.join(ROOT, "third_party/openraft/openraft/src"),
    "quorum-set": os.path.join(ROOT, "third_party/quorum-set/src"),
    "openraft-rt": os.path.join(ROOT, "third_party/openraft/rt/src"),
    "validit": os.path.join(ROOT, "third_party/validit/src"),
    "display-more": os.path.join(ROOT, "third_party/display-more/src"),
}
PORT = os.path.join(ROOT, "src/ports/openraft")
LIST = os.path.join(ROOT, "scripts/port_openraft_modules.txt")
ANCHOR = "crate::ports::openraft"
SHIMS = ANCHOR + "::shims"
QS = ANCHOR + "::quorum_set"
RT = SHIMS + "::openraft_rt"
VALIDIT = SHIMS + "::validit"
DISPLAY_MORE = SHIMS + "::display_more"

EXTERNAL = "display_more|validit|maplit|rand|tracing|futures_util|futures_channel|anyerror|openraft_rt|peel_off|rt"

# (regex, replacement, ledger tag). Specific paths before the generic re-anchor.
RULES = {
    "openraft": [
        (re.compile(r"\bcrate::(?!ports::openraft)"), ANCHOR + "::", "crate-root re-anchor"),
        (re.compile(r"(?<![:\w])quorum_set::"), QS + "::", "quorum_set -> port module"),
        (re.compile(r"(?<![:\w])(" + EXTERNAL + r")::"), SHIMS + r"::\1::", "external crate -> shim"),
        # `warn` clashes with the builtin attribute when a macro of that name is reached by path, so the
        # shim names it `warn_` (the only call-site text the rules change; counted with the rule above).
        (re.compile(r"shims::tracing::warn!"), "shims::tracing::warn_!", "external crate -> shim"),
    ],
    "quorum-set": [
        (re.compile(r"\bcrate::(?!ports::openraft)"), QS + "::", "crate-root re-anchor"),
        (re.compile(r"(?<![:\w])(" + EXTERNAL + r")::"), SHIMS + r"::\1::", "external crate -> shim"),
    ],
    "openraft-rt": [
        (re.compile(r"\bcrate::(?!ports::openraft)"), RT + "::", "crate-root re-anchor"),
        (re.compile(r"(?<![:\w])(" + EXTERNAL + r")::"), SHIMS + r"::\1::", "external crate -> shim"),
    ],
    "validit": [
        (re.compile(r"\$crate::"), VALIDIT + "::", "$crate re-anchor"),
        (re.compile(r"\bcrate::(?!ports::openraft)"), VALIDIT + "::", "crate-root re-anchor"),
        (re.compile(r"(?<![:\w])(" + EXTERNAL + r")::"), SHIMS + r"::\1::", "external crate -> shim"),
    ],
    "display-more": [
        (re.compile(r"\bcrate::(?!ports::openraft)"), DISPLAY_MORE + "::", "crate-root re-anchor"),
    ],
}

# A macro_rules! in a vendored crate is exported there with #[macro_export] (crate root); inside this
# crate it is reached by path instead, which needs a `pub(crate) use` after the definitions (T1).
MACRO_EXPORT = re.compile(r"^\s*#\[macro_export\]\s*$")
APPEND = {("validit", "macros.rs"): "\npub(crate) use {be_true, equal, greater, greater_equal, less, less_equal};\n"}

# T9 removals: (origin, rel) -> list of (start marker, end marker, inclusive) or exact lines to delete.
REMOVE_LINES = {("quorum-set", "quorum/quorum_set_impl.rs"): ["use crate::Node;", "use crate::QuorumTree;"]}
REMOVE_BLOCKS = {("quorum-set", "quorum/quorum_set_impl.rs"):
                 [("/// Hierarchical quorum implementation for [`QuorumTree`].", "fn collect_tree_ids<ID>")],
                 # [O2, T9] the startup key-log-id scan is host code (storage/helper.rs, not ported); its
                 # engine half ties the generic `CLID` to the type config, which T4 cannot express
                 ("openraft", "engine/log_id_list.rs"):
                 [('/// Load the last log id of each leader from storage.', "pub(crate) async fn get_key_log_ids")],
                 ("openraft", "storage/v2/raft_log_reader.rs"):
                 [('/// Retrieves a list of key log ids that mark the beginning of each Leader.', "async fn get_key_log_ids")]}

# [O2, T4] per-file substitutions the monomorphization needs beside the generic erasure.
T4_EXTRA = {
    # the unit state machine is the default `SM` of the engine types; with the trait monomorphic
    # rustc checks that default at the declaration, so the impl cannot stay test-only
    ("openraft", "storage/v2/raft_state_machine.rs"): [("#[cfg(any(test, feature = \"bench\"))]\n", "")],
    # the runtime's `Mutex<T>` asks `T: 'static`, which the generic projection used to defer
    ("openraft", "type_config/util.rs"): [("    fn mutex<T>(value: T) -> MutexOf<T>\n    where T: OptionalSend {", "    fn mutex<T>(value: T) -> MutexOf<T>\n    where T: OptionalSend + 'static {")],
    # `Vec<T>` has two `AsRef` impls; the batch trait used to pick `[T]`
    ("openraft", "engine/command.rs"): [("entries.as_ref().display()", "entries.as_slice().display()")],
}

IF_HEAD = re.compile(r"^(\s*)if (.*)$")

def split_let_chains(lines, counts):
    """T3: `if A && let P = E && C {` (one conjunct per line, `{` alone on its line) -> nested ifs.
    Applies only where the header spans several lines and no `else` follows the block."""
    out = []; i = 0
    while i < len(lines):
        line = lines[i]; m = IF_HEAD.match(line)
        if m and not line.rstrip().endswith("{"):
            j = i + 1; conds = [m.group(2)]
            while j < len(lines) and lines[j].strip().startswith("&& "):
                conds.append(lines[j].strip()[3:]); j += 1
            if j < len(lines) and lines[j].strip() == "{" and len(conds) > 1:
                indent = m.group(1); depth = 0; k = j
                while True:
                    depth += lines[k].count("{") - lines[k].count("}")
                    if depth == 0 and k > j:
                        break
                    k += 1
                after = lines[k + 1].strip() if k + 1 < len(lines) else ""
                if not after.startswith("else"):
                    for c in conds:
                        out.append(f"{indent}if {c} {{")
                    out.extend(lines[j + 1:k]); out.append(lines[k])
                    out.extend(f"{indent}}}" for _ in conds[1:])
                    counts["let-chain conjunct split (T3)"] = counts.get("let-chain conjunct split (T3)", 0) + len(conds) - 1
                    i = k + 1
                    continue
        out.append(line); i += 1
    return out

# Hand-written expansions of dropped derives (TO2), appended per file; see the sidecar module.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from port_openraft_expansions import EXPANSIONS, LIFTS

# Attributes dropped whole (multi-line aware): the line must start with one of these.
DROP_ATTR_PREFIXES = ("#[since(", "#[since]", "#[tracing::instrument(", "#[add_async_trait]", "#[error(",
                      "#[display(", "#[variant_name(")
DROP_USE = re.compile(r"^\s*use openraft_macros::\w+;\s*$")
INLINE_ATTR = re.compile(r"#\[(from|source)\]\s*")   # thiserror field attributes inside variants
DERIVE = re.compile(r"#\[derive\(([^)]*)\)\]")
DROP_DERIVES = {"thiserror::Error", "derive_more::Display", "derive_more::From", "derive_more::TryInto",
                "VariantName"}

def header(origin, rel):
    where = {"openraft": "openraft `openraft/src/%s`", "quorum-set": "quorum-set 0.2.0 `src/%s`",
             "openraft-rt": "openraft-rt `rt/src/%s`", "validit": "validit 0.2.6 `src/%s`",
             "display-more": "display-more 0.2.6 `src/%s`"}[origin] % rel
    return (f"//! Port of {where} (pinned: third_party/openraft.lock).\n"
            f"//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and\n"
            f"//! dropping proc-macro attributes only); every further edit is logged in\n"
            f"//! docs/ghost-log/openraft/port-audit.md. Measure against the original with\n"
            f"//! scripts/port_diff_openraft.sh.\n\n")

def strip_derives(line, counts):
    m = DERIVE.search(line)
    if not m:
        return line
    items = [x.strip() for x in m.group(1).split(",") if x.strip()]
    kept = [x for x in items if x not in DROP_DERIVES]
    if len(kept) == len(items):
        return line
    counts["proc-macro derive dropped"] = counts.get("proc-macro derive dropped", 0) + (len(items) - len(kept))
    if kept:
        return line[:m.start()] + "#[derive(" + ", ".join(kept) + ")]" + line[m.end():]
    rest = line[:m.start()] + line[m.end():]
    return rest if rest.strip() else ""   # the whole line was the derive: drop it

def read_list():
    mods = []
    for line in open(LIST):
        line = line.split("#")[0].strip()
        if not line:
            continue
        origin, rel = line.split(":", 1)
        mods.append((origin, rel))
    return mods

def dest_of(origin, rel):
    sub = {"openraft": "", "quorum-set": "quorum_set/", "openraft-rt": "shims/openraft_rt/",
           "validit": "shims/validit/", "display-more": "shims/display_more/"}[origin]
    return os.path.join(PORT, sub + rel)

def seed(origin, rel, force):
    src = os.path.join(ORIG[origin], rel)
    dst = dest_of(origin, rel)
    if not os.path.exists(src):
        print(f"{origin}:{rel}: original missing (run scripts/fetch_openraft.sh)"); return
    if os.path.exists(dst) and not force:
        body = [l for l in open(dst) if not l.startswith("//!") and l.strip()]
        if body:
            print(f"{origin}:{rel}: already has a body, skipped (use --force)"); return
    counts = {}
    lines = open(src).read().split("\n")
    for exact in REMOVE_LINES.get((origin, rel), []):
        n0 = len(lines); lines = [l for l in lines if l.strip() != exact]
        counts["dead code removed (T9)"] = counts.get("dead code removed (T9)", 0) + (n0 - len(lines))
    for start, end_fn in REMOVE_BLOCKS.get((origin, rel), []):
        si = next(i for i, l in enumerate(lines) if l.strip() == start)
        ei = next(i for i, l in enumerate(lines) if l.strip().startswith(end_fn))
        k = ei
        while "{" not in lines[k]:
            k += 1
        depth = 0
        while True:
            depth += lines[k].count("{") - lines[k].count("}")
            if depth == 0: break
            k += 1
        # k is the closing line of the helper fn; drop trailing blank line too
        cut = k + 1
        if cut < len(lines) and lines[cut].strip() == "": cut += 1
        counts["dead code removed (T9)"] = counts.get("dead code removed (T9)", 0) + (cut - si)
        lines = lines[:si] + lines[cut:]
    out = transform(lines, origin, counts)
    if (origin, rel) in T4_EXTRA:
        text = "\n".join(out)
        for a, b in T4_EXTRA[(origin, rel)]:
            n = text.count(a)
            if n:
                text = text.replace(a, b)
                counts["T4 monomorphization (lines)"] = counts.get("T4 monomorphization (lines)", 0) + n * max(1, a.count("\n"))
        out = text.split("\n")
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, "w") as f:
        f.write(header(origin, rel))
        f.write("\n".join(out))
        if not out or out[-1] != "":
            f.write("\n")
        if (origin, rel) in APPEND:
            f.write(APPEND[(origin, rel)])
            counts["macro re-export appended"] = counts.get("macro re-export appended", 0) + 1
        if (origin, rel) in EXPANSIONS:
            exp = EXPANSIONS[(origin, rel)]
            if origin == "openraft":
                exp = "\n".join(monomorphize(exp.split("\n"), counts))
            f.write(exp)
            counts["proc-macro expansion appended (lines)"] = exp.count("\n")
    total = sum(counts.values())
    detail = ", ".join(f"{k}: {v}" for k, v in sorted(counts.items()))
    print(f"{origin}:{rel}: {len(out)} lines, {total} rewrites ({detail})")


# ---------------------------------------------------------------------------------------------------
# T4 (O2): monomorphization to the one type configuration. Verus rejects the generic associated
# types of `RaftTypeConfig` (`Responder<T>`, `Batch<T>`, the runtime's), so every seeded openraft
# file is monomorphized: the generic parameter `C` becomes the concrete type `C` of
# src/ports/openraft/type_config_impl.rs. Textually: the parameter `C` (and its bound
# `C: RaftTypeConfig`) is removed from every generic list (declarations and uses alike, so that
# `Engine<C>` and `LogIdOf<C>` read `Engine` and `LogIdOf`), `where C: RaftTypeConfig` bounds are
# dropped, `PhantomData<C>` becomes `PhantomData<()>`, and a file that still names `C` imports the
# concrete type. `C::NodeId` and `<C as RaftTypeConfig>::X` stay as they are: `C` is a type.
# Counted per file as "T4 monomorphization".
C_BOUND_LINE = re.compile(r"^\s*(where\s+)?C\s*:\s*RaftTypeConfig(<[^>]*>)?\s*,?\s*$")
C_BOUND_INLINE = re.compile(r"\s*\bwhere\s+C\s*:\s*RaftTypeConfig(<[^>]*>)?\s*,\s*")
C_BOUND_INLINE_END = re.compile(r"\s*\bwhere\s+C\s*:\s*RaftTypeConfig(<[^>]*>)?\s*(?=[{;]|$)")
C_ELEM = re.compile(r"^\s*C\s*(:\s*RaftTypeConfig\b.*)?$")
C_NAME = re.compile(r"(?<![\w:])C\b(?!\w)")
# `C::NodeId` on a concrete type is ambiguous to rustc: the trait must be named
C_ASSOC = re.compile(r"(?<![\w:])C::(NodeId|Node|Term|D|R|LeaderId|Vote|Payload|Entry|AsyncRuntime|ErrorSource|Responder|Batch)\b")
IMPORT_C = "use crate::ports::openraft::type_config_impl::C;"

def _matching_gt(s, i):
    depth = 0; j = i
    while j < len(s):
        c = s[j]
        if c == '"':
            return -1
        if c == "<":
            depth += 1
        elif c == ">" and not (j > 0 and s[j - 1] == "-"):
            depth -= 1
            if depth == 0:
                return j
        j += 1
    return -1

def _split_top(s):
    parts = []; depth = 0; cur = ""
    for c in s:
        if c in "<([":
            depth += 1
        elif c in ">)]":
            depth -= 1
        if c == "," and depth == 0:
            parts.append(cur); cur = ""
        else:
            cur += c
    parts.append(cur)
    return parts

def mono_str(s, counter):
    out = s; i = 0
    while True:
        k = out.find("<", i)
        if k < 0:
            break
        prev = out[k - 1] if k > 0 else " "
        if not (prev.isalnum() or prev == "_" or out[max(0, k - 2):k] == "::"):
            i = k + 1; continue
        j = _matching_gt(out, k)
        if j < 0:
            i = k + 1; continue
        inner = out[k + 1:j]
        inner2 = mono_str(inner, counter)
        parts = _split_top(inner2)
        head_is_alias = re.search(r"[A-Za-z]Of(::)?$", out[:k]) is not None
        kept = [q for q in parts if not C_ELEM.match(q) and not (head_is_alias and q.strip() == "Self")]
        if len(kept) != len(parts):
            counter[0] += 1
            if not kept and out[:k].endswith("PhantomData"):
                kept = ["()"]
            if not kept:
                pre = out[:k]
                if pre.endswith("::"):
                    pre = pre[:-2]
                out = pre + out[j + 1:]
                i = len(pre)
            else:
                new_inner = ", ".join(q.strip() for q in kept)
                out = out[:k + 1] + new_inner + out[j:]
                i = k + 1 + len(new_inner) + 1
        else:
            if inner2 != inner:
                out = out[:k + 1] + inner2 + out[j:]
            i = k + 1 + len(inner2) + 1
    return out

def monomorphize(lines, counts):
    out = []
    n_lines = 0
    i = 0
    while i < len(lines):
        line = lines[i]
        s = line.strip()
        if s.startswith("//"):
            out.append(line); i += 1; continue
        if C_BOUND_LINE.match(line):
            n_lines += 1
            nxt = lines[i + 1].strip() if i + 1 < len(lines) else ""
            if out and out[-1].strip() == "where" and (nxt == "" or nxt[0] in "{;=}" or not re.match(r"^[A-Za-z_'(<]", nxt)):
                out.pop()
            i += 1
            continue
        new = C_BOUND_INLINE.sub(" where ", line)
        new = C_BOUND_INLINE_END.sub("", new)
        new = C_ASSOC.sub(r"<C as crate::ports::openraft::RaftTypeConfig>::\1", new)
        new = new.replace("Responder<Self, T>", "Responder<T>")
        counter = [0]
        new = mono_str(new, counter)
        if new != line:
            n_lines += 1
        out.append(new)
        i += 1
    if n_lines:
        counts["T4 monomorphization (lines)"] = counts.get("T4 monomorphization (lines)", 0) + n_lines
    return out

INLINE_MOD = re.compile(r"^(\s*)(pub(\([a-z]+\))? )?mod \w+ \{\s*$")

def _names_c(lines):
    return any(C_NAME.search(l) for l in lines if not l.strip().startswith("//"))

def add_c_import(lines, counts):
    """`use` the concrete type where the file names it (after leading inner attributes), and
    inside each inline module that names it (an inline module has its own scope)."""
    if not _names_c(lines):
        return lines
    out = []
    n = 0
    i = 0
    while i < len(lines):
        line = lines[i]
        out.append(line)
        m = INLINE_MOD.match(line)
        if m:
            # the module's body: up to the matching brace
            depth = 0; j = i
            while j < len(lines):
                depth += lines[j].count("{") - lines[j].count("}")
                if depth == 0:
                    break
                j += 1
            if _names_c(lines[i + 1:j]):
                out.append(m.group(1) + "    " + IMPORT_C)
                n += 1
        i += 1
    k = 0
    while k < len(out) and (out[k].startswith("//!") or out[k].startswith("#![") or out[k].strip() == ""):
        k += 1
    out = out[:k] + [IMPORT_C] + out[k:]
    counts["T4 monomorphization (lines)"] = counts.get("T4 monomorphization (lines)", 0) + 1 + n
    return out

def transform(lines, origin, counts):
    """The per-line rules (attribute drops, derive drops, re-anchoring) and the let-chain split."""
    out = []
    i = 0
    while i < len(lines):
        line = lines[i]
        s = line.strip()
        if s.startswith(DROP_ATTR_PREFIXES):
            # consume the whole attribute: until its `[`...`]` balance closes
            depth = 0; j = i
            while j < len(lines):
                depth += lines[j].count("[") - lines[j].count("]")
                j += 1
                if depth <= 0:
                    break
            counts["proc-macro attribute dropped"] = counts.get("proc-macro attribute dropped", 0) + (j - i)
            i = j
            continue
        if MACRO_EXPORT.match(line):
            counts["macro_export dropped"] = counts.get("macro_export dropped", 0) + 1
            i += 1
            continue
        if DROP_USE.match(line):
            counts["openraft_macros use dropped"] = counts.get("openraft_macros use dropped", 0) + 1
            i += 1
            continue
        new = strip_derives(line, counts)
        n_inline = len(INLINE_ATTR.findall(new))
        if n_inline:
            new = INLINE_ATTR.sub("", new)
            counts["proc-macro attribute dropped"] = counts.get("proc-macro attribute dropped", 0) + n_inline
        if new == "" and line.strip():
            i += 1
            continue
        for rx, rep, tag in RULES[origin]:
            n = len(rx.findall(new))
            if n:
                new = rx.sub(rep, new)
                counts[tag] = counts.get(tag, 0) + n
        out.append(new)
        i += 1
    out = split_let_chains(out, counts)
    if origin == "openraft":
        out = add_c_import(monomorphize(out, counts), counts)
    return out

METHOD_HEAD = r"^    (pub(\([a-z]+\))? )?(async )?fn %s\b"

def extract_free(lines, start_text):
    """A top-level item starting with `start_text` (column 0) up to its closing `}` at column 0."""
    si = next(i for i, l in enumerate(lines) if l.startswith(start_text))
    ei = next(i for i in range(si, len(lines)) if lines[i] == "}")
    return si, ei + 1

def extract_method(lines, name):
    """A 4-space-indented method `fn name` with its contiguous preceding attributes and doc comments,
    up to its closing `    }`."""
    rx = re.compile(METHOD_HEAD % re.escape(name))
    fi = next(i for i, l in enumerate(lines) if rx.match(l))
    si = fi
    while si > 0 and lines[si - 1].startswith(("    #[", "    ///")):
        si -= 1
    ei = next(i for i in range(fi, len(lines)) if lines[i] == "    }")
    return si, ei + 1

def lift(origin, rel, spec, force):
    src = os.path.join(ORIG[origin], rel)
    dst = os.path.join(PORT, spec["dest"])
    if not os.path.exists(src):
        print(f"{origin}:{rel}: original missing (run scripts/fetch_openraft.sh)"); return
    if os.path.exists(dst) and not force:
        print(f"lift {spec['dest']}: exists, skipped (use --force)"); return
    lines = open(src).read().split("\n")
    counts = {}
    body = []
    ranges = []
    body.extend(spec["preamble"].split("\n"))
    for kind, name in spec["items"]:
        if kind == "free":
            si, ei = extract_free(lines, name)
            body.extend(lines[si:ei]); body.append("")
            ranges.append((name, si + 1, ei))
    body.extend(spec["impl_header"].split("\n"))
    for kind, name in spec["items"]:
        if kind == "method":
            si, ei = extract_method(lines, name)
            body.extend(lines[si:ei]); body.append("")
            ranges.append((name, si + 1, ei))
    body.append("}")
    out = transform(body, origin, counts)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, "w") as f:
        f.write(spec["header"])
        f.write("\n".join(out))
        if not out or out[-1] != "":
            f.write("\n")
    lifted = sum(e - s + 1 for _, s, e in ranges)
    detail = ", ".join(f"{k}: {v}" for k, v in sorted(counts.items()))
    print(f"lift {origin}:{rel} -> {spec['dest']}: {len(ranges)} items, {lifted} original lines ({detail})")
    for name, s0, e0 in ranges:
        print(f"    {name}: {rel}:{s0}-{e0}")

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    force = "--force" in sys.argv
    mods = read_list()
    if args:
        mods = [(o, r) for (o, r) in mods if r in args or f"{o}:{r}" in args]
    for origin, rel in mods:
        seed(origin, rel, force)
    for (origin, rel), spec in LIFTS.items():
        if not args or rel in args or spec["dest"] in args:
            lift(origin, rel, spec, force)

#!/usr/bin/env python3
"""Seed src/ports/tikv/<file> from the pinned TiKV (third_party/tikv.lock, v8.5.8), T1a of
docs/ghost-log/tikv/roadmap.md.

The ONLY edits applied are mechanical and counted (the diff-1 ledger, docs/ghost-log/tikv/port-audit.md):
  (1) import re-anchoring. Two source crates are ported into one module tree: `txn_types` (its `crate::`
      becomes `crate::ports::tikv::txn_types::`) and TiKV's `src/storage` (its `crate::` becomes
      `crate::ports::tikv::`, and `txn_types::` the ported module). `tikv_kv::` and `crate::storage::kv::`
      both become `crate::ports::tikv::storage::kv::` (TiKV re-exports the one as the other). Every other
      external crate becomes `crate::ports::tikv::shims::<crate>::`.
  (2) dropping proc-macro attributes no shim can supply: the `thiserror::Error` derive and its
      `#[error(..)]` attributes.
  (3) dropping the declarations of modules that are not ported (`consistency_check`, `mvcc_read_tracker`,
      `scanner`, `stream_event`): their items the port uses come from the shims; `metrics` keeps its
      declaration and is a hand-written no-op shim; `extern crate` declarations are dropped; TiKV's
      `pub mod tests` of `mvcc/mod.rs` is gated `#[cfg(test)]`.
Every rewritten or dropped line is counted and printed. `lib.rs` becomes `mod.rs`.

Usage: scripts/port_seed_tikv.py [file ...] [--force]   (default: all mapped files)
"""
import glob, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIG = os.path.join(ROOT, "third_party/tikv")
PORT = os.path.join(ROOT, "src/ports/tikv")
ANCHOR = "crate::ports::tikv"
SHIMS = ANCHOR + "::shims"

# (source path in the pin, destination under src/ports/tikv, the crate the source belongs to)
FILES = [
    ("components/txn_types/src/lib.rs", "txn_types/mod.rs", "txn_types"),
    ("components/txn_types/src/types.rs", "txn_types/types.rs", "txn_types"),
    ("components/txn_types/src/lock.rs", "txn_types/lock.rs", "txn_types"),
    ("components/txn_types/src/write.rs", "txn_types/write.rs", "txn_types"),
    ("components/txn_types/src/timestamp.rs", "txn_types/timestamp.rs", "txn_types"),
    ("src/storage/mvcc/mod.rs", "storage/mvcc/mod.rs", "tikv"),
    ("src/storage/mvcc/txn.rs", "storage/mvcc/txn.rs", "tikv"),
    ("src/storage/mvcc/reader/mod.rs", "storage/mvcc/reader/mod.rs", "tikv"),
    ("src/storage/mvcc/reader/reader.rs", "storage/mvcc/reader/reader.rs", "tikv"),
    ("src/storage/mvcc/reader/point_getter.rs", "storage/mvcc/reader/point_getter.rs", "tikv"),
    # the codec (trusted, roadmap §0) and the storage interface's cursor, carried verbatim as code so that
    # the port runs; they are not verified (the codec's contract is stated in surface/trusted.txt)
    ("components/tikv_util/src/codec/mod.rs", "shims/tikv_util/codec/mod.rs", "tikv_util"),
    ("components/tikv_util/src/codec/bytes.rs", "shims/tikv_util/codec/bytes.rs", "tikv_util"),
    ("components/tikv_util/src/codec/number.rs", "shims/tikv_util/codec/number.rs", "tikv_util"),
    ("components/tikv_util/src/keybuilder.rs", "shims/tikv_util/keybuilder.rs", "tikv_util"),
    ("components/tikv_kv/src/cursor.rs", "storage/kv/cursor.rs", "tikv_kv"),
    # tidb's `codec` crate (`components/codec`; trusted with tikv_util's codec): the number codec the
    # write parser reads with; `byte` (the memcomparable byte codec) is not carried
    ("components/codec/src/lib.rs", "shims/codec/mod.rs", "codec"),
    ("components/codec/src/buffer.rs", "shims/codec/buffer.rs", "codec"),
    ("components/codec/src/number.rs", "shims/codec/number.rs", "codec"),
    ("components/codec/src/error.rs", "shims/codec/error.rs", "codec"),
    ("components/codec/src/convert.rs", "shims/codec/convert.rs", "codec"),
    # the `farmhash` crate (crates.io 1.1.5, edition 2015), verbatim: `Key::gen_hash` (the latch slot of
    # T2) is its fingerprint64
    ("src/lib.rs", "shims/farmhash/mod.rs", "farmhash"),
    ("src/platform.rs", "shims/farmhash/platform.rs", "farmhash"),
    ("src/farmhashna.rs", "shims/farmhash/farmhashna.rs", "farmhash"),
    ("src/farmhashmk.rs", "shims/farmhash/farmhashmk.rs", "farmhash"),
    ("src/farmhashuo.rs", "shims/farmhash/farmhashuo.rs", "farmhash"),
    ("src/farmhashxo.rs", "shims/farmhash/farmhashxo.rs", "farmhash"),
    ("src/farmhashna_shared.rs", "shims/farmhash/farmhashna_shared.rs", "farmhash"),
    ("src/farmhashcc_shared.rs", "shims/farmhash/farmhashcc_shared.rs", "farmhash"),
    ("src/farmhashmk_shared.rs", "shims/farmhash/farmhashmk_shared.rs", "farmhash"),
]

FARMHASH = sorted(glob.glob(os.path.expanduser("~/.cargo/registry/src/*/farmhash-1.1.5")))
ROOTS = {"farmhash": FARMHASH[0] if FARMHASH else None}   # every other crate is under the pinned TiKV tree

CRATES = ["kvproto", "tikv_util", "collections", "bitflags", "byteorder", "error_code", "thiserror", "log_wrappers",
          "resource_metering", "farmhash", "static_assertions",
          "engine_traits", "raftstore", "concurrency_manager", "tidb_query_datatype", "pd_client", "engine_rocks",
          "prometheus", "lazy_static", "tracing", "log", "slog", "slog_global", "fail", "api_version"]

def rules_for(crate):
    rules = []
    if crate == "txn_types":
        rules.append((re.compile(r"\bcrate::(?!ports::tikv)"), ANCHOR + "::txn_types::", "crate-root re-anchor (txn_types)"))
    elif crate == "tikv_util":
        rules.append((re.compile(r"\bcrate::(?!ports::tikv)"), SHIMS + "::tikv_util::", "crate-root re-anchor (tikv_util)"))
    elif crate == "codec":
        rules.append((re.compile(r"\bcrate::(?!ports::tikv)"), SHIMS + "::codec::", "crate-root re-anchor (codec)"))
    elif crate == "farmhash":
        pass   # edition-2015 paths, rewritten line by line below
    elif crate == "tikv_kv":
        rules.append((re.compile(r"\bcrate::(?!ports::tikv)"), ANCHOR + "::storage::kv::", "crate-root re-anchor (tikv_kv)"))
        rules.append((re.compile(r"(?<![\w:])(?:::)?txn_types(?=::)"), ANCHOR + "::txn_types", "txn_types -> the ported module"))
    else:
        rules.append((re.compile(r"(?<![\w:.])codec::"), SHIMS + "::codec::", "codec crate -> shim"))
        rules.append((re.compile(r"\bcrate::storage::kv::"), ANCHOR + "::storage::kv::", "storage::kv re-anchor"))
        rules.append((re.compile(r"\bcrate::(?!ports::tikv)"), ANCHOR + "::", "crate-root re-anchor (tikv)"))
        rules.append((re.compile(r"(?<![\w:])(?:::)?txn_types(?=::)"), ANCHOR + "::txn_types", "txn_types -> the ported module"))
        rules.append((re.compile(r"(?<![\w:])(?:::)?tikv_kv(?=::)"), ANCHOR + "::storage::kv", "tikv_kv -> storage::kv"))
    for c in CRATES:
        rules.append((re.compile(r"(?<![\w:])(?:::)?" + c + r"(?=::)"), SHIMS + "::" + c, c + " -> shim"))
    return rules

DERIVE = re.compile(r"#\[derive\(([^)]*)\)\]")
DROP_DERIVES = {"Error", "thiserror::Error"}
MULTILINE_DERIVE = re.compile(r"#\[derive\(\s*\n([^)]*?)\)\]", re.S)
DROP_ATTR = re.compile(r"^\s*#\[(error)\(.*\)\]\s*$")
DROP_MODS = re.compile(r"^\s*(pub(\([a-z]+\))? )?mod (consistency_check|mvcc_read_tracker|scanner|stream_event|byte);\s*$")
# a `use` group member rooted at an unported module (multi-line), e.g. `scanner::{ ... },`
DROP_USE_MEMBER = re.compile(r"\n[ \t]*(consistency_check|scanner|byte)::\{[^}]*\},")
THISERROR_USE = re.compile(r"^\s*use thiserror::Error;\s*$")
TESTS_REEXPORT = re.compile(r"^pub use self::reader::tests as reader_tests;\s*$")
INTRINSIC_UNLIKELY = re.compile(r"^(use std::intrinsics::|\s+intrinsics::)(\{likely, unlikely\}|unlikely|likely)(;|,)\s*$")
FARMHASH_USE = re.compile(r"^use (platform|farmhash\w*)(::|;)")
RANGE_2015 = re.compile(r"(\d+) ?\.\.\.(\d+)")   # `0 ...16` -> `0 ..=16`
CODEC_CRATE = re.compile(r"^(\s*(?:pub )?use )codec::")   # the `codec` crate (tidb's), imported only; `codec` elsewhere is tikv_util's module
EXTERN_CRATE = re.compile(r"^\s*extern crate \w+;\s*$")
TESTS_MOD = re.compile(r"^pub mod tests \{\s*$")


# ---- the thiserror derive, expanded ----------------------------------------------------------------
# `#[derive(Error)]` cannot be supplied by a shim (a proc macro), so the seed expands it: for each
# derive site it reads the `#[error(..)]` / `#[from]` / `#[source]` attributes, removes them, and appends
# to the file the `Display`, `std::error::Error` and `From` impls the derive would have generated (the
# same format strings, the same sources, the same conversions). Counted under T9-derive.

def balanced(text, i, open_ch, close_ch):
    """index just past the bracket matching text[i] (== open_ch); skips string literals"""
    depth, j, n = 0, i, len(text)
    while j < n:
        c = text[j]
        if c == '"':
            j += 1
            while text[j] != '"':
                j += 2 if text[j] == "\\" else 1
        elif c == open_ch:
            depth += 1
        elif c == close_ch:
            depth -= 1
            if depth == 0:
                return j + 1
        j += 1
    raise ValueError("unbalanced")


def split_top(s, sep=","):
    parts, depth, cur, i = [], 0, "", 0
    while i < len(s):
        c = s[i]
        if c == '"':
            j = i + 1
            while s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            cur += s[i:j + 1]; i = j + 1; continue
        if c in "([{<":
            depth += 1
        elif c in ")]}>":
            depth -= 1
        if c == sep and depth == 0:
            parts.append(cur); cur = ""
        else:
            cur += c
        i += 1
    if cur.strip():
        parts.append(cur)
    return [p.strip() for p in parts if p.strip()]


def parse_fields(body):
    """body of `(..)` or `{..}`; returns [(name or None, type, from, source)] and the body with the
    field attributes removed"""
    fields, new = [], []
    for f in split_top(body):
        is_from, is_source = "#[from]" in f, "#[source]" in f
        g = f.replace("#[from]", "").replace("#[source]", "").strip()
        g = re.sub(r"^pub(\([a-z]+\))?\s+", "", g)
        if re.match(r"^\w+\s*:(?!:)", g):   # a named field (`name: Type`, not a path `io::Error`)
            nm, ty = g.split(":", 1)
            fields.append((nm.strip(), ty.strip(), is_from, is_source))
        else:
            fields.append((None, g, is_from, is_source))
        new.append(f.replace("#[from] ", "").replace("#[source] ", "").replace("#[from]", "").replace("#[source]", ""))
    return fields, ", ".join(new)


def fmt_call(err, fields, named):
    """the write! for one `#[error(..)]` payload over fields bound as their names / _0, _1"""
    if err.strip() == "transparent":
        return None
    parts = split_top(err)
    fmt, args = parts[0], parts[1:]
    if not named:
        fmt = re.sub(r"\{(\d+)", r"{_\1", fmt)
    args = [re.sub(r"(?<![\w)\]])\.(\w+)", r"\1", a) if named else re.sub(r"(?<![\w)\]])\.(\d+)", r"_\1", a) for a in args]
    return "write!(f, " + ", ".join([fmt] + args) + ")"


def expand_thiserror(text, counts):
    derive_rx = re.compile(r"#\[derive\(([^)]*)\)\]\s*\n")
    out_impls, pos, changed = [], 0, []
    while True:
        m = derive_rx.search(text, pos)
        if not m:
            break
        pos = m.end()
        items = [x.strip() for x in m.group(1).split(",")]
        if "Error" not in items and "thiserror::Error" not in items:
            continue
        # outer #[error(transparent)] on a struct
        i = m.end()
        outer_err = None
        while text.startswith("#[", i):
            j = balanced(text, i + 1, "[", "]")
            attr = text[i:j]
            if attr.startswith("#[error("):
                outer_err = attr[len("#[error("):-2]
                text = text[:i] + text[j:].lstrip("\n")   # dropped
                counts["#[error] attribute expanded"] = counts.get("#[error] attribute expanded", 0) + 1
                continue
            i = j
            while text[i] in " \n":
                i += 1
        hm = re.match(r"pub(?:\([a-z]+\))?\s+(enum|struct)\s+(\w+)(<[^>]*>)?\s*", text[i:])
        kind, name = hm.group(1), hm.group(2)
        k = i + hm.end()
        if kind == "struct":
            close = ")" if text[k] == "(" else "}"
            e = balanced(text, k, text[k], close)
            fields, newbody = parse_fields(text[k + 1:e - 1])
            if newbody != text[k + 1:e - 1]:
                counts["#[from]/#[source] dropped"] = counts.get("#[from]/#[source] dropped", 0) + sum(1 for f in fields if f[2] or f[3])
                text = text[:k + 1] + newbody + text[e - 1:]
            impl = []
            if outer_err is not None and outer_err.strip() == "transparent":
                impl.append(f"impl std::fmt::Display for {name} {{\n    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{ std::fmt::Display::fmt(&self.0, f) }}\n}}")
                impl.append(f"impl std::error::Error for {name} {{\n    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {{ std::error::Error::source(&self.0) }}\n}}")
            else:
                raise ValueError("struct derive(Error) without transparent: " + name)
            for (fn_, ty, is_from, _) in fields:
                if is_from:
                    impl.append(f"impl From<{ty}> for {name} {{\n    fn from(source: {ty}) -> Self {{ {name}(source) }}\n}}")
            out_impls.append((name, impl))
            continue
        # enum
        e = balanced(text, k, "{", "}")
        body = text[k + 1:e - 1]
        variants, newbody, q = [], "", 0
        while q < len(body):
            # whitespace and comments
            if body[q] in " \n\t":
                newbody += body[q]; q += 1; continue
            if body.startswith("//", q):
                r = body.index("\n", q); newbody += body[q:r]; q = r; continue
            err = None
            while body.startswith("#[", q):
                r = balanced(body, q + 1, "[", "]")
                attr = body[q:r]
                if attr.startswith("#[error("):
                    err = attr[len("#[error("):-2]
                    counts["#[error] attribute expanded"] = counts.get("#[error] attribute expanded", 0) + 1
                    q = r
                    while body[q] in " \n\t":
                        q += 1
                    continue
                newbody += attr + "\n" + " " * 4; q = r
                while body[q] in " \n\t":
                    q += 1
            vm = re.match(r"(\w+)", body[q:])
            vname = vm.group(1); q += vm.end()
            while q < len(body) and body[q] == " ":
                q += 1
            fields, shape = [], "unit"
            if q < len(body) and body[q] in "({":
                close = ")" if body[q] == "(" else "}"
                r = balanced(body, q, body[q], close)
                fields, nb = parse_fields(body[q + 1:r - 1])
                n_dropped = sum(1 for f in fields if f[2] or f[3])
                if n_dropped:
                    counts["#[from]/#[source] dropped"] = counts.get("#[from]/#[source] dropped", 0) + n_dropped
                shape = "tuple" if close == ")" else "named"
                newbody += vname + (" " if close == "}" else "") + body[q] + (nb if n_dropped else body[q + 1:r - 1]) + close
                q = r
            else:
                newbody += vname
            variants.append((vname, shape, fields, err))
            # trailing comma
            while q < len(body) and body[q] in " \t":
                q += 1
            if q < len(body) and body[q] == ",":
                newbody += ","; q += 1
        text = text[:k + 1] + newbody + text[e - 1:]
        # Display
        arms = []
        for (vname, shape, fields, err) in variants:
            if shape == "unit":
                pat, named = f"{name}::{vname}", True
            elif shape == "tuple":
                pat, named = f"{name}::{vname}(" + ", ".join(f"_{ix}" for ix in range(len(fields))) + ")", False
            else:
                pat, named = f"{name}::{vname} {{ " + ", ".join(f[0] for f in fields) + " }", True
            if err is None:
                raise ValueError(f"{name}::{vname} has no #[error]")
            call = fmt_call(err, fields, named)
            if call is None:   # transparent variant
                call = "std::fmt::Display::fmt(" + (fields[0][0] if named else "_0") + ", f)"
            arms.append(f"            {pat} => {call},")
        impl = [f"#[allow(unused_variables)]\nimpl std::fmt::Display for {name} {{\n    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{\n        match self {{\n" + "\n".join(arms) + "\n        }\n    }\n}"]
        # source()
        sarms = []
        for (vname, shape, fields, err) in variants:
            for ix, (fn_, ty, is_from, is_source) in enumerate(fields):
                if is_from or is_source or fn_ == "source":
                    if shape == "tuple":
                        pat = f"{name}::{vname}(" + ", ".join("source" if jx == ix else "_" for jx in range(len(fields))) + ")"
                    else:
                        pat = f"{name}::{vname} {{ {fn_}: source, .. }}"
                    # thiserror's AsDynError: a boxed trait object is dereferenced, a sized error is borrowed
                    sarms.append(f"            {pat} => Some(" + ("&**source" if ty.startswith("Box<dyn") else "source") + "),")
        impl.append(f"impl std::error::Error for {name} {{\n    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {{\n        match self {{\n" + "\n".join(sarms) + "\n            _ => None,\n        }\n    }\n}")
        # From
        for (vname, shape, fields, err) in variants:
            if len(fields) == 1 and fields[0][2]:
                fn_, ty = fields[0][0], fields[0][1]
                ctor = f"{name}::{vname}(source)" if shape == "tuple" else f"{name}::{vname} {{ {fn_}: source }}"
                impl.append(f"impl From<{ty}> for {name} {{\n    fn from(source: {ty}) -> Self {{ {ctor} }}\n}}")
        out_impls.append((name, impl))
    if not out_impls:
        return text, ""
    counts["thiserror derive expanded"] = len(out_impls)
    gen = "\n// [port, T9-derive] The `thiserror::Error` derives of this file, expanded by scripts/port_seed_tikv.py from the\n// dropped `#[error(..)]`, `#[from]` and `#[source]` attributes: the same messages, sources and conversions.\n"
    for name, impl in out_impls:
        gen += "\n" + "\n".join(impl) + "\n"
    return text, gen


def header(orig, crate="tikv"):
    if crate == "farmhash":
        return (f"//! The `farmhash` crate 1.1.5 (crates.io), `src/{orig}`, carried verbatim as a shim (T9-import): the hash of\n"
                f"//! `Key::gen_hash`. Seeded by scripts/port_seed_tikv.py (edition-2015 `use` paths rewritten only).\n\n")
    return (f"//! Port of TiKV `{orig}` (pinned: third_party/tikv.lock, v8.5.8).\n"
            f"//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror\n"
            f"//! derive and the declarations of unported modules only); every further edit is logged in\n"
            f"//! docs/ghost-log/tikv/port-audit.md.\n\n")


def strip_derives(line, counts):
    m = DERIVE.search(line)
    if not m:
        return line
    items = [x.strip() for x in m.group(1).split(",") if x.strip()]
    kept = [x for x in items if x not in DROP_DERIVES]
    if len(kept) == len(items):
        return line
    counts["proc-macro derive dropped"] = counts.get("proc-macro derive dropped", 0) + 1
    if kept:
        return line[:m.start()] + "#[derive(" + ", ".join(kept) + ")]" + line[m.end():]
    return line[:m.start()] + line[m.end():]


def seed(entry, force):
    orig, dest, crate = entry
    root = ROOTS.get(crate, ORIG)
    if root is None:
        print(f"{orig}: the {crate} crate's source is not on this machine (cargo registry), skipped")
        return
    src = os.path.join(root, orig)
    dst = os.path.join(PORT, dest)
    if os.path.exists(dst) and not force:
        print(f"{orig}: exists, skipped (use --force)")
        return
    counts, out, pending_use = {}, [], []
    text = open(src).read()
    n_multi = len(MULTILINE_DERIVE.findall(text))
    if n_multi:
        text = MULTILINE_DERIVE.sub(lambda m: "#[derive(" + " ".join(m.group(1).split()) + ")]", text)
        counts["multi-line derive joined"] = n_multi
    rules = rules_for(crate)
    n_mem = len(DROP_USE_MEMBER.findall(text))
    if n_mem:
        text = DROP_USE_MEMBER.sub("", text)
        counts["unported module's re-export dropped"] = n_mem
    text, n_exp = expand_thiserror(text, counts)
    for line in text.splitlines(keepends=True):
        if DROP_ATTR.match(line):
            counts["#[error] attribute dropped"] = counts.get("#[error] attribute dropped", 0) + 1
            continue
        if EXTERN_CRATE.match(line):
            counts["extern crate declaration dropped"] = counts.get("extern crate declaration dropped", 0) + 1
            while out and re.match(r"^\s*#\[(cfg|allow)\(.*\)\]\s*$", out[-1]):
                out[-1] = "// [port, T9-import] " + out[-1].strip() + "\n"   # its attribute goes with it
            out.append("// [port, T9-import] " + line.strip() + "  (the port links no crates)\n")
            continue
        if THISERROR_USE.match(line):
            counts["thiserror derive import dropped"] = counts.get("thiserror derive import dropped", 0) + 1
            out.append("// [port, T9-derive] " + line.strip() + "  (the derive is expanded at the end of this file)\n")
            continue
        if TESTS_REEXPORT.match(line):
            counts["tests re-export cfg-gated"] = counts.get("tests re-export cfg-gated", 0) + 1
            out.append("#[cfg(test)] // [port, T9-cfg]\n")
            out.append(line)
            continue
        if INTRINSIC_UNLIKELY.match(line):
            counts["std::intrinsics likely/unlikely -> shim"] = 1
            im = INTRINSIC_UNLIKELY.match(line)
            if im.group(1).startswith("use"):
                out.append("use crate::ports::tikv::shims::" + im.group(2) + "; // [port, T9-import] the branch hints, without `core_intrinsics`\n")
            else:   # a member of a `use std::{..}` group: dropped there, imported on its own line after the group
                pending_use.append("use crate::ports::tikv::shims::" + im.group(2) + "; // [port, T9-import] the branch hints, without `core_intrinsics`\n")
            continue
        if pending_use and line.startswith("};"):
            out.append(line)
            out.extend(pending_use)
            pending_use = []
            continue
        if crate == "farmhash" and FARMHASH_USE.match(line):
            counts["edition-2015 use path"] = counts.get("edition-2015 use path", 0) + 1
            line = "use " + ("self::" if orig == "src/lib.rs" else "super::") + line[4:]
        if crate == "farmhash" and RANGE_2015.search(line):
            counts["edition-2015 range pattern"] = counts.get("edition-2015 range pattern", 0) + 1
            line = RANGE_2015.sub(r"\1..=\2", line)
        if TESTS_MOD.match(line) and crate == "tikv":
            counts["tests module cfg-gated"] = counts.get("tests module cfg-gated", 0) + 1
            out.append("#[cfg(test)] // [port, T9-cfg] TiKV exposes its mvcc test helpers to other crates; here they compile only as tests\n")
            out.append(line)
            continue
        if CODEC_CRATE.match(line):
            counts["codec crate -> shim"] = counts.get("codec crate -> shim", 0) + 1
            line = CODEC_CRATE.sub(lambda m: m.group(1) + SHIMS + "::codec::", line)
        if DROP_MODS.match(line):
            counts["unported module declaration dropped"] = counts.get("unported module declaration dropped", 0) + 1
            out.append("// [port, T9-mod] " + line.strip() + "  (not ported; its items come from the shims)\n")
            continue
        new = strip_derives(line, counts)
        for rx, rep, tag in rules:
            n = len(rx.findall(new))
            if n:
                new = rx.sub(rep, new)
                counts[tag] = counts.get(tag, 0) + n
        out.append(new)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, "w") as f:
        f.write(header(orig, crate))
        f.writelines(out)
        if n_exp:
            for rx, rep, tag in rules:   # the expansion names the same crates the attributes did
                n_exp = rx.sub(rep, n_exp)
            f.write(n_exp)
    total = sum(counts.values())
    detail = ", ".join(f"{k}: {v}" for k, v in sorted(counts.items()))
    print(f"{orig} -> {dest}: {len(out)} lines, {total} rewrites ({detail})")


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    force = "--force" in sys.argv
    todo = FILES if not args else [e for e in FILES if e[0] in args or e[1] in args]
    for e in todo:
        seed(e, force)

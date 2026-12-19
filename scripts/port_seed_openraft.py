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


# ---------------------------------------------------------------------------------------------------
# O2: the verified region inside `verus!`. A tier file (roadmap §0: the Engine and its state) gets
# `use vstd::prelude::*;` and a `verus! { ... }` around its items (after its `use` lines); its
# `Display`/`Debug`/`Validate` impls are `#[verifier::external]` (formatting and the validit checks
# are host-side; O3 turns the latter into type invariants); the panic macros are routed to
# shims/verus_glue.rs (deferred obligations, O3). Each edit is counted.
TIER_PREFIXES = ("engine/", "raft_state/", "vote/", "progress/", "membership/", "proposer/", "log_id/", "entry/", "quorum/",
                 # the plain data the engine constructs and reads: the errors, the wire messages, the
                 # replication records, the snapshot records
                 "errors/", "raft/message/")
TIER_FILES = {"log_id_range.rs", "change_members.rs", "node.rs", "utime.rs",
              "replication/response.rs", "replication/replicate.rs", "replication/replication_session_id.rs",
              "replication/payload.rs", "replication/event_watcher.rs", "replication/replication_context.rs", "replication/stream_state.rs", "core/server_state.rs", "storage/snapshot.rs", "storage/snapshot_meta.rs",
              "raft/linearizable_read/read_log_id.rs", "storage/snapshot_signature.rs",
              # [O2 step 5] the carrier and the plain data it matches on
              "core/raft_core.rs", "core/notification.rs", "core/notification_name.rs", "core/stage.rs",
              "core/sm/response.rs", "core/raft_msg/membership_payloads.rs",
              "raft/linearizable_read/linearizer_option.rs"}
# host-side error plumbing (`AnyError`, `std::io`): declared opaque where the tier names its types
TIER_EXCLUDE = {("openraft", "errors/error_source.rs"), ("openraft", "errors/storage_error.rs"),
                ("openraft", "errors/storage_io_result.rs"),
                # a `Display` adaptor over a formatting closure
                ("quorum-set", "progress/display_vec_progress.rs")}
GLUE = "crate::ports::openraft::shims::verus_glue::"
PANIC_MACROS = re.compile(r"(?<![\w:])(debug_assert_eq|debug_assert_ne|debug_assert|assert_eq|assert_ne|assert|unreachable|panic)!\(")
# `Deref`/`DerefMut` impls (newtype sugar): Verus has no auto-deref through a user `Deref`, and the
# `Self::Target` projection of the undeclared trait is an internal panic (vir/recursive_types.rs:257)
EXTERNAL_IMPL = re.compile(r"^impl\b.*\b(Display|Debug|Validate|Deref|DerefMut)\b.*\bfor\b")
TOP_USE = re.compile(r"^(pub(\([a-z]+\))? )?use ")
CONST_STR = re.compile(r"^(\s*(pub(\([a-z]+\))? )?const [A-Z_0-9]+: )&str\b")
# A function returning `impl Trait` (iterators over the membership maps, a lease display) is host-side
# glue over std collections: Verus's erasure has no representation for the opaque type (an internal
# panic at `membership::nodes`), so the function is trusted (`external_body`) and its callers reason
# about it through its signature only (T6; the raft-rs port keeps the same functions outside `verus!`).
IMPL_RET = re.compile(r"^\s*(pub(\([a-z]+\))? )?fn \w+.*-> impl ")

STR_LIT = re.compile(r'"(?:[^"\\]|\\.)*"|\'(?:[^\'\\]|\\.)\'')

def brace_delta(line):
    """`{` minus `}` on a line, ignoring string and char literals and a trailing `//` comment."""
    s = STR_LIT.sub("", line)
    s = s.split("//")[0]
    return s.count("{") - s.count("}")

def block_end(lines, i):
    """Index of the line closing the block whose header starts at line `i` (the header may span lines)."""
    j = i
    while brace_delta(lines[j]) == 0 and not lines[j].rstrip().endswith("{"):
        j += 1
    depth = 0
    while True:
        depth += brace_delta(lines[j])
        if depth <= 0:
            return j
        j += 1

FN_LINE = re.compile(r"^(\s*)(pub(\([a-z]+\))? )?(const )?(async )?fn \w+")
FMT_MACRO = re.compile(r"(?<![\w:])(write|writeln|format)!\(")

STRUCT_LINE = re.compile(r"^(\s*)(pub(\([a-z]+\))? )?struct \w+")
FIELD_LINE = re.compile(r"^(\s+)([a-z_][a-z_0-9]*)\s*:")

def open_fields(lines, counts):
    """[O2, T13] Verus reads a datatype with any private field as opaque outside its module, which
    forbids the field expressions the handlers use on the engine's state; every struct field of the
    tier is `pub(crate)` (a visibility change only)."""
    out = list(lines); i = 0; n = 0
    while i < len(out):
        l = out[i]
        if STRUCT_LINE.match(l) and not l.strip().startswith("//") and not l.rstrip().endswith(";"):
            j = i
            while not out[j].rstrip().endswith("{") and not out[j].rstrip().endswith(";"):
                j += 1
            if out[j].rstrip().endswith(";"):
                i = j + 1
                continue
            k = block_end(out, j)
            depth = 0
            for m in range(j, k + 1):
                if m > j and depth == 1:
                    f = FIELD_LINE.match(out[m])
                    if f and not out[m].strip().startswith("//"):
                        # `pub` (not `pub(crate)`): an `open spec fn` or a `requires`/`ensures` of a `pub`
                        # function may name the field only if it is as visible as the function
                        out[m] = f.group(1) + "pub " + out[m][len(f.group(1)):]
                        n += 1
                    elif re.match(r"^\s*pub\(crate\) [a-z_][a-z_0-9]*\s*:", out[m]):
                        # [O3] the same for a `pub(crate)` field (the order specifications are `open`)
                        ind = out[m][: len(out[m]) - len(out[m].lstrip())]
                        out[m] = ind + "pub " + out[m].lstrip()[len("pub(crate) "):]
                        n += 1
                depth += brace_delta(out[m])
            i = k + 1
            continue
        i += 1
    if n:
        counts["T13 (struct field made pub: Verus datatype transparency)"] = counts.get("T13 (struct field made pub: Verus datatype transparency)", 0) + n
    return out

LOOP_KW = re.compile(r"^\s*(for |while |loop\b|while let )")

def replace_fns(lines, mapping, counts):
    """Replace whole functions by name (attributes, signature, body; the doc comment above stays)."""
    out = list(lines)
    for name, new_text in mapping:
        hits = [i for i, l in enumerate(out) if FN_LINE.match(l) and re.search(r"\bfn " + re.escape(name) + r"[<(]", l)]
        assert len(hits) == 1, (name, hits)
        i = hits[0]
        start = i
        while start > 0 and out[start - 1].strip().startswith("#["):
            start -= 1
        j = i
        while not out[j].rstrip().endswith("{"):
            j += 1
        k = block_end(out, j)
        out[start:k + 1] = new_text.rstrip("\n").split("\n")
        counts[FN_LABEL] = counts.get(FN_LABEL, 0) + 1
    return out

def mark_loop_fns(lines, counts):
    """A function with a loop gets `#[verifier::loop_isolation(false)]`: its loops read the lengths and
    bounds established before them (Verus isolates loop bodies by default; the file-level form of the
    attribute is not read in a module file)."""
    out = list(lines); i = 0; n = 0
    while i < len(out):
        l = out[i]
        if FN_LINE.match(l) and not l.strip().startswith("//"):
            j = i
            while not out[j].rstrip().endswith("{") and not out[j].rstrip().endswith(";"):
                j += 1
            if out[j].rstrip().endswith(";"):
                i = j + 1
                continue
            k = block_end(out, j)
            a = i - 1; external = False
            while a >= 0 and out[a].strip().startswith("#["):
                if "verifier::external" in out[a]:
                    external = True
                a -= 1
            if not external and any(LOOP_KW.match(b) for b in out[j + 1:k]):
                out.insert(i, FN_LINE.match(l).group(1) + "#[verifier::loop_isolation(false)]")
                n += 1; k += 1
            i = k + 1
            continue
        i += 1
    if n:
        counts["loop_isolation(false) on a function with a loop"] = counts.get("loop_isolation(false) on a function with a loop", 0) + n
    return out

def mark_fmt_fns(lines, counts):
    """A function (outside the external impls) whose body formats text is host-side glue: `external_body`
    (T8 in the raft-rs ledger; here the body stays in place, trusted)."""
    out = list(lines); i = 0; n = 0
    while i < len(out):
        l = out[i]
        if l.strip() == "#[verifier::external]" and i + 1 < len(out) and out[i + 1].lstrip().startswith("impl"):
            i = block_end(out, i + 1) + 1
            continue
        if FN_LINE.match(l) and not l.strip().startswith("//"):
            j = i
            while not out[j].rstrip().endswith("{") and not out[j].rstrip().endswith(";"):
                j += 1
            if out[j].rstrip().endswith(";"):
                i = j + 1
                continue
            k = block_end(out, j)
            sig0 = " ".join(out[i:j + 1])
            if ("Formatter" in sig0 or "fmt::Result" in sig0) or any(FMT_MACRO.search(b) for b in out[j:k + 1] if not b.strip().startswith("//")):
                a = i - 1; marked = False
                while a >= 0 and out[a].strip().startswith("#["):
                    if "verifier::external" in out[a]:
                        marked = True
                    a -= 1
                if not marked:
                    sig = " ".join(out[i:j + 1])
                    attr = "#[verifier::external]" if ("Formatter" in sig or "fmt::Result" in sig) else "#[verifier::external_body]"
                    out.insert(i, FN_LINE.match(l).group(1) + attr)
                    n += 1; k += 1
            i = k + 1
            continue
        i += 1
    if n:
        counts["T8 (formatting body trusted: external_body)"] = counts.get("T8 (formatting body trusted: external_body)", 0) + n
    return out

# [O2, T3] Verus rejects a `mut` by-value receiver: the body binds `let mut this = self` instead.
DEMUT_SELF = {("openraft", "progress/entry/mod.rs"): ["with_inflight"],
              ("openraft", "raft/linearizable_read/linearizer_option.rs"): ["with_wait_timeout"],
              ("openraft", "membership/membership.rs"): ["change", "compute_target_membership"]}

def demut_self(lines, names, counts):
    out = list(lines)
    for name in names:
        idx = [i for i, l in enumerate(out) if re.match(r"^\s*(pub(\([a-z]+\))? )?fn " + name + r"\(mut self\b", l)]
        assert len(idx) == 1, (name, idx)
        i = idx[0]
        out[i] = out[i].replace("(mut self", "(self", 1)
        j = i
        while not out[j].rstrip().endswith("{"):
            j += 1
        k = block_end(out, j)
        indent = re.match(r"^\s*", out[i]).group(0)
        assert out[k] == indent + "}", (name, out[k])
        changed = 0
        for m in range(j + 1, k):
            new = re.sub(r"\bself\b", "this", out[m])
            if new != out[m]:
                changed += 1; out[m] = new
        out.insert(j + 1, indent + "    let mut this = self;")
        counts["T3 (`mut self` receiver: `let mut this = self`)"] = counts.get("T3 (`mut self` receiver: `let mut this = self`)", 0) + changed + 2
    return out

def in_tier(origin, rel):
    if (origin, rel) in TIER_EXCLUDE:
        return False
    return origin == "quorum-set" or (origin == "openraft" and (rel.startswith(TIER_PREFIXES) or rel in TIER_FILES))

# [O2, T10] The `validit::Valid<T>` wrapper is erased: it validates only under `cfg(debug_assertions)`
# and is otherwise the identity, and Verus has no auto-deref through a user `Deref`. O3 restates the
# `Validate` checks as the type invariants.
VALID_NEW = re.compile(r"(?<![\w:])Valid::new\(")
VALID_USE = "use crate::ports::openraft::shims::validit::Valid;"

def erase_valid(lines, counts):
    out = []; n = 0
    for line in lines:
        if line.strip() == VALID_USE:
            n += 1; continue
        if line.strip().startswith("//"):
            out.append(line); continue
        s = line; changed = False
        while True:
            k = s.find("Valid<")
            while k > 0 and (s[k - 1].isalnum() or s[k - 1] == "_" or s[k - 1] == ":"):
                k = s.find("Valid<", k + 1)
            if k < 0:
                break
            j = _matching_gt(s, k + 5)
            assert j > 0, line
            s = s[:k] + s[k + 6:j] + s[j + 1:]; changed = True
        s2 = VALID_NEW.sub("(", s)
        s2 = s2.replace("old_progress.into_inner().", "old_progress.")
        if s2 != s:
            s = s2; changed = True
        if changed:
            n += 1
        out.append(s)
    if n:
        counts["T10 (validit wrapper erased)"] = counts.get("T10 (validit wrapper erased)", 0) + n
    return out

# [O2, T11] A host operation whose Rust form Verus cannot take (a provided method of an external
# trait, an associated constant) goes through a function of shims/verus_glue.rs.
HOST_NOW = re.compile(r"(?<![\w:])C::now\(\)")
UNWRAP_RE = re.compile(r"\.(unwrap|expect)\(")

def wrap_verus(lines, counts, stubs=""):
    out = []
    n_glue = 0; n_ext = 0
    for line in lines:
        s = line.strip()
        if not s.startswith("//"):
            new, n = PANIC_MACROS.subn(GLUE + r"\1!(", line)
            if n:
                n_glue += n; line = new
            if EXTERNAL_IMPL.match(line):
                out.append("#[verifier::external]")
                n_ext += 1
            # [T13] a crate-private trait's default methods are missing from the other modules' context
            # (Verus internal panic, vir/sst_to_air.rs:1991, reproduced on a two-module probe)
            if line.startswith("pub(crate) trait "):
                line = "pub trait " + line[len("pub(crate) trait "):]
                counts["T13 (trait made pub: Verus default-method context)"] = counts.get("T13 (trait made pub: Verus default-method context)", 0) + 1
            # [T13, O3] a crate-private datatype cannot appear in an `open spec fn` of a `pub` trait impl
            # (the order specifications of O3: "field expression for a non-visible datatype")
            for kw in ("struct", "enum"):
                if line.startswith(f"pub(crate) {kw} "):
                    line = f"pub {kw} " + line[len(f"pub(crate) {kw} "):]
                    counts["T13 (datatype made pub: open spec visibility)"] = counts.get("T13 (datatype made pub: open spec visibility)", 0) + 1
            # [O3] a debug-only check is a stated invariant the code relies on: it is an obligation in every
            # build (`cfg(debug_assertions)` attributes dropped, `cfg!(debug_assertions)` read as true)
            if line.strip() == "#[cfg(debug_assertions)]":
                counts["O3 debug check made unconditional"] = counts.get("O3 debug check made unconditional", 0) + 1
                continue
            if "cfg!(debug_assertions)" in line:
                line = line.replace("cfg!(debug_assertions)", "true")
                counts["O3 debug check made unconditional"] = counts.get("O3 debug check made unconditional", 0) + 1
            # the panic family is O3's: `unwrap`/`expect` go through the glue trait (trusted for now)
            new, n = UNWRAP_RE.subn(r".\1_glue(", line)
            if n:
                counts["panic site routed to glue (O3 obligation)"] = counts.get("panic site routed to glue (O3 obligation)", 0) + n; line = new
            new, n = HOST_NOW.subn(GLUE + "now()", line)
            if n:
                counts["T11 (host operation through a glue function)"] = counts.get("T11 (host operation through a glue function)", 0) + n; line = new
            if IMPL_RET.match(line):
                out.append(line[:len(line) - len(line.lstrip())] + "#[verifier::external_body]")
                counts["T6 (impl-Trait return: external_body)"] = counts.get("T6 (impl-Trait return: external_body)", 0) + 1
            # verus! treats a `const` like a function: a borrowed constant needs its lifetime (T3)
            new, n = CONST_STR.subn(r"\1&'static str", line)
            if n:
                counts["T3 (const &str lifetime)"] = counts.get("T3 (const &str lifetime)", 0) + n; line = new
        out.append(line)
    out = mark_fmt_fns(out, counts)
    out = open_fields(out, counts)
    last = -1
    for i, l in enumerate(out):
        if TOP_USE.match(l):
            last = i
    if last < 0:
        last = 0
        while last < len(out) and (out[last].startswith("//!") or out[last].startswith("#![") or out[last].strip() == ""):
            last += 1
        last -= 1
    uses = ["use vstd::prelude::*;"]
    if any(("unwrap_glue(" in l or "expect_glue(" in l) for l in out):
        uses.append("use crate::ports::openraft::shims::verus_glue::UnwrapGlue;")
    out = out[:last + 1] + uses + ["", "verus! {"] + out[last + 1:]
    while out and out[-1].strip() == "":
        out.pop()
    if stubs:
        out.extend(stubs.rstrip("\n").split("\n"))
        counts[STUB_LABEL] = counts.get(STUB_LABEL, 0) + stubs.count("impl")
    out.append("")
    out.append("} // verus!")
    if n_glue:
        counts["panic site routed to glue (O3 obligation)"] = counts.get("panic site routed to glue (O3 obligation)", 0) + n_glue
    if n_ext:
        counts["impl marked external (formatting, validit)"] = counts.get("impl marked external (formatting, validit)", 0) + n_ext
    counts["verus! wrapper (lines)"] = counts.get("verus! wrapper (lines)", 0) + 5
    return out

# A macro_rules! in a vendored crate is exported there with #[macro_export] (crate root); inside this
# crate it is reached by path instead, which needs a `pub(crate) use` after the definitions (T1).
MACRO_EXPORT = re.compile(r"^\s*#\[macro_export\]\s*$")
APPEND = {("validit", "macros.rs"): "\npub(crate) use {be_true, equal, greater, greater_equal, less, less_equal};\n"}

# T9 removals: (origin, rel) -> list of (start marker, end marker, inclusive) or exact lines to delete.
REMOVE_LINES = {("quorum-set", "quorum/quorum_set_impl.rs"): ["use crate::Node;", "use crate::QuorumTree;"],
                # [O2, T9] the `(Term, u64)` log ids of the std leader id: dead at the adv configuration, and
                # their macro-generated impls cannot be placed inside `verus!` (the module is not ported)
                ("openraft", "log_id/mod.rs"): ["mod std_log_id;"]}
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

# [O2, T3] per-file substitutions for syntax Verus's erasure rejects, each a (old, new, ledger label):
# a trait method returning `Self` needs `where Self: Sized` (the erased signature is type-checked
# without the trait's implicit bound); a closure returned inside an `impl Iterator` must take its
# captured `&self` by `move` (the erasure routes captures through a local the closure would outlive).
PC_DOC = ("    /// Compare this vote with another vote by partial order.\n    ///\n"
          "    /// Returns `Some(Ordering)` if the votes are comparable, `None` if incomparable.\n"
          "    /// Votes are compared first by leader_id, then by committed status.\n"
          "    /// When leader IDs are incomparable, committed votes are considered greater\n"
          "    /// than uncommitted ones to minimize election conflicts.\n")
TOV = ("    /// Convert to the openraft-provided [`Vote`] struct.\n    ///\n"
       "    /// This creates an owned [`Vote<LID>`] from any vote implementation.\n"
       "    /// [`Vote`] is openraft's standard vote representation, which differs from\n"
       "    /// user-defined vote types that may be optimized for storage.\n"
       "    fn to_owned_vote(&self) -> Vote<Self::LeaderId> {\n"
       "        Vote::from_leader_id(self.leader_id().clone(), self.is_committed())\n    }\n")
PC_SIG = "    fn partial_cmp<V>(&self, other: &V) -> Option<std::cmp::Ordering>\n    where V: RaftVote<LeaderId = Self::LeaderId> {\n"
PC_BODY = ("        let self_ref: RefVote<'_, Self::LeaderId> = RefVote::new(self.leader_id(), self.is_committed());\n"
           "        let other_ref: RefVote<'_, Self::LeaderId> = RefVote::new(other.leader_id(), other.is_committed());\n"
           "        PartialOrd::partial_cmp(&self_ref, &other_ref)\n    }\n")
TT_FN = ("    fn to_type<T>(&self) -> T\n    where T: RaftLogId<CommittedLeaderId = Self::CommittedLeaderId> {\n"
         "        T::new(self.committed_leader_id().clone(), self.index())\n    }\n")
O2_EXTRA = {
    ("openraft", "entry/raft_entry.rs"): [
        ("fn new(log_id: LogId<Self::CommittedLeaderId>, payload: Self::Payload) -> Self;",
         "fn new(log_id: LogId<Self::CommittedLeaderId>, payload: Self::Payload) -> Self where Self: Sized;",
         "T3 (trait method returning Self: `where Self: Sized`)")],
    ("openraft", "log_id/log_index_option_ext.rs"): [
        ("    fn prev_index(&self) -> Self;", "    fn prev_index(&self) -> Self where Self: Sized;",
         "T3 (trait method returning Self: `where Self: Sized`)")],
    ("openraft", "proposer/candidate.rs"): [
        ("self.progress().iter().filter(|item| item.val).map(|item| item.id.clone())",
         "self.progress().iter().filter(move |item| item.val).map(move |item| item.id.clone())",
         "T3 (returned closure: `move`)")],
    # `verify_intersection` is quorum-set's self-check over all 2^n candidate sets (tests and docs;
    # no engine path calls it): outside the verified region
    ("quorum-set", "quorum/quorum_intersection.rs"): [
        ("    fn bridge_to(&self, other: Other) -> Self;", "    fn bridge_to(&self, other: Other) -> Self where Self: Sized;",
         "T3 (trait method returning Self: `where Self: Sized`)"),
        ("pub fn verify_intersection<A, B>(a: &A, b: &B) -> bool\n", "#[verifier::external]\npub fn verify_intersection<A, B>(a: &A, b: &B) -> bool\n",
         "T9 (quorum-set self-check outside the verified region: external)")],
    # the validity check reports through `Box<dyn Error>` (no Verus representation); O3 restates it as
    # the type invariant
    ("quorum-set", "progress/vec_progress.rs"): [
        ("    fn validate_voter_order(&self) -> Result<(), Box<dyn Error>> {\n",
         "    #[verifier::external]\n    fn validate_voter_order(&self) -> Result<(), Box<dyn Error>> {\n",
         "T9 (validit check outside the verified region: external)"),
        # the candidate ids go through a `Vec<Id>` (ids are `Copy`-sized integers at the one type
        # configuration): Verus has no representation for `Map<slice::Iter, closure>`, and `is_quorum`
        # asks for a `Clone` iterator, which `slice::Iter` is
        ("            let ids = entries[..=i].iter().map(|entry| entry.id());\n            if quorum_set.is_quorum(ids) {\n",
         "            let mut ids: Vec<Entry::Id> = Vec::new();\n            for entry in entries[..=i].iter() {\n                ids.push(entry.id().clone());\n            }\n            if quorum_set.is_quorum(ids.iter()) {\n",
         "T3 (iterator chain: explicit loop)"),
        ("                    let it = self.entries[0..=i].iter().map(|item| item.id());\n",
         "                    let mut it: Vec<Entry::Id> = Vec::new();\n                    for item in self.entries[0..=i].iter() {\n                        it.push(item.id().clone());\n                    }\n",
         "T3 (iterator chain: explicit loop)"),
        ("                    if self.quorum_set.is_quorum(it) {\n", "                    if self.quorum_set.is_quorum(it.iter()) {\n",
         "T3 (iterator chain: explicit loop)"),
        ("            self.entries.swap(i, i + 1);\n", "            crate::ports::openraft::shims::verus_glue::vec_swap(&mut self.entries, i, i + 1);\n",
         "T11 (host operation through a glue function)", 2),
        # the debug-build self-check (O3 restates it as the type invariant)
        ('        self.validate().expect_glue("VecProgress progress invariant violation");\n', "",
         "validit check dropped in the port (O3 obligation)")],
    # [O2, T3] A trait method whose type parameter is bounded by the trait itself is rejected by Verus
    # (a default body: internal panic in `inherit_default_bodies`; a required method: "cyclic
    # self-reference"). `RaftVote::partial_cmp` moves, body and all, to the extension trait
    # `RaftVoteExt` (its bound names the supertrait); `RaftLogId::to_type` is used by tests only and
    # is removed (T9).
    ("openraft", "vote/raft_vote.rs"): [
        ("\n" + PC_DOC + "    fn partial_cmp<V>(&self, other: &V) -> Option<Ordering>\n    where V: RaftVote<LeaderId = Self::LeaderId> {\n" + PC_BODY, "",
         "T3 (trait method bounded by its own trait: moved to the extension trait)"),
        # `to_owned_vote` builds a `Vote<_>: RaftVote` in its default body: the same self-reference
        ("\n" + TOV, "", "T3 (trait method bounded by its own trait: moved to the extension trait)"),
        ("pub trait RaftVoteExt: RaftVote {\n",
         "pub trait RaftVoteExt: RaftVote {\n" + TOV + "\n" + PC_DOC + "    fn partial_cmp<V>(&self, other: &V) -> Option<Ordering>\n    where V: RaftVote<LeaderId = Self::LeaderId> {\n" + PC_BODY + "\n",
         "T3 (trait method bounded by its own trait: moved to the extension trait)")],
    ("openraft", "vote/committed.rs"): [
        ("use crate::ports::openraft::vote::RaftVote;\n", "use crate::ports::openraft::vote::RaftVote;\nuse crate::ports::openraft::vote::raft_vote::RaftVoteExt;\n",
         "T3 (trait method bounded by its own trait: moved to the extension trait)")],
    ("openraft", "log_id/raft_log_id.rs"): [
        ("    /// Converts this log ID into another type that implements [`RaftLogId`].\n    fn to_type<T>(&self) -> T\n    where T: RaftLogId<CommittedLeaderId = Self::CommittedLeaderId> {\n        T::new(self.committed_leader_id().clone(), self.index())\n    }\n\n", "",
         "T9 (test-only trait method removed)")],
    ("openraft", "engine/handler/leader_handler/mod.rs"): [
        ("        Some(now.saturating_duration_since(activity_at))\n",
         "        Some(crate::ports::openraft::shims::verus_glue::saturating_duration_since(now, activity_at))\n",
         "T11 (host operation through a glue function)")],
    ("openraft", "engine/engine_config.rs"): [
        ("            AsyncRuntimeOf::thread_rng().random_range(self.election_timeout_min..self.election_timeout_max);\n",
         "            crate::ports::openraft::shims::verus_glue::random_range(self.election_timeout_min, self.election_timeout_max);\n",
         "T11 (host operation through a glue function)"),
        ("                election_timeout: Duration::ZERO, // sampled below\n",
         "                election_timeout: crate::ports::openraft::shims::verus_glue::duration_zero(), // sampled below\n",
         "T11 (host operation through a glue function)"),
        # the engine configuration is read off the host `Config` (field reads of an opaque type)
        ("    pub(crate) fn new(id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, config: &Config) -> Self {\n",
         "    #[verifier::external_body]\n    pub(crate) fn new(id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, config: &Config) -> Self {\n",
         "T12 (boundary constructor trusted: external_body)")],
    ("openraft", "engine/handler/establish_handler/mod.rs"): [
        ("        self.leader.as_mut().map(|x| x.as_mut())\n",
         "        match self.leader.as_mut() {\n            Some(x) => Some(&mut **x),\n            None => None,\n        }\n",
         "T3 (Option combinator with a closure: match)")],
    # the generic `From<I: IntoIterator>` is the API's sugar; Verus's trait-conflict checker reads the
    # header of an external impl too and has no `IntoIterator::Item`, so the port offers the three
    # concrete conversions the hosts use (a set, a vector, an array), outside the region
    ("openraft", "change_members.rs"): [
        # the derived `Clone` of the recursive enum (`Batch(Vec<Self>)`) is a dependency cycle for
        # Verus; a hand-written clone carries the derive's meaning, trusted (T3)
        ("#[derive(Debug, Clone)]\n#[derive(PartialEq, Eq)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub enum ChangeMembers<NID, N>\n",
         "#[derive(Debug)]\n#[derive(PartialEq, Eq)]\n#[cfg_attr(feature = \"serde\", derive(serde::Deserialize, serde::Serialize), serde(bound = \"\"))]\npub enum ChangeMembers<NID, N>\n",
         "T3 (derived Clone of a recursive enum written out, trusted)"),
        ("    Batch(Vec<ChangeMembers<NID, N>>),\n}\n", """    Batch(Vec<ChangeMembers<NID, N>>),
}

impl<NID, N> Clone for ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
{
    // [O2, T3] the derived clone of a recursive enum is a dependency cycle for Verus; the
    // hand-written clone is trusted with the derive's meaning
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        match self {
            Self::AddVoterIds(v) => Self::AddVoterIds(v.clone()),
            Self::AddVoters(v) => Self::AddVoters(v.clone()),
            Self::RemoveVoters(v) => Self::RemoveVoters(v.clone()),
            Self::ReplaceAllVoters(v) => Self::ReplaceAllVoters(v.clone()),
            Self::AddNodes(v) => Self::AddNodes(v.clone()),
            Self::SetNodes(v) => Self::SetNodes(v.clone()),
            Self::RemoveNodes(v) => Self::RemoveNodes(v.clone()),
            Self::ReplaceAllNodes(v) => Self::ReplaceAllNodes(v.clone()),
            Self::Batch(v) => Self::Batch(v.clone()),
        }
    }
}
""", "T3 (derived Clone of a recursive enum written out, trusted)"),
        ("""impl<NID, N, I> From<I> for ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
    I: IntoIterator<Item = NID>,
{
    fn from(r: I) -> Self {
        let ids = r.into_iter().collect::<BTreeSet<NID>>();
        ChangeMembers::ReplaceAllVoters(ids)
    }
}
""", """#[verifier::external]
impl<NID, N> From<BTreeSet<NID>> for ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
{
    fn from(r: BTreeSet<NID>) -> Self {
        let ids = r.into_iter().collect::<BTreeSet<NID>>();
        ChangeMembers::ReplaceAllVoters(ids)
    }
}

#[verifier::external]
impl<NID, N> From<Vec<NID>> for ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
{
    fn from(r: Vec<NID>) -> Self {
        let ids = r.into_iter().collect::<BTreeSet<NID>>();
        ChangeMembers::ReplaceAllVoters(ids)
    }
}

#[verifier::external]
impl<NID, N, const K: usize> From<[NID; K]> for ChangeMembers<NID, N>
where
    NID: NodeId,
    N: Node,
{
    fn from(r: [NID; K]) -> Self {
        let ids = r.into_iter().collect::<BTreeSet<NID>>();
        ChangeMembers::ReplaceAllVoters(ids)
    }
}
""", "T9 (API conversion outside the verified region: external)")],
    ("openraft", "membership/into_nodes.rs"): [
        # the `()` node is not the config's node type, and `(): Clone` is unknown to Verus's conflict checker
        ("""impl<NID> IntoNodes<NID, ()> for BTreeSet<NID>
where NID: NodeId
{
    fn into_nodes(self) -> BTreeMap<NID, ()> {
        self.into_iter().map(|node_id| (node_id, ())).collect()
    }
}
""", "", "T9 (API conversion for another node type removed)"),
        ("impl<NID> IntoNodes<NID, EmptyNode> for BTreeSet<NID>\n", "#[verifier::external]\nimpl<NID> IntoNodes<NID, EmptyNode> for BTreeSet<NID>\n",
         "T9 (API conversion outside the verified region: external)"),
        ("impl<NID, N> IntoNodes<NID, N> for HashMap<NID, N>\n", "#[verifier::external]\nimpl<NID, N> IntoNodes<NID, N> for HashMap<NID, N>\n",
         "T9 (API conversion outside the verified region: external)")],
    # the progress labels are display strings (T8: formatting out of the verified region)
    ("openraft", "raft_state/io_state.rs"): [
        ("fn new_progress<T>(initial_value: Option<T>, id: impl ToString, name: &'static str) -> IOProgress<T>\n",
         "fn new_progress<T>(initial_value: Option<T>, id: String, name: &'static str) -> IOProgress<T>\n", "T8 (display label as a String)"),
        ('            log_progress: new_progress(None, "xx", LOG_PROGRESS_NAME),\n            apply_progress: new_progress(None, "xx", APPLY_PROGRESS_NAME),\n            snapshot: new_progress(None, "xx", SNAPSHOT_PROGRESS_NAME),\n',
         '            log_progress: new_progress(None, crate::ports::openraft::shims::verus_glue::text("xx"), LOG_PROGRESS_NAME),\n            apply_progress: new_progress(None, crate::ports::openraft::shims::verus_glue::text("xx"), APPLY_PROGRESS_NAME),\n            snapshot: new_progress(None, crate::ports::openraft::shims::verus_glue::text("xx"), SNAPSHOT_PROGRESS_NAME),\n',
         "T8 (display label as a String)"),
        ("            log_progress: new_progress(Some(IOId::new(vote)), id, LOG_PROGRESS_NAME),\n            apply_progress: new_progress(applied, id, APPLY_PROGRESS_NAME),\n            snapshot: new_progress(snapshot, id, SNAPSHOT_PROGRESS_NAME),\n",
         "            log_progress: new_progress(Some(IOId::new(vote)), crate::ports::openraft::shims::verus_glue::text(id), LOG_PROGRESS_NAME),\n            apply_progress: new_progress(applied, crate::ports::openraft::shims::verus_glue::text(id), APPLY_PROGRESS_NAME),\n            snapshot: new_progress(snapshot, crate::ports::openraft::shims::verus_glue::text(id), SNAPSHOT_PROGRESS_NAME),\n",
         "T8 (display label as a String)")],
    ("openraft", "raft_state/io_state/io_progress.rs"): [
        ("    pub(crate) fn new_synchronized(v: Option<T>, id: impl ToString, name: &'static str) -> Self\n",
         "    pub(crate) fn new_synchronized(v: Option<T>, id: String, name: &'static str) -> Self\n", "T8 (display label as a String)"),
        ("            id: id.to_string(),\n", "            id,\n", "T8 (display label as a String)"),
        ("    pub(crate) fn set_id(&mut self, id: impl ToString) {\n        self.id = id.to_string();\n",
         "    pub(crate) fn set_id(&mut self, id: String) {\n        self.id = id;\n", "T8 (display label as a String)")],
    # the storage-error subject and verb of an IO id are read by the host callback only
    ("openraft", "raft_state/io_state/io_id.rs"): [
        ("    pub(crate) fn subject(&self) -> ErrorSubject {\n", "    #[verifier::external]\n    pub(crate) fn subject(&self) -> ErrorSubject {\n",
         "T9 (host-side error plumbing: external)"),
        ("    pub(crate) fn verb(&self) -> ErrorVerb {\n", "    #[verifier::external]\n    pub(crate) fn verb(&self) -> ErrorVerb {\n",
         "T9 (host-side error plumbing: external)")],
    # [T4] the term is `u64` at the type config; a macro-generated impl is invisible inside `verus!`
    ("openraft", "vote/raft_term/raft_term_impls.rs"): [
        ("impl_raft_term_infallible!(u8, u16, u32, u64);\nimpl_raft_term_fallible!(u128, i8, i16, i32, i64, i128, usize, isize);\n",
         "impl RaftTerm for u64 {\n    fn next(&self) -> Self {\n        self + 1\n    }\n\n    fn as_u64(&self) -> Option<u64> {\n        Some((*self).into())\n    }\n}\n",
         "T4 monomorphization (lines)")],
    # `BasicNode` (an address string) and `NodeInfo` are not the node type of the config; their constructors format
    ("openraft", "node.rs"): [
        ("    pub fn new(addr: impl ToString) -> Self {\n", "    #[verifier::external]\n    pub fn new(addr: impl ToString) -> Self {\n",
         "T8 (formatting body outside the verified region: external)"),
        ("    pub fn new(raft_addr: impl ToString, data: impl ToString) -> Self {\n",
         "    #[verifier::external]\n    pub fn new(raft_addr: impl ToString, data: impl ToString) -> Self {\n",
         "T8 (formatting body outside the verified region: external)")],
    ("openraft", "engine/handler/following_handler/mod.rs"): [
        # `Batch<T>` is `Vec<T>` at the type config; the trait's `last` shadows the slice method
        ("            entries: Batch::of(entries),\n", "            entries,\n", "T4 monomorphization (lines)"),
        ("        let last_log_id = entries.last().map(|ent| ent.log_id());\n",
         "        let last_log_id = entries.as_slice().last().map(|ent| ent.log_id());\n", "T4 monomorphization (lines)"),
        ("        for (i, m) in memberships.into_iter().enumerate() {\n            crate::ports::openraft::shims::tracing::debug!(\"apply membership config #{} from leader: {}\", i, m);\n            self.state.membership_state.append(Arc::new(m));\n        }\n",
         "        let mut i = 0;\n        for m in memberships.into_iter() {\n            crate::ports::openraft::shims::tracing::debug!(\"apply membership config #{} from leader: {}\", i, m);\n            self.state.membership_state.append(Arc::new(m));\n            i += 1;\n        }\n",
         "T3 (iterator chain: explicit loop)")],
    # `RefUnwindSafe` is an auto trait Verus does not model; the host clock type is a plain `Copy` struct
    ("openraft-rt", "instant.rs"): [("    + RefUnwindSafe\n", "", "T3 (host-shim auto-trait bound dropped)"),
                                    ("    + Unpin\n", "", "T3 (host-shim auto-trait bound dropped)"),
                                    ("    + UnwindSafe\n", "", "T3 (host-shim auto-trait bound dropped)")],
}

from port_openraft_t3 import T3_EXTRA, T3_LATE, T3_LATE2, T3_LATE3  # noqa: E402  (the per-site iterator rewrites, O2)
from port_openraft_o2 import SPEC_STUBS, LABEL as STUB_LABEL  # noqa: E402  (the vstd spec stubs, O2 step 3)
from port_openraft_fns import FN_REPLACE, LABEL as FN_LABEL  # noqa: E402  (whole-function rewrites, O2 step 3)
import port_openraft_to3 as to3  # noqa: E402  (the handler borrow rewrite, TO3)
from port_openraft_carrier import CARRIER  # noqa: E402  (the carrier inside verus!, O2 step 5)
from port_openraft_o3 import O3  # noqa: E402  (panic-freedom: contracts and the orders)
import port_openraft_o4 as o4  # noqa: E402  (the ghost log and the coupling, O4; runs last)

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
# [O6] Test code (cfg(test) only): openraft's unit tests name their type configuration `UTConfig` (the
# port's `C`), a few crate-level test helpers (`crate::testing`, moved to engine/testing.rs), and
# `impls::Vote` (the port's `Vote`). These names occur in no other code; the verified region is unchanged.
TEST_LABEL = "O6 test code: the unit tests' type configuration and helpers (cfg(test) only)"
TEST_RULES = [
    (re.compile(r"^\s*use crate::engine::testing::UTConfig( as C)?;\s*$"), ""),
    (re.compile(r"^\s*type C = UTConfig;\s*$"), ""),
    (re.compile(r"(?<![\w:])UTConfig::<[^<>]*>"), "C"),
    (re.compile(r"(?<![\w:])UTConfig(<[^<>]*>)?(?!\w)"), "C"),
    (re.compile(r"\bcrate::testing::"), "crate::engine::testing::"),
    (re.compile(r"\bcrate::impls::Vote\b"), "crate::Vote"),
    (re.compile(r"Membership<u64, \(\)>"), "Membership<u64, crate::EmptyNode>"),
    # the node type is `EmptyNode` in the port (`()` has no `Clone` in Verus; O2)
    (re.compile(r"(?<=<)((?:u64, )+)\(\)>"), r"\1crate::EmptyNode>"),
    (re.compile(r"\btarget_node: \(\),"), "target_node: crate::EmptyNode {},"),
    (re.compile(r"=>\s*\(\)(?=\s*[,}])"), "=> crate::EmptyNode {}"),
    (re.compile(r"\(\*nid, \*n\)"), "(*nid, n.clone())"),   # `()` is `Copy`, `EmptyNode` is not
    (re.compile(r"\bcrate::engine::testing::UTConfig\b"), "C"),
    (re.compile(r"^(\s*)let (mut )?(\w+) = eng\.new_candidate\((.*)\);"), r"\1eng.new_candidate(\4); let \2\3 = eng.candidate.as_mut().unwrap();"),
    (re.compile(r"^(\s*)let (mut )?(\w+) = eng\.new_pre_candidate\((.*)\);"), r"\1eng.new_pre_candidate(\4); let \2\3 = eng.pre_candidate.as_mut().unwrap();"),
    (re.compile(r"\beng\.state\.deref_mut\(\)"), "&mut eng.state"),
    (re.compile(r"\bForwardToLeader::new\(([^,()]+), \(\)\)"), r"ForwardToLeader::new(\1, crate::EmptyNode {})"),
    (re.compile(r"^(\s*)impl<C> Engine<C, \(\)>"), r"\1impl<C> Engine<C>"),
    # validation is erased in the port (T10): the tests' switch for it goes
    (re.compile(r"^\s*[\w.]+\.enable_validation\((true|false)\);.*$"), ""),
    (re.compile(r"^\s*use openraft_rt_tokio::TokioInstant;\s*$"), ""),
    (re.compile(r"\bTokioInstant::now\(\)"), "crate::ports::openraft::shims::verus_glue::now()"),
    (re.compile(r"\buse openraft_rt_tokio::TokioRuntime;"), "use crate::ports::openraft::shims::host_runtime::HostRuntime as TokioRuntime;"),
]
# [O6] Inline test modules of seeded files that need openraft's async runtime: not run.
TEST_DISABLE = {
    ("openraft", "type_config/util.rs"): "the tokio runtime (`run`, `spawn`, channels)",
    ("openraft", "storage/v2/raft_log_reader.rs"): "futures streams over the tokio runtime",
    ("openraft", "vote/raft_vote.rs"): "a user type implementing `RaftVote`, whose port trait carries the O3 specification functions",
    ("openraft", "vote/leader_id/leader_id_std.rs"): "the std leader-id mode over several integer term types (the port is the adv mode over u64)",
    ("openraft", "vote/raft_term/raft_term_impls.rs"): "`RaftTerm` over several integer types (the port keeps u64)",
    ("openraft", "vote/leader_id/leader_id_cmp.rs"): "a user leader-id type, whose port trait carries the O3 specification functions",
    ("openraft", "engine/command_name.rs"): "the `strum`-derived `as_str`/`ALL`/`COUNT` (the derive is dropped in the port)",
    ("openraft", "core/notification_name.rs"): "the `strum`-derived `as_str`/`ALL`/`COUNT` (the derive is dropped in the port)",
    ("openraft", "engine/command_scheduler.rs"): "`Config::default()` of the host configuration (a shim without `Default`)",
    ("openraft", "node.rs"): "a user `NodeId` type (the port's node id is u64)",
    ("openraft", "log_id/mod.rs"): "the generic `RaftLogId::to_type` (removed in the port, T4)",
}

# [O6] In test code the assertions and unwraps are the real ones: the seed routes them to the glue, whose
# `check`/`unwrap_glue` are proof obligations with no run-time effect (O3), which would make every test pass.
TEST_GLUE_MACRO = re.compile(r"crate::ports::openraft::shims::verus_glue::((?:debug_)?assert(?:_eq|_ne)?|panic|unreachable|unimplemented|todo)!")
TEST_MOD_HEAD = re.compile(r"^(\s*)#\[cfg\((test|any\(test, feature = \"bench\"\))\)\]\s*$")

def call_end(text, i):
    """index just past the `)` closing the call whose `(` is at text[i]"""
    d = 0
    for k in range(i, len(text)):
        if text[k] == "(": d += 1
        elif text[k] == ")":
            d -= 1
            if d == 0: return k + 1
    raise ValueError("unbalanced call")

def split_args(s):
    out, d, cur = [], 0, ""
    for c in s:
        if c in "([{": d += 1
        elif c in ")]}": d -= 1
        if c == "," and d == 0:
            out.append(cur); cur = ""
        else:
            cur += c
    if cur.strip(): out.append(cur)
    return out

# Calls whose port signature takes a `Vec` where openraft took `impl IntoIterator` (T4): an array or set
# literal argument becomes a `Vec`; `VoteResponse::new` takes `&Vote` (openraft: `impl Borrow`);
# `extend_from_same_leader` takes the range `LeaderLogIds` (openraft: the ids of one leader).
VEC_ARG_CALLS = re.compile(r"(\bnew_with_defaults|\bLogIdList::new|\bLogIdList::<[^(]*>::new|\.extend|\bLeader::new|\bLeader::<[^(]*>::new|\bleader_append_entries)\(")
def _rewrite_calls(text, rx, fix):
    pos = 0; res = []
    for m in rx.finditer(text):
        if m.start() < pos: continue
        o = m.end() - 1; e = call_end(text, o)
        res.append(text[pos:o + 1]); res.append(",".join(fix(split_args(text[o + 1:e - 1])))); res.append(")")
        pos = e
    res.append(text[pos:])
    return "".join(res)
def test_call_forms(text, counts):
    def vec_fix(args):
        out = []
        # `new_with_defaults`'s learner set may be any collection expression (a set, an `Option`)
        if len(args) == 2 and args[1].strip() and not args[1].strip().startswith(("[", "btreeset!", "vec!")):
            s = args[1].strip()
            args = [args[0], args[1].replace(s, "crate::ports::openraft::engine::testing::to_vec(" + s + ")", 1)]
        for a in args:
            s = a.strip()
            if s.startswith("["):
                a = a.replace(s, "vec!" + s, 1); counts[TEST_LABEL] = counts.get(TEST_LABEL, 0) + 1
            elif s.startswith("btreeset!"):
                a = a.replace(s, s + ".into_iter().collect::<Vec<_>>()", 1); counts[TEST_LABEL] = counts.get(TEST_LABEL, 0) + 1
            out.append(a)
        return out
    def ref_fix(args):
        if args and not args[0].strip().startswith("&"):
            args[0] = args[0].replace(args[0].strip(), "&" + args[0].strip(), 1); counts[TEST_LABEL] = counts.get(TEST_LABEL, 0) + 1
        return args
    def lli_fix(args):
        if len(args) == 1 and args[0].strip().startswith("["):
            args = [args[0].replace(args[0].strip(), "crate::ports::openraft::engine::testing::leader_log_ids_of(vec!" + args[0].strip() + ")", 1)]
            counts[TEST_LABEL] = counts.get(TEST_LABEL, 0) + 1
        return args
    # the node type's name in expected strings (`()` in openraft's tests, `EmptyNode` in the port)
    text = re.sub(r'"[^"\n]*"', lambda m: m.group(0).replace(": ()", ": EmptyNode").replace(":()", ":EmptyNode"), text)
    # (test code only: these forms also occur in the port's own code, where the tables expect them)
    text = re.sub(r"\.(voter_ids|learner_ids|ids)\(\)\.collect", r".\1().into_iter().collect", text)
    text = re.sub(r"\bIOProgress::new_synchronized\(([^,]+), ([^,]+), ", r"IOProgress::new_synchronized(\1, (\2).to_string(), ", text)
    text = _rewrite_calls(text, VEC_ARG_CALLS, vec_fix)
    text = _rewrite_calls(text, re.compile(r"\bVoteResponse::new\("), ref_fix)
    text = _rewrite_calls(text, re.compile(r"\.extend_from_same_leader\("), lli_fix)
    return text

def unroute_test_code(lines, counts):
    """inside each `#[cfg(test)] mod` block: the std assertion macros and `unwrap`/`expect` again"""
    out = list(lines); i = 0
    while i < len(out):
        if TEST_MOD_HEAD.match(out[i]):
            j = i + 1
            while j < len(out) and out[j].strip().startswith("#["):
                j += 1
            if j < len(out) and re.match(r"^\s*((pub(\([a-z]+\))? )?mod \w+|impl\b.*|(pub(\([a-z]+\))? )?fn \w+.*) \{\s*$", out[j]):
                k = block_end(out, j)
                span = "\n".join(out[j:k + 1])
                new = TEST_GLUE_MACRO.sub(r"\1!", span).replace(".unwrap_glue()", ".unwrap()").replace(".expect_glue(", ".expect(")
                new = test_call_forms(new, counts)
                if new != span:
                    counts[TEST_LABEL] = counts.get(TEST_LABEL, 0) + 1
                    nl = new.split("\n")
                    out[j:k + 1] = nl
                    k = j + len(nl) - 1
                # Verus does not erase `#[test]` functions inside `verus!`: the test code is external to it
                if not any("verifier::external" in out[x] for x in range(i, j)):
                    ind = out[i][:len(out[i]) - len(out[i].lstrip())]
                    out.insert(i + 1, ind + "#[verifier::external]")
                    k += 1
                    counts[TEST_LABEL] = counts.get(TEST_LABEL, 0) + 1
                i = k
        i += 1
    return out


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
    if origin == "openraft":
        out = erase_valid(out, counts)
    if (origin, rel) in DEMUT_SELF:
        out = demut_self(out, DEMUT_SELF[(origin, rel)], counts)
    if in_tier(origin, rel):
        out = wrap_verus(out, counts, SPEC_STUBS.get((origin, rel), ""))
    if (origin, rel) in T4_EXTRA:
        text = "\n".join(out)
        for a, b in T4_EXTRA[(origin, rel)]:
            n = text.count(a)
            if n:
                text = text.replace(a, b)
                counts["T4 monomorphization (lines)"] = counts.get("T4 monomorphization (lines)", 0) + n * max(1, a.count("\n"))
        out = text.split("\n")
    for table in (O2_EXTRA, T3_EXTRA, T3_LATE, T3_LATE2, T3_LATE3, CARRIER, O3):
        if (origin, rel) not in table:
            continue
        text = "\n".join(out)
        for entry in table[(origin, rel)]:
            a, b, label = entry[:3]
            want = entry[3] if len(entry) > 3 else 1
            n = text.count(a)
            if n != want:
                first = a.split("\n")[0].strip()
                k = text.find(first)
                ctx = text[max(0, k - 300):k + 600] if k >= 0 else "(first line not found)"
                raise AssertionError(f"{origin}:{rel}: expected {want} match(es), found {n}:\n{a}\n--- context ---\n{ctx}")
            text = text.replace(a, b)
            counts[label] = counts.get(label, 0) + n
        out = text.split("\n")
    exp = None
    if (origin, rel) in EXPANSIONS:
        exp = EXPANSIONS[(origin, rel)]
        if origin == "openraft":
            exp = "\n".join(monomorphize(exp.split("\n"), counts))
        if in_tier(origin, rel):
            # the expansions of a region file go inside its `verus!` block (a trait impl for a type of
            # the block is checked there anyway, and an attribute on one of its methods needs the block)
            exp_lines = []
            for l in exp.split("\n"):
                if EXTERNAL_IMPL.match(l):
                    exp_lines.append("#[verifier::external]")
                    counts["impl marked external (formatting, validit)"] = counts.get("impl marked external (formatting, validit)", 0) + 1
                exp_lines.append(l)
            exp = "\n".join(exp_lines)
            k = len(out) - 1
            while out[k] != "} // verus!":
                k -= 1
            out = out[:k] + exp.rstrip("\n").split("\n") + [""] + out[k:]
            counts["proc-macro expansion appended (lines)"] = exp.count("\n")
            exp = None
    if (origin, rel) in FN_REPLACE:
        out = replace_fns(out, FN_REPLACE[(origin, rel)], counts)
    if (origin, rel) in TEST_DISABLE:
        text = "\n".join(out)
        k = len(re.findall(r"#\[cfg\(test\)\]\n((?:\s*#\[[^\n]*\]\n)*)(\s*)mod (\w+) \{", text))
        assert k == 1, (origin, rel, k)
        text = re.sub(r"#\[cfg\(test\)\]\n((?:\s*#\[[^\n]*\]\n)*)(\s*)mod (\w+) \{", lambda m: "#[cfg(any())]   // [O6] upstream test not run in the port: needs " + TEST_DISABLE[(origin, rel)] + "\n" + m.group(1) + m.group(2) + "mod " + m.group(3) + " {", text)
        counts[TEST_LABEL] = counts.get(TEST_LABEL, 0) + 1
        out = text.split("\n")
    if origin == "openraft" and rel in to3.FILE_TO_HANDLER:
        out = to3.transform_handler(out, to3.FILE_TO_HANDLER[rel], counts)
    if origin == "openraft" and rel == "engine/engine_impl.rs":
        out = to3.transform_engine(out, counts)
    if in_tier(origin, rel):
        out = mark_loop_fns(out, counts)
    out = o4.apply(out, (origin, rel), counts)
    out = unroute_test_code(out, counts)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, "w") as f:
        f.write(header(origin, rel))
        f.write("\n".join(out))
        if not out or out[-1] != "":
            f.write("\n")
        if (origin, rel) in APPEND:
            f.write(APPEND[(origin, rel)])
            counts["macro re-export appended"] = counts.get("macro re-export appended", 0) + 1
        if exp is not None:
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
# [O2, T4] the state-machine parameter `SM` (default `()`) is monomorphized the same way: the engine
# only forwards state-machine commands, and the unit state machine is the one of the type config
C_BOUND_LINE = re.compile(r"^\s*(where\s+)?(C\s*:\s*RaftTypeConfig(<[^>]*>)?|SM\s*:\s*RaftStateMachine(<[^>]*>)?)\s*,?\s*$")
C_BOUND_INLINE = re.compile(r"\s*\bwhere\s+(C\s*:\s*RaftTypeConfig(<[^>]*>)?|SM\s*:\s*RaftStateMachine(<[^>]*>)?)\s*,\s*")
C_BOUND_INLINE_END = re.compile(r"\s*\bwhere\s+(C\s*:\s*RaftTypeConfig(<[^>]*>)?|SM\s*:\s*RaftStateMachine(<[^>]*>)?)\s*(?=[{;]|$)")
C_ELEM = re.compile(r"^\s*(C\s*(:\s*RaftTypeConfig\b.*)?|SM\s*(=\s*\(\)|:\s*RaftStateMachine\b.*)?)$")
SM_NAME = re.compile(r"(?<![\w:])SM\b(?!\w|::)")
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
        new = new.replace("BoxAsyncOnceMut<'static, SM>", "BoxAsyncOnceMut<'static, ()>")
        counter = [0]
        new = mono_str(new, counter)
        if '"' not in new:
            new = SM_NAME.sub("()", new)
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
        for rx, rep in TEST_RULES:
            n = len(rx.findall(new))
            if n:
                new = rx.sub(rep, new)
                counts[TEST_LABEL] = counts.get(TEST_LABEL, 0) + n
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
    if origin == "openraft":
        out = erase_valid(out, counts)
    if in_tier(origin, rel):
        out = wrap_verus(out, counts, "")
    for table in (O2_EXTRA, T3_EXTRA, T3_LATE, T3_LATE2, T3_LATE3, CARRIER, O3):
        if (origin, rel) not in table:
            continue
        text = "\n".join(out)
        for entry in table[(origin, rel)]:
            a, b, label = entry[:3]
            want = entry[3] if len(entry) > 3 else 1
            n = text.count(a)
            if n != want:
                first = a.split("\n")[0].strip()
                k = text.find(first)
                ctx = text[max(0, k - 300):k + 600] if k >= 0 else "(first line not found)"
                raise AssertionError(f"{origin}:{rel}: expected {want} match(es), found {n}:\n{a}\n--- context ---\n{ctx}")
            text = text.replace(a, b)
            counts[label] = counts.get(label, 0) + n
        out = text.split("\n")
    if (origin, rel) in FN_REPLACE:
        out = replace_fns(out, FN_REPLACE[(origin, rel)], counts)
    if in_tier(origin, rel):
        out = mark_loop_fns(out, counts)
    out = to3.transform_carrier(out, counts)
    out = o4.apply(out, ("openraft-lift", spec["dest"]), counts)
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
